#!/bin/bash
# Build Poly/ML 5.9.2, HOL4 and every CakeML theory of milestones 1-26 at the pins, at the paths the cloud drivers use,
# then export statements.jsonl for milestones 6-26 and pack the tree for a GitHub release.
#   sudo bash build_all.sh            (run as root; designed for a Colab VM, works in any Ubuntu container)
# Why these choices:
# - Paths are /root/upstream/{polyml,HOL,cakeml} because HOL heaps and .uo/.dat files store absolute paths and the
#   heap is tied to the poly binary that made it; a tree built elsewhere would not load in the cloud containers.
# - Poly/ML is the v5.9.2 tag from GitHub, configured like candle-hol4-lean4-study vendor/polyml
#   (--enable-intinf-as-int). The vendored copy differs from the tag only in Windows project files (checked 15 Dec).
# - Every script of manifest/milestone1..26/theories.tsv is a Holmake target (build_targets.tsv, 642 scripts in
#   182 directories), so any later milestone finds its whole closure built. A failed target is logged and the build
#   goes on, because one broken leaf must not stop the other milestones.
# env: J (parallel jobs, default nproc), LOG (default /root/prebuilt/logs), SKIP_EXPORT=1, SKIP_PACK=1
set -uo pipefail
HOL_PIN=5da890e716bb47caff1dd1adb23f074a83dd9ec2
CAKEML_PIN=080a3bdd0ff444663865436b59819714452f969d
POLY_TAG=v5.9.2
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="$(cd "$HERE/../.." && pwd)"
U=/root/upstream
W=/root/prebuilt; LOG=${LOG:-$W/logs}; mkdir -p "$U" "$LOG"
J=${J:-$(nproc)}
log() { echo "$(date -u +%FT%TZ) $*" | tee -a "$LOG/build.log"; }

log "start J=$J host=$(hostname) cpus=$(nproc) mem=$(free -g | awk '/Mem/{print $2}')G $(. /etc/os-release; echo $PRETTY_NAME)"
apt-get install -y libgmp-dev zstd rsync >/dev/null 2>&1 || { apt-get update -qq && apt-get install -y libgmp-dev zstd rsync >/dev/null; }

if [ ! -x $U/polyml/bin/poly ]; then
  rm -rf $U/polyml-src
  git clone -q --depth 1 --branch $POLY_TAG https://github.com/polyml/polyml.git $U/polyml-src
  (cd $U/polyml-src && ./configure --prefix=$U/polyml --enable-intinf-as-int > "$LOG/polyml.log" 2>&1 \
     && make -j"$J" >> "$LOG/polyml.log" 2>&1 && make compiler >> "$LOG/polyml.log" 2>&1 && make install >> "$LOG/polyml.log" 2>&1) \
     || { log "polyml FAILED"; exit 1; }
  rm -rf $U/polyml-src
  log "polyml done $($U/polyml/bin/poly -v | head -1)"
fi
export PATH=$U/polyml/bin:$PATH LD_LIBRARY_PATH=$U/polyml/lib HOLDIR=$U/HOL CAKEMLDIR=$U/cakeml

if [ ! -f $U/HOL/.prebuilt-hol-done ]; then
  [ -d $U/HOL ] || git clone -q https://github.com/HOL-Theorem-Prover/HOL.git $U/HOL
  (cd $U/HOL && git checkout -q $HOL_PIN && poly --script tools/smart-configure.sml > "$LOG/hol_configure.log" 2>&1 \
     && bin/build > "$LOG/hol_build.log" 2>&1) || { log "HOL build FAILED (see hol_build.log)"; exit 1; }
  touch $U/HOL/.prebuilt-hol-done
  log "HOL done"
fi

if [ ! -d $U/cakeml ]; then
  git clone -q https://github.com/CakeML/cakeml.git $U/cakeml && (cd $U/cakeml && git checkout -q $CAKEML_PIN)
  log "cakeml cloned"
fi

# One Holmake over all directories first. Why: the row loop below runs one directory at a time and leaves most cores
# idle (load 1.4 of 8 measured); in a single dependency graph, theories of different directories build side by side.
# Two separate Holmake processes would race on shared dependencies, so it must be one process.
# The helper folder must be inside cakeml/: Holmake finds holproject.toml, which links the directories, by walking up from
# the current folder. From outside, it wrote .uo files without the dependencies in other directories (54 failures, 16 Dec).
# PAR_J: one job per 8 GB of RAM, at most nproc, so several large theories at once do not run out of memory; the second
# pass with 2 jobs retries what failed for lack of memory. The row loop then finds the rows built and records results.
if [ "${SKIP_PAR:-0}" != 1 ] && [ ! -f "$W/.par-done" ]; then
  PAR_J=${PAR_J:-$(( $(free -g | awk '/Mem/{print $2}') / 8 ))}
  [ "$PAR_J" -gt "$J" ] && PAR_J=$J; [ "$PAR_J" -lt 1 ] && PAR_J=1
  mkdir -p $U/cakeml/par
  python3 - "$HERE/build_targets.tsv" > $U/cakeml/par/Holmakefile <<'P'
import sys
tgts = []
for l in list(open(sys.argv[1]))[1:]:
    m, d, ts = l.rstrip("\n").split("\t")
    tgts += ["$(CAKEMLDIR)/%s/%sTheory.uo" % (d, t) for t in ts.split()]
print("all: " + " ".join(dict.fromkeys(tgts)) + "\n.PHONY: all")
P
  pgrep -f "[m]emguard.sh" >/dev/null || { setsid nohup bash "$HERE/memguard.sh" > "$W/memguard.out" 2>&1 < /dev/null & }
  for k in "$PAR_J" 2; do
    s=$(date +%s); log "parallel pass start -j$k"
    (cd $U/cakeml/par && $U/HOL/bin/Holmake -k -j"$k" all > "$LOG/par_j$k.log" 2>&1); rc=$?
    log "parallel pass -j$k rc=$rc $(( $(date +%s) - s ))s"
    [ $rc = 0 ] && break
  done
  rm -rf $U/cakeml/par; touch "$W/.par-done"
fi

mkdir -p "$W/done"
tail -n +2 "$HERE/build_targets.tsv" | while IFS=$'\t' read -r m d ts; do
  key="$(echo "$d" | tr / _)"
  [ -f "$W/done/$key.$m" ] && continue
  tgts=""; for t in $ts; do tgts="$tgts ${t}Theory"; done
  s=$(date +%s)
  (cd $U/cakeml/$d && $U/HOL/bin/Holmake -j"$J" $tgts > "$LOG/holmake_${m}_${key}.log" 2>&1)
  rc=$?
  log "$m $d rc=$rc $(( $(date +%s) - s ))s"
  [ $rc = 0 ] && touch "$W/done/$key.$m" || echo -e "$m\t$d\t$rc" >> "$W/failed.tsv"
done
log "theories done; failed rows: $( [ -f $W/failed.tsv ] && wc -l < $W/failed.tsv || echo 0)"

if [ "${SKIP_EXPORT:-0}" != 1 ]; then
  mkdir -p "$W/exports"
  for n in $(seq 6 26); do
    (cd "$REPO" && bash workflow/export/run_export.sh milestone$n "$W/exports/milestone$n" > "$LOG/export_m$n.log" 2>&1)
    log "export milestone$n rc=$?"
  done
fi

[ "${SKIP_PACK:-0}" = 1 ] || bash "$HERE/pack.sh"
log "all done"
