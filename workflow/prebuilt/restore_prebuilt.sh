#!/bin/bash
# Restore the prebuilt HOL4 + CakeML tree into /root/upstream from the release of the private raw repository.
#   bash restore_prebuilt.sh [TAG]        (as root; needs gh with access to HOL4-to-Lean-4/candle-hol4-lean4-raw,
#                                          or GH_TOKEN for plain curl)
# Then: export PATH=/root/upstream/polyml/bin:$PATH LD_LIBRARY_PATH=/root/upstream/polyml/lib \
#              HOLDIR=/root/upstream/HOL CAKEMLDIR=/root/upstream/cakeml
# Why each check: HOL heaps are tied to the poly binary and to the absolute prefix, so the script refuses another
# prefix and checks that the shipped poly runs on this machine (libgmp, glibc) and loads the HOL heap.
set -euo pipefail
REPO=HOL4-to-Lean-4/candle-hol4-lean4-raw
TAG=${1:-prebuilt-hol5da890e-cakeml080a3bd}
U=/root/upstream
D=${DL_DIR:-/root/prebuilt-dl}
[ "$(id -u)" = 0 ] || { echo "run as root (the tree must live at /root/upstream)"; exit 2; }
if [ -e $U/HOL ] || [ -e $U/cakeml ] || [ -e $U/polyml ]; then
  [ "${FORCE:-0}" = 1 ] || { echo "$U already has HOL/cakeml/polyml; set FORCE=1 to replace them"; exit 2; }
  rm -rf $U/HOL $U/cakeml $U/polyml
fi
command -v zstd >/dev/null || apt-get install -y zstd >/dev/null 2>&1 || { apt-get update -qq && apt-get install -y zstd >/dev/null; }
dpkg -s libgmp10 >/dev/null 2>&1 || apt-get install -y libgmp10 >/dev/null 2>&1 || true
mkdir -p "$D" $U
fetch() {  # asset name -> $D/name
  if command -v gh >/dev/null; then
    gh api -H "Accept: application/octet-stream" "repos/$REPO/releases/assets/$2" > "$D/$1"
  else
    curl -sSfL -H "Authorization: Bearer $GH_TOKEN" -H "Accept: application/octet-stream" \
      "https://api.github.com/repos/$REPO/releases/assets/$2" -o "$D/$1"
  fi
}
if command -v gh >/dev/null; then J=$(gh api "repos/$REPO/releases/tags/$TAG")
else J=$(curl -sSfL -H "Authorization: Bearer $GH_TOKEN" "https://api.github.com/repos/$REPO/releases/tags/$TAG"); fi
echo "$J" | python3 -c "import sys,json; [print(a['name'], a['id'], a['size']) for a in json.load(sys.stdin)['assets']]" > "$D/assets.txt"
s=$(date +%s)
while read -r name id size; do
  [ -f "$D/$name" ] && [ "$(stat -c %s "$D/$name")" = "$size" ] && continue
  echo "download $name ($((size/1048576)) MB)"; fetch "$name" "$id"
done < "$D/assets.txt"
(cd "$D" && sha256sum -c --quiet SHA256SUMS) || { echo "checksum mismatch"; exit 1; }
echo "downloaded and checked in $(( $(date +%s) - s ))s"
s=$(date +%s)
cat "$D"/upstream.tar.zst.part* | zstd -d -q -c | tar -C / -xpf -
echo "unpacked in $(( $(date +%s) - s ))s"
grep -q "\"prefix\": \"$U\"" $U/PREBUILT.json || { echo "tree was built for another prefix"; exit 1; }
export PATH=$U/polyml/bin:$PATH LD_LIBRARY_PATH=$U/polyml/lib HOLDIR=$U/HOL CAKEMLDIR=$U/cakeml
ldd $U/polyml/bin/poly | grep -q "not found" && { echo "poly misses a library:"; ldd $U/polyml/bin/poly; exit 1; }
poly -v | grep -q "5.9.2" || { echo "unexpected poly: $(poly -v)"; exit 1; }
echo 'val _ = print ("HOL-OK\n");' | $U/HOL/bin/hol --noconfig 2>/dev/null | grep -q HOL-OK \
  || echo 'val _ = print ("HOL-OK\n");' | $U/HOL/bin/hol 2>/dev/null | grep -q HOL-OK || { echo "HOL heap does not load"; exit 1; }
echo "restored: $(cat $U/PREBUILT.json | tr -d '\n')"
# statements of milestones 6-26: put them where mk_translate_ws.py looks for them (files already in manifest/ are kept)
if [ -f "$D/exports-m6-m26.tar.zst" ]; then
  zstd -d -q -c "$D/exports-m6-m26.tar.zst" | tar -C $U -xf -
  M="$(cd "$(dirname "$0")/../.." && pwd)/manifest"; n=0
  for e in $U/exports/milestone*; do
    t="$M/$(basename "$e")"; [ -d "$t" ] || continue
    for f in statements.jsonl export_counts.tsv; do [ -e "$t/$f" ] || { cp "$e/$f" "$t/$f"; n=$((n+1)); }; done
  done
  echo "statements: $(ls -d $U/exports/milestone* | wc -l) milestones in $U/exports, $n files copied to manifest/"
fi
[ "${KEEP_DL:-0}" = 1 ] || rm -rf "$D"
