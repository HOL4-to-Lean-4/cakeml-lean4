#!/bin/bash
# Export all theorem/definition statements of the theories of a milestone from the BUILT upstream theories
# (no --fast: the theories were built with proofs checked).
# usage: run_export.sh [MILESTONE] [OUT_DIR]   (defaults: milestone1, manifest/<MILESTONE>)
# The load path holds the .hol/objs directory of every script directory of the milestone and of all its base
# milestones (manifest/<m>/milestone.json "base"; derived from the theories.tsv files).
# env: EXPORT_TIMEOUT (seconds for the HOL step, default 7200), HOLDIR, CAKEMLDIR (defaults /root/upstream/...), POLYML_DIR
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="$(cd "$HERE/../.." && pwd)"
export HOLDIR="${HOLDIR:-/root/upstream/HOL}" CAKEMLDIR="${CAKEMLDIR:-/root/upstream/cakeml}"
# Poly/ML: set POLYML_DIR (holding bin/ and lib/), or have `poly` on PATH (the pinned v5.9.2 build).
if [ -n "${POLYML_DIR:-}" ]; then export PATH="$POLYML_DIR/bin:$PATH" LD_LIBRARY_PATH="$POLYML_DIR/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"; fi
command -v poly >/dev/null || { echo "poly not found: set POLYML_DIR"; exit 2; }
MS="${1:-milestone1}"
OUT="${2:-$REPO/manifest/$MS}"
TMP="$(mktemp -d)"
TSV="$REPO/manifest/$MS/theories.tsv"
[ -f "$TSV" ] || { echo "no $TSV"; exit 2; }
# theory names, from script paths
tail -n +2 "$TSV" | cut -f1 | while read -r p; do b="$(basename "$p")"; echo "${b%Script.sml}"; done > "$TMP/thys.txt"
# script directories of the milestone and its bases (last line = directory of the last theory of $MS)
python3 -I - "$REPO" "$MS" > "$TMP/dirs.txt" <<'PY'
import sys, os
sys.path.insert(0, os.path.join(sys.argv[1], "workflow"))
import modules
ms = modules.bases(sys.argv[2]) + [sys.argv[2]]
seen = []
for m in ms:
    for s in modules.theories(m):
        d = os.path.dirname(s)
        if d in seen: seen.remove(d)
        seen.append(d)
last = os.path.dirname(modules.theories(sys.argv[2])[-1])
seen.remove(last); seen.append(last)
print("\n".join(seen))
PY
LASTDIR="$(tail -n 1 "$TMP/dirs.txt")"
{ echo 'infix |> fun x |> f = f x;'
  echo 'val C = OS.Process.getEnv "CAKEMLDIR" |> valOf;'
  echo 'val _ = List.app (fn d => Meta.loadPath := (C ^ "/" ^ d ^ "/.hol/objs") :: !Meta.loadPath) ['
  sed 's/.*/  "&"/' "$TMP/dirs.txt" | paste -sd, -
  echo '];'
  echo "val _ = use \"$HERE/export_theories.sml\";"
} > "$TMP/run.sml"
# run inside the objs directory of the last theory's directory: HOL4's loader resolves the first module relative to
# the working directory; all other directories are given by absolute path.
cd "$CAKEMLDIR/$LASTDIR/.hol/objs"
# The bootstrap theories of milestone 26 load about 8 times faster from CakeML's compile heap with one GC thread
# (ag32Bootstrap: 3.5 instead of 27 minutes). The timeout keeps one export from blocking a whole prebuilt release.
HOLOPTS=(run); HEAP="$CAKEMLDIR/cv_translator/cake_compile_heap"
[ "$MS" = milestone26 ] && [ -f "$HEAP" ] && HOLOPTS=(--gcthreads=1 run "--holstate=$HEAP")
EXPORT_THYS="$TMP/thys.txt" EXPORT_OUT="$TMP/export.raw" timeout "${EXPORT_TIMEOUT:-7200}" "$HOLDIR/bin/hol" "${HOLOPTS[@]}" "$TMP/run.sml" > "$TMP/hol.log" 2>&1 || { tail -30 "$TMP/hol.log"; exit 1; }
cd "$REPO"
python3 -I "$HERE/postprocess.py" "$TMP/export.raw" "$TSV" "$CAKEMLDIR" "$OUT"
rm -rf "$TMP"
