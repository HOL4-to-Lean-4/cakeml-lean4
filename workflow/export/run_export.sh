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
# which theories to load together, by absolute path (sessions.py says why there can be several sessions)
python3 -I "$HERE/sessions.py" "$MS" "$TMP"
{ echo 'infix |> fun x |> f = f x;'
  # candle/overloading is a HOL4 project of its own: its built files name it $(candle_overloading)
  echo "val _ = holpathdb.extend_db {vname = \"CAKEMLDIR\", path = \"$CAKEMLDIR\"};"
  echo "val _ = holpathdb.extend_db {vname = \"candle_overloading\", path = \"$CAKEMLDIR/candle/overloading\"};"
  echo "val _ = use \"$HERE/export_theories.sml\";"
} > "$TMP/run.sml"
cd "$TMP"
# The bootstrap theories of milestone 26 load about 8 times faster from CakeML's compile heap with one GC thread
# (ag32Bootstrap: 3.5 instead of 27 minutes). The timeout keeps one export from blocking a whole prebuilt release.
HOLOPTS=(run); HEAP="$CAKEMLDIR/cv_translator/cake_compile_heap"
[ "$MS" = milestone26 ] && [ -f "$HEAP" ] && HOLOPTS=(--gcthreads=1 run "--holstate=$HEAP")
RAW=""
for t in "$TMP"/*.thys; do
  r="${t%.thys}.raw"; RAW="$RAW${RAW:+,}$r"
  EXPORT_THYS="$t" EXPORT_OUT="$r" timeout "${EXPORT_TIMEOUT:-7200}" "$HOLDIR/bin/hol" "${HOLOPTS[@]}" "$TMP/run.sml" > "$TMP/hol.log" 2>&1 || { tail -30 "$TMP/hol.log"; exit 1; }
done
cd "$REPO"
python3 -I "$HERE/postprocess.py" "$RAW" "$TSV" "$CAKEMLDIR" "$OUT"
rm -rf "$TMP"
