#!/usr/bin/env bash
# Sol arm: Astra audit of every unit, as audit/run_audit.sh (same units, PROMPT.md, codex_astra.sh, read-only sandbox),
# but PAR units at a time (author, 3 Dec: the calls are independent) and GPT_HH only (no SSS fallback).
#   usage: run_astra_audit.sh UNITS_ROOT/<name> [PAR] [MODEL]
set -euo pipefail
R="$(cd "$1" && pwd)"; PAR=${2:-5}; M="${3:-gpt-6.2-astra}"
CA="${CODEX_ASTRA:-$(cd "$(dirname "$0")/../../.." && pwd)/candle-hol4-lean4-study/tools/astra_gateway/codex_astra.sh}"
mkdir -p "$R/out"; export R M CA GATEWAY
tail -n +2 "$R/units.tsv" | cut -f1 | xargs -P "$PAR" -I{} bash -c '
  [ -s "$R/out/{}.last" ] && exit 0
  ASTRA_GATEWAY=${GATEWAY:-GPT_HH} bash "$CA" "$R/{}" "$R/out/{}" "$M" < "$R/{}/PROMPT.md" || echo "unit {} rc=$?" >&2'
