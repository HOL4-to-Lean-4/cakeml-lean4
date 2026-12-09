#!/usr/bin/env bash
# Sol arm (milestone 1 extra experiment): one GPT-6.2 Sol translator run (codex exec) in TRANSLATE_ROOT/WSDIR.
#   usage: run_sol.sh TRANSLATE_ROOT WSDIR PROMPT_FILE OUTPREFIX       (needs root for unshare -m)
# Like run_astra_prover.sh: a private mount namespace shows the model only its workspace (bound at /run/sol_job/ws) and
# the Lean toolchain; the HOL4 and CakeML trees, the repository clones, the other workspaces, transcripts and the shared
# folder are hidden. Codex sandbox workspace-write (no network). Gateway GPT_HH only (author, 3 Dec), effort high
# (as Opus and Sonnet). Writes OUTPREFIX.{raw,last,err,meta.json} (meta.json: reported model, token usage, seconds, rc).
set -euo pipefail
R=$(realpath "$1"); W=$2; P=$(realpath "$3"); OUT=$(realpath -m "$4"); MODEL=${SOL_MODEL:-gpt-6.2-sol}
HERE=$(cd "$(dirname "$0")" && pwd)
GWSRC=${ASTRA_GW_DIR:-$(dirname "$(dirname "$HERE")")/../candle-hol4-lean4-study/tools/astra_gateway}
GWSRC=$(realpath "$GWSRC")
STAGE=$(mktemp -d /run/sol_stage.XXXX); cp "$GWSRC"/astra.py "$GWSRC"/codex_astra.sh "$GWSRC"/codex_usage.py "$STAGE"/; cp "$P" "$STAGE/PROMPT.md"
OUTD=$(dirname "$OUT"); mkdir -p "$OUTD"
HIDE="/home /root/work /root/upstream /root/astra_ws /root/m1tools /root/m1raw /mnt /root/.claude /root/.codex /tmp ${SOL_HIDE_EXTRA:-}"
export R W STAGE HIDE MODEL OUT OUTD GATEWAY
date -u +%FT%TZ > "$OUT.start"
unshare -m --propagation private bash -c '
  set -e
  mkdir -p /run/sol_job/ws /run/sol_out; mount --bind "$R/$W" /run/sol_job/ws; mount --bind "$OUTD" /run/sol_out
  for d in $HIDE; do [ -e "$d" ] && mount -t tmpfs -o mode=0755 none "$d"; done
  mkdir -p /tmp
  cd /run/sol_job/ws
  ASTRA_GATEWAY=${GATEWAY:-GPT_HH} SANDBOX=workspace-write PATH="$HOME/.elan/bin:$PATH" bash "$STAGE/codex_astra.sh" /run/sol_job/ws "/run/sol_out/$(basename "$OUT")" "$MODEL" < "$STAGE/PROMPT.md"
' && rc=0 || rc=$?
rm -rf "$STAGE"; echo "rc=$rc" > "$OUT.done"; date -u +%FT%TZ >> "$OUT.done"; exit $rc
