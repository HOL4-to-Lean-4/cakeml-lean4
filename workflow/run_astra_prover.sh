#!/usr/bin/env bash
# Run Astra (codex exec through tools/astra_gateway/codex_astra.sh) as a prover on PROVE_ROOT/ws, with
# everything that could hold HOL4 proofs or earlier Lean proofs hidden by a private mount namespace.
#   usage: run_astra_prover.sh PROVE_ROOT [MODEL] [PROMPT_IN_ROOT OUTNAME]      (needs root for unshare -m)
#   PROMPT_IN_ROOT/OUTNAME (added 4 Dec, plan v3.5 P7): a prompt file inside PROVE_ROOT (default ws/BRIEF.md) and the output
#   prefix (default astra), for continuation rounds in a new session.
# Writes PROVE_ROOT/astra.{raw,last,err,meta.json}. Run preflight_prover.py on PROVE_ROOT/ws first.
set -euo pipefail
R=$(realpath "$1"); MODEL=${2:-gpt-6.2-astra}; PIN=${3:-ws/BRIEF.md}; ON=${4:-astra}
HERE=$(cd "$(dirname "$0")" && pwd)
GWSRC=${ASTRA_GW_DIR:-$(dirname "$(dirname "$HERE")")/candle-hol4-lean4-study/tools/astra_gateway}
STAGE=$(mktemp -d /run/astra_stage.XXXX); cp "$GWSRC"/astra.py "$GWSRC"/codex_astra.sh "$GWSRC"/codex_usage.py "$STAGE"/
HIDE="/home /root/work /root/upstream /root/astra_ws /mnt /root/.claude /root/.codex /tmp ${ASTRA_HIDE_EXTRA:-}"
export R STAGE HIDE MODEL PIN ON
unshare -m --propagation private bash -c '
  set -e
  mkdir -p /run/astra_job; mount --bind "$R" /run/astra_job
  for d in $HIDE; do [ -e "$d" ] && mount -t tmpfs -o mode=0755 none "$d"; done
  mkdir -p /tmp
  cd /run/astra_job/ws
  SANDBOX=workspace-write bash "$STAGE/codex_astra.sh" /run/astra_job/ws "/run/astra_job/$ON" "$MODEL" < "/run/astra_job/$PIN"
'
rc=$?; rm -rf "$STAGE"; exit $rc
