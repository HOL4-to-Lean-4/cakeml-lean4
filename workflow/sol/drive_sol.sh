#!/usr/bin/env bash
# Sol arm: first run of a workspace, then continue in a NEW codex session only when a run ended without a final answer
# (gateway error, disconnect, rate limit): the Opus and Sonnet runs were resumed only after usage limits, never after they
# had stopped on their own. A run that ends with a final message is finished, as for Claude.
#   usage: drive_sol.sh TRANSLATE_ROOT WSDIR [MAX_CONTINUATIONS]     outputs TRANSLATE_ROOT/logs/WSDIR[.cN].* (a folder of its own, so a
# stage-2 part never sees its siblings through the output mount)
set -uo pipefail
R=$(realpath "$1"); W=$2; MAX=${3:-8}; HERE=$(cd "$(dirname "$0")" && pwd); L="$R/logs"; mkdir -p "$L"
CONT="$L/continue_prompt.md"
cat > "$CONT" <<'P'
Your run was interrupted (connection or gateway error). Continue the task of BRIEF.md from where you stopped; check the current state of lean/ first. Same rules as before.
P
finished() { [ -s "$1.last" ] && python3 - "$1.raw" <<'PY'
import json, sys
ok = False
for l in open(sys.argv[1], errors="replace"):
    try: o = json.loads(l)
    except Exception: continue
    if o.get("type") == "turn.completed": ok = True
    if o.get("type") in ("turn.failed", "error"): ok = False
sys.exit(0 if ok else 1)
PY
}
[ -f "$L/$W.done" ] || bash "$HERE/run_sol.sh" "$R" "$W" "$R/$W/BRIEF.md" "$L/$W"
prev="$L/$W"; n=1
while ! finished "$prev" && [ "$n" -le "$MAX" ]; do
  echo "$(date -u +%FT%TZ) $W: run $(basename "$prev") ended without a final answer; continuing (c$n) after 120 s"
  sleep 120
  bash "$HERE/run_sol.sh" "$R" "$W" "$CONT" "$L/$W.c$n"; prev="$L/$W.c$n"; n=$((n+1))
done
finished "$prev" && echo "$(date -u +%FT%TZ) $W finished ($(basename "$prev"))" || echo "$(date -u +%FT%TZ) $W gave up after $MAX continuations"
