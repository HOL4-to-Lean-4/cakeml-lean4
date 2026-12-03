#!/usr/bin/env bash
# Continuation rounds after a Codex translator stopped on its own (author, 3 Dec: "claude models do get the continue
# implicitly": the Opus and Sonnet stage-1 runs were cut by usage limits into 5 and 3 sessions, each resumed with
# "continue the task"). Each round is a new codex session with the same continue prompt (Codex exec cannot resume an
# ephemeral session; the state is in the workspace files). Rounds stop when a round changes no file (the model regards
# the task as done) or after MAX rounds (default 4 = the number of resumes Opus received in milestone 1 stage 1).
#   usage: continue_sol.sh TRANSLATE_ROOT WSDIR [MAX]      (SOL_MODEL selects the model; outputs logs/WSDIR.kN.*)
set -uo pipefail
R=$(realpath "$1"); W=$2; MAX=${3:-4}; HERE=$(cd "$(dirname "$0")" && pwd); L="$R/logs"; mkdir -p "$L"
P="$L/continue_round_prompt.md"
echo "Continue the task of BRIEF.md from where you stopped; check the current state of lean/ first. Same rules as before." > "$P"
for k in $(seq 1 "$MAX"); do
  [ -f "$L/$W.k$k.done" ] || bash "$HERE/run_sol.sh" "$R" "$W" "$P" "$L/$W.k$k"
  n=$(python3 -c "
import json,sys
n=0
for l in open(sys.argv[1],errors='replace'):
    try: o=json.loads(l)
    except Exception: continue
    if o.get('type')=='item.completed' and (o.get('item') or {}).get('type')=='file_change': n+=1
print(n)" "$L/$W.k$k.raw")
  echo "$(date -u +%FT%TZ) $W round k$k: $n file changes"
  [ "$n" -eq 0 ] && break
done
