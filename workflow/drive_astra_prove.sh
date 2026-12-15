#!/bin/bash
# Astra prover of one part: first run, then (plan v3.5 P7) continuation rounds in new sessions with a fixed prompt while
# theorems of the part are still `sorry`, at most 4 rounds; a round that changes no file ends the rounds. Gateway refusals
# make codex_astra.sh wait (GW_WAIT) on GPT_HH. PROVER_MODEL (default gpt-6.2-astra) picks the model. usage: drive_astra_prove.sh PROVE_ROOT
set -uo pipefail
R=$(realpath "$1"); HERE=$(cd "$(dirname "$0")" && pwd); export GW_WAIT=${GW_WAIT:-21600} ASTRA_GATEWAY=${GATEWAY:-GPT_HH}
# One driver per part: a second start on a part whose driver is alive exits (e.g. a part started early by hand).
if [ -s "$R/DRIVER.pid" ] && kill -0 "$(cat "$R/DRIVER.pid")" 2>/dev/null; then echo "driver already running on $R (pid $(cat "$R/DRIVER.pid"))"; exit 0; fi
echo $$ > "$R/DRIVER.pid"
open_count() { python3 - "$R" <<'PY'
import re, sys, os
r = sys.argv[1]; b = open(os.path.join(r, "ws", "BRIEF.md")).read()
m = re.search(r"Prove only the `sorry` theorems in these files \(paths under `lean/`\): (.*?)\. Theorems", b, re.S)
n = 0
for f in re.findall(r"`([^`]+\.lean)`", m.group(1)):
    t = open(os.path.join(r, "ws", "lean", f), errors="replace").read()
    n += len(re.findall(r"\bsorry\b", re.sub(r"/-.*?-/|--[^\n]*", "", t, flags=re.S)))
print(n)
PY
}
# PREFLIGHT_ARGS: e.g. the --manifest list the workspace was built with (default: every milestone manifest)
[ -n "${SKIP_PREFLIGHT:-}" ] || python3 "$HERE/preflight_prover.py" "$R/ws" ${PREFLIGHT_ARGS:-} > "$R/preflight.log" 2>&1 || { echo "PREFLIGHT FAILED $R"; exit 1; }   # SKIP_PREFLIGHT: resume of a workspace that already holds the prover's own proofs
[ -s "$R/astra.last" ] || bash "$HERE/run_astra_prover.sh" "$R" "${PROVER_MODEL:-gpt-6.2-astra}" ws/BRIEF.md astra
echo "Continue the task of ws/BRIEF.md from where you stopped: some theorems of your part are still \`sorry\`. Check the current state of lean/ first. Same rules as before." > "$R/continue_prompt.md"
for k in $(seq ${FIRST_K:-1} 4); do
  n=$(open_count); echo "$(date -u +%FT%TZ) $(basename $R): $n sorry left before round k$k"
  [ "$n" -eq 0 ] && break
  h0=$(find "$R/ws/lean" -name '*.lean' -newer "$R/continue_prompt.md" | wc -l)
  touch "$R/continue_prompt.md"
  bash "$HERE/run_astra_prover.sh" "$R" "${PROVER_MODEL:-gpt-6.2-astra}" continue_prompt.md "astra.k$k"
  ch=$(find "$R/ws/lean" -name '*.lean' -newer "$R/continue_prompt.md" | wc -l)
  echo "$(date -u +%FT%TZ) round k$k changed $ch files"; [ "$ch" -eq 0 ] && break
done
echo "$(date -u +%FT%TZ) $(basename $R) final: $(open_count) sorry left"
# DECISIONS 58: a sorry count is read only together with a build of the part
(cd "$R/ws/lean" && PATH=$HOME/.elan/bin:$PATH timeout 3600 lake build > "$R/final_build.log" 2>&1) && echo "$(date -u +%FT%TZ) $(basename $R) final build ok" || echo "$(date -u +%FT%TZ) $(basename $R) final build FAILED"
