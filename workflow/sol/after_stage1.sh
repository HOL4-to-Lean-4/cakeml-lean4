#!/bin/bash
# After Sol stage 1: stage 2 (4 parts in parallel), merge, build check. Stops before audit if the merged build fails.
set -uo pipefail
export PATH=$HOME/.elan/bin:$PATH WORK_ROOT=/root/work/cakeml_m1
T=$WORK_ROOT/translate_sol; S=/home/user/cakeml-lean4/workflow/sol; L=/root/work/sol_pipeline.log
log() { echo "$(date -u +%FT%TZ) $*" >> $L; }
while pgrep -f "drive_sol.sh $T ws1" >/dev/null; do sleep 60; done
(cd $T/ws1/lean && timeout 3600 lake build > $T/ws1_build.log 2>&1) && log "ws1 build ok" || { log "ws1 build FAILED; stop"; exit 1; }
cd /root/m1tools && python3 workflow/mk_translate_ws.py stage2 sol >> $L 2>&1 || { log "stage2 ws failed"; exit 1; }
for P in A B C D; do python3 $S/codex_brief.py $T/ws2$P/BRIEF.md >> $L; done
for P in A B C D; do (bash $S/drive_sol.sh $T ws2$P > $T/drive_ws2$P.log 2>&1) & done; wait
log "stage2 parts done"
cd /root/m1tools && python3 workflow/mk_translate_ws.py merge sol >> $L 2>&1
(cd $T/merged/lean && rm -rf .lake/build && timeout 3600 lake build > $T/merged_build.log 2>&1) && log "merged build ok" || log "merged build FAILED (merge repair needed)"
