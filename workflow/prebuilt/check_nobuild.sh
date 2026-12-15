#!/bin/bash
# After a restore, run Holmake on every row of build_targets.tsv and report whether any build output changed.
#   bash check_nobuild.sh            -> prints rows, seconds, and the number of rebuilt files (expect 0)
# Why: Holmake decides by file times and dependencies; if the restore kept them, no theory is rebuilt.
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
U=/root/upstream
export PATH=$U/polyml/bin:$PATH LD_LIBRARY_PATH=$U/polyml/lib HOLDIR=$U/HOL CAKEMLDIR=$U/cakeml
STAMP=$(mktemp); sleep 1; s=$(date +%s); n=0; bad=0
while IFS=$'\t' read -r m d ts; do
  grep -qP "^$m\t$d\t" $U/PREBUILT_failed.tsv 2>/dev/null && continue
  tgts=""; for t in $ts; do tgts="$tgts ${t}Theory"; done
  (cd $U/cakeml/$d && $U/HOL/bin/Holmake $tgts > /tmp/check_nobuild.log 2>&1) || { echo "Holmake failed in $d"; bad=$((bad+1)); }
  n=$((n+1))
done < <(tail -n +2 "$HERE/build_targets.tsv")
changed=$(find $U/HOL $U/cakeml -newer "$STAMP" -type f \( -name '*.uo' -o -name '*.ui' -o -name '*.dat' -o -name '*Theory.sml' -o -name '*Theory.sig' -o -name '*.state' \) | wc -l)
echo "rows=$n holmake_failures=$bad seconds=$(( $(date +%s) - s )) rebuilt_files=$changed"
find $U/HOL $U/cakeml -newer "$STAMP" -type f \( -name '*.uo' -o -name '*.dat' -o -name '*.state' \) | head -20
[ "$changed" = 0 ] && [ "$bad" = 0 ]
