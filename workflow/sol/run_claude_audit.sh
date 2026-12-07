#!/usr/bin/env bash
# Sol arm (milestone 1 extra experiment): Claude Opus 5.5 audit of every unit of one translation, with the same units and
# PROMPT.md as the Astra audit (run_audit.sh), for a cross-family second audit of the GPT-translated arm.
#   usage: run_claude_audit.sh UNITS_ROOT/<name> OUT_DIR [PAR] [MODEL]     (PAR units at a time, default 5)
# Each unit is copied to a private folder; `claude -p` there with Read, Glob and Grep only (read-only, as Astra's read-only
# sandbox), effort high, no other settings (--setting-sources ""), every other folder of the machine denied.
# Writes OUT_DIR/<unit>.{jsonl,err,last}; split_batches.py is not needed (units are per module, as in milestone 1).
set -euo pipefail
R=$(realpath "$1"); O=$(realpath -m "$2"); PAR=${3:-5}; M=${4:-claude-opus-5-5}
mkdir -p "$O"; J=/root/claude_audit_job/$(basename "$O"); mkdir -p "$J"   # one job folder per output: concurrent audits of two arms share module names
cat > "$J/settings.json" <<'S'
{"permissions": {"allow": ["Read(./**)", "Glob", "Grep"],
 "deny": ["Read(//home/**)", "Read(//root/work/**)", "Read(//root/upstream/**)", "Read(//mnt/**)", "Read(//root/m1tools/**)",
          "Read(//root/m1raw/**)", "Read(~/.claude/**)", "Read(~/.codex/**)", "Read(~/.config/**)", "Read(~/.ssh/**)",
          "Edit", "Write", "Bash", "WebFetch", "WebSearch", "Task", "Agent"]}}
S
export R O M J
tail -n +2 "$R/units.tsv" | cut -f1 | xargs -P "$PAR" -I{} bash -c '
  mod={}; [ -s "$O/$mod.last" ] && exit 0
  U="$J/u_$mod"; rm -rf "$U"; cp -r "$R/$mod" "$U"
  ( cd "$U" && env -u CLAUDECODE claude -p "$(cat PROMPT.md)" --model "$M" --effort high --settings "$J/settings.json" \
      --setting-sources "" --strict-mcp-config --disable-slash-commands --tools "Read,Glob,Grep" --permission-mode dontAsk \
      --output-format stream-json --verbose < /dev/null > "$O/$mod.jsonl" 2> "$O/$mod.err" ) || echo "unit $mod rc=$?" >&2
  python3 -c "
import json, sys
r = None
for l in open(sys.argv[1], errors=\"replace\"):
    try: o = json.loads(l)
    except Exception: continue
    if o.get(\"type\") == \"result\": r = o
if r and not r.get(\"is_error\") and r.get(\"result\"):
    open(sys.argv[2], \"w\").write(r[\"result\"])
" "$O/$mod.jsonl" "$O/$mod.last"
  rm -rf "$U"'
