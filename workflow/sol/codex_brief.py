#!/usr/bin/env python3
"""Sol arm (milestone 1 extra experiment): adapt a translator brief to Codex tools.

usage: codex_brief.py BRIEF.md      (rewrites the file in place; exit 1 if the tools paragraph is not found)
The only change: the tools paragraph of the "Environment" section names the Codex tools (shell, apply_patch) instead of
Claude Code's Read/Write/Edit/Glob/Grep/Bash. Every other word of the brief stays as the Opus and Sonnet translators had it."""
import io, re, sys

CODEX = ("Your tools are a shell and `apply_patch`. Use the shell only to read and search files inside your working directory\n"
         "(`cat`, `sed -n`, `head`, `ls`, `grep`, `rg`, `find`), to run `lake build ...` and `lake env lean ...` from `lean/`, and\n"
         "`date -u ...`. Write and edit files only with `apply_patch`, never with shell redirection or scripts. The sandbox has\n"
         "no network.")
p = sys.argv[1]
t = io.open(p, encoding="utf-8").read()
n, k = re.subn(r"Your tools are Read, Write, Edit, Glob, Grep and Bash\..*?with\s+pipes\s+or\s+redirections\.", CODEX, t, count=1, flags=re.S)
if k != 1:
    sys.exit("tools paragraph not found in " + p)
io.open(p, "w", encoding="utf-8", newline="\n").write(n)
print("adapted", p)
