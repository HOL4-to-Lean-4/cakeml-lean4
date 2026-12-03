# Sol arm (milestone 1 extra experiment, DECISIONS 23-24)

| Script | What it does |
|---|---|
| `codex_brief.py BRIEF.md` | Replaces the tools paragraph of a translator brief with the Codex tools; nothing else changes. |
| `run_sol.sh ROOT WSDIR PROMPT OUT` | One `codex exec` run of gpt-6.2-sol (effort high, sandbox workspace-write, no network) through GPT_HH only, in a private mount namespace that shows only the workspace and the Lean toolchain. |
| `drive_sol.sh ROOT WSDIR` | First run, then a new run with a fixed "continue" prompt only if a run ended without a final answer (gateway error). Outputs in `ROOT/logs/`. |
| `run_claude_audit.sh UNITS/<name> OUT [PAR]` | Claude Opus 5.5 audit of the same audit units and `PROMPT.md` as Astra's, read-only tools, PAR units at a time. |
| `run_astra_audit.sh UNITS/<name> [PAR]` | Astra audit as `audit/run_audit.sh`, PAR units at a time, GPT_HH only. |
| `continue_sol.sh ROOT WSDIR [MAX]` | Continuation rounds after a run stopped on its own (DECISIONS 28): new sessions with a fixed continue prompt until a round changes no file, at most 4. |
| `after_stage1.sh` | Stage 2 (four parts in parallel), merge and build check, started when stage 1 ends. |

Workspaces are built with the milestone-1 tooling: `git worktree add /root/m1tools e175820`, `MODELS` there extended by
`"sol": "gpt-6.2-sol"`, `mk_translate_ws.py stage1 --which sol`, then `codex_brief.py` on `ws1/BRIEF.md`. The Batteries copy in
`ws1/lean/.lake/packages/` keeps its `.git` folder (Lake checks the package URL through git; without network, a copy without
`.git` makes Lake try to clone Batteries again).
