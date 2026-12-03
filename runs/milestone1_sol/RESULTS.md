# Milestone 1, Sol arm (extra experiment, 3 December 2026)

GPT-6.2 Sol translated milestone 1 (the 25 scripts of the `typeSound` closure: 1,131 theorems, 604 definition blocks)
from the same inputs, briefs and rules as Opus 5.5 and Sonnet 5.5 (DECISIONS 23). Astra and Claude Opus 5.5 each audited
the result with the milestone-1 audit protocol (DECISIONS 24). At the author's request, GPT-6.2 Astra also ran stage 1 of
the same task. The main protocol and the released translation are unchanged. All GPT calls went through the GPT_HH
gateway, and each run's log records the model the gateway reported (always the requested one).

## Main results

1. **Sol stopped stage 1 early on its own, with a green build and a third of the work missing.** The first run ended
   after 52 minutes and about 190 actions. It had no context compaction and hit no limit. 7 of the 25 modules were empty
   (among them the parse-tree conversion and the type-soundness invariants), the top-level semantics was a placeholder,
   and `NAMES.tsv` had 35 rows. The transcript shows why: after five failed builds of `Semantics.lean` ("unknown
   tactic"), Sol replaced the definition with a placeholder, got the build green, wrote the bookkeeping files and ended
   with an honest list of the gaps. It treated a passing build as the finish line. In Codex a run ends with the model's
   first final answer, so nothing sent it back to the open items. Study 1 saw the same behaviour in Opus 4.7. This is
   the failure that the workflow's later checks exist for: a build check alone accepts an incomplete translation, while
   the name scan and the audit report the missing pieces.
2. **Continuation rounds closed the gap.** The Claude translators of milestone 1 were cut by usage limits into 5 (Opus)
   and 3 (Sonnet) sessions, each resumed with "continue the task", so they had received continuation prompts that Sol had
   not. Sol therefore got the same prompt in new sessions (DECISIONS 28): 4 rounds, with 70, 10, 8 and 5 changed files.
   After them every module had its definitions (604 blocks), `NAMES.tsv` had 2,974 rows and the build passed. The
   falling counts show the rounds converging, though the fourth round still changed files. So the cap of 4, not
   completion, ended them. The state at the first stop is kept in the raw repository (`translate_sol/ws1_firststop/`).
3. **Stage 2 needed no help.** Each of the four parts stated all its assigned theorems in one run (303, 281, 277, 276 of
   303, 276, 277, 275; the extra ones are added helper statements), and the merged project built without a merge repair.
   Stating theorems is more mechanical than designing definitions, which explains why the early stop did not repeat:
   the task has a clear end (every row of `ASSIGNMENT.tsv`).
4. **Lost polymorphism: Sol sits between Opus and Sonnet.** The type-variable scan reports 97 blocking cases on the
   merged Sol translation, against 29 (Opus) and 121 (Sonnet) before repair. On stage 1 alone, Sol has 69 and Astra 15.
   The same error class leads in all three Claude and GPT translations, so it is a property of the task (HOL4's implicit
   type variables, which a translator must make explicit) more than of one model family. Astra's low count shows a
   model can avoid most of it.
5. **Audit by Astra (same protocol as the Opus and Sonnet arms): 78 counted findings, plus 77 on datatype internals.**
   The 78 are V-P findings (55 on definitions, 23 on theorems); Astra reported 40 on Opus and 113 on Sonnet, so Sol again
   sits between them. The other 77 are V-C findings on constants that HOL4's `Datatype` package generates for its own
   encoding (`*_REP`, `*_ABS`, `*_CONS`). Sol gave Lean definitions to 127 of them (Astra as translator to 124), while Opus
   mapped 2 of 135 and wrote `-` for the rest. HOL4 saves only the bijection laws of these constants, so a concrete Lean
   value fixes what HOL4 leaves open: a V-C by the letter of the contract, but about an encoding detail that no CakeML
   theorem mentions and that a Lean `inductive` does not have. DECISIONS 29 therefore lists such findings separately and
   does not count them (they are marked `"internal": true` in `compare.json`). Without that rule the GPT arm would be
   ranked by a modelling habit, not by fidelity.
6. **The Claude audit agrees on most counted findings and adds a module Astra skipped.** Claude reported 54 counted
   findings (plus 7 on internals). 42 are shared with Astra, 36 are Astra-only and 12 Claude-only. All 12 Claude-only
   findings are lost polymorphism confirmed by the scan, 8 of them in `TypeSoundInvariants`, where Astra reported
   nothing. Of Astra's 36 lone findings the scan confirms 16; the other 20 are meaning differences (for example a premise
   whose scope changed in `nsAll2_nsLookup_none`). So the two auditors rarely contradict each other: the disagreement
   is mostly coverage, each one skipping places the other checks, and on internals it was scope (Claude reported only
   7 of the 77, as if it judged them out of scope too). This is why a second auditor from another family adds findings
   rather than noise.
7. **Neither audit finds every scan-confirmed case.** Of the 97 lost-polymorphism cases, Astra flags 53, Claude 49 and
   the two together 65; 32 are missed by both. This supports keeping the deterministic scan as a separate step: the
   audit models report what they notice, and a fixed check finds the systematic class completely.

## Cost (`costs.tsv`, ledger phase `m1-sol`; OpenAI standard prices, short-context tier, read 3 December 2026)

| Step | Runs | Tokens in (cached) | Tokens out | US$ |
|---|---|---|---|---|
| Sol translation (stage 1, 4 continuation rounds, stage 2 parts A-D) | 9 | 130.8 M (97.9%) | 0.48 M | 23.17 |
| Astra stage 1 (one resume, 4 rounds) | 5 | 59.2 M (97.0%) | 0.13 M | 42.31 |
| Astra audit of the Sol translation | 25 | 16.7 M (87.8%) | 0.16 M | 28.48 |
| Claude Opus audit of the Sol translation | 25 | 15.5 M (88.3%) | 0.25 M | 22.35 |

Prices per million tokens: gpt-6.2-sol 2.00 input, 0.10 cached, 10.00 output; gpt-6.2-astra 8.00, 0.40, 40.00; Claude
as Claude Code reports it. Requests in the long-context tier cost twice as much and the logs give totals per run, so the
GPT figures are lower bounds. Not counted: the first Astra stage-1 run and one Sol round, both cut by a container
restart before Codex wrote their usage, and the orchestrating session. Sol's whole translation cost about a fifth of
Opus's (US$116.50) and less than half of Sonnet's (US$57.98), because Sol's tokens are cheap and almost all cached;
it is also the reason its total tokens (131 M) are comparable to Claude's while the price is not.

## Rule breaches the models reported
Sol (round k2) ran `git` and listed the workspace's parent folder before reading the brief; the mount namespace showed
nothing outside the workspace, and git found no repository. Sol part B wrote a temporary file under `/tmp`. Astra ran
`git status` and `which lake`. No run had network access, and none wrote HOL4 proof text by its own report.

## Files
`audit_astra/`, `audit_claude/` (one answer per unit), `compare.json` (every finding with its auditor),
`scans/` (merged Sol, stage 1 of Sol and of Astra), `final_messages/`, `translation/sol_merged/` (the Sol translation,
no build files), `costs.tsv`. Transcripts and workspaces: raw repository `cakeml-lean4/milestone1-sol/`.
Tooling: `workflow/sol/`.

## Disclosure
The orchestrating session (Claude) chose the runner settings, the continuation rule's details, the matching of
findings by declaration name and the classification of internal constants, and it is not independent of the Claude
models measured. The findings were not settled (no Neon sample, no witness checks): the counts above are raw audit
reports and scan results.
