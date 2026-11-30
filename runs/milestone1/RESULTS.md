# Milestone 1: semantics and type soundness (27-29 November 2026)

Scope: the 25 scripts of the `typeSound` closure, translated whole (DECISIONS 13; `manifest/milestone1/`, pins in
`PINS.md`): 1,131 theorems and 604 definition blocks. Workflow: plan v3.4, section "Phase 2", with DECISIONS 9-19.
Result: the repaired Opus 5.5 translation in `lean/`, every theorem proved, no `sorry`, no statement or definition
changed by the provers, scans clean.

## Steps and results

| Step | Sonnet 5.5 | Opus 5.5 |
|---|---|---|
| Stage 1 (definitions) and stage 2 (statements, parts A-D, merge) | builds; parts A and B both added `sorting.PERM`, fixed by a merge-repair run | builds |
| Scan before repair (`scans/`) | 121 blocking (TYVARS-LOST: lost polymorphism) | 29 blocking (TYVARS-LOST) |
| Astra audit before repair (`audit/sonnet`, `audit/opus`) | 113 findings | 40 findings |
| Settled (`audit/dispositions.json`) | 106 accepted (78 Neon, 21 type-variable scan, 2 check script, 5 author), 7 rejected (author) | 38 accepted (28 Neon, 6 type-variable scan, 3 check script, 1 Lean check), 2 rejected (author) |
| Accepted findings by class | V-P on definitions 61, V-P on theorems 37, V-C on definitions 8 | V-P on definitions 20, V-P on theorems 14, V-C on definitions 4 |
| Repairs (Opus only, DECISIONS 12) | not repaired (measured only) | round 1: 31 findings; re-audit of the 11 changed modules: 4 findings (incomplete or new lost polymorphism in `list_compare_def`, `toplevel_semi_dex_non0`, `type_ctor_long`, `nsMap_build_ctor_tenv`) and 5 scan blockers. Round 2 repaired them, with one `NAMES.tsv` mapping error fixed by hand; re-audit of the 4 changed modules: 0 findings; scan 0 blocking |
| Proving (Opus translation after repair) | | all theorems proved; see below |

Neon (Gemini Neon, separate session) reviewed the stratified sample of DECISIONS 14 (24 units) and accepted
every sampled finding, and the one re-audit unit sent to it after round 1. It rejected none, so the sample measured no
disagreement between the two reviewers.
The fixed HOL4/Lean check script (`workflow/ground/ground.py`) settled 5 findings and could not settle 14; the author
broke those ties (`ties_milestone1.md`).

The type-variable scan found 121 cases of lost polymorphism in the Sonnet translation. Astra reported 113 findings on that translation;
21 of them were confirmed by the scan. Lost polymorphism is the largest error class in both translations.

## Proving

| Run | Translation | Parts | Result |
|---|---|---|---|
| Opus 5.5, 4 provers | repaired | A (Misc), D (6 modules) | all proved |
| Opus 5.5 | repaired | B (6 modules), C (5 modules) | stopped by the author at 23 (B) and 29 (C) unproved theorems to save weekly usage |
| GPT-6.2 Astra (test, author's decision 29 Nov) | repaired, from the Opus state of B and C | B, C | the 52 remaining theorems all proved (B 75 min, C 60 min) |
| Opus 5.5, 4 provers (Claude-only baseline) | unrepaired (before audit) | A-D | all proved except 18: 17 in part B (the prover stopped on its own after 824 turns and 126 minutes, saying it had run out of budget; no turn, time or cost limit was set and no usage limit was hit: `do_app` cases, `op_type_sound`, `exp_type_sound` and the theorems that depend on it), 1 refuted |

Opus 5.5 ran at effort `high` in every run. In both translations it stalled at the same place: the case
analysis of `do_app` (a match over all primitive operations). Its notes say `simp` and `split` cannot unfold `do_app`
("matcher blow-up"). In the baseline, part B made 191 edits to `SemanticPrimitivesProps.lean`
in 824 turns and three context compactions (context up to 383K tokens). It then stopped on its own with the `do_app`
theorems and everything that depends on them unproved. The Opus prover of the repaired part B was stuck on the same
group when it was paused (23 theorems left in the same two files). Astra proved them by first writing per-operation case lemmas
(`CakeML/Aux/PartB/PrimitiveCases.lean`).

The baseline prover refuted `evaluateProps.pmatch_not_type_error_EQ` of the unrepaired translation: for an empty type
`α` its hypothesis is vacuous (HOL4 types are never empty). Astra had reported this, and repair round 1 added
`[Nonempty α]`; the repaired statement was proved.

Checks on the merged proofs (`workflow/check_proved.py` against the repaired translation, `scan.py --phase proved`):
1,168 theorem declarations compared, 0 statements changed, 0 definitions changed, 0 `sorry`, no forbidden tokens;
scan 0 blocking. The 146 MISSING-THM reports are HOL4 definition equations (`_def`, `_ind`, `_cases`, ...), which
the translation states as definitions. A scan of every prover's tool calls finds no path outside its workspace
(other than its own scratch files), no HOL4 source, and no network or git command. Astra ran in a private mount namespace that hid
the HOL4 sources, the other workspaces, the transcripts and the shared folder (`workflow/run_astra_prover.sh`).
Merging the four parts needed one fix: 12 helper lemmas of part B had the same names as helpers of part A
(`Aux.SNOC_eq` and others); they were renamed `Aux.PartB_*`.

## Cost (`ledger/costs.csv`, phase `m1`; Claude at API prices as Claude Code reports them)

| Step | Claude US$ | Tokens |
|---|---|---|
| Sonnet translation (stage 1, stage 2, merge repair) | 57.98 | 169.3 M |
| Opus translation (stage 1, stage 2) | 116.50 | 189.5 M |
| Opus repairs (2 rounds) | 5.60 | 10.4 M |
| Opus proving of the repaired translation | 126.32 | 213.8 M |
| Opus proving, Claude-only baseline | 153.41 | 265.8 M |
| **Claude total** | **459.81** | 848.8 M |
| Astra audits (65 calls) | 46.11 | 26.1 M (89% cached) |
| Astra proving test (2 runs) | 48.97 | 86.4 M (99% cached; 0.9 M uncached input, 0.19 M output) |
| **Astra total** | **95.06** | 112.5 M |

Over 90% of the Claude tokens are cache reads. Astra is priced at OpenAI's standard API rates for gpt-6.2-astra
(US$8 input, US$0.40 cached input, US$40 output per million tokens; model page read 30 November 2026), including
each run's probe call. Requests above 272K input tokens cost more (input and cache twice, output 1.5 times); the logs
give totals per run, not per request, so this is a lower bound. Astra ran through a gateway, which bills differently. Not in the table: the orchestrating session (about US$50 at list
prices, estimated from its own usage log), the Sonnet helper that ported the scripts, the minutes of the Opus provers B
and C after their last resume (stopped before a result was written), and Neon's tokens (recorded in its own session).
The pilot (phase `pilot`, US$21.41) is separate.

## Problems found and fixed during the milestone
- Pushes went to a stale local `main`; fixed by pushing `HEAD:main`.
- Scan false alarms (relation arguments counted as type binders, guillemet names, out-of-scope constants, a type and a
  constant sharing a `NAMES.tsv` key); a TYVARS-LOST check was added and made blocking (DECISIONS 12c).
- `ledger.py` summed the cumulative cost of resumed sessions; it now takes the largest value per session (`--merge`).
- Usage limits interrupted most runs; `drive_translate.sh` resumes at the reset time. Container restarts killed the
  drivers several times; they were restarted by hand.
- The preflight strips comment lines that match HOL4 proof text; the merge restores the original comments.
- Lake re-cloned Batteries in prover workspaces (a `.git` the preflight flags); it holds no HOL4 text.

## Records
`audit/` (Astra answers and meta per unit, dispositions, Neon samples, check-script results, repair lists),
`scans/`, `ties_milestone1.md` (with the author's decisions), `final_messages/` (last message of every run),
`prove/` (strip reports, Astra meta). Transcripts: private raw repository, `cakeml-lean4/milestone1-2026-11-29/`.
Known issues: `KNOWN_ISSUES.md`.

## Disclosures
Astra audits the translations and was also used as a prover in this milestone (a test on 52 theorems). Its audit of
a module came before any proving. The orchestrating Claude session chose some of the settings (part split,
sample seed) and is not independent of the models measured.
