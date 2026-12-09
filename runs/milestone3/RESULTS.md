# Milestone 3: source-language results (8-9 December 2026)

Scope: the 27 new scripts of P10's M3 (`manifest/milestone3/`): the big-step/small-step equivalence
(`bigSmallEquiv.small_big_decs_equiv`), the completeness of the PEG parser (`pegComplete.completeness`) and the soundness
of type inference, 1,141 theorems in the script text and 379 definition blocks, on top of the released M1-M2 `lean/`.
Protocol: plan v3.5 P5 (Astra-led), DECISIONS 41-48. GPT-6.2 Astra translates, repairs and proves both its repaired and
its raw translation (P1 direct baseline); Claude Opus 5.5 audits stage 1, the merged translation and every repair; Gemini
Neon audits a blind sample of 6 modules (P11) and reviews every Opus finding (DECISIONS 14). The workflow is the one used
in M1-M2, with no model-specific check added (author, 8 December). GPT_HH did not answer at any probe, so every GPT call
went through SSS (DECISIONS 43); each run's log records the model the gateway reported, always the requested one.

**Target theorem of type inference.** `inferSound.infer_prog_sound` (and `infer_top_sound`) are inside a comment block
(lines 1005-1388 of `inferSoundScript.sml`) at the CakeML pin 080a3bd, so HOL4 does not prove them and they are not
translated. The type-inference end results at the pin are `infer_d_sound` and `infertype_prog_inc_sound` (DECISIONS 48).

## Main results

1. **Astra's translation had 3 errors, all of one kind: a nested formula or set written with the wrong shape.**
   - Stage 1 (S1-F1, `bigSmallInvariants.evaluate_ctxt`): HOL4's premise `BadRef ∨ IsThunk a b ∨ (NotThunk ∧ store_assign … =
     NONE)` became `(BadRef ∨ IsThunk a b ∨ NotThunk) → store_assign … = none → …`, so the Lean relation lacks two of HOL4's
     type-error cases.
   - Merged translation: `cmlPEG.PEG_exprs` and `gramProps.cmlG_applied` dropped elements of long nested `INSERT` chains
     (one `choice` subexpression of the `nMultOps` rule; four grammar productions).
   This continues Astra's pattern from M1-M2 (`runs/FINDINGS.md`, F1): its errors are in how a long formula is grouped or
   nested, not in what the constants mean. The scan found no lost polymorphism (0 blocking reports at every stage).
2. **Every method agreed on the same 3 errors.** Opus reported them (1 at stage 1, 2 after the merge); a fixed HOL4 check
   confirmed S1-F1's grouping (`ground/`); Neon reviewed all 3 and accepted each; Neon's blind audit of the 6 sampled modules
   found 1 error, `PEG_exprs`, which is Opus's (the other two are outside the sample). Proving the raw translation, Astra
   refuted exactly the statements these errors make false, with Lean-checked counterexamples (`prove/refuted/`):
   `PEG_exprs` and `cmlG_applied`, and 5 theorems of `bigSmallEquiv` that are false under the unrepaired `evaluate_ctxt`
   (`one_step_backward_type_error`, `evaluate_ctxt_T_total`, `evaluate_ctxts_T_total`, `evaluate_state_T_total`,
   `evaluate_dec_state_T_total`). It proved every other theorem of the raw translation. Unlike M1, where the prover found 4
   errors that every audit missed, here the prover found nothing the audits had not found.
3. **The repaired translation is fully proved.** Astra proved all 1,141 theorems of the repaired translation (0 `sorry`).
   `check_proved.py`: 0 statements and 0 definitions changed, no forbidden tokens; `check_frozen.py`: the M1-M2 base is
   unchanged; `scan.py --phase proved`: 0 blocking. `small_big_decs_equiv`, `completeness`, `infer_d_sound` and
   `infertype_prog_inc_sound` depend only on `propext`, `Classical.choice` and `Quot.sound`. The repaired translation is
   released as `lean/` (P1).
4. **Stage 1 stopped early again and used all 4 continuation rounds** (13, 91, 6 and 11 changed files after a first run of
   21 minutes), as in M1-M2 (DECISIONS 28). The cap, not completion, ended the rounds; the scan and the audits found no
   missing definition. Stage 2 needed one run per part (11-16 minutes each); all 1,138 assigned theorems have a
   `NAMES.tsv` row (3 names occur twice in the scripts and were assigned once each).

## Counts

| Measure | Astra translation |
|---|---|
| Scan, stage 1 / merged / repaired / proved: blocking | 0 / 0 / 0 / 0 |
| Opus stage-1 audit (27 units) | 1 (V-P, inductive) |
| Opus merged audit (27 units) | 2 (V-P, theorem statements) |
| Neon blind audit, 6 sampled modules (P11) | 1 (the same as Opus's `PEG_exprs`); Chapman estimate 1 |
| Neon review of Opus findings | 3 of 3 accepted |
| Repairs | stage 1: 1 finding, 1 round; merged: 2 findings, 1 round; delta audits 0 and 0 |
| Raw translation proved / refuted | 1,134 / 7 |
| Repaired translation proved | 1,141 |

## Proving (Astra; 4 parts, the split of stage 2; no proving hints; HOL4 proofs never in the workspace)

| Part (modules) | Repaired | Raw |
|---|---|---|
| A `Unify`, `CmlPEG`, `GramProps`, `MlMonadBase` (281) | all (73 min) | 279 proved, 2 refuted (85 min, +7 min cut) |
| B `InferProps`, `InferSound`, `TypeEDeterm`, `PegSound`, `BigClock` (284) | all (11 min, +164 min cut) | all (140 min) |
| C `Mlint`, `Infer`, `EnvRel`, `BigSmallEquiv`, `Determ`, `FunBigStepEquiv`, `SmallStepProps` (287) | all (137 min) | 5 refuted, rest proved (62 min, +26 min cut) |
| D `Mlvector`, `InferEComplete`, `InferESound`, `CmlNTProps`, `PegComplete`, `BigStepProps`, `Interp` (285) | all (91 min, +79 min cut) | all (196 min) |

A container restart on 9 December (about 03:25 UTC) stopped four running prover sessions ("cut"). They were rerun from
the workspace state, as DECISIONS 37 does for setup faults, and do not count towards P7's 4 continuation rounds. Every
workspace passed the blocking preflight before each start and again before the reruns (DECISIONS 47 changed which text
the preflight counts as proof text; the author decided it on 9 December). Astra ran in a private mount namespace without
the HOL4 sources, the other workspaces or the shared folder; every brief states that HOL4 proofs are not available.

## Cost (`costs.tsv`; GPT at OpenAI's official standard prices; Claude as Claude Code reports it)

| Step | Runs | Tokens in (cached) | Tokens out | US$ |
|---|---|---|---|---|
| Astra translation, stage 1 (first run + 4 rounds) | 5 | 61.4 M (98%) | 0.20 M | 39.89 |
| Astra translation, stage 2 (4 parts) | 4 | 26.2 M (98%) | 0.10 M | 19.14 |
| Astra repairs (stage 1, merged) | 2 | 0.53 M | 0.003 M | 0.96 |
| Astra proving, repaired | 5 | 205.7 M (99%) | 0.49 M | 117.10 |
| Astra proving, raw (direct baseline) | 8 | 324.8 M (99%) | 0.80 M | 187.98 |
| Opus audits (stage 1, merged, 2 delta audits) | 57 | 21.8 M | 0.27 M | 30.68 |
| **GPT total (Astra), priced runs** | | | | **365.07** |
| **Claude total (Opus audits)** | | | | **30.68** |

Every figure comes from the token usage the API reported for that run (DECISIONS 49). Four prover sessions have no such
record and are not priced:

| Cut session | Started (UTC, 9 Dec) | Ran for |
|---|---|---|
| `prove_rep_B/astra.cut1` (repaired, part B) | 00:41 | about 164 min |
| `prove_rep_D/astra.k1.cut1` (repaired, part D, round 2) | 02:06 | about 79 min |
| `prove_raw_C/astra.cut1` (raw, part C) | 02:59 | about 26 min |
| `prove_raw_A/astra.k1.cut1` (raw, part A, round 2) | 03:18 | about 7 min |

*Why they have no record:* Codex reports a run's usage once, in its final `turn.completed` event, and these runs used
`--ephemeral`, so Codex kept no session file with per-call usage. The container restart at about 03:25 UTC killed them
before that event, so neither their event logs (`*.cut1.raw`, which hold the commands and messages but no token counts)
nor any local file holds their usage. The SSS gateway keeps per-request logs only in its web dashboard, which the API key
cannot read. The GPT total is therefore the measured cost of the completed runs, and the true M3 cost is higher by the
cost of these four sessions: they ran about 276 of the 1,070 prover minutes (26%). For M4 and later, every call is
recorded as it happens (DECISIONS 49), so a restart can no longer lose usage.

Requests in the long-context tier cost more and the logs give totals per run, so the GPT figures are lower bounds in any
case. Neon used 1.80 M input and output tokens (11.7 M cache reads) for the blind audits and 0.23 M for the reviews, on
the author's subscription. The orchestrating Claude session is not included.

Per theorem, the measured M3 cost is US$0.35 (US$395.75 for 1,141 theorems; US$0.18 without the raw-translation proof),
against P9's estimate of US$0.23-0.33. One measured proof run of the repaired translation cost US$0.10 per theorem
(P9: US$0.098), but this excludes the two cut repaired sessions (243 of the 555 repaired-proof minutes), so the real figure
is higher: inference and parser proofs are longer than the M1-M2 logic proofs. Claude's measured share is 8% of the total
(P9 expected about a seventh).

## Files
`audit/` (Opus answers per unit: stage 1, stage-1 delta, merged, repair delta), `neon/` (blind audit and review prompts
and answers), `ground/` (HOL4 check of S1-F1), `repair_s1/`, `repair1/` (findings, Astra's repair notes),
`translate/` (Astra's final messages and continuation log), `scans/`, `prove/` (final messages, drive logs, strip
reports, merge and check logs, the two refutation files), `costs.tsv`, `costs_summary.tsv`, `neon_module_sample.json`.
Translations, proofs and transcripts: raw repository `cakeml-lean4/milestone3-work/`.

## Disclosures
Astra translates, repairs its own translation and proves it; Opus is the cross-family auditor and Neon audits blind.
The orchestrating session (Claude) chose the run settings within the frozen plan and is not independent of the Claude
models measured.
