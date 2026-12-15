# Milestone 5: characteristic formulae and the proof-producing translator (15 December 2026)

Scope: the 21 scripts of P10's M5 (`manifest/milestone5/`): the characteristic-formula (CF) framework with its soundness
theorem `cf.cf_sound`, the proof-producing translator (`ml_translator`, `ml_prog`, `evaluate_dec`, `ml_pmatch`,
`ml_optimise`, the monadic base and store), `semanticsProps`, `cfTactics`, `xcf`, and the translator demos and tests:
911 theorems in the script text (905 distinct names in the workspace, 137 of them local) and 427 definition blocks, on top
of the released M1-M3 `lean/` (DECISIONS 66).
Protocol: plan v3.5 P5 with GPT-6.3 Astra in every Astra role (DECISIONS 65: effort high, context window 500k, SSS key
BACK2, BACK as fallback; every run used BACK2). Opus 5.5 audits as Claude Code subagents with the full-depth instruction
(DECISIONS 64), because agy's Claude quota was out until 17 December. Neon audits a blind sample of 5 modules (P11) and
reviews every accepted finding (DECISIONS 14).

## Main results

1. **Astra 6.3 made 4 kinds of error, all in stage 1, and none in the 905 stage-2 statements** (DECISIONS 68).
   - Lost polymorphism: `cf.letrec_pull_params`, `cf.fun_rec_aux` and the record update `idrec.f_fupd`.
   - Two swapped clauses in generated refinement invariants (`ML_TRANSLATOR_TEST_BAR2_v`, `AST_WORD_SIZE_v`). HOL4 prints
     the saved clauses in an order other than constructor order, and the Lean clauses paired the constructors with the
     printed right-hand sides by position. This is the same error kind as M3's three: the shape of a long formula.
   - 7 V-C definitions in `cfFFIType` (`Num` ... `Inner`): the script deletes their defining theorems
     (`delete_binding`, lines 324-327), so HOL4's saved theorems leave the constructors open, but the Lean definitions
     were concrete.
   Astra repaired all 12 in one round (9 minutes); the Opus delta audit of the 3 changed units found nothing.
2. **Proving the raw translation found none of these errors.** Astra proved every theorem of its raw translation, with 0
   refuted, although that translation keeps the swaps, the concrete FFI constructors and `f_fupd`'s lost type variable
   (the scan of the proved raw library still reports it). A consistent exchange of two type stamps and a too-concrete
   definition leave every saved statement provable. In M1 and M3 the raw prover refuted the statements that the errors
   made false (FINDINGS F2); here the audits and the scan were the only checks that saw the errors (FINDINGS F6).
3. **Opus found 11 of the 12 findings and the scan 3 (2 of them also Opus's); Neon accepted all 11 Opus findings.**
   Opus compared 1,482 declarations at stage 1 and 2,456 in the merged translation. Neon's blind audit of 5 modules of
   the merged (already repaired) translation found no counted error, in agreement with Opus's 0 merged findings. Its 8
   reports were 6 false claims from one wrong belief about HOL4's `pair_size` (HOL4 adds 1, `basicSizeScript.sml:14`, and
   so does the Lean base) and 2 correct observations about datatype-internal constants (`idrec_ABS`, `idrec_REP`), which
   are outside the count (DECISIONS 29, 70).
4. **The repaired translation is fully proved and released as `lean/`.** All 905 theorems are proved (0 `sorry`).
   `check_proved.py`: 0 statements and 0 definitions changed, no forbidden tokens; `check_frozen.py`: the M1-M3 base is
   unchanged; `scan.py --phase proved`: 0 blocking. `cf.cf_sound` and `cf.cf_sound'` depend only on `propext`,
   `Classical.choice` and `Quot.sound`.
5. **Translation was fast; one proving part was slow and expensive.** Stage 1 ran 16 minutes plus 4 continuation rounds
   (about 5 minutes each); the first run again stopped early (F1/F5 workflow point). Stage 2's four first runs ended within
   9 minutes. Proving took 45-84 minutes per part, except the repaired part D (`Cf`, the CF soundness proof), which took 281
   minutes and US$275.59, 61% of the milestone's GPT cost (see Proving).

## Counts

| Measure | Astra 6.3 translation |
|---|---|
| Scan blocking: stage 1 / after s1 repair / merged / repaired proved / raw proved | 3 / 0 / 0 / 0 / 1 (`f_fupd`, unrepaired by design) |
| Opus stage-1 audit (22 units, 1,482 declarations) | 11 (2 V-P lost polymorphism, 2 V-P swaps, 7 V-C) |
| Opus delta audit of the s1 repairs (3 units) | 0 |
| Opus merged audit (22 units, 2,456 declarations) | 0 |
| Neon blind audit, 5 sampled modules (P11) | 0 counted (6 false, 2 datatype-internal) |
| Neon review of Opus findings | 11 of 11 accepted |
| Repairs | stage 1: 12 findings, 1 round |
| Raw translation proved / refuted | 905 / 0 |
| Repaired translation proved | 905 |

## Proving (Astra 6.3; 4 parts, the split of stage 2; no proving hints; HOL4 proofs never in the workspace)

| Part (modules) | Repaired | Raw |
|---|---|---|
| A `MlTranslator` (337) | all, 84 min, US$21.54 | all, 74 min, US$20.83 |
| B `CfHeaps`, `CfHeapsBase`, `EvaluateDec`, `MlMonadStore`, `MlPmatch`, `MlTranslatorTest` (188) | all, 56 min, US$16.94 | all, 54 min, US$14.26 |
| C `CfApp`, `CfFFIType`, `MlOptimise`, `MlPmatchDemo`, `MlProg`, `MlTranslatorDemo`, `SemanticsProps` (191) | all, 61 min, US$18.87 | all, 45 min, US$17.63 |
| D `Cf`, `CfNormalise`, `CfStore`, `CfTactics`, `MlMonadTranslatorBase`, `Xcf` (189) | all, 281 min in 4 runs, US$275.59 | all, 58 min in 2 runs, US$18.04 |

Part D's two arms prove the same statements: raw and repaired differ only in `CfFFIType` and `MlTranslatorTest`
(DECISIONS 69). The repaired first run worked for 226 minutes, proved 113 theorems and cost US$253.72; three continuation
rounds (15, 29 and 13 minutes) proved the rest. Its prompt-cache hit rate was 63% at every context size, against 94-97% in
every other prover run, and its context grew to 450k tokens while the other parts stayed under 200k. The logs do not show
why the cache missed (no idle gaps over 5 minutes, same gateway key). Insight: on a hard part the cost of one agent run
can vary by an order of magnitude between two runs of the same model on the same statements, so per-milestone cost
estimates need a margin for such runs.

Every workspace passed the blocking preflight before each start (DECISIONS 71 made it skip WINDOW matches in the code of
released files; comments of every file and all new text stay checked). Astra ran in a private mount namespace without the
HOL4 sources; every brief states that HOL4 proofs are not available. Raw part D was started early on a slot freed by parts
B and C; `drive_astra_prove.sh` now runs one driver per part.

## Cost (`costs.tsv`; GPT at OpenAI's official standard prices, from the usage each run reported)

| Step | Runs | Tokens in (cached) | Tokens out | US$ |
|---|---|---|---|---|
| Astra translation, stage 1 (cut run, first run, 4 rounds) | 6 | 27.8 M (94%) | 0.11 M | 29.18 |
| Astra translation, stage 2 (4 parts + 1 round) | 6 | 12.5 M (90%) | 0.06 M | 16.82 |
| Astra repair (stage 1) | 1 | 0.73 M | 0.006 M | 1.46 |
| Astra proving, repaired | 7 | 168.6 M (81%) | 0.48 M | 332.93 |
| Astra proving, raw (direct baseline) | 5 | 82.9 M (96%) | 0.24 M | 70.76 |
| **GPT total (Astra 6.3)** | 25 | | | **451.15** |
| Opus audits (stage 1, delta, merged), Claude Code subagents | 47 + 1 mis-scoped | 4.39 M in total | | not priced |
| Neon blind audit (5) and review (3), subscription | 8 | 3.10 M uncached, 21.3 M cache read | 0.40 M | not priced |

The stage-1 run cut by the container restart at about 04:00 UTC kept its usage record (`ws1.cut1`, US$11.29) and is
included. Opus ran as Claude Code subagents, which report only a total token count per run, so its cost cannot be priced
(DECISIONS 64); the 4.39 M tokens include the mis-scoped `PreludeNew` run (0.09 M, DECISIONS 67). The orchestrating
session is not included.

Per theorem, M5 cost US$0.50 in GPT (US$451.15 for 911 theorems), or US$0.42 without the raw-translation proof (P9's
routine estimate: US$0.23-0.33; M4 with 6.3: US$0.41; M3 with 6.2: US$0.35). Had the slow repaired part-D first run cost as much as
the other parts' runs (about US$20), M5 would have cost about US$0.24 per theorem, inside the estimate; that one run moved
M5 above it.

## Workflow faults
- A container restart at about 04:00 UTC cut the first stage-1 run; it was rerun from the workspace state (DECISIONS 57
  practice), and its usage is counted.
- Astra put declarations in companion files (`*Extras`, `*Raw`, `*Carriers`, 6 new Prelude files) that the audit units
  did not include; `audit/extend_units.py` now attaches them, and one mis-scoped run is listed but not counted
  (DECISIONS 67).
- Undoing the `Cf` polymorphism repairs breaks stage 2, so the raw translation keeps them (DECISIONS 69); its refutation
  count is a lower bound.
- The prover preflight blocked on a WINDOW match in released M3 prover code (DECISIONS 71).
- One Lean build inside a prover session was killed for lack of memory while the M6-M26 HOL4 build ran beside it; the
  prover rebuilt and continued.

## Files
`audit/` (Opus answers and token usage per unit: stage 1, stage-1 delta, merged), `neon/` (blind audit and review
prompts and answers), `repair_s1/` (findings, Astra's repair notes), `translate/` (Astra's final messages),
`scans/`, `prove/` (final messages, drive logs, strip reports and preflight logs per part, merge and check logs),
`costs.tsv`, `neon_module_sample.json`. Translations, proofs and transcripts: raw repository `cakeml-lean4/milestone5-work/`.

## Disclosures
Astra translates, repairs its own translation and proves it; Opus is the cross-family auditor and Neon audits blind.
The orchestrating session (Claude) chose the run settings within the frozen plan and is not independent of the Claude
models measured.
