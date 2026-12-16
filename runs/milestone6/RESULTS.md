# Milestone 6: basis containers and monadic translation (15-16 December 2026)

Scope: the 55 scripts of P10's M6 (`manifest/milestone6/`): the basis library programs and proofs (`ListProg` ... `Word8ArrayProof`,
the pure `mlmap`, `mlset`, `mlrat`, `mloption`, `mlprettyprinter`), `cfDiv`, `cfLetAuto`, `cfMain`, the monadic translator
`ml_monad_translator` with `ml_monadBase`'s CF layer `cfMonad`, and the 15 monadic translator examples: 758 theorem commands
in the script text, 25,585 lines. Stage 2 stated 753 assigned theorems (751 distinct names; `cfDiv` stores `gify` and
`lprefix_mono_lprefix` twice), on top of the released M1-M3 + M5 `lean/` (DECISIONS 77). The HOL4 example theory
`balanced_map` (`examples/data-structures/balanced_bst`), used by `mlmap`, was added to the manifest during the milestone
(DECISIONS 78).
Protocol: plan v3.5 P5 with GPT-6.3 Astra in every Astra role (DECISIONS 65: effort high, context window 500k, SSS key BACK2,
BACK as fallback; every run used BACK2). Opus 5.5 audits as Claude Code subagents with the full-depth instruction
(DECISIONS 64, `audit/opus_subagent_instruction.md`), because agy's Claude quota is out until 17 December. Neon audits a
blind sample of 11 modules (P11) and reviews every accepted finding (DECISIONS 14).

## Main results

1. **All errors were in stage 1 again: 6 counted Astra errors, plus 3 in a library Astra had to reconstruct** (DECISIONS
   78-79).
   - 3 wrong character literals in `StringProg` (`char_escape_seq_v`, `escape_str_v`, `escape_char_v`): `CHR 92` (the
     backslash) where the saved closures have `#"\""` (`CHR 34`).
   - 2 side conditions with an extra index argument (`VectorProg.foldr_aux_side`, `foldri_aux_side`).
   - 1 `Int` for `num` (`array_local_stateProg.farray_init_farray2`).
   - Not counted (workspace fault, DECISIONS 78): 3 errors in `balanced_map`, which was missing from the workspace and which
     Astra rebuilt from memory (one flipped comparison order, two lost type generalizations).
   Astra repaired all 9 in one round (13 minutes); the Opus delta audit of the changed declarations found nothing. The 753
   stage-2 statements had no error.
2. **Proving the raw translation again found none of the errors** (FINDINGS F7, second instance). The raw translation keeps
   the 3 wrong characters, `Int` for `num` and the 3 `balanced_map` errors (the `VectorProg` repair stays, because stage 2
   states the side conditions with 4 arguments, DECISIONS 69 practice). Astra proved all 753 raw statements with 0 refuted
   and no suspected statement. A wrong escape character changes a generated CakeML string program, but no saved theorem
   states what the escape output is, so every statement stays provable.
3. **The cross-family audits agree: Opus 10 findings (9 accepted), Neon 0 in its blind sample, the scan 0.** Opus found
   every counted error; its one false finding (`SetProg.empty_1_v` V-C) was rejected by Neon's review (DECISIONS 79). Opus
   repeated the same claim in the merged audit, and it is rejected for the same reason. Neon's blind audit of 11 modules
   (915 declarations compared) found no error, which agrees with Opus's 0 new findings in those modules after repair.
4. **The repaired translation is fully proved and released as `lean/`.** All 753 statements are proved (0 `sorry`).
   `check_proved.py`: 0 statements and 0 definitions changed, no forbidden tokens; `check_frozen.py`: the M1-M3 + M5 base is
   unchanged; `scan.py --phase proved`: 0 blocking after one fix round (result 5). Every theorem in the M6 modules, Astra's
   helpers and generated lemmas included (5,205 in the repaired library, 5,338 in the raw one), depends only on `propext`,
   `Classical.choice` and `Quot.sound` (`Lean.collectAxioms`, `prove/axioms_check.lean`).
5. **The scan blocked `decide +kernel`, which the prover brief does not forbid.** The proved-phase scan counts the tactic
   with `native_decide`. The raw proofs used it 68 times (`MapProg` 59, `DoubleProg` 6, `CfDiv` 3), the repaired proofs 6
   times (`DoubleProg` 1, `Aux/M6PartC/Spacing` 5). `#print axioms` showed no extra axiom (the kernel checks these proofs;
   no `Lean.ofReduceBool`). The scan stays as it is: one extra Astra round per affected part replaced every use (with
   `grind`, plain `decide` or helper lemmas), 2-3 minutes and US$0.68-0.99 per part; statements unchanged (DECISIONS 80).

| Measure | Astra 6.3 translation |
|---|---|
| Scan blocking: stage 1 / after s1 repair / merged / repaired proved / raw proved | 0 / 0 / 0 / 0 (6 before the fix round) / 0 (68 before) |
| Opus stage-1 audit (56 units, 3,756 declarations) | 10 (6 counted V-P, 3 V-P in the rebuilt `balanced_map`, 1 false V-C) |
| Opus delta audit of the s1 repairs (4 units) | 0 |
| Opus merged audit (56 units, 4,488 declarations) | 0 new (1 repeat of the rejected `empty_1_v` claim) |
| Neon blind audit, 11 sampled modules (P11) | 0 |
| Neon review of Opus findings | 9 of 10 accepted |
| Repairs | stage 1: 9 findings, 1 round |
| Raw translation proved / refuted | 753 / 0 |
| Repaired translation proved | 753 |

## Proving (Astra 6.3; 4 parts, the split of stage 2; no proving hints; HOL4 proofs never in the workspace)

| Part | Theorems | Repaired | Raw |
|---|---|---|---|
| A `MlbasicsProg`, `TestAssumProg`, `TestRun`, `MlMonadTranslator` | 189 | 81 min, 1 run, US$15.51 | 56 min, 1 run, US$13.88 |
| B `IntProg`, `MapProg`, `PrettyPrinterProg`, `Mlrat`, `RatProg`, `RuntimeFFI`, `RuntimeProof`, `Word64Prog`, `Word8Prog`, `CfDiv`, `CfMonad` | 188 | 129 min, 3 runs, US$50.79 | 146 min, 2 runs + fix, US$61.33 |
| C `CharProg`, `ClFFI`, `CommandLineProof`, `DoubleFFI`, `DoubleProg`, `ListProof`, `VectorProg`, `CfLetAuto`, `CfMain`, `PolyArraySortProg`, `StdPrelude` | 188 | 99 min, 2 runs + fix, US$32.45 | 107 min, 2 runs + fix, US$33.20 |
| D `ArrayProof`, `HashtableProof`, `ListProg`, `Mlmap`, `Mlprettyprinter`, `SetProg`, `StringProg`, `Word8ArrayProof`, `FloydWarshallProg`, `MonadicDoubleArgProg`, `MonadicPtrEq`, `MlMonadOracle` | 188 | 113 min, 2 runs, US$39.19 | 115 min, 2 runs, US$39.36 |

Part B (`MapProg`'s refinement theorems about balanced trees) was the hardest in both arms: its last raw theorem
(`MapProg`'s `insert` specification) took a whole continuation round of 82 minutes and US$43.39. Raw and repaired proving
cost about the same (US$147.77 and US$137.94), which fits result 2: the errors did not touch any statement the provers
worked on. The four repaired parts started at 21:33 UTC beside the last raw part, since the container has 4 cores; the
full raw library build beside 4 provers was killed for lack of memory once and was rerun after proving.

Every workspace passed the blocking preflight before each start; Astra ran in a private mount namespace without the HOL4
sources, and every brief states that HOL4 proofs are not available.

## Cost (`costs.tsv`; GPT at OpenAI's official standard prices, from the usage each run reported)

| Step | Runs | Tokens in (cached) | Tokens out | US$ |
|---|---|---|---|---|
| Astra translation, stage 1 (first run, 4 rounds) | 5 | 46.6 M (95%) | 0.12 M | 40.85 |
| Astra translation, stage 2 (4 parts) | 4 | 11.5 M (91%) | 0.07 M | 15.45 |
| Astra repair (stage 1) | 1 | 0.65 M | 0.005 M | 1.32 |
| Astra proving, repaired (incl. 1 fix round) | 9 | 172.8 M (96%) | 0.43 M | 137.94 |
| Astra proving, raw (direct baseline, incl. 2 fix rounds) | 9 | 191.0 M (96%) | 0.45 M | 147.77 |
| **GPT total (Astra 6.3)** | 28 | | | **343.32** |
| Opus audits (stage 1, delta, merged), Claude Code subagents | 116 | 11.14 M in total | | not priced |
| Neon blind audit (11) and review (5), subscription | 16 | 3.66 M uncached, 25.96 M cache read | 0.51 M | not priced |

The raw part-B fix round was cut by a container restart after it had finished its edits; its usage up to the cut is
included, and the part was rebuilt and checked by hand (build ok, 0 `decide +kernel`, 0 `sorry`). Opus ran as Claude Code
subagents, which report only a total token count per run, so its cost cannot be priced (DECISIONS 64). The orchestrating
session is not included.

Per theorem, M6 cost US$0.46 in GPT (US$343.32 for 753 theorems), or US$0.26 without the raw-translation proof, inside
P9's routine estimate of US$0.23-0.33 (M5: US$0.50 and US$0.42, where one slow part-D run cost US$253.72). Insight: with no
outlier run, a GPT-6.3 Astra-led milestone costs what the plan estimated; the raw baseline nearly doubles it.

## Workflow faults
- The drafted manifest lacked the HOL4 example `balanced_map`; Astra reported it and rebuilt it, and the source was added
  before the audit (DECISIONS 78).
- Two Opus delta subagents wrote the same result file; the lost result was recorded from the subagent's answer, and later
  prompts give the full output path (DECISIONS 79).
- Two container restarts: one before the milestone (the HOL4 build restarted from scratch, about 1.5 hours), one during
  the raw part-B fix round (result 5).
- The scan blocked `decide +kernel` after proving; the prover brief should name it (DECISIONS 80).

## Files
`audit/` (Opus answers and token usage per unit: stage 1, stage-1 delta, merged; the accepted findings), `neon/` (stage-1
review and blind-audit prompts and answers), `repair_s1/` (Astra's repair notes and its rejected `empty_1_v` repair),
`translate/` (Astra's final messages), `scans/`, `prove/` (final messages, drive logs, strip reports, preflight logs,
fix-round prompts per part; merge and check logs), `costs.tsv`, `neon_module_sample.json`. Translations, proofs and
transcripts: raw repository `cakeml-lean4/milestone6-work/`.

## Disclosures
Astra translates, repairs its own translation and proves it; Opus is the cross-family auditor and Neon audits blind.
The orchestrating session (Claude) chose the run settings within the frozen plan and is not independent of the Claude
models measured.
