# Milestone 4: GPT arms of the 4-way comparison (10-14 December 2026)

Scope: P4's host milestone, `flat_ticksProof` (`manifest/milestone4/`): 8 scripts (asm, backend_common, backendProps,
flatLang, flatSem, flatProps, flat_ticks, flat_ticksProof), 206 theorems, on the frozen M1 base (`lean/` at 8911266).
Target theorem: `flat_ticksProof.remove_ticks_decs_semantics`. Protocol: plan v3.5 P4 with the routine of P5 (DECISIONS
50-62). This file reports the two GPT arms: GPT-6.2 Astra (main arm: translates, repairs, proves its repaired and its raw
translation) and GPT-6.2 Sol (measured only: translates, is audited, is not repaired or proved). The Claude arms (Opus,
Sonnet) follow. The GPT-6.3 Astra repeat of the Astra arm is in `runs/milestone4_astra63/`.

Every GPT call went through SSS with the author's keys BACK and BACK2 (DECISIONS 51); each run's record shows the model the
gateway reported, always the requested one. Claude Opus 5.5 ran through agy (`claude-opus-5-5-high`, DECISIONS 53); Gemini
Neon (`gemini-4-neon-high`) ran the blind audit of all 8 modules of each arm (P11).

## Main results

1. **Each GPT translator made one real error, and each error is of the kind that model made before.**
   - Astra: in `flatSem.evaluate_def` the `evaluate_dec` clause matches `Rval [Unitv]`. `Unitv` is a `def`, not a
     constructor, so Lean binds it as a pattern variable and the clause accepts any single value; HOL4 accepts only
     `Conv NONE []` (FlatSem-F1). The scan also blocked one lost type variable (SCAN-1): `pmatch_rows_Match_exp_alt_size`
     dropped HOL4's unused bound variable `env : 'c`.
   - Sol: the local lemma `flatProps.build_rec_env_help_lem` lost polymorphism (two triple components that HOL4 leaves free
     are fixed to the function-definition type). The scan cannot see it because the lemma is local (no exported type
     variables to compare).
   *Insight:* Astra's errors again concern how a Lean construct reads a HOL4 pattern or formula (M1-M3: grouping and
   precedence), and Sol's again concern lost polymorphism (M1: 97 cases). Neither model made a semantic error in a
   definition.
2. **Two auditors of different families found each error; neither auditor found both.** Astra arm: Opus and Neon's blind
   audit both reported FlatSem-F1; Astra audited its own translation and reported 0. Sol arm: Astra and Neon both reported
   the lost polymorphism; Opus reported 0. Neon's blind audit found both errors, at the cost of about 23M tokens.
   *Insight:* the model that wrote a translation misses its own errors (Astra, as in M1-M3), and Opus misses lost
   polymorphism in local lemmas (as it missed Sol's tier-2 choice errors in M2). A second auditor of another family is what
   catches these.
3. **The prover confirmed the audit and found nothing new.** Proving Astra's raw translation, Astra refuted
   `flatSem.evaluate_def` with a Lean-checked counterexample (`prove/refuted/`: an integer literal is a non-unit singleton
   that the Lean pattern accepts and HOL4's evaluator rejects) and proved every other statement. But 46 of those proofs use
   the refuted equation, so they depend on `sorryAx` (DECISIONS 59).
   *Insight:* in the raw arm one false defining equation poisons every proof built on it; a raw "205 of 206 proved" claim
   is not a result. Only the repaired arm's proofs are unconditional.
4. **The repaired translation is fully proved.** One repair round fixed FlatSem-F1 and SCAN-1 (two lines); Opus's delta
   audit reported 0. Astra proved all 206 theorems of the repaired translation: merged build passes, `check_proved.py`
   reports 0 statements and 0 definitions changed and no forbidden tokens, `check_frozen.py` 0 violations, `scan.py
   --phase proved` 0 blocking. Two parts (C, D) needed one build-fix round after a container restart had cut their first
   sessions (DECISIONS 57, 58).
5. **Stage-2 split sensitivity (P9).** Astra's stage 2 in 8 parts (same stage-1 workspace) builds, leaves 206 statements,
   0 blocking reports, and Opus and Astra each reported 0 findings: neither FlatSem-F1 nor SCAN-1 recurred.
   *Insight:* both 4-part errors are single-session slips, not effects of a part's size; one 8-part run cannot show that the
   split never matters, but it shows no systematic effect here.
6. **Both translators stopped stage 1 early and used all 4 continuation rounds**, as in M1-M3 (DECISIONS 28). Stage 2 needed
   one run per part with 0 missing theorems for both arms.

## Counts

| Measure | Astra (6.2) | Sol (6.2) |
|---|---|---|
| Scan stage 1, blocking (TYVARS reported) | 0 (38) | 0 (36) |
| Stage-1 audits, Astra / Opus | 0 / 0 | 0 / 0 |
| Scan merged, blocking | 1 (SCAN-1) | 0 |
| Merged audits, Astra / Opus / Neon blind (8 of 8 modules) | 0 / 1 / 1 | 1 / 0 / 1 |
| Real errors (settled, DECISIONS 56) | 2 (FlatSem-F1, SCAN-1) | 1 |
| Repair | 1 round, 2 lines; delta audit 0 | not repaired (P2) |
| Raw translation: proved / refuted / proofs depending on the refuted one | 205 / 1 / 46 | not proved |
| Repaired translation proved | 206 of 206 | - |
| 8-part stage 2: blocking / Astra / Opus findings | 0 / 0 / 0 | - |

## Proving (Astra 6.2; 4 parts of the stage-2 split; no hints; HOL4 proofs never in the workspace)

| Part (modules) | Repaired: runs, minutes, USD | Raw: runs, minutes, USD |
|---|---|---|
| A (flatProps) | 4, 55, 42.02 | 4, 121, 57.88 |
| B (backendProps) | 2, 17, 2.30 | 1, 13, 2.41 |
| C (flat_ticksProof) | 3, 35, 11.75 | 2, 60, 12.91 |
| D (asm, backend_common, flatLang, flatSem, flat_ticks) | 3, 42, 11.64 | 2, 26, 5.63 |

Runs include the sessions a restart cut (`*.cut1`), the resumes and the build-fix rounds; every one has its own usage record.
*Insight:* part A (flatProps, the clock and evaluation lemmas) took most of the time and cost in both arms; the raw arm
spent more there because its provers worked against the false `evaluate_def`.

## Cost (measured; OpenAI and Anthropic list prices; `costs.tsv`)

| Item | GPT USD | Opus USD (agy, lower bound) |
|---|---|---|
| Astra arm: translate, repair, prove repaired, Astra and Opus audits, setup faults | 124.50 | 9.37 |
| Astra raw-translation proof (P1 direct baseline) | 78.83 | - |
| Sol arm: translate, audits, setup faults | 31.12 | 8.63 |
| 8-part sensitivity run (translate stage 2, audits) | 29.16 | 6.61 |
| **Total** | **263.62** | **24.62** |

The Astra arm's routine cost is $133.87 for 206 theorems ($0.65 per theorem, against $0.35 in M3). *Insight:* M4 is
proof-heavy (semantics lemmas with clocks and simulation relations), and proving the repaired translation alone cost $67.71;
the restart reruns added a few dollars. agy reports no thinking tokens, so Opus costs are lower bounds (DECISIONS 53). Neon
runs on the author's subscription: 23.4M input and 0.63M output tokens for the two blind audits.

## Records

`audit/astra/` (Astra's answers per unit), `audit/agy/` (Opus and Neon answers, ledgers), `scans/`, `repair1/`
(FINDINGS.json, REPAIRS.md), `prove/` (per-part answers, PROGRESS.tsv, merge and check logs, `refuted/`), `translate/`
(answers per run, continuation log), `costs.tsv`. Work folders and transcripts: raw repo `cakeml-lean4/milestone4-work/`.
