# Milestone 4: GPT-6.3 Astra repeat of the Astra arm (14 December 2026)

Scope and protocol as `runs/milestone4/` (8 scripts, 206 theorems, frozen M1 base). GPT-6.3 Astra (`gpt-6.3-astra` via SSS,
BACK2 key first) repeats every role GPT-6.2 Astra had: translator (stage 1 with continuation rounds, stage 2 in 4 parts,
merge), auditor, and prover of its raw translation. Same briefs, runners, continuation rule and reasoning effort (high);
context window 500k (author's choice). DECISIONS 60-63. Each run's record shows the model the gateway reported, always
`gpt-6.3-astra`.

**Opus audit (DECISIONS 64).** Claude via agy was out until 17 December, so on the author's instruction (15 December) Opus
5.5 audited the 8 merged-translation units as subagents of a Claude Code session on the author's subscription, read-only,
with the unit prompt unchanged plus an instruction to compare every declaration with the whole HOL4 script and the saved
statements. It reported 0 findings on all 8 modules (404 declarations compared). Stage 1 had no repair, so the merged units
contain every stage-1 definition unchanged.

## Main results

1. **6.3 did not make 6.2's error, and no check found an error in its translation.** 6.3 translated the `evaluate_dec`
   clause as `if xs = [Unitv] then …`, the reading HOL4 means; 6.2 had matched `Rval [Unitv]` and so accepted any single
   value (FlatSem-F1). Scans: 0 blocking at stage 1 and after the merge (TYVARS reported 36 and 41, as 6.2's 38 and 43).
   Astra 6.2 and Astra 6.3 audited stage 1 and the merged translation (8 units each) and reported 0; Neon's blind audit of
   all 8 modules reported 0; Opus's audit of the 8 merged units reported 0.
   *Insight:* one milestone cannot show a lower error rate, but the one error class 6.2 showed here (how a Lean pattern reads
   a HOL4 term) did not recur, and three auditors of two families agree on 0.
2. **6.3 proved its raw translation in full: 206 of 206.** Merged build passes; `check_proved.py`: 0 statements and 0
   definitions changed, no forbidden tokens, 0 `sorry`; `check_frozen.py` 0 violations; `scan.py --phase proved` 0 blocking.
   Parts B, C and D needed one run each; part A (flatProps) one continuation round for its 4 hardest lemmas
   (`evaluate_add_to_clock`, `evaluate_add_to_clock_io_events_mono`, `IMP_semantics_eq`, `simple_do_app_thm`).
   *Insight:* the prover is the strongest check of a statement (M1-M3); it found no false statement, which agrees with the
   audits. With every audit at 0, the raw translation is the released one and no repair or second proof is needed (P1).
3. **As auditor, 6.3 found both real M4 errors and nothing else.** On the 32 units 6.2 Astra audited (stage 1 and merged,
   6.2 Astra arm and Sol arm), 6.3 reported FlatSem-F1 in 6.2's translation, which 6.2 had missed in its own work, and the
   lost polymorphism in Sol's `build_rec_env_help_lem`, and no other finding.
   *Insight:* on M4, 6.3 alone matched the union of Opus and Neon, with no false findings.
4. **6.3 is faster and cheaper in every role.** Same number of continuation rounds at stage 1 (all 4, as every GPT
   translator so far), but in about half the time and cost.

## Comparison with 6.2 (same milestone, same roles; minutes and USD from the per-call records)

| Role | 6.2 Astra | 6.3 Astra |
|---|---|---|
| Stage 1: runs, minutes, USD | 6, 63, 24.17 | 5, 32, 19.97 |
| Stage 2 (4 parts): minutes, USD | 81, 17.12 | 20, 9.06 |
| Real errors in own translation | 2 (FlatSem-F1, SCAN-1) | 0 (all four auditors and the prover) |
| Repair rounds | 1 | 0 |
| Prove released translation: minutes, USD | 149, 67.71 (repaired; incl. restart reruns) | 106, 39.87 (raw) |
| Prove raw translation | 205 proved, 1 refuted, 46 conditional | 206 proved |
| Self-audit, stage 1 + merged: findings, USD | 0, 12.60 | 0, 14.77 |
| As auditor of the other M4 translations: real errors found / false findings | missed its own FlatSem-F1 | 2 of 2 / 0 |
| Routine arm cost (translate, self-audit, repair, prove released) | 122.25 ($0.59/thm) | 83.67 ($0.41/thm) |

The 6.2 prover times include sessions cut by two container restarts and two build-fix rounds (DECISIONS 57, 58), so the
prover comparison favours 6.3 by some minutes; translation and audit times are free of such faults in both runs.

## Cost (measured; OpenAI list price, which is the same for 6.2 and 6.3; `costs.tsv`)

| Item | USD |
|---|---|
| 6.3 translate (stage 1, stage 2) | 29.03 |
| 6.3 prove raw translation | 39.87 |
| 6.3 self-audits (stage 1, merged) | 14.77 |
| 6.2 audits of 6.3 (common GPT auditor of all M4 arms) | 12.81 |
| 6.3 as auditor of the 6.2 Astra and Sol translations | 29.61 |
| **Total GPT** | **126.11** |

Neon's blind audit used 9.5M input and 0.30M output tokens (subscription, not priced). Opus used 0.81M tokens in total
(Claude Code subscription; subagents report only a total, so it is not priced; `audit/opus_subagents/usage.tsv`).

## Records

`audit/opus_subagents/` (Opus answers and usage), `audit/astra/` (aud62, aud63: stage-1 audits of 6.3 by 6.2 and 6.3; aud62m, aud63m: merged; audit63: 6.3 auditing the 6.2
arms), `audit/agy/` (Neon blind answers, ledger), `scans/`, `prove/` (per-part answers, PROGRESS.tsv, merge and check
logs), `translate/`, `costs.tsv`. Work folders: raw repo `cakeml-lean4/milestone4-work/cakeml_m4_a63/`.
