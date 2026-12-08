# Milestone 1, GPT arms: semantics and type soundness (4-8 December 2026)

Scope: the 25 scripts of the `typeSound` closure (1,131 theorems, 604 definition blocks), the same inputs, briefs and
rules as the Claude arms (`runs/milestone1/RESULTS.md`). Protocol: plan v3.5 (P1-P12) and DECISIONS 28-40.
GPT-6.2 Astra is the main GPT translator: its translation is audited, repaired and proved. GPT-6.2 Sol is the second
arm and was measured in `runs/milestone1_sol/` (translation, Astra and Opus audits). Claude Opus 5.5 audits the Astra
translation; Gemini Neon audits a stratified sample of 8 of the 25 modules of both GPT arms blind (P11). Astra proves
both its raw and its repaired translation. The GPT calls of 4 December went through GPT_HH, all later ones through SSS
(DECISIONS 34); each run's log records the model the gateway reported, always the requested one.

## Main results

1. **Astra's translation has few errors, and the scan and the audits find almost none.** Stage 1 (definitions) needed
   one resume and all 4 continuation rounds (`runs/milestone1_sol/`); stage 2 stated all 1,131 theorems in one run per
   part and the merged project built. The type-variable scan reports 15 blocking cases; 12 are word widths that Astra
   wrote as a `Nat` index (`BitVec w`), which DECISIONS 30 does not count. The other 3 are record updates that can
   change the type of a field in HOL4 (`sem_env.v_fupd`, `state.ffi_fupd`, `semantics.state.sem_st_fupd`). Opus's
   audit reported 2 of them and nothing else; Neon reviewed and accepted both. For comparison, before repair the scan
   reports 29 (Opus 5.5), 97 (Sol) and 121 (Sonnet 5.5) lost-polymorphism cases, and the Astra audits reported 40
   findings on the Opus translation.
2. **The prover found 4 translation errors that every audit missed.** Proving the raw translation, Astra proved every
   theorem except 4, which it refuted with Lean-checked counterexamples:
   `semanticPrimitivesProps.Boolv_11` and `simple_val_rel_rewrites` (an `↔` grouped wrongly, the Lean notation trap of
   milestone 2: `A = B ↔ C` instead of `A = (B ↔ C)`), and `cmlPtreeConversion.ptree_Expr_def'` and `ptree_Expr_pevaled`
   (in the definition of `ptree_Expr`, a `return` inside a `match` in `do` notation leaves the function and skips the
   final `bind_loc`, so some parse trees lose their location annotation). Neon's blind sample included
   `CmlPtreeConversion` and, like Opus, reported nothing there. All auditors missed the same error, so the two-auditor
   capture-recapture estimate (0 findable errors in the sample) is far too low here: its independence assumption
   fails when auditors share a blind spot. A prover that tries to prove every statement is a check of a different
   kind, and it caught what reading did not.
3. **Two repair rounds and delta audits.** Round 1 repaired the 3 record updates (P5 delta audit by Opus: 0 findings).
   Round 2 repaired the 4 prover findings: 2 statements and the `ptree_Expr` definition (delta audit: 0 findings). Astra then
   proved the 3 changed statements, plus 2 of its earlier proofs that had to be redone (DECISIONS 39), in one run of
   21 minutes. With them every theorem of the repaired translation is proved.
4. **Bridge between the auditor families (M1 Sol double audit).** On the Sol translation, Astra reported 78 counted
   findings and Opus 54, 42 shared (`runs/milestone1_sol/`). On the 8 sampled modules, Neon reported 50, Opus 41, Astra
   42; every Opus or Astra finding there was also Neon's, and Neon's 50 are exactly their union (Chapman estimates 50 and
   52). So Opus, which audits the GPT arms, reports about 80% of the findings that the union of three auditors reports
   on a translation with many errors, and its count on the Astra translation (2) cannot hide a large error class: even
   scaled up it stays an order of magnitude below the Claude translations' counts. The auditor-free measures
   (scan, prover refutations) give the same ranking.

## Counts by arm (counted findings; datatype internals listed, not counted: DECISIONS 29)

| Measure | Opus 5.5 | Sonnet 5.5 | Astra | Sol |
|---|---|---|---|---|
| Scan before repair: lost polymorphism | 29 | 121 | 3 (+12 word widths, DECISIONS 30) | 97 |
| Audit by Astra (sealed) | 40 | 113 | (own work) | 78 (+77 internals) |
| Audit by Opus | (own work) | | 2 | 54 (+7 internals) |
| Neon blind audit, 8 sampled modules | not run | not run | 0 (+1 internal) | 50 (+18 internals) |
| Raw translation: refuted by the prover | 1 (Opus baseline prover) | not proved | 4 (Astra prover) | not proved |
| Repairs | 2 rounds, 35 findings | not repaired | 2 rounds, 7 findings | not repaired |

## Proving (Astra; 4 parts as in the Claude arms; no proving hints; HOL4 proofs never in the workspace)

| Translation | A (Misc) | B (6 modules) | C (5 modules) | D (6 modules) |
|---|---|---|---|---|
| Raw | all (47 min) | 2 refuted, rest proved (194 min) | 2 refuted, rest proved (181 min) | all (80 min) |
| Repaired (round 1) | all (29 min) | the same 2 refuted (136 min) | the same 2 refuted (109 min) | all (54 min) |

After repair round 2, one Astra run (21 min) proved `Boolv_11`, `simple_val_rel_rewrites` and `ptree_Expr_def'`
(`ptree_Expr_pevaled` already had a proof that used `ptree_Expr_def'`) and redid 2 earlier proofs (DECISIONS 39).
Times add up the runs of each part, including the continuation rounds (P7, at most 4) and the rounds rerun after
setup faults, which do not count towards the 4 (DECISIONS 37). Astra ran each part in a private mount namespace without
the HOL4 sources, the other workspaces or the shared folder; every brief stated that HOL4 proofs are not available, and
the blocking preflight checked each workspace before the prover started (DECISIONS 38-39).
Checks on the final result (the merged proofs of the repaired translation with the round-2 fixes,
`workflow/merge_parts.py` and `check_proved.py` against the round-2 translation, `lake build`): the build passes;
1,146 theorem declarations compared, 0 statements and 0 definitions changed, no forbidden tokens, 0 `sorry`. Scan
(`scan.py --phase proved`): only the 12 word-width reports that DECISIONS 30 does not count.

## Cost (`costs.tsv`; GPT at OpenAI's official standard prices, read 3 and 8 December 2026; Claude as Claude Code reports it)

| Role | Runs | Tokens in (cached) | Tokens out | US$ |
|---|---|---|---|---|
| Astra translation stage 1 (one resume, 4 rounds) | 5 | 59.2 M (97%) | 0.13 M | 42.31 |
| Astra translation stage 2 (4 parts) | 4 | 19.6 M (89%) | 0.08 M | 27.18 |
| Astra repairs (2 rounds) | 2 | 1.0 M | 0.005 M | 1.44 |
| Astra proving, raw | 12 | 271.1 M (96%) | 0.68 M | 211.67 |
| Astra proving, repaired | 9 | 225.2 M (99%) | 0.48 M | 125.55 |
| Astra proving, round-2 fixes | 1 | 6.2 M (98%) | 0.02 M | 3.86 |
| Opus audits (full, 2 delta) | 29 | 14.7 M | 0.24 M | 22.07 |
| **GPT total (Astra)** | | | | **412.01** |
| **Claude total (Opus audits)** | | | | **22.07** |

Prices per million tokens: gpt-6.2-astra 8.00 input, 0.40 cached input, 40.00 output. Requests in the long-context tier
cost more and the logs give totals per run, so the GPT figures are lower bounds. Sol's translation and the two audits
of it are in `runs/milestone1_sol/` (US$23.17, 28.48, 22.35). Neon used 3.4 M input tokens (24.4 M cache reads) in the 13
of its 17 M1 calls that have a token record, on the author's subscription.
For comparison, the Opus arm cost US$116.50 to translate and US$126.32 to prove after repair (Claude), plus US$46.11 of
Astra audits. The Astra arm translated for US$69.49, about 60% of Opus, and needed far fewer repairs. Proving the repaired
translation cost about what Opus's proving cost (US$125.55 against US$126.32). Proving the raw translation cost
US$211.67, because it held 4 false statements that the prover worked on before refuting them.

## Files
`audit/` (Opus answers per unit, delta audits), `neon/` (blind answers, review, overlap tables), `scans/`, `prove/`
(strip reports, progress tables, final messages), `costs.tsv`. Translations, proofs and transcripts: raw repository
`cakeml-lean4/gpt-arms-m1m2/cakeml_m1/`.

## Disclosures
Astra translates, repairs its own translation and proves it; Opus is the cross-family auditor and Neon audits blind.
The orchestrating session (Claude) chose the run settings within the frozen plan and is not independent of the Claude
models measured.
