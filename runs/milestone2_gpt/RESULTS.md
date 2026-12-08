# Milestone 2, GPT arms: Candle `proves_sound` (4-8 December 2026)

Scope: the 7 Candle scripts of milestone 2 (381 theorems, 128 definition blocks), translated on top of the frozen
milestone 1 base exactly as the Claude arms were (`runs/milestone2/RESULTS.md`). Protocol: plan v3.5 (P1-P12) and
DECISIONS 30-40. Translators: GPT-6.2 Astra (main GPT arm, repaired and proved) and GPT-6.2 Sol (second arm, measured
only). Auditors: Claude Opus 5.5 audits both translations at stage 1 and after the merge, Astra does a sealed audit of
Sol, and Gemini Neon does an independent blind audit of all 7 modules of both arms (P11). Astra proves both its raw and
its repaired translation. All GPT calls went through the SSS gateway (author's choice, DECISIONS 34); each run's log
records the model the gateway reported, always the requested one.

## Main results

1. **Astra made one kind of error, 7 times, and every auditor and the prover found exactly those 7.** Opus reported 7
   V-P findings on Astra's merged translation, all in `holSyntaxExtra`: HOL4 `A ⇒ (B ⇔ C)` written as `A → B ↔ C`, which
   Lean parses as `(A → B) ↔ C` (DECISIONS 36). Neon's blind audit of all 7 modules reported the same 7 and nothing
   else. Astra, proving the raw translation without being told about any finding, refuted exactly these 7 with
   Lean-checked counterexamples (`CakeML/Aux/M2PartA/Refuted.lean`) and proved the other 374. Three independent methods
   agreeing on the same set is the strongest evidence in the study so far that the set is complete for this milestone.
   The error is a Lean notation trap that neither Claude translation showed: Astra's audit of the Claude arms reported no
   such case, and the Opus baseline prover proved all 381 Opus statements.
2. **Sol repeated the choice-term errors of Sonnet and Astra caught them.** Sol's translation has 3 counted findings,
   all V-C tier 2: `holSemantics.instance`, `holSyntaxExtra.fresh` and `fresh_term` define a concrete choice where HOL4's
   specification leaves the value open. Sonnet 5.5 made the same 3 errors in the Claude arm; Opus 5.5 avoided them by
   making the constants opaque. Astra's sealed audit and Neon's blind audit both report exactly these 3; Opus reported 0
   on Sol at both stages. So on this milestone Opus as auditor missed an error class that it avoids as translator.
3. **No lost polymorphism in either GPT translation.** The type-variable scan has 0 blocking reports on both merged
   translations (Sonnet had 1, `interprets0`; both Claude arms also had the known `REV_ASSOCD` false alarm).
4. **Both GPT translators stopped stage 1 early and needed all 4 continuation rounds** (Astra 12, 3, 4, 10 changed files;
   Sol 16, 4, 3, 5), as Sol did in milestone 1 (DECISIONS 28). The fourth round still changed files in both, so the
   cap, not completion, ended the rounds; the scan, the audits and the stage-2 check (0 assigned theorems missing
   from `NAMES.tsv`) found nothing left open. Stage 2 needed one run per part in both arms.
5. **Repair and re-audit.** Astra repaired all 7 findings in one round; Opus's delta audit of the 7 changed theorems
   reports 0 findings (P5, DECISIONS 40). Astra then proved all 381 theorems of the repaired translation (0 `sorry`).
   Sol is measured only and was not repaired.

## Counts by arm (counted findings; datatype internals listed, not counted: DECISIONS 29)

| Measure | Opus 5.5 | Sonnet 5.5 | Astra | Sol |
|---|---|---|---|---|
| Scan: blocking lost polymorphism (merged) | 0 (+1 false alarm) | 1 (+1 false alarm) | 0 | 0 |
| Stage-1 audit by Opus | (audited by Astra: 0) | (audited by Astra: 4) | 0 | 0 |
| Merged audit by Opus | (by Astra: 0) | (by Astra: 5) | 7 | 0 |
| Merged audit by Astra (sealed) | 0 | 5 | (own work) | 3 (+7 internals) |
| Neon blind audit, all 7 modules (P11) | not run | not run | 7 | 3 (+7 internals) |
| Raw translation proved / refuted | 381 / 0 (Opus prover) | not proved | 374 / 7 | not proved |
| Repaired translation proved | 381 (Astra prover) | not repaired | 381 | not repaired |

The auditor-free measures come first because they do not depend on who audits: the scan and the prover's refutations.
On both, Astra and Opus are tied at 0 lost polymorphism, and the prover found only Astra's 7. The audit rows are
not directly comparable across families, since the Claude arms were audited by Astra and the GPT arms by Opus; the
milestone-1 Sol double audit (`runs/milestone1_gpt/RESULTS.md`, "Bridge") measures how the two auditors differ.

Neon blind overlap (`neon/overlap_*.json`, `workflow/audit/blind_overlap.py`): Astra arm, Neon 7 and Opus 7, all shared;
Sol arm, Neon 3 and Astra 3, all shared, Opus 0. The Chapman estimate of findable errors equals the union in both arms
(7 and 3). It assumes the auditors miss independently, so it is a lower bound; milestone 1 shows a case where all
auditors missed the same error (see there, result 2).

## Proving (Astra, 4 parts as in the Claude arms; no proving hints; HOL4 proofs never in the workspace)

| Translation | A `holSyntaxExtra` (237) | B `holSemanticsExtra` (45) | C `setSpec`, `holSyntax` (51) | D `holSyntaxLib`, `holSoundness` (48) |
|---|---|---|---|---|
| Raw | 230 proved, 7 refuted (2 runs, 74 min) | all (31 min) | all (27 min) | all (28 min) |
| Repaired | all (55 min) | all (34 min) | all (23 min) | all (29 min) |

Every brief stated that HOL4 proofs are not available, and the preflight (`preflight_prover.py`, blocking) found no HOL4
proof text in any workspace after 7 comment lines of the frozen M1 base were removed (DECISIONS 38). Astra ran in a
private mount namespace that hid the HOL4 sources, the other workspaces and the shared folder.
Checks on the merged proofs (`workflow/merge_parts.py`, `check_proved.py` against each translation, `check_frozen.py`,
`lake build`): both builds pass; 0 statements and 0 definitions changed, no forbidden tokens, M1 base unchanged. The
repaired result has 0 `sorry`; the raw result has exactly the 7 refuted statements left as `sorry`, and the refutation
file compiles with no `sorry`. Scan of the repaired result (`scan.py --phase proved`): 0 blocking.
`holSoundness.proves_sound` depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Cost (`costs.tsv`; GPT at OpenAI's official standard prices, read 3 and 8 December 2026; Claude as Claude Code reports it)

| Role | Runs | Tokens in (cached) | Tokens out | US$ |
|---|---|---|---|---|
| Astra translation (stage 1 with 4 rounds, stage 2) | 10 | 43.3 M (92%) | 0.14 M | 50.28 |
| Sol translation (stage 1 with 4 rounds, stage 2) | 10 | 45.1 M (92%) | 0.18 M | 13.37 |
| Astra sealed audit of Sol (stage 1, merged) | 5 | 4.2 M (74%) | 0.04 M | 11.52 |
| Astra repair | 1 | 0.43 M | 0.003 M | 0.78 |
| Astra proving, raw | 5 | 50.7 M (99%) | 0.18 M | 33.37 |
| Astra proving, repaired | 4 | 56.5 M (99%) | 0.17 M | 33.28 |
| Opus audits of both arms (stage 1, merged, delta) | 29 | 6.4 M | 0.12 M | 11.45 |
| **GPT total** | | | | **142.60** |
| **Claude total (Opus audits)** | | | | **11.45** |

Prices per million tokens: gpt-6.2-astra 8.00 input, 0.40 cached input, 40.00 output; gpt-6.2-sol 2.00, 0.10, 10.00.
Requests in the long-context tier cost more and the logs give totals per run, so the GPT figures are lower bounds. Neon used 3.0 M input tokens
(20.0 M cache reads) in its 17 calls (both blind audits and the review sample), on the author's subscription.
For comparison, the Claude arms of milestone 2 cost US$114.96 (Claude) plus US$47.01 (Astra audits and proving).
The Astra arm (translation, repair, proving of the repaired translation: US$84.34) proves the same 381 theorems as the
Opus arm (translation and baseline proving: US$88.38) for about the same price; Sol translates for about a quarter of
Astra's price; its 3 errors were found by Astra and Neon but not by Opus, so a cheap translator needs an auditor that
knows its error class.

## Files
`audit/` (Opus answers per unit at both stages and the delta audit, Astra's sealed audit of Sol), `neon/` (blind audit
answers, review sample, overlap tables), `scans/`, `prove/` (strip reports, progress tables, final messages),
`costs.tsv`. Translations, proofs and transcripts: raw repository `cakeml-lean4/gpt-arms-m1m2/cakeml_m2/`.

## Disclosures
Astra translates, repairs its own translation and proves it; Opus is the cross-family auditor. Neon, a third family,
audits blind. The orchestrating session (Claude) chose the run settings within the frozen plan and is not independent of
the Claude models measured.
