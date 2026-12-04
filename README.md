# cakeml-lean4

Migration of CakeML's HOL4 development to Lean 4: definitions and theorem statements are
translated from HOL4, checked, and then proved in Lean. HOL4 proofs are not translated.

The work proceeds by milestone theorems. Each milestone's dependency closure is translated
bottom-up in dependency order, and modules already done by an earlier milestone are reused.

1. Semantics and type soundness (the closure of the first study). **Done 29 November 2026**: all 1,131
   theorems proved in `lean/`, no known violations in the audited scope; results in `runs/milestone1/RESULTS.md`,
   known issues in `runs/milestone1/KNOWN_ISSUES.md`.
2. Candle `proves_sound` (the 7 Candle scripts, taken whole). **Done 30 November 2026**: all 381 theorems proved in
   `lean/` (GPT-6.2 Astra as prover), no known violations in the audited scope; results in `runs/milestone2/RESULTS.md`,
   known issues in `runs/milestone2/KNOWN_ISSUES.md`. Phase 1 studied a reduced Candle package in
   [candle-hol4-lean4-study](https://github.com/HOL4-to-Lean-4/candle-hol4-lean4-study).
3. `small_big_decs_equiv`, parser `completeness`, `infer_prog_sound`.
4. Larger milestones towards the compiler's top-level correctness theorem.

Workflow (decisions of 27 November 2026, `plan/DECISIONS.md`): Claude Sonnet 5.5 and Claude Opus 5.5
each translate the whole development once (definitions, then statements); GPT-6.2 Astra audits both
translations; Gemini Neon reviews a sample of Astra's findings; HOL4 runs ground every disputed claim;
GPT-6.2 Astra proves the repaired Opus translation and Claude Opus 5.5 proves the unrepaired one as the Claude-only baseline
(from milestone 2). The
migration runs in Linux cloud sessions; Astra runs through the GPT_HH gateway, or SSS if that fails.
From milestone 2 Astra also audits the stage-1 definitions and writes witness checks (DECISIONS 17-18).
From milestone 3 (plan v3.5, frozen 4 December 2026, `plan/v3.5/` and `plan/DECISIONS.md` P1-P12): GPT-6.2 Astra
translates, repairs and proves, Claude Opus 5.5 audits, Gemini Neon reviews a sample and audits a module sample blind;
milestones M3-M26 are listed in `plan/v3.5/milestones/milestones_r2.tsv`. To continue, start from `plan/HANDOVER.md`. Aristotle is
not used.

## Layout

| Directory | Contents |
|---|---|
| `vendor/` | Pinned CakeML, HOL4 and Poly/ML commits, and the Docker recipe for HOL4 |
| `manifest/` | Freeze pins, theories in scope, dependency order, batch plan |
| `lean/` | One Lake project, one module per HOL4 theory, mirroring CakeML's directory tree |
| `workflow/` | Briefs and scripts for translation, validation, review and HOL4 grounding |
| `runs/<batch>/` | Transcripts, findings and reports per batch |
| `ledger/costs.csv` | Tokens, money and time for every model call |
| `plan/` | The study plan, in LaTeX |

## License

BSD 3-Clause (see `LICENSE`). The Lean code here is translated from CakeML's HOL4 sources,
which are BSD 3-Clause licensed by the CakeML developers; vendored upstream code in `vendor/`
keeps its own license files.
