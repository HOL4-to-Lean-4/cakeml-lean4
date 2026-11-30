# Milestone 2: Candle `proves_sound` (30 November 2026)

Scope: the 7 Candle scripts that milestone 1 did not translate (`manifest/milestone2/`): `setSpec`, `holSyntaxLib`,
`holSyntax`, `holSyntaxExtra`, `holSemantics`, `holSemanticsExtra`, `holSoundness`, taken whole from upstream at the
milestone 1 pins (CakeML 080a3bd, HOL4 5da890e). 381 theorems (29 `[local]`) and 128 definition blocks.
Both translators started from the released milestone 1 translation in `lean/` (25 modules), which stayed frozen:
`workflow/check_frozen.py` found no change to it in any translation or proof.
Result: the Opus 5.5 translation in `lean/`, every theorem proved by GPT-6.2 Astra, no `sorry`, no statement or
definition changed by the prover, scans clean except one known false alarm. `holSoundness.proves_sound` depends only on
`propext`, `Classical.choice` and `Quot.sound`.

## Steps and results

| Step | Sonnet 5.5 | Opus 5.5 |
|---|---|---|
| Stage 1 (definitions) | builds; 4 opaque constants | builds; 8 opaque constants (`CHOICE`, `fresh`, `fresh_term`, unspecified cases) |
| Astra audit of the stage-1 definitions (DECISIONS 18, new) | 4 findings | 0 findings |
| Stage 2 (statements, 4 parts, merge) | all 381 stated; one definition added (`interprets0_poly`) | all 381 stated; no definition added |
| Scan before audit | 2 blocking TYVARS-LOST (`interprets0`, and the `REV_ASSOCD` false alarm) | 1 (the `REV_ASSOCD` false alarm) |
| Astra audit of the merged translation | 5 findings | 0 findings |
| Neon (all 5 sampled under DECISIONS 14) | accepted 5 of 5 | none to review |
| Witness checks (DECISIONS 17, new) | not needed: every finding was sampled | not needed |
| Repairs | not repaired (measured only) | none needed |

Accepted findings on the Sonnet translation (`audit/dispositions.json`):

| Declaration | Kind | Class | What |
|---|---|---|---|
| `holSemantics.interprets0` | definition | V-P | lost polymorphism: name and result types fixed (also found by the type-variable scan) |
| `holSemantics.«instance»` | definition | V-C, tier 2 | the transparent choice term fixes a value that HOL4's specification leaves open |
| `holSyntaxExtra.fresh` | definition | V-C, tier 2 | same, at `fresh UNIV` |
| `holSyntaxExtra.fresh_term` | definition | V-C, tier 2 | same, at `fresh_term UNIV tm` |
| `holSemanticsExtra.interprets_nil` | theorem | V-P | no `[Nonempty U]`: false for an empty carrier, which HOL4 types cannot be |

The four definition findings were already reported by the stage-1 audit. Under the stage order of DECISIONS 18 they
would have been repaired before stage 2 on the Opus side; the Sonnet translation is measured only and was not repaired.
Opus avoided all four by making `fresh`, `fresh_term` and the unspecified cases of `instance` opaque, keeping
`interprets0` polymorphic, and stating `[Nonempty U]` throughout.

The `REV_ASSOCD` TYVARS-LOST report is a false alarm of the scan: HOL4 has a constant and a theorem both named
`REV_ASSOCD`, the scan compares the theorem's four type variables with the constant's Lean binders. The constant
has the HOL4 type (`'b -> ('a # 'b) list -> 'a -> 'a`). To fix in `scans/scan.py` before milestone 3.

## Proving (Opus translation; it needed no repair, so both provers had the same statements)

| Run | Parts | Result | Time | Cost |
|---|---|---|---|---|
| GPT-6.2 Astra (main prover, DECISIONS of 30 Nov) | A-D, in parallel | all 381 proved | A 78 min, B 28, C 8, D 15 | US$37.14 |
| Opus 5.5 (Claude-only baseline) | A-D, in parallel | all 381 proved | A about 101 min, B about 36, C 9, D 14 (A and B paused 9 h at the weekly usage limit) | US$59.96 |

Parts: A `holSyntaxExtra` (237 theorems), B `holSemanticsExtra` (45), C `setSpec` and `holSyntax` (51), D `holSyntaxLib`
and `holSoundness` (48). No prover brief had proving hints; every brief stated that HOL4 proofs are not available,
and the preflight found no HOL4 proof text in any prover workspace (one comment line per workspace removed).
Neither prover refuted a statement or reported one as suspect.

Checks on both merged results (`workflow/check_proved.py` against the translation, `check_frozen.py`, `lake build`):
2,535 theorem declarations compared, 0 statements changed, 0 definitions changed, 0 `sorry`. Scan of the Astra result
(`scan.py --phase proved`): only the `REV_ASSOCD` false alarm. Astra ran in a private mount namespace that hid the HOL4
sources, the other workspaces and the shared folder; its command logs mention no path outside its workspace. The Opus
provers' tool calls touched no path outside their workspaces except the harness's own output files.
All four Astra runs reported that `lake build` could not run in their workspace (Lake re-cloned Batteries and the
sandbox had no network); they checked their files with `lake env lean`. The merged result builds.

## Cost (`ledger/costs.csv`, phase `m2`; Claude at API prices as Claude Code reports them)

| Step | US$ | Tokens (input + output + cache) |
|---|---|---|
| Sonnet translation (stage 1, stage 2) | 17.95 | 47.4 M |
| Opus translation (stage 1, stage 2) | 28.42 | 44.9 M |
| Aborted first start of both translators (`lake` was not on the PATH) | 8.63 | 21.3 M |
| Opus proving, Claude-only baseline | 59.96 | 97.1 M |
| **Claude total** | **114.96** | 210.7 M |
| Astra audits (stage 1 both, merged both; 13 calls) | 9.87 | 5.0 M |
| Astra proving (4 runs) | 37.14 | 37.5 M (95% cached) |
| **Astra total** | **47.01** | 42.5 M |

Astra is priced at OpenAI's standard rates for gpt-6.2-astra (US$8 input, US$0.40 cached input, US$40 output per million
tokens), without the probe calls; requests above 272K input tokens cost more, so this is a lower bound. The Astra calls
went through the SSS gateway except the last audit unit and proving part D, which went through GPT_HH (from 03:25 UTC
GPT_HH returned "rate limit exceeded"; each call tries GPT_HH first, `meta.json` records which served it). Not in the
table: Neon's 3 calls (250 K input tokens, Neon thread ledger), the orchestrating session, and the helper that adapted the
scripts.

## Problems found and fixed
- The first translator start had no `lake` on the PATH; both runs stopped without writing a translation (US$8.63).
  `run_translate.sh`, `resume_translate.sh` and `run_prover.sh` now put `~/.elan/bin` on the PATH.
- `ALLOW_OPAQUE.txt` was not on the append-only list of the frozen base; added.
- `mk_translate_ws.py merge` lost one base row of `NAMES.tsv` (a type and a constant share the HOL4 name
  `semantics$semantics`); merge now keys rows by name and kind.
- Stage-2 translators could write `PROGRESS.tsv` this time (per-part settings and a pre-made file).
- Rule breaches reported by the models: Opus stage 1 and part A used a pipe or redirection in a `lake build` command
  (the permission prefix rule let it through); Lake re-cloned Batteries over the network in the Opus stage-1 workspace.
  No source file was affected.
- Prover settings built without `WORK_ROOT` set did not deny the milestone-2 translation folders; they were added by hand
  before any prover started (`mk_prove_ws.py` should take the work root from `--out`).

## Records
`audit/` (Astra answers and meta per unit for both audits, `neon_sample.json`, `dispositions.json`), `neon/` (Neon's
prompts and answers), `scans/`, `final_messages/`, `prove/` (Astra meta, strip reports, progress tables), `stage/`.
Transcripts and work folders: private raw repository, `cakeml-lean4/milestone2-work/` (branch `claude/project-thread-481n48`).

## Disclosures
Astra audits the translations and is also the main prover. The Opus translation had no audit finding, so the
"repaired" translation that Astra proved is the same as the unrepaired one that the Claude-only baseline proved.
The orchestrating Claude session chose the part split and adapted the scripts, and is not independent of the models measured.
