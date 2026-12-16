# Cross-milestone findings for the paper

This note collects findings that span milestones and arms. Each entry names its sources. It is extended after every
milestone; counts are copied from the milestone `RESULTS.md` files, which stay authoritative.

## F1. Each translator model has its own systematic error

The errors of each translator are not spread evenly over error classes. Each model repeats one or two kinds of
mistake, and the kinds differ between models.

| Translator | Repeated error | Evidence |
|---|---|---|
| Sonnet 5.5 | Lost polymorphism (a HOL4 type variable fixed to one type) | M1 scan before repair: 121 blocking cases. M2: 1. |
| Opus 5.5 | Lost polymorphism, fewer cases | M1 scan before repair: 29. M2: 0. |
| Sol (GPT-6.2) | Lost polymorphism; concrete choice terms where HOL4 leaves a value open | M1 scan: 97. M2: its 3 counted findings are the V-C tier-2 choice errors on `holSemantics.instance`, `holSyntaxExtra.fresh` and `fresh_term`, the same 3 that Sonnet made. Opus avoided them by making these constants opaque. |
| Astra (GPT-6.2) | The shape of long nested formulas and sets. M1-M2: `↔` precedence (HOL4 `A ⇒ (B ⇔ C)` or `A = (B ⇔ C)` written without brackets, which Lean parses as `(A → B) ↔ C` or `(A = B) ↔ C`). M3: a premise `A ∨ B ∨ (C ∧ D)` written as `(A ∨ B ∨ C) → D`, and elements dropped from long nested `INSERT` chains | M1: 2 of the 4 errors in the raw translation (`Boolv_11`, `simple_val_rel_rewrites`). M2: all 7 errors (`holSyntaxExtra`). M3: all 3 errors (`bigSmallInvariants.evaluate_ctxt`, `cmlPEG.PEG_exprs`, `gramProps.cmlG_applied`). Neither Claude translation showed this kind of error in M1-M2. Lost polymorphism: 3 in M1 (record updates), 0 in M2, 0 in M3. |

Lost polymorphism is therefore not a Claude-only error: Sol, a GPT model, shows it at a rate between Opus and Sonnet.
It looks like a property of the task (HOL4 leaves type variables implicit, and the translator must make them
explicit), which some models handle well (Astra) and others do not. The `↔` precedence trap, by contrast, has so far
appeared only in Astra's translations. M3 widens Astra's pattern beyond `↔`: every one of its errors so far is a
grouping or nesting error in a long formula or set literal, never a wrong meaning of a constant.

**Insight for teams adopting the workflow.** A team that knows the systematic error of its own translator could add a
cheap check for it, for example a syntactic scan for unbracketed `↔` under `→` or `=` when the translator is Astra. The
study does not add such model-specific checks: the workflow stays fixed across milestones and arms, so that the
milestone-4 comparison of the four translators is not biased towards one model's known trap (author's decision,
8 December 2026). The generic type-variable scan stays, because it was in the frozen workflow from the start.

Sources: `runs/milestone1/RESULTS.md`, `runs/milestone1_sol/RESULTS.md`, `runs/milestone1_gpt/RESULTS.md` (result 2 and
the counts table), `runs/milestone2/RESULTS.md`, `runs/milestone2_gpt/RESULTS.md` (results 1 and 2),
`runs/milestone3/RESULTS.md` (result 1).

## F2. Proving every raw statement catches errors that all audits miss

The study proves the raw (unrepaired) translation, a design kept from study 1. In milestone 1 this found errors that
reading did not:

- Astra's raw translation had 4 false statements, which the Astra prover refuted with Lean-checked counterexamples:
  `Boolv_11` and `simple_val_rel_rewrites` (`↔` precedence, see F1), and `ptree_Expr_def'` and `ptree_Expr_pevaled`
  (a `return` inside a `match` in `do` notation skips the final `bind_loc`). Opus's full audit reported none of the 4.
  Neon's blind sample of 8 modules included `CmlPtreeConversion`, which holds the 2 `ptree_Expr` errors, and Neon
  reported nothing there either. (`semanticPrimitivesProps`, which holds the other 2, was not in Neon's sample.)
- The Opus baseline prover refuted `evaluateProps.pmatch_not_type_error_EQ` in the unrepaired Opus translation (false for
  an empty type). The Astra audit had already reported it, and the repair had fixed it.

In milestone 2 the prover and both auditors found exactly the same 7 Astra errors, so there proving confirmed the audit
count instead of adding to it. Milestone 3 is the same: Opus found 3 errors, Neon accepted all 3 (its blind sample found
the one in its sample), and the raw-translation prover refuted exactly the 7 statements these 3 errors make false and
proved the other 1,134. So proving added errors in 1 of 3 milestones, but in each it either confirmed the audit set or
found what the audits missed; it is the only check that can tell the two cases apart.

**Consequence for the error estimate.** The two-auditor capture-recapture (Chapman) estimate assumes that auditors miss
errors independently. In the M1 Astra sample both auditors reported 0 and the estimate was 0, while the sample held 2
real errors that both missed. Auditors can share a blind spot, so an audit-only estimate undercounts exactly those
errors. A prover that attempts every statement is a check of a different kind and should be reported next to the
audit-based estimate, not replaced by it.

Sources: `runs/milestone1_gpt/RESULTS.md` (result 2, `neon/overlap_astra.json`), `runs/milestone1/RESULTS.md`,
`runs/milestone2_gpt/RESULTS.md` (result 1), `runs/milestone3/RESULTS.md` (result 2).

## F3. Auditors miss errors they avoid as translators

In M2 Opus reported 0 findings on Sol's translation at both stages, while Astra's sealed audit and Neon's blind audit
both reported Sol's 3 choice-term errors. Opus avoids this error as a translator (it made the constants opaque) but did
not flag it in another model's work. A cheap translator therefore needs an auditor that knows its error class.

Source: `runs/milestone2_gpt/RESULTS.md` (result 2).

## F4. A translator does not find its own errors; a second family does (M4)

In M4 each GPT-6.2 translator made one real error, and in each case it was found by two auditors from other model
families, never by the model that wrote the translation. Astra's `Unitv` pattern error (`flatSem.evaluate_def`) was found by
Opus and Neon, while Astra's audit of its own work reported 0. Sol's lost polymorphism in a local lemma was found by Astra and
Neon, while Opus reported 0 (as in M2, F3). Neon's blind audit of all 8 modules found both. The raw-translation prover
refuted `evaluate_def` and found nothing new. Of its other 205 proofs, 46 used the refuted equation, so in a raw arm one
false definition can void many proofs that build on it.

Source: `runs/milestone4/RESULTS.md` (results 1-3).

## F5. A newer model of the same family removed the error class (M4, GPT-6.3 Astra)

GPT-6.3 Astra repeated 6.2's role on M4 with the same briefs and settings. It translated the `Unitv` clause correctly. No
check (scan, Astra 6.2, Astra 6.3, Neon blind, Opus, prover) found an error, and the raw translation proved 206 of 206, so
no repair was needed. It took about half the time, and the routine cost was $0.41 per theorem against $0.59. As an auditor
it found both real M4 errors and reported nothing false. Like every GPT translator so far, its stage-1 first run stopped
early and used all 4 continuation rounds (F1's workflow point holds across versions). One milestone shows the direction,
not a rate.

Source: `runs/milestone4_astra63/RESULTS.md`.

## F6. On M4, Opus and GPT-6.3 Astra translated with no error; Sonnet lost type generality (M4, Claude arms)

Of the five M4 translators, two had no error that any check found: Opus 5.5 and GPT-6.3 Astra. GPT-6.2 Astra and Sol had
one or two each (F4), and Sonnet 5.5 had 17. Fifteen of Sonnet's 17 errors fix a type that HOL4 leaves general, which
matches M1, where Sonnet lost the most polymorphism. Its `Unitv` error is the one 6.2 Astra made, so a constant inside a
HOL4 case pattern traps translators of both families. Astra found all 17 of Sonnet's errors, Neon found 16 and Opus 10.
Opus again missed theorem-level polymorphism (as with Sol in M2, F3). The Opus translation was proved 206 of 206 by both
Opus and Astra. Unlike every GPT translator, Opus and Sonnet did not stop stage 1 early.

Source: `runs/milestone4_claude/RESULTS.md`.

## F7. Proving cannot see errors that keep every statement true (M5)

In M5 GPT-6.3 Astra's stage-1 errors were two swapped clauses in generated refinement invariants (two constructors get
each other's type stamp), 7 constructors defined concretely where HOL4 deletes their definitions (V-C), and 3 cases of
lost polymorphism. Its raw translation, which keeps the swaps, the concrete constructors and one lost type variable, was
proved in full (905 of 905, 0 refuted). A consistent exchange of two stamps and a too-concrete definition leave every
saved statement provable, so the prover had nothing to refute. Only Opus's audit (11 of 12) and the scan (3, two shared)
found them. F2 shows that proving catches errors that audits miss; F7 shows the reverse, so neither check can replace the
other. The swaps repeat Astra's error class from F1 (the shape of a long formula, here the order of printed clauses) in a
newer model version, so F5's removal of one error does not mean the class is gone.

Source: `runs/milestone5/RESULTS.md` (results 1-3).

## F8. The audits carried M6; proving and the scan saw none of its errors (M6)

In M6 GPT-6.3 Astra's 6 counted stage-1 errors were 3 wrong character literals in generated string-escape code
(`StringProg`: the backslash where HOL4 has the double quote), 2 side conditions with an extra argument (`VectorProg`) and
one `Int` for `num` (`array_local_stateProg`). Opus's full-depth audit found all 6, plus 3 errors in the `balanced_map`
theory that Astra rebuilt from memory because the workspace lacked its source, and one false V-C claim that Neon's review
rejected. The structural scan found none of them, and the raw translation, which keeps 4 of the 6 and all 3 `balanced_map`
errors, was proved in full (753 of 753, 0 refuted). This repeats F7 on a second milestone: once most of a milestone is
translator output (`*Prog` scripts: generated CakeML code and its refinement invariants), errors sit in code constants that
no saved theorem pins down, so the audit is the only check that sees them. The character-literal errors also repeat
Astra's error class of F1 and F7 (copying positions in long printed terms). Neon's blind sample of 11 modules (20% of 55,
915 declarations) found no further error in the repaired translation; it bounds what the audits missed only weakly, because
none of the 3 modules with errors fell in the sample.

Source: `runs/milestone6/RESULTS.md` (results 1-3), DECISIONS 78-80.
