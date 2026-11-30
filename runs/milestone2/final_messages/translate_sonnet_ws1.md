Stage 1 is finished. All seven Candle theories are translated to definitions, and `lake build` completes with no errors. There are no `sorry`, `problem` or `partial` lines. The only warning in my files is an unused variable `hv` in `HolSyntaxExtra.lean:336`.

## Modules

| HOL4 theory | Lean module, namespace | What it holds |
|---|---|---|
| setSpec | `Candle/SetTheory/SetSpec.lean`, `setSpec` | 28 definitions |
| holSyntaxLib | `Candle/SyntaxLib/HolSyntaxLib.lean`, `holSyntaxLib` | the `result` type, `RESULT`, `CLASH`, list helpers |
| holSyntax | `Candle/Standard/Syntax/HolSyntax.lean`, `holSyntax` | `type`, `term`, `has_type`, `RACONV`, `proves`, `update`, `updates`, `extends`, `INST_CORE`, `VSUBST`, `TYPE_SUBST`, `type_ok`, `term_ok` and the rest |
| holSyntaxExtra | `Candle/Standard/Syntax/HolSyntaxExtra.lean`, `holSyntaxExtra` | `subtype`, `subterm`, `dbterm_t`, `bind`, `db*`, `variant`, `fresh`, `fresh_term`, `tymatch`, `match_type` and the rest |
| holSemantics | `Candle/Standard/Semantics/HolSemantics.lean`, `holSemantics` | `typesem`, `termsem0`, `instance`, `satisfies0`, `models0`, `entails0`, `is_structure0` and the rest |
| holSemanticsExtra | `Candle/Standard/Semantics/HolSemanticsExtra.lean`, `holSemanticsExtra` | `equal_on` (the theory's only definition) |
| holSoundness | `Candle/Standard/Semantics/HolSoundness.lean`, `holSoundness` | imports and a docstring only; HOL4 has no definitions there |
| new Prelude module | `Prelude/SetToList.lean`, `HOL` | `EXISTS_UNIQUE` with `∃!`, `CHOICE`, `REST`, `SET_TO_LIST` |

Other files:
- `CakeML.lean` imports the new Prelude module.
- `NAMES.tsv` has 544 new rows.
- `ALLOW_OPAQUE.txt` has 4 new entries.
- `PROGRESS.tsv` did not exist before, so I created it. It has 11 `done` lines.
- `CONVENTIONS.md` has a new section 13.

I checked that the library constants used by the stage-2 statements in all seven theories exist in the Prelude or in `Misc`. `UPDATE_LIST` (`=++`) is in `Misc`. Nothing else was missing.

## Modelling choices and differences from HOL4

- **Membership relation:** `mem` is an explicit first argument. `[Nonempty U]` is added wherever choice is used.
- **`^mem` overloads:** they are not Lean constants, because `True`, `False` and `Unit` clash with Lean names. The module docstrings and CONVENTIONS section 13.2 give a table of replacements. Constants that depend on `mem` have a `0` suffix (`termsem0`, `satisfies0`, ...).
- **`new_specification` constants:** `sub`, `power`, `union`, `upair`, `apply`, `fresh`, `fresh_term`, `instance` and `CHOICE` are `SELECT` of the specification predicate. `VARIANT_PRIMES` is `LEAST`, because it is uniquely determined.
- **Missing patterns:** they use `opaque` constants applied to the arguments, so equalities between unspecified values cannot be proved. The four opaques are `RESULT_unspec`, `CLASH_unspec`, `dest_var_unspec` and `termsem0_unspec`. All four are in `ALLOW_OPAQUE.txt`.
- **`type_lt` and `term_lt`:** they are impredicative (`∀ P, rules P → P a b`), because Lean rejects the nested `LEX`/`LLEX` occurrence in an `inductive`.
- **Overloaded projections:** `tysof`, `tmsof`, `sigof` and `axsof` are type classes with instances for `sig`, `thy` and `List update`.
- **Renames:**
  - `Bool` is `BoolTy`, and the term `Equal` is `EqualTm`.
  - The type `dbterm` is `dbterm_t`; the function keeps its name.
  - `|-` is `proves`.
  - `===` is `equation`, with a scoped notation.
  - `extends` is `«extends»`, and `instance` is `«instance»`.
- **Inductive-relation constructors:** HOL4 leaves these rules unnamed, so I chose the constructor names. Section 13.5 lists them.
- **Termination:** `INST_CORE`, `variant`, `tymatch` and `term_union` use measures that are Lean proof devices. The helper lemmas are in the root namespace `Aux`; statements must not use them. `variant` uses the measure `(avoid_max avoid + 1) - strlen name`, which is not in HOL4. The equations are HOL4's.
- **`SET_TO_LIST`:** it is defined by fuel recursion, with `ARB` for infinite sets.
- **Same-name constants:** `holSyntaxExtra.union`, `insert` and `subtract`, and `setSpec.true` and `false`, must be written with their namespace.

## Not translated

These are the generated `_size`, `_CASE`, `_REP`, `_ABS`, `_CONS`, `SET`, `REL` and `MAP` constants. They are marked `-` in `NAMES.tsv`. Several stage-2 statements mention them: `dbterm_case_*`, `dbterm_Axiom`, `dbterm_size_def`, and the `mlstring_size` and `type_size` uses inside it. Section 13.10 says to state these with `match`/`sizeOf` or add the constants.

## Compliance

- **Clean room:** I used only files in the working directory plus the Lean and Batteries sources. I used no web, git, MCP or subagents. No HOL4 proof text is in any file, and the definitions use no `axiom`, `unsafe`, `implemented_by`, `extern` or `native_decide`.
- **Rule 8 (Bash):** it was not followed throughout.
  - Early in the session, before the restriction applied, I ran some read-only Bash commands outside the allowed set: `cat`, `wc`, `grep`, `head` and `ls -R`.
  - After that I used only `lake build`, `lake env lean`, `cd`, `ls` and `date -u`, with no pipes or redirections.
  - One `cd lean && ls` was denied.
- **Network:** on the first `lake build`, lake re-cloned batteries from GitHub. That was a network access outside the clean-room rule, and I could not undo it.