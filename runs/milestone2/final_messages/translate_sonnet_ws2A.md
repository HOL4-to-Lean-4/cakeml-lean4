## Final report: stage 2, `holSyntaxExtra` theorem statements

**Result.** I stated 237 of the 237 assigned theorems in `lean/CakeML/Candle/Standard/Syntax/HolSyntaxExtra.lean`. Each has proof `sorry` and sits in HOL4 source order inside `namespace holSyntaxExtra`. Each has a `/- HOL4: … -/` comment holding the statement only. `lake build` succeeds with all 73 jobs, and `HolSemantics`, `HolSemanticsExtra`, `HolSoundness` and the root module also build. The only warnings are `sorry` warnings (one per new theorem), an unused variable `hv` at line 336 in a stage-1 theorem, and two unused variables in `Misc.lean`. I did not touch any of those.

**Theorems not stated.** None.

**Definitions added.** None. No `problem` rows were needed in `PROGRESS.tsv`.

**Stage-1 definitions believed wrong.** None found. The stage-1 part of the file (up to `def match_type`) is unchanged.

**Other files edited**
- `lean/NAMES.tsv`: I added 25 rows for the `[local]` theorems, placed after the `ACONV_db` row. The rows for the other assigned theorems already existed.
- `PROGRESS.tsv`: it now has 237 lines, one per theorem, all `done`. Note: I wrote one UTC timestamp (taken once, after the build) on every line, not one per theorem.
- `lean/scratch/T1.lean`, `T2.lean` and `T3.lean` are my own drafts from earlier. The final statements are already in the main file, and I could not delete them with the allowed commands. `lake build` does not use them.

**Places where meaning could differ from HOL4**
1. **`RACONV` name shadowing.** The theorem `holSyntaxExtra.RACONV` hides `holSyntax.RACONV` inside the namespace, so statements write `holSyntax.RACONV` explicitly. Modules that `open holSyntaxExtra` also see theorem names such as `RACONV`, `sym` and `trans`. The full build passes, so nothing breaks today, but later proofs there may need qualified names.
2. **Free variables as parameters.** Where HOL4 states a theorem with free variables, I made them theorem parameters. This is equivalent to universal quantification.
3. **Type variables.**
   - Lean declarations bind type variables explicitly, for example `{α β γ : Type}` in `undo_zip_map_fst`.
   - `VSUBST_WELLTYPED` has a type parameter `α` for an otherwise unconstrained type variable in the HOL4 statement. It is unused in the body, as in HOL4.
4. **Redundant clauses in `type_cmp_thm` and `term_cmp_thm`.** I omitted clauses that Lean rejects as unreachable. The case split is still complete, so I believe the meaning matches HOL4.
5. **Theorems stated via `Theorem x = <proof>` forms.** I took their statements from the stored statement in `hol4/export/holSyntaxExtra.txt`, not from the proof text.

**Compliance**
- **Clean room:** I used only workspace files, with no web, git, MCP or subagents. Bash was limited to `lake build`, `lake env lean`, `cd lean`, `ls` and `date -u`, with no pipes, redirections or chaining.
- **Rule 7:** the `/- HOL4: -/` comments hold statements only, with no proof or tactic text.
- **Lean file rules:**
  - The only `sorry` uses are theorem proofs.
  - There are no `axiom`, `partial`, `unsafe`, `implemented_by`, `extern`, `native_decide` or `opaque`.
  - Imports are unchanged (core and Batteries only).
  - No stage-1 declarations were changed.