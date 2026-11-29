I proved all 275 assigned theorems, and none of them uses another `sorry` theorem (`uses_sorry` is `no` on every row). The full `cd lean && lake build` finished with "Build completed successfully (44 jobs)".

My six files no longer contain any `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `partial` or `opaque` in proof code. The only matches for those words are existing definition names such as `strsub_unsafe` and `Aw8sub_unsafe`, and the `opaque type_def_to_ctMap_unspec` that was already in `TypeSysProps.lean`. The rest of the project still has `sorry` warnings, for example in `Misc.lean` and `TypeSound.lean`. None of them come from my files.

The 275 theorems by file:
- `CakeML/Basis/Pure/Mlstring.lean`: 118
- `CakeML/Semantics/TokenUtils.lean`: 3
- `CakeML/Semantics/LexerFun.lean`: 14
- `CakeML/Semantics/SemanticPrimitives.lean`: 6
- `CakeML/Semantics/Proofs/TypeSoundInvariants.lean`: 16
- `CakeML/Semantics/Proofs/TypeSysProps.lean`: 118

All helper lemmas I added are named `Aux.PD_*`. No frozen definition, statement, name or import was changed. `lean/PROGRESS.tsv` has one row per theorem, 275 rows, all `proved`.

- **Unproved theorems:** none.
- **Refuted theorems:** none.
- **Statements I suspect are wrong:** none.

RUN COMPLETE