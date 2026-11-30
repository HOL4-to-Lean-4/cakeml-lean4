I proved all 48 `sorry` theorems in my two files and refuted none. `cd lean && lake build` completes successfully (75 jobs). However, 10 of the 11 soundness theorems rely on lemmas that are still `sorry` in other provers' files.

**`HolSyntaxLib.lean`: 37 of 37 proved, none relying on `sorry`.** `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.

**`HolSoundness.lean`: 11 of 11 proved.** These are `binary_inference_rule`, `ABS_correct`, `ASSUME_correct`, `BETA_correct`, `DEDUCT_ANTISYM_correct`, `EQ_MP_correct`, `INST_correct`, `INST_TYPE_correct`, `MK_COMB_correct`, `REFL_correct` and `proves_sound`.
- Only `ASSUME_correct` is free of `sorry`.
- The other 10 are recorded as `uses_sorry = yes`. They use lemmas that are still `sorry` in setSpec, holSyntaxExtra and holSemanticsExtra. Examples are `termsem_equation`, `termsem_aconv`, `termsem_VSUBST`, `termsem_INST`, `MEM_term_union`, `boolean_eq_true` and `abstract_eq`.
- They become fully proved only once those lemmas are proved in their own files.

**Unproved:** none. **Refuted:** none. **Statements I suspect are wrong:** none.

**What I added:**
- Two new helper files, `lean/CakeML/Aux/PartD/SyntaxLib.lean` and `lean/CakeML/Aux/PartD/Soundness.lean`. Every declaration in them is in `namespace Aux.PartD`.
- One new import line in each of my two files. No definition, statement, name or existing import was changed.
- `lean/PROGRESS.tsv`, which did not exist before; I created it with one row per theorem.
- `#print axioms` was run from a scratch file outside the project.

**Network use:** my first `lake env lean` call made Lake delete and re-clone the Batteries package, because it reported that the URL had changed. That was Lake's own behaviour, not a step I chose. The project then had no build output, so I ran one full `lake build` before starting.

RUN COMPLETE