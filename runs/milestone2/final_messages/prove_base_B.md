I proved all 45 theorems in `lean/CakeML/Candle/Standard/Semantics/HolSemanticsExtra.lean`, and none of them uses `sorry`. The full `cd lean && lake build` finished with "Build completed successfully (73 jobs)", exit code 0, and no warnings from this file.

- **Proved: 45.**
- **Unproved:** none.
- **Refuted:** none. I did not change `lean/CakeML/Proofs/Refuted.lean`.
- **Statements I suspect are wrong:** none.

**Does anything rely on `sorry`?** No. The set-theory lemmas in `SetSpec.lean` are all still `sorry`, so I proved the ones I needed again as `Aux.PartB.ss_*`, using only `is_set_theory`. A `#print axioms` check during the run showed no theorem in this file depends on `sorryAx`.

**Earlier rows in `PROGRESS.tsv`:** rows 23, 24 and 27 were first logged as `uses_sorry yes`, for termsem_typesem, termsem_typesem_matchable and termsem_equation. Back then they relied on the `sorry` setSpec lemmas. Rows 46–48 record them again as `proved no`, because they now use my own lemmas instead.

**Helpers:** they are all in `namespace Aux.PartB` in the same file. The two biggest are:
- `VARIANT_THM'` and `VFREE_IN_VSUBST'`, used for `termsem_VSUBST`;
- `INST_CORE_sem`, a correctness lemma for `INST_CORE` (well-founded on `sizeof`), from which `termsem_INST` follows.

I didn't edit any other file, and no definition, statement or import changed. The file contains none of the forbidden words (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial`, `opaque`).

RUN COMPLETE