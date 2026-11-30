All 51 `sorry` theorems in my two files are proved, and `cd lean && lake build` finishes with "Build completed successfully (73 jobs)". `#print axioms` on a sample of the harder ones shows only `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`.

**Proved: 51**
- `CakeML/Candle/SetTheory/SetSpec.lean`: all 42 theorems (`separation_unique` through `mem_bigcross`).
- `CakeML/Candle/Standard/Syntax/HolSyntax.lean`: all 9 theorems (`domain_def`, `codomain_def`, `VFREE_IN_FINITE`, `VFREE_IN_FINITE_ALT`, `PRIMED_NAME_EXISTS`, `LEAST_EXISTS`, `VARIANT_THM`, `SIZEOF_VSUBST`, `sizeof_positive`).
- None of these proofs uses another `sorry` theorem (`uses_sorry` = no for every row). The only lemma from outside the two files is `mlstring.explode_implode`, which was already proved.

**How it was done**
- Only `by sorry` proofs were replaced; no statement, definition or import was changed.
- The helpers have to sit in the same files as the definitions they use, so they are declared there under `_root_.Aux.PartC.*`. Those in SetSpec are `mem_abstract` and `mem_funspace`. Those in HolSyntax are `leaves`, `leafName`, `VFREE_IN_leaves`, `FINITE_of_list`, `le_sum_of_mem`, `length_SNOC`, `length_GENLIST`, `least_exists_aux`, `LEAST_spec`, `REV_ASSOCD_cases`, `mem_FILTER_of` and `sizeof_VSUBST`.
- `Aux.PartC.sizeof_VSUBST` and its two lemmas are copies of the existing `Aux.sizeof_VSUBST` lemmas, placed earlier in the file. The originals come after `SIZEOF_VSUBST`, so that theorem couldn't use them.
- `lean/PROGRESS.tsv` did not exist yet; I created it with one row per theorem.

**Setup note:** the first `lake env lean` deleted the Batteries package and cloned it again from GitHub ("URL has changed"). The project had also never been built (there was no `.lake/build`), so the first build compiled everything from scratch, Batteries included.

**Unproved:** none.
**Refuted:** none.
**Statements suspected wrong:** none.

RUN COMPLETE