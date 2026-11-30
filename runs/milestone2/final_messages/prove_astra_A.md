Proved all **237** assigned theorems in `HolSyntaxExtra.lean`. Lean 4.28.0 accepted every proof in the offline declaration check, and comparison with the original confirmed that all frozen declarations and imports were preserved.

Of the 237 proofs, **184** are independent of `sorry` and **53** depend transitively on upstream `sorry` theorems. These dependencies are recorded in `lean/PROGRESS.tsv`.

The whole-project build remains unverified. Lake had removed the local Batteries checkout after reporting a URL change, and `cd lean && lake build` failed while trying to clone it again. A separate offline check using the upstream source reported four errors outside the assigned file and none in `HolSyntaxExtra.lean`.

**Unproved:** none. **Refuted:** none. **Suspected incorrect:** none.

RUN COMPLETE