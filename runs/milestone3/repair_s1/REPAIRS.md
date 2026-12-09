# Repair round 1

## S1-F1 — fixed

In `lean/CakeML/Semantics/AltSemantics/Proofs/BigSmallInvariants.lean`,
`bigSmallInvariants.evaluate_ctxt.forceStoreBad` now requires a failed
store assignment only in the `NotThunk` branch. Either `BadRef` or
`IsThunk a b` suffices on its own to derive the `Cforce` type error.
This matches `bigSmallInvariantsScript.sml` lines 96–100 and
`hol4/export/bigSmallInvariants.txt` lines 478–481.
