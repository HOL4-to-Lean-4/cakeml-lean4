# FlatSem repairs

Both changes are in `lean/CakeML/Compiler/Backend/Semantics/FlatSem.lean`.

- **FlatSem-F1** — In the `evaluate_dec` equation of `flatSem.evaluate_def`, the success branch now matches `Rval [Conv none []]`, the constructor form of `Rval [Unitv]`. Every other value list yields `Rabort Rtype_error`, as specified in `hol4/export/flatSem.txt` lines 1077–1081.
- **SCAN-1** — In `flatSem.pmatch_rows_Match_exp_alt_size`, restored the quantified argument `(env : α)` with its own type parameter. HOL4 quantifies this unused argument separately from the match result’s `env'` in `hol4/export/flatSem.txt` lines 606–607.
