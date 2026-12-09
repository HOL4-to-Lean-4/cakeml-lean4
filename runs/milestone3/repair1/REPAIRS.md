# CakeML grammar repairs

- **CmlPEG-F1** — In `lean/CakeML/Compiler/Parsing/CmlPEG.lean`, restored the complete `nMultOps` choice to the subexpression set in `cmlPEG.PEG_exprs`. The added `choicel` expands to the saved nested choice over a valid multiplicative symbol, `StarT`, `mod`, and `div`, in that order. See `hol4/export/cmlPEG.txt` lines 1627–1630.
- **GramProps-F1** — In `lean/CakeML/Semantics/Proofs/GramProps.lean`, restored four productions to `gramProps.cmlG_applied`. The `nTypeName` set includes `[TK LparT, NN nTyVarList, TK RparT, NN nUQTyOp]`, the `nPbase` set includes `[NN nConstructorName]`, and the `nMultOps` set includes both `[TK (AlphaT «mod»)]` and `[TK StarT]`. See `hol4/export/gramProps.txt` lines 297, 323, and 345.
