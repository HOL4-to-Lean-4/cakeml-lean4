Fixed both findings. **CmlPEG-F1** restores the complete `nMultOps` choice to `cmlPEG.PEG_exprs`. **GramProps-F1** restores four missing productions across `nTypeName`, `nPbase`, and `nMultOps` in `gramProps.cmlG_applied`.

No findings remain open. Both repairs are documented in [REPAIRS.md](./REPAIRS.md).

**Final build:** `cd lean && lake build` succeeded with 120 jobs.