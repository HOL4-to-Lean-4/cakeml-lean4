# Round 1 repairs

| Finding | Lean file and declaration | Change | HOL4 saved equation |
| --- | --- | --- | --- |
| F1 | `lean/CakeML/Semantics/SemanticPrimitives.lean`, `semanticPrimitives.sem_env.v_fupd` | The update can now change the value namespace from element type `α` to `β`. It copies the constructor namespace `c`. | [semanticPrimitives.txt, line 1632](hol4/export/semanticPrimitives.txt#L1632) |
| F2 | `lean/CakeML/Semantics/SemanticPrimitives.lean`, `semanticPrimitives.state.ffi_fupd` | The update now accepts `ffi_state σ → ffi_state τ` and returns a state indexed by `τ`. It copies the other seven fields. | [semanticPrimitives.txt, line 1571](hol4/export/semanticPrimitives.txt#L1571) |
| F3 | `lean/CakeML/Semantics/Semantics.lean`, `semantics.state.sem_st_fupd` | The update can now change the FFI type of the embedded semantic state from `σ` to `τ`. It copies `tenv`, `type_ids` and `sem_env`. | [semantics.txt, line 212](hol4/export/semantics.txt#L212) |
