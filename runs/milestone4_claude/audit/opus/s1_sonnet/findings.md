Opus (Claude Code subagents, full-depth prompt) on Sonnet stage 1, 7 findings, all V-P:
- BackendCommon F1 backend_common.add_metadata: lost polymorphism ('d fixed to metadata), conf 0.75
- BackendProps F1 state_cc (8 vs 7 type vars), F2 state_co (6 vs 4; index fixed to Nat), F3 syntax_to_full_oracle (index fixed to Nat): lost polymorphism, conf 0.6/0.55/0.5
- FlatLang F1 flatLang.exp_size: inlined list helpers drop pair_size's +1 for Handle/Mat/Letrec clauses (value differs), conf 0.85
- FlatProps F1 store_v_vs, F2 result_vs: lost polymorphism (fixed to flatSem.v), conf 0.8
Other modules (Asm, FlatSem, FlatTicks, FlatTicksProof): 0.
