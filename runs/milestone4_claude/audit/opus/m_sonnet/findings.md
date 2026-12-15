# Opus (subagent) audit of the Sonnet merged M4 translation
10 findings, 410 declarations checked.
- FlatSem: evaluate_def uses `Rval [Unitv]` as a pattern (Unitv is a def, so it becomes a pattern variable; statement false). Same error class as 6.2 Astra.
- Lost polymorphism: add_metadata, state_cc, state_co, syntax_to_full_oracle, ctor_same_type, pmatch_stamps_ok, index_witness_length, store_v_vs, result_vs.
- Missed this time: flatLang.exp_size (+1 of pair_size dropped), which Opus found in the stage-1 audit.
