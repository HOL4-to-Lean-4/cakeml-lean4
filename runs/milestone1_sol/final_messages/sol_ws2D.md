Translated all 275 assigned theorem statements in source order, each with `:= by sorry`. No theorems were omitted and no definitions were added. The final `lake build` succeeded with 39 jobs.

The exported `tveLookup_freevars` kept its name. The distinct local theorem with the same HOL4 name became `tveLookup_freevars_local`. Both mappings are recorded. [NAMES.tsv](/run/sol_job/ws/lean/NAMES.tsv)

I logged nine stage 1 polymorphism issues. `read_Ident_ret` fixes the types of two pass-through values. The semicolon scanner and splitter require `locs` annotations. The three `tenv_*_ok` predicates, `type_ctor`, `add_tenvE`, and `build_ctor_tenv` restrict namespace keys or constructor-map data to CakeML-specific types. The affected statements preserve the HOL4 types by unfolding the relevant definitions, reusing the local bindings produced by `add_tenvE`, or supplying a fixed location for the scanner’s ignored annotations. I found no remaining statement-level change in meaning. [PROGRESS.tsv](/run/sol_job/ws/PROGRESS.tsv)

I followed the clean-room rules and copied no HOL4 proof text into the deliverables.