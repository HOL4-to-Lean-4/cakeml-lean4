Translated all 277 assigned theorem statements. Verified their entries in [NAMES.tsv](/run/sol_job/ws/lean/NAMES.tsv) and recorded 277 completions and one Stage 1 finding in [PROGRESS.tsv](/run/sol_job/ws/PROGRESS.tsv). The final `lake build` succeeded with the expected `sorry` warnings.

- Added zero definitions. Stage 1 specializes `type_ctor` to concrete stamp keys and constructor-type entries. `type_tenv_ctor_weakening` uses the defining equation at its original HOL4 polymorphic type.
- The export omits the local `ptree_Expr_def'` statement. I reconstructed equivalent conditional equations from the saved definition. The exact local normalization remains unverified.

I followed the clean-room rules and rule 7. All HOL4 quotations contain statements only.