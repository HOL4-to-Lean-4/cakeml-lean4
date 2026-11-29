I proved 259 theorems in my six files (each has a `proved` row in `lean/PROGRESS.tsv`), and 17 remain unproved. The full `cd lean && lake build` succeeds (44 jobs). I removed the two temporary `set_option warn.sorry false` lines from `SemanticPrimitivesProps.lean` and `TypeSound.lean` before that build.

Three of the 259 depend on theorems that are still `sorry` in other modules, and their rows say `uses_sorry yes`:
- **`typeSound.lookup_var_sound`** uses `typeSysProps.type_subst`, `typeSysProps.type_v_freevars` and `typeSysProps.nil_deBruijn_inc`.
- **`typeSound.pat_type_sound`** uses `weakening.type_v_weakening`.
- **`typeSound.shape_type_sound`** uses `weakening.type_v_weakening`, through the pattern lemma.

All helpers I added are named `Aux.*`, plus one tactic macro, `tv_other`, inside `TypeSound.lean` that discharges impossible typing cases. Nothing I added uses `sorry`, `axiom`, `native_decide` or the other banned forms.

**Unproved (17):**

The ten `semanticPrimitivesProps` theorems all need a full case analysis of `do_app`. Its match is too large: generating its equations or a case split exceeds the 200000-heartbeat limit, and raising `maxHeartbeats` does not help. Only `unfold` plus `rfl` on fully concrete argument lists works.
- `semanticPrimitivesProps.do_app_cases`
- `semanticPrimitivesProps.do_app_NONE_ffi`
- `semanticPrimitivesProps.do_app_SOME_ffi_same`
- `semanticPrimitivesProps.do_app_ffi_unchanged`
- `semanticPrimitivesProps.do_app_ffi_changed`
- `semanticPrimitivesProps.do_app_not_timeout`
- `semanticPrimitivesProps.do_app_type_error`
- `semanticPrimitivesProps.simple_val_rel_do_app_rev_NONE`
- `semanticPrimitivesProps.simple_val_rel_do_app_rev_SOME`
- `semanticPrimitivesProps.shape_val_rel_do_app`

The seven `typeSound` theorems:
- `typeSound.op_type_sound`: needs the same `do_app` analysis, op by op.
- `typeSound.exp_type_sound`: depends on `op_type_sound`, plus a large induction over `evaluate`.
- `typeSound.datatype_allocation_type_sound`: needs extensive bookkeeping of the new constructor-map invariants; I ran out of budget before doing it.
- `typeSound.datatype_allocation_type_sound_retarget`: same reason as the previous one.
- `typeSound.decs_type_sound_no_check`: depends on `exp_type_sound`.
- `typeSound.decs_type_sound`: depends on `decs_type_sound_no_check`.
- `typeSound.semantics_type_sound`: depends on `decs_type_sound`.

**Refuted:** none.

**Statements suspected wrong:** none.

RUN COMPLETE