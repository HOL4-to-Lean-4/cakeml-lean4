The stage-2 task is done: all 276 assigned theorems have a Lean statement, and the final `cd lean` then `lake build` finished with "Build completed successfully (35 jobs)". Each theorem's proof is `by sorry`. The temporary `warn.sorry false` options are removed, so the build prints the sorry warnings again.

**Statements written, out of 276 assigned**

| File | Theorems |
|---|---|
| `Mllist.lean` | 43 |
| `Gram.lean` | 3 |
| `Evaluate.lean` | 12 |
| `TypeSystem.lean` | 4 |
| `SemanticPrimitivesProps.lean` | 152 |
| `TypeSound.lean` | 62 |

All statements are in HOL4 source order, with a `/- HOL4: … -/` comment above each. No theorem was left unstated. I checked the new Lean files with `autoImplicit` off, so a misspelt constant would have been an error.

**Definitions added**
- `relation.transitive`, `relation.total` and `relation.O`.
- `list.LLEX`.
- `sorting.PERM`, `sorting.SORTED` and `sorting.SORTS`.
- `mergesort.sort2`, `mergesort.sort3` and `mergesort.merge`.
- `pred_set.BIGUNION`.

Each has a `NAMES.tsv` row and a PROGRESS `problem` line saying "added definition". `NAMES.tsv` has rows for every theorem, including the locals. The exported `typeSound.EVERY_LIST_REL` keeps its name. The local theorem of the same name is `EVERY_LIST_REL_local`.

**Stage-1 definitions that look wrong (not edited, logged as `problem`)**
- `list_compare` is stated only for one element type (`α = β`). HOL4 has two type variables, so Lean is more specific.
- `mllist.collate` has the same restriction. The assigned `collate_*` theorems only use one type variable, so their statements are not affected.
- `fix_clock` takes both states at the same ffi type. HOL4 has independent ffi type variables, so Lean is more specific.
- I did not look further at the stage-1 `do_app`, which has no Opapp, Eval or PtrEq cases (HOL4 gives NONE there).

**Places where meaning could differ**
- Each unused HOL4 binder gets its own extra type parameter, as HOL4 gives it a fresh type variable. This covers the `x` in `v_unchanged`, the `cns` in `eq_same_type`, the `tn` and `cn'` in `type_env_conv_thm`, and the `fn` in `type_recfun_env_help`. Where an existential binder has such a type, I added `[Nonempty]`, since HOL4 types are nonempty.
- Namespace theorems that HOL4 leaves polymorphic in the module and name types keep those as type parameters.
- `do_app_NONE_ffi` and `do_app_SOME_ffi_same` use two distinct ffi types.
- `find_recfun_el` writes `EL n` as `funs[n]? = some …`.
- HOL4 `bool` is `Prop`, `type_ds F` is `type_ds False`, and `ctMap |++ l` is `FUPDATE_LIST`.
- A free HOL4 variable that two conjuncts share, such as `ctMap` in `exp_type_sound` and `type_e_con_check`, is one theorem argument.
- `HD` in `exp_type_sound` relies on the existing `Nonempty v` instance.

**Compliance**
- **Clean room:** I used only workspace files and my own knowledge. I used no web, GitHub, git, MCP, browser tools or subagents, and read no other paths.
- **Rule 7:** I wrote no HOL4 proof text anywhere. Only theorem statements are quoted, and I never edited a stage-1 declaration.
- **Banned constructs:** Lean core and Batteries only, with no `axiom`, `partial`, `unsafe`, `implemented_by`, `extern`, `native_decide` or `opaque`. `sorry` appears only as a theorem proof.
- **Reading statements:** Reading the HOL4 script for the local theorems meant I saw the lines around each statement. I copied only the statement text.

Files are in `~/work/cakeml_m1/translate_sonnet/ws2B`:
- `lean/CakeML/Semantics/Proofs/TypeSound.lean`
- `lean/NAMES.tsv`
- `PROGRESS.tsv`