# Repair round 2: what changed for each finding

I checked every finding against `hol4/export` and the HOL4 scripts. S1, S3, S4, S5 and A1 are correct and fixed.
For S2, the Lean code is correct. The script was misled by a wrong row in `lean/NAMES.tsv`, so I fixed that row and
did not change any Lean code.
Theorem proofs are still `sorry`. No definition uses `sorry`. I added no `axiom`, `native_decide`, `partial` or
`opaque`, so `lean/ALLOW_OPAQUE.txt` is unchanged. `cd lean && lake build` succeeds (43 jobs).
The round 1 record follows below, unchanged.

## S1 `mllist.list_compare_def` (CakeML.Basis.Pure.Mllist)

HOL4 `ternaryComparisons$list_compare` has the type `('a -> 'b -> ordering) -> 'a list -> 'b list -> ordering`
(export `mllist.list_compare_def [type_vars: 'a 'b]`). The Lean constant it maps to (`HOL.list_compare`) took
only one element type, so the theorem could not have two.

- `lean/CakeML/Prelude/Toto.lean`, `HOL.list_compare`: the type is now
  `{α β} (cmp : α → β → ordering) : List α → List β → ordering`. The body is unchanged.
  The overload `HOL.list_cmp` (HOL4 `list_cmp` = `list_compare`) is now `{α β} := @list_compare α β`.
- `lean/CakeML/Basis/Pure/Mllist.lean`, `list_compare_def`: it now takes `{α β}`, with `cmp : α → β → ordering`,
  first lists at `List α` and second lists at `List β`. The empty lists are annotated. I removed the comment that
  said Lean states only the case `'b = 'a`.
- The only other user, `HOL.string_compare` (`list_compare char_compare`), typechecks unchanged at `α = β = char`.

## S2 `semantics.semantics_t` (CakeML.Semantics.Semantics): finding wrong, Lean code not changed

The HOL4 datatype has no type variables:
`hol4/cakeml/semantics/semanticsScript.sml:83`: `semantics = CannotParse | IllTyped | Execute (behaviour set)`
(export: `semantics_TY_DEF [type_vars: -]`, `semantics_nchotomy [type_vars: -]`). The Lean type has none either:
`lean/CakeML/Semantics/Semantics.lean:126`: `inductive semantics_t where` with `Execute : set behaviour → semantics_t`.

The 1 type variable comes from the HOL4 constant `semantics$semantics` (`semantics_def [type_vars: 'a]`, the `'ffi`
of the state argument). In `hol4/export/NAMES_TEMPLATE.tsv`, line 2088 is that constant (`... const`) and line 2105
is the type. `lean/NAMES.tsv` line 2088 mapped the constant to the type:
`semantics$semantics	semantics.semantics_t	type`. The Lean constant is
`def semantics {φ : Type} (st : state φ) ... : semantics_t` (`Semantics.lean:143`), which has the one type binder.

- `lean/NAMES.tsv` line 2088 is now `semantics$semantics	semantics.semantics	const`. Line 2105 (the type,
  `semantics.semantics_t`) is unchanged. No Lean file was changed.

## S3 `typeSysProps.type_ctor_long` (CakeML.Semantics.Proofs.TypeSysProps)

The export lists `[type_vars: 'a 'b 'c 'd 'e 'f]`. These are the two `id` types plus the four map types of the
polymorphic `type_ctor` (stamp, tvs, type-list element, identity). The Lean statement fixed the map to `ctMap`.

- `type_ctor_long` now takes `{α β κ τ σ ι}`, with `cm : fmap κ (τ × List σ × ι)`. `mn : α` and `i : id α β` are
  unchanged. I updated the comment.

## S4 `typeSysProps.nsMap_build_ctor_tenv` (CakeML.Semantics.Proofs.TypeSysProps)

The export lists `[type_vars: 'a 'b 'c 'd 'e 'f]`. These are the five `build_ctor_tenv` types (type name, tvs,
constructor name, identity, module name) plus the result type of `h`. `ga` and `g` work on the fixed types
`ast_t` and `t`, as in HOL4.

- `nsMap_build_ctor_tenv` now takes `{α β γ δ ε μ}`, with `h : δ → ε`,
  `tds : List (β × α × List (γ × List ast_t))` and `ids : List δ`. The body is unchanged. I updated the comment.

## S5 `weakening.type_tenv_ctor_weakening` (CakeML.Semantics.Proofs.Weakening)

The export lists `[type_vars: 'a 'b 'c 'd 'e 'f]`. These are the two namespace types plus the four `type_ctor`
map types. The Lean statement fixed the maps to `typeSoundInvariants.ctMap`.

- `type_tenv_ctor_weakening` now takes `{α β κ τ σ ι} [Nonempty τ] [Nonempty ι]`, with
  `ctMap ctMap' : fmap κ (τ × List σ × ι)`, `tenvC : namespace α β (τ × List σ × ι)` and
  `envC : namespace α β (Nat × κ)`.
- The instances are needed because `weakCT [Nonempty β]` (`SUBMAP`) gets the range `τ × List σ × ι`. This follows the
  conventions (HOL4 types are nonempty). I replaced the stale comment that said `type_ctor` had a fixed map type.

## A1 `lexer_fun.toplevel_semi_dex_non0` (CakeML.Semantics.LexerFun)

HOL4 (`lexer_funScript.sml:553`, `[local]`) states `∀i d toks j. toplevel_semi_dex i d toks = SOME j ⇒ 0 < j`,
and `toplevel_semi_dex` is polymorphic in the second token component. The Lean version fixed it to `locs`.

- `toplevel_semi_dex_non0` (now at `LexerFun.lean:858`) takes `{α : Type}` with `toks : List (token × α)`. This is
  the proposed repair.

## Other files (round 2)

- `lean/NAMES.tsv`: only line 2088 changed (S2). No declaration was renamed.
- `lean/ALLOW_OPAQUE.txt`, `lean/CONVENTIONS.md`: unchanged.
- The round 1 notes under "Seen while repairing" about `toplevel_semi_dex_non0`, `nsMap_build_ctor_tenv` and the
  Weakening comment are now handled by A1, S4 and S5.

---

# Repair round 1: what changed for each finding

Finding ids repeat across modules, so each one is listed as module / id. I checked every finding against
`hol4/export` (and the HOL4 sources where the finding cites them). All 31 are correct and all 31 are fixed.
Theorem proofs are still `sorry`. No definition uses `sorry`, and no `axiom`, `native_decide` or `partial` was added.
`cd lean && lake build` succeeds.

## CakeML.Basis.Pure.Mllist

- **F1 `mllist.collate`** (definition, `lean/CakeML/Basis/Pure/Mllist.lean`): the type is now
  `{α β} (f : α → β → ordering) : List α → List β → ordering`, which matches HOL4 `collate_def`
  (type_vars `'a 'b`). The body is unchanged. The theorems `collate_equal_thm`, `collate_short_thm`,
  `collate_long_thm` and `collate_cpn_reln_thm` are single-type in HOL4 (`'a`). They still typecheck at `β := α`
  and were not changed.

## CakeML.Semantics.Proofs.SemanticPrimitivesProps

- **F1 `semanticPrimitivesProps.dest_Refv`** (definition): the non-`Refv` case was `ARB`. It is now
  `dest_Refv_unspec s`, using a new `opaque dest_Refv_unspec {α} [Nonempty α] : store_v α → α`. The value
  depends on the argument, so no equation between two non-`Refv` inputs can be proved. HOL4 saves only
  `dest_Refv (Refv v) = v`.
- **F2 `semanticPrimitivesProps.FV`** (definition): the `Open` clause was `ARB`. It is now `FV_Open_unspec p e`,
  using a new `opaque FV_Open_unspec : List modN → exp → set (id modN varN)` declared before the mutual block.
  The saved `FV_def` has no `Open` equation.
- **F3 `semanticPrimitivesProps.FV_dec`** (definition): the catch-all was `ARB`. It is now `FV_dec_unspec d`,
  using a new `opaque FV_dec_unspec : dec → set (id modN varN)`. HOL4 `FV_dec_def` has equations only for Dlet,
  Dletrec, Dtype, Dtabbrev and Dexn.
- **F4 `semanticPrimitivesProps.simple_val_rel_thunk_op`** (theorem): it now takes `{φ ε}`. In the NONE
  implication the `sb` call is annotated at `result v v` and the `sa` call at `result v ε`. The SOME part was
  left as it was: `result_rel vr vr` fixes both results to `(v,v) result`, as in HOL4 (type_vars `'a 'ffi`). This
  depends on SemanticPrimitives F2.
  - Typecheck-only follow-up, **`simple_val_rel_thunk_op_NONE`**: once `thunk_op` is polymorphic in the error
    type, its two `none`s had undetermined types. It got the same annotation (`{φ ε}`, `sb` at `v v`, `sa` at
    `ε`), which matches HOL4 type_vars `'a 'ffi`.
- **F6 `semanticPrimitivesProps.witnessed_index_arith`** (theorem): it now takes `{α β γ}`, with the three empty
  stores at `List (store_v α/β/γ)` (HOL4 type_vars `'a 'b 'c`).
  - Typecheck-only follow-up, **`witnessed_index_comparison`** (not a finding): once `do_unsafe_index_test` is
    store-polymorphic, its `[]` stores had undetermined types. I gave them HOL4's independent types
    `{α β}` (HOL4 type_vars `'a 'b`).
- **F7 `semanticPrimitivesProps.index_witness_shapes`** (theorem): it now takes `{α}`. The second store
  `[W8array [0, 0]]` is at `List (store_v α)`. The first stays at `v` through `Varray [Litv ...]` (HOL4 type_vars `'a`).
- **F9 `semanticPrimitivesProps.string_index_witnesses`** (theorem): it now takes `{α β γ δ ε}`, one store type
  per conjunct (HOL4 type_vars `'a .. 'e`).

The new opaques are listed in `lean/ALLOW_OPAQUE.txt`.

## CakeML.Semantics.LexerFun

- **F1 `lexer_fun.read_Ident_ret`** (definition): it now has the type
  `{α β} ... (new_loc : α) (rest : β) : symbol × α × β`, as in HOL4 (type_vars `'a 'b`). Callers (`read_Ident`)
  and the helper `Aux.read_Ident_ret_snd` use it at `locn`/`string` and are unchanged.
- **F2 `lexer_fun.toplevel_semi_dex`** (definition): it now has the type
  `{α} : Nat → Nat → List (token × α) → Option Nat` (HOL4 type_vars `'a`).
- **F4 `lexer_fun.split_top_level_semi`** (definition): it now has the type
  `{α} (toks : List (token × α)) : List (List (token × α))`.
  - Typecheck-only follow-up: the termination helper `Aux.toplevel_semi_dex_bound` (not a HOL4 constant) was
    generalized to `{α}` so that the existing `decreasing_by` proof still applies. I kept the existing proof
    rather than the one the finding suggested.

## CakeML.Semantics.SemanticPrimitives

- **F1 `semanticPrimitives.store_ffi`** (type abbreviation): the parameters are now `(φ α)`, giving
  `store α × ffi_state φ`. This matches HOL4's parameter order: `type_to_structure` in
  `hol4/HOL4-src/parse/type_grammar.sml:282` sorts the type variables, so `'ffi` comes before `'v`. Nothing else
  uses it.
- **F2 `semanticPrimitives.thunk_op`** (definition): it now takes `{φ ε}` and returns
  `Option ((List (store_v v) × ffi_state φ) × result v ε)` (HOL4 type_vars `'a 'ffi`). The callers in
  `do_app` instantiate `ε := v`.
- **F3 `semanticPrimitives.con_arity`** (definition): it now takes `{α β}`, with
  `envC : namespace α β (Nat × stamp)` and `cn : id α β` (HOL4 type_vars `'a 'b`).
- **F4 `semanticPrimitives.index_witness_length`** (definition): the store is now `{α} (s : List (store_v α))`.
- **F5 `semanticPrimitives.unsafe_index_bound`** (definition): the store is now `{α} (s : List (store_v α))`.
- **F6 `semanticPrimitives.do_unsafe_index_arith`** (definition): the store is now `{α} (s : List (store_v α))`.
- **F7 `semanticPrimitives.do_unsafe_index_test`** (definition): the store is now `{α} (s : List (store_v α))`.
- **F8 `semanticPrimitives.do_if`** (definition): it now has the type `{α} (x : v) (e1 e2 : α) : Option α`.
  The helper lemma `do_if_exp` in Evaluate and the `evaluate` uses instantiate `α := exp` and are unchanged.

## CakeML.Semantics.Proofs.TypeSoundInvariants

- **F1 `typeSoundInvariants.type_ctor`** (definition): it now has the type
  `{κ ι α β γ} (cm : fmap κ (α × List β × γ)) : ι → Nat × κ → α × List β × γ → Prop`
  (HOL4 type_vars `'a .. 'e`).
- **F2 `typeSoundInvariants.ctMap_has_exns`** (definition): the argument is now
  `{α β} (cm : fmap stamp (List α × List β × type_ident))`.
- **F3 `typeSoundInvariants.ctMap_has_bools`** (definition): the argument is now
  `{α β} (cm : fmap stamp (List α × List β × type_ident))`.
- **F4 `typeSoundInvariants.consistent_ctMap`** (definition): it now takes
  `{φ α β γ} [Nonempty γ] (st : state φ) (type_ids : set γ) (cm : fmap stamp (α × β × γ))`.
  `[Nonempty γ]` is needed by `FRANGE`, as in the conventions (HOL4 types are nonempty).

All uses (`ctMap_ok`, `good_ctMap`, `type_all_env`, `type_sound_invariant`, the TypeSound, TypeSysProps and
Weakening statements) pass a `ctMap`. They typecheck unchanged.

## CakeML.Semantics.Proofs.TypeSysProps

- **F2 `typeSysProps.type_def_to_ctMap`** (definition): the mismatched-length fallback was `ARB`. It is now
  `type_def_to_ctMap_unspec tenvT next_stamp tds ids`, using a new opaque of all four arguments (listed in
  `ALLOW_OPAQUE.txt`). HOL4 saves equations only for `[] []` and for two cons lists.
- **F3 `typeSysProps.check_ctor_tenv_ok`** (theorem): it now takes `{ι μ}`, with `tis : List ι`. The built
  namespace is annotated `namespace μ conN (List tvarN × List t × ι)` (HOL4 type_vars `'a 'b`). This depends on
  TypeSystem F1.
  - Typecheck-only follow-up, **`nsMap_build_ctor_tenv`** (not a finding): once `build_ctor_tenv` is
    polymorphic, its module-name type was undetermined. I added `{μ}` with the annotation
    `namespace μ _ _` on the left side.

## CakeML.Semantics.FpSem

- **F1 `fpSem.fp_top_comp`** (definition): it now has the type
  `{α : Type} (_ : α) : word64 → word64 → word64 → word64 := fpfma` (HOL4 type_vars `'a`). I used `Type`
  rather than the suggested `Type u`, because the conventions map HOL4 type variables to `Type`.

## CakeML.Semantics.Gram

- **F1 `gram.NN`** (overload abbrev): it now has the type `{α} (nt : MMLnonT) : grammar.symbol α MMLnonT`. Every use
  in `cmlG` sits next to `TK` or under the grammar's expected type, so it elaborates at `token` unchanged.

## CakeML.Basis.Pure.Mlstring

- **F1 `mlstring.translate_aux`** (definition): it now has the type
  `{α} (f : char → α) (s : mlstring) : Nat → Nat → List α` (HOL4 type_vars `'a`). `translate` uses it at `char`
  and is unchanged.
- **F2 `mlstring.translate_aux_thm`** (theorem): it now takes `{α}` with `f : char → α`. The stale comment about
  the `'a = char` instance was removed.

## CakeML.Semantics.Proofs.EvaluateProps

- **F1 `evaluateProps.pmatch_not_type_error_EQ`** (theorem): I added `[Nonempty α]` for the type of the unused
  `∀a` binder, so the No_match tail condition is not vacuous for an empty `α`. The comment explains why.

## CakeML.Semantics.TypeSystem

- **F1 `typeSystem.build_ctor_tenv`** (definition): it now has the type
  `{α β γ δ μ} (tenvT : namespace mlstring mlstring (List mlstring × t)) :
  List (β × α × List (γ × List ast_t)) → List δ → namespace μ γ (β × List t × δ)`.
  These are HOL4's five type variables: tvs, type name, constructor name, identity, and output module name. I
  kept the existing `tenvT` type rather than the suggested `tenv_abbrev`, because `tenvT` was not part of the
  finding. The callers in `type_d` and the TypeSound statements typecheck unchanged.

## Other files

- `lean/ALLOW_OPAQUE.txt`: I added `semanticPrimitivesProps.dest_Refv_unspec`,
  `semanticPrimitivesProps.FV_Open_unspec`, `semanticPrimitivesProps.FV_dec_unspec` and
  `typeSysProps.type_def_to_ctMap_unspec`.
- `lean/CONVENTIONS.md` sections 9 and 10 now describe these four opaques instead of `ARB`.
- `lean/NAMES.tsv` is unchanged. No HOL4 constant was renamed. The new opaques are helpers, not HOL4
  constants, and the existing `HOL.*_unspec` opaques have no rows either.

## Seen while repairing, not changed (not in FINDINGS.json)

- `lexer_fun.toplevel_semi_dex_non0` (a local HOL4 theorem) is still stated for `List (token × locs)`. HOL4's
  version is polymorphic in the second component.
- `typeSysProps.nsMap_build_ctor_tenv` still fixes the tvs, constructor-name and identity types (HOL4 has
  `'a .. 'f`). I only added the module-name type, which it needed to typecheck.
- The comment above `weakening` (Weakening.lean, near line 386) still says `type_ctor` has a fixed map type.
  That is no longer true after TypeSoundInvariants F1. The statement itself is fine.
