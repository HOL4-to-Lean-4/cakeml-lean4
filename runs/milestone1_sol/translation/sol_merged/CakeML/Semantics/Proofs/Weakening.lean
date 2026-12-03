import CakeML.Semantics.Proofs.TypeSysProps

namespace weakening

open ast typeSystem typeSoundInvariants finite_map
open «namespace» (id nsLookup nsLookupMod)

/- HOL4: Definition weak_tenvE_def:
weak_tenvE tenv tenv' =
  (num_tvs tenv ≥ num_tvs tenv' ∧
   ∀n inc tvs t.
    (tveLookup n inc tenv' = SOME (tvs,t)) ⇔
    (tveLookup n inc tenv = SOME (tvs,t)))
End -/
def weak_tenvE (e e' : tenv_val_exp) : Prop :=
  num_tvs e' ≤ num_tvs e ∧
  ∀ n inc k ty, tveLookup n inc e' = some (k, ty) ↔ tveLookup n inc e = some (k, ty)

/- HOL4: Definition weakS_def:
weakS tenvS tenvS' ⇔ tenvS' SUBMAP tenvS
End -/
def weakS (impl spec : fmap α β) : Prop := SUBMAP spec impl

/- HOL4: Definition weak_ns_mods_def:
  weak_ns_mods impl spec ⇔
    (∀path. nsLookupMod impl path = NONE ⇔ nsLookupMod spec path = NONE) ∧
    (∀mn id. nsLookup impl (Long mn id) = NONE ⇔
             nsLookup spec (Long mn id) = NONE)
End -/
def weak_ns_mods (impl : «namespace».«namespace» μ ν α)
    (spec : «namespace».«namespace» μ ν β) : Prop :=
  (∀ path, nsLookupMod impl path = none ↔ nsLookupMod spec path = none) ∧
  (∀ m name, nsLookup impl (id.Long m name) = none ↔ nsLookup spec (id.Long m name) = none)

/- HOL4: Definition weak_def:
weak tenv' tenv ⇔
  tenv'.t = tenv.t ∧ weak_tenv tenv' tenv ∧
  weak_ns_mods tenv'.v tenv.v ∧ weak_ns_mods tenv'.c tenv.c
End -/
def weak (impl spec : type_env) : Prop :=
  impl.t = spec.t ∧ weak_tenv impl spec ∧ weak_ns_mods impl.v spec.v ∧ weak_ns_mods impl.c spec.c

/- HOL4: Definition weakCT_def:
weakCT cenv_impl cenv_spec ⇔ cenv_spec SUBMAP cenv_impl
End -/
def weakCT (impl spec : fmap α β) : Prop := SUBMAP spec impl

open Classical

/- HOL4:
   !tenvE. weak_tenvE tenvE tenvE
-/
theorem weak_tenvE_refl :
  ∀ tenvE, weakening.weak_tenvE tenvE tenvE := by sorry

/- HOL4:
   !tenv. tenv_val_ok tenv.v ⇒ weak_tenv tenv tenv
-/
theorem weak_tenv_refl :
  ∀ tenv, typeSoundInvariants.tenv_val_ok tenv.v → typeSystem.weak_tenv tenv tenv := by sorry

/- HOL4:
   !tenvS. weakS tenvS tenvS
-/
theorem weakS_refl :
  ∀ (tenvS : fmap α β), weakening.weakS tenvS tenvS := by sorry

/- HOL4:
 !l t tenvS. FLOOKUP tenvS l = NONE ⇒ weakS (tenvS |+ (l,t)) tenvS
-/
theorem weakS_bind :
  ∀ l t (tenvS : fmap α β), finite_map.FLOOKUP tenvS l = none → weakening.weakS (finite_map.FUPDATE tenvS (l, t))
    tenvS := by sorry

/- HOL4:
  !tenv tenv' tvs t.
  weak_tenvE tenv' tenv ∧
  check_freevars (num_tvs tenv) tvs t ⇒
  check_freevars (num_tvs tenv') tvs t
-/
theorem weak_tenvE_freevars :
  ∀ tenv tenv' tvs t, weakening.weak_tenvE tenv' tenv ∧ typeSystem.check_freevars (typeSystem.num_tvs tenv) tvs t
    → typeSystem.check_freevars (typeSystem.num_tvs tenv') tvs t := by sorry

/- HOL4:
  !tenv tenv' n tvs t.
  weak_tenvE tenv' tenv ⇒
  weak_tenvE (Bind_name n tvs t tenv') (Bind_name n tvs t tenv)
-/
theorem weak_tenvE_bind :
  ∀ tenv tenv' n tvs t, weakening.weak_tenvE tenv' tenv → weakening.weak_tenvE (typeSystem.tenv_val_exp.Bind_name
    n tvs t tenv') (typeSystem.tenv_val_exp.Bind_name n tvs t tenv) := by sorry

/- HOL4:
  !tenv tenv' n tvs t.
  weak_tenvE tenv' tenv ⇒
  weak_tenvE (opt_bind_name n tvs t tenv') (opt_bind_name n tvs t tenv)
-/
theorem weak_tenvE_opt_bind :
  ∀ tenv tenv' n tvs t, weakening.weak_tenvE tenv' tenv → weakening.weak_tenvE (typeSystem.opt_bind_name n tvs t
    tenv') (typeSystem.opt_bind_name n tvs t tenv) := by sorry

/- HOL4:
  !tenv tenv' tvs.
  weak_tenvE tenv' tenv ⇒
  weak_tenvE (bind_tvar tvs tenv') (bind_tvar tvs tenv)
-/
theorem weak_tenvE_bind_tvar :
  ∀ tenv tenv' tvs, weakening.weak_tenvE tenv' tenv → weakening.weak_tenvE (typeSystem.bind_tvar tvs tenv')
    (typeSystem.bind_tvar tvs tenv) := by sorry

/- HOL4:
  !tenv tenv' n tvs t.
  tenv_val_exp_ok tenv ∧
  num_tvs tenv = 0 ∧
  weak_tenvE tenv' tenv ⇒
  weak_tenvE (bind_tvar tvs tenv') (bind_tvar 0 tenv)
-/
theorem weak_tenvE_bind_tvar2 [Nonempty α] [Nonempty β] :
  ∀ tenv tenv' (n : α) tvs (t : β), typeSoundInvariants.tenv_val_exp_ok tenv ∧ typeSystem.num_tvs tenv = 0 ∧
    weakening.weak_tenvE tenv' tenv → weakening.weak_tenvE (typeSystem.bind_tvar tvs tenv') (typeSystem.bind_tvar
    0 tenv) := by sorry

/- HOL4:
  !bindings tenvE tenvE' n tvs t .
  weak_tenvE tenvE' tenvE ⇒
  weak_tenvE (bind_var_list tvs bindings tenvE') (bind_var_list tvs bindings tenvE)
-/
theorem weak_tenvE_bind_var_list [Nonempty α] [Nonempty β] :
  ∀ bindings tenvE tenvE' (n : α) tvs (t : β), weakening.weak_tenvE tenvE' tenvE → weakening.weak_tenvE
    (typeSystem.bind_var_list tvs bindings tenvE') (typeSystem.bind_var_list tvs bindings tenvE) := by sorry

/- HOL4:
  ∀cn tenv tenv' tvs ts tn.
    weak_tenv tenv' tenv ∧
    nsLookup tenv.c cn = SOME (tvs,ts,tn)
    ⇒
    nsLookup tenv'.c cn = SOME (tvs,ts,tn)
-/
theorem eLookupC_weak :
  ∀ cn tenv tenv' tvs ts tn, typeSystem.weak_tenv tenv' tenv ∧ «namespace».nsLookup tenv.c cn = some (tvs, ts, tn)
    → «namespace».nsLookup tenv'.c cn = some (tvs, ts, tn) := by sorry

/- HOL4:
  ∀n tenv tenv' tvs t.
    weak_tenv tenv' tenv ∧
    nsLookup tenv.v n = SOME (tvs,t)
    ⇒
    ∃tvs' t'. nsLookup tenv'.v n = SOME (tvs',t') ∧ tscheme_inst (tvs,t) (tvs',t')
-/
theorem eLookupV_weak :
  ∀ n tenv tenv' tvs t, typeSystem.weak_tenv tenv' tenv ∧ «namespace».nsLookup tenv.v n = some (tvs, t) → (∃ tvs'
    t', «namespace».nsLookup tenv'.v n = some (tvs', t') ∧ typeSystem.tscheme_inst (tvs, t) (tvs', t')) := by sorry

/- HOL4:
  weak_ns_mods env env
-/
theorem weak_ns_mods_refl :
  weakening.weak_ns_mods env env := by sorry

/- HOL4:
  weak_ns_mods impl1 spec1 ∧ weak_ns_mods impl2 spec2 ⇒
  weak_ns_mods (nsAppend impl1 impl2) (nsAppend spec1 spec2)
-/
theorem weak_ns_mods_nsAppend :
  weakening.weak_ns_mods impl1 spec1 ∧ weakening.weak_ns_mods impl2 spec2 → weakening.weak_ns_mods
    («namespace».nsAppend impl1 impl2) («namespace».nsAppend spec1 spec2) := by sorry

/- HOL4:
  weak_ns_mods impl spec ∧
  nsOpen path impl = SOME opened_impl ∧
  nsOpen path spec = SOME opened_spec ⇒
  weak_ns_mods opened_impl opened_spec ∧
  (∀id. nsLookup opened_impl id = NONE ⇔ nsLookup opened_spec id = NONE)
-/
theorem weak_ns_mods_open :
  weakening.weak_ns_mods impl spec ∧ «namespace».nsOpen path impl = some opened_impl ∧ «namespace».nsOpen path
    spec = some opened_spec → weakening.weak_ns_mods opened_impl opened_spec ∧ (∀ id, «namespace».nsLookup
    opened_impl id = none ↔ «namespace».nsLookup opened_spec id = none) := by sorry

/- HOL4:
  nsSub R spec1 impl1 ∧ nsSub R spec2 impl2 ∧
  weak_ns_mods impl1 spec1 ∧
  (∀id. nsLookup impl1 id = NONE ⇔ nsLookup spec1 id = NONE) ⇒
  nsSub R (nsAppend spec1 spec2) (nsAppend impl1 impl2)
-/
theorem nsSub_nsAppend_same_domain :
  «namespace».nsSub R spec1 impl1 ∧ «namespace».nsSub R spec2 impl2 ∧ weakening.weak_ns_mods impl1 spec1 ∧ (∀ id,
    «namespace».nsLookup impl1 id = none ↔ «namespace».nsLookup spec1 id = none) → «namespace».nsSub R
    («namespace».nsAppend spec1 spec2) («namespace».nsAppend impl1 impl2) := by sorry

/- HOL4:
  weak impl1 spec1 ∧ weak impl2 spec2 ∧
  (∀id. nsLookup impl1.v id = NONE ⇔ nsLookup spec1.v id = NONE) ∧
  (∀id. nsLookup impl1.c id = NONE ⇔ nsLookup spec1.c id = NONE) ⇒
  weak (extend_dec_tenv impl1 impl2) (extend_dec_tenv spec1 spec2)
-/
theorem weak_extend_same_domain :
  weakening.weak impl1 spec1 ∧ weakening.weak impl2 spec2 ∧ (∀ id, «namespace».nsLookup impl1.v id = none ↔
    «namespace».nsLookup spec1.v id = none) ∧ (∀ id, «namespace».nsLookup impl1.c id = none ↔ «namespace».nsLookup
    spec1.c id = none) → weakening.weak (typeSystem.extend_dec_tenv impl1 impl2) (typeSystem.extend_dec_tenv spec1
    spec2) := by sorry

/- HOL4:
  weak impl spec ∧
  open_tenv path impl = SOME opened_impl ∧
  open_tenv path spec = SOME opened_spec ⇒
  weak opened_impl opened_spec ∧
  (∀id. nsLookup opened_impl.v id = NONE ⇔
        nsLookup opened_spec.v id = NONE) ∧
  (∀id. nsLookup opened_impl.c id = NONE ⇔
        nsLookup opened_spec.c id = NONE)
-/
theorem weak_open_tenv :
  weakening.weak impl spec ∧ typeSystem.open_tenv path impl = some opened_impl ∧ typeSystem.open_tenv path spec =
    some opened_spec → weakening.weak opened_impl opened_spec ∧ (∀ id, «namespace».nsLookup opened_impl.v id =
    none ↔ «namespace».nsLookup opened_spec.v id = none) ∧ (∀ id, «namespace».nsLookup opened_impl.c id = none ↔
    «namespace».nsLookup opened_spec.c id = none) := by sorry

/- HOL4:
  weak impl spec ∧ open_tenv path spec = SOME opened_spec ⇒
  ∃opened_impl. open_tenv path impl = SOME opened_impl
-/
theorem weak_open_tenv_exists :
  weakening.weak impl spec ∧ typeSystem.open_tenv path spec = some opened_spec → (∃ opened_impl,
    typeSystem.open_tenv path impl = some opened_impl) := by sorry

/- HOL4:
  weak_tenvE impl spec ∧ (∀n. hidden_impl n ⇔ hidden_spec n) ⇒
  weak_tenvE (tveMask hidden_impl impl) (tveMask hidden_spec spec)
-/
theorem weak_tenvE_mask :
  weakening.weak_tenvE impl spec ∧ (∀ n, hidden_impl n ↔ hidden_spec n) → weakening.weak_tenvE (typeSystem.tveMask
    hidden_impl impl) (typeSystem.tveMask hidden_spec spec) := by sorry

/- HOL4:
 (!tvs tenv p t bindings. type_p tvs tenv p t bindings ⇒
    !tenv' tvs'.
      tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧ weak_tenv tenv' tenv ⇒
      type_p tvs' tenv' p t bindings) ∧
 (!tvs tenv ps ts bindings. type_ps tvs tenv ps ts bindings ⇒
    !tenv' tvs'.
      tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧ weak_tenv tenv' tenv ⇒
      type_ps tvs' tenv' ps ts bindings)
-/
theorem type_p_weakening :
  (∀ tvs tenv p t bindings, typeSystem.type_p tvs tenv p t bindings → (∀ tenv' tvs', tvs' ≥ tvs ∧ tenv'.t = tenv.t
    ∧ typeSystem.weak_tenv tenv' tenv → typeSystem.type_p tvs' tenv' p t bindings)) ∧ (∀ tvs tenv ps ts bindings,
    typeSystem.type_ps tvs tenv ps ts bindings → (∀ tenv' tvs', tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧
    typeSystem.weak_tenv tenv' tenv → typeSystem.type_ps tvs' tenv' ps ts bindings)) := by sorry

/- HOL4:
  (∀tvs tenv sa t. type_shape tvs tenv sa t ⇒
     ∀tenv' tvs'.
       tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧ weak_tenv tenv' tenv ⇒
       type_shape tvs' tenv' sa t) ∧
  (∀tvs tenv sas ts. type_shapes tvs tenv sas ts ⇒
     ∀tenv' tvs'.
       tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧ weak_tenv tenv' tenv ⇒
       type_shapes tvs' tenv' sas ts)
-/
theorem type_shape_weakening :
  (∀ tvs tenv sa t, typeSystem.type_shape tvs tenv sa t → (∀ tenv' tvs', tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧
    typeSystem.weak_tenv tenv' tenv → typeSystem.type_shape tvs' tenv' sa t)) ∧ (∀ tvs tenv sas ts,
    typeSystem.type_shapes tvs tenv sas ts → (∀ tenv' tvs', tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧ typeSystem.weak_tenv
    tenv' tenv → typeSystem.type_shapes tvs' tenv' sas ts)) := by sorry

/- HOL4:
  (!tenv tenvE e t. type_e tenv tenvE e t ⇒
    ∀tenv' tenvE'. weak tenv' tenv ∧ weak_tenvE tenvE' tenvE ⇒ type_e tenv' tenvE' e t) ∧
 (!tenv tenvE es ts. type_es tenv tenvE es ts ⇒
    ∀tenv' tenvE'. weak tenv' tenv ∧ weak_tenvE tenvE' tenvE ⇒ type_es tenv' tenvE' es ts) ∧
 (!tenv tenvE funs bindings. type_funs tenv tenvE funs bindings ⇒
    ∀tenv' tenvE'. weak tenv' tenv ∧ weak_tenvE tenvE' tenvE ⇒ type_funs tenv' tenvE' funs bindings)
-/
theorem type_e_weakening_lem :
  (∀ tenv tenvE e t, typeSystem.type_e tenv tenvE e t → (∀ tenv' tenvE', weakening.weak tenv' tenv ∧
    weakening.weak_tenvE tenvE' tenvE → typeSystem.type_e tenv' tenvE' e t)) ∧ (∀ tenv tenvE es ts,
    typeSystem.type_es tenv tenvE es ts → (∀ tenv' tenvE', weakening.weak tenv' tenv ∧ weakening.weak_tenvE tenvE'
    tenvE → typeSystem.type_es tenv' tenvE' es ts)) ∧ (∀ tenv tenvE funs bindings, typeSystem.type_funs tenv tenvE
    funs bindings → (∀ tenv' tenvE', weakening.weak tenv' tenv ∧ weakening.weak_tenvE tenvE' tenvE →
    typeSystem.type_funs tenv' tenvE' funs bindings)) := by sorry

/- HOL4:
 (!tenv tenvE e t tenv' tenvE'.
   type_e tenv tenvE e t ∧ weak tenv' tenv ∧ weak_tenvE tenvE' tenvE ⇒ type_e tenv' tenvE' e t) ∧
 (!tenv tenvE es ts tenv' tenvE'.
   type_es tenv tenvE es ts ∧ weak tenv' tenv ∧ weak_tenvE tenvE' tenvE ⇒ type_es tenv' tenvE' es ts) ∧
 (!tenv tenvE funs bindings tenv' tenvE'.
   type_funs tenv tenvE funs bindings ∧ weak tenv' tenv ∧ weak_tenvE tenvE' tenvE ⇒ type_funs tenv' tenvE' funs bindings)
-/
theorem type_e_weakening :
  (∀ tenv tenvE e t tenv' tenvE', typeSystem.type_e tenv tenvE e t ∧ weakening.weak tenv' tenv ∧
    weakening.weak_tenvE tenvE' tenvE → typeSystem.type_e tenv' tenvE' e t) ∧ (∀ tenv tenvE es ts tenv' tenvE',
    typeSystem.type_es tenv tenvE es ts ∧ weakening.weak tenv' tenv ∧ weakening.weak_tenvE tenvE' tenvE →
    typeSystem.type_es tenv' tenvE' es ts) ∧ (∀ tenv tenvE funs bindings tenv' tenvE', typeSystem.type_funs tenv
    tenvE funs bindings ∧ weakening.weak tenv' tenv ∧ weakening.weak_tenvE tenvE' tenvE → typeSystem.type_funs
    tenv' tenvE' funs bindings) := by sorry

/- HOL4:
  !x:num.x ≥ 0
-/
theorem gt_0 :
  ∀ (x : Nat), x ≥ 0 := by sorry

/- HOL4:
  ∀ctMap ctMap' tvs ts stamp.
  weakCT ctMap' ctMap ∧
  FLOOKUP ctMap stamp = SOME (tvs,ts)
  ⇒
  FLOOKUP ctMap' stamp = SOME (tvs,ts)
-/
theorem weak_ctMap_lookup :
  ∀ (ctMap : fmap α (β × γ)) ctMap' tvs ts stamp, weakening.weakCT ctMap' ctMap ∧ finite_map.FLOOKUP ctMap stamp =
    some (tvs, ts) → finite_map.FLOOKUP ctMap' stamp = some (tvs, ts) := by sorry

/- HOL4:
 !ctMap. weakCT ctMap ctMap
-/
theorem weakCT_refl :
  ∀ (ctMap : fmap α β), weakening.weakCT ctMap ctMap := by sorry

/- HOL4:
 weakCT C1 C2 ∧ weakCT C2 C3 ⇒ weakCT C1 C3
-/
theorem weakCT_trans :
  weakening.weakCT C1 C2 ∧ weakening.weakCT C2 C3 → weakening.weakCT C1 C3 := by sorry

/- HOL4:
 !ctMap ctMap'.
  DISJOINT (FDOM ctMap') (FDOM ctMap) ⇒
  weakCT (FUNION ctMap' ctMap) ctMap
-/
theorem disjoint_env_weakCT :
  ∀ (ctMap : fmap α β) ctMap', pred_set.DISJOINT (finite_map.FDOM ctMap') (finite_map.FDOM ctMap) →
    weakening.weakCT (finite_map.FUNION ctMap' ctMap) ctMap := by sorry

/- HOL4:
 !ctMap ctMap'. weakCT (FUNION ctMap' ctMap) ctMap'
-/
theorem weakCT2 :
  ∀ (ctMap : fmap α β) ctMap', weakening.weakCT (finite_map.FUNION ctMap' ctMap) ctMap' := by sorry

/- HOL4:
 !ctMap tenvC envC ctMap'.
  weakCT ctMap' ctMap ∧
  nsAll2 (type_ctor ctMap) envC tenvC
  ⇒
  nsAll2 (type_ctor ctMap') envC tenvC
-/
theorem type_tenv_ctor_weakening :
  ∀ (ctMap : fmap κ (α × List β × γ)) (tenvC : «namespace».«namespace» μ ν (α × List β × γ)) envC ctMap',
    let ctor (m : fmap κ (α × List β × γ)) (_ : «namespace».id μ ν)
        (rs : Nat × κ) (ts : α × List β × γ) : Prop :=
      FLOOKUP m rs.2 = some ts ∧ ts.2.1.length = rs.1
    weakCT ctMap' ctMap ∧ «namespace».nsAll2 (ctor ctMap) envC tenvC →
      «namespace».nsAll2 (ctor ctMap') envC tenvC := by sorry

/- HOL4:
  !ctMap tenvS tenvV envV ctMap' tenvS'.
  weakCT ctMap' ctMap ∧
  weakS tenvS' tenvS ∧
  nsAll2 (λi v (tvs,t).
          ∀tvs' ctMap' tenvS'.
            (tvs = 0 ∨ tvs = tvs') ∧
            weakCT ctMap' ctMap ∧
            weakS tenvS' tenvS
            ⇒
            type_v tvs' ctMap' tenvS' v t)
         envV tenvV
  ⇒
  nsAll2 (λi v (tvs,t). type_v tvs ctMap' tenvS' v t) envV tenvV
-/
theorem type_tenv_val_weakening_lemma :
  ∀ ctMap tenvS (tenvV : «namespace».«namespace» μ ν (Nat × typeSystem.t)) envV ctMap' tenvS',
    weakCT ctMap' ctMap ∧ weakS tenvS' tenvS ∧
    «namespace».nsAll2 (fun _ v scheme =>
      ∀ tvs' ctMap' tenvS', (scheme.1 = 0 ∨ scheme.1 = tvs') ∧
        weakCT ctMap' ctMap ∧ weakS tenvS' tenvS →
        type_v ctMap' tenvS' tvs' v scheme.2) envV tenvV →
    «namespace».nsAll2 (fun _ v scheme => type_v ctMap' tenvS' scheme.1 v scheme.2) envV tenvV := by sorry

/- HOL4:
  (\(x,y). P x y) = (\xy. P (FST xy) (SND xy))
-/
theorem remove_lambda_prod {P : α → β → γ} :
  (fun (xy : α × β) => match xy with | (x, y) => P x y) = (fun xy => P xy.1 xy.2) := by sorry

/- HOL4:
 (!tvs ctMap tenvS v t. type_v tvs ctMap tenvS v t ⇒
    !tvs' ctMap' tenvS'.
      ((tvs = 0) ∨ (tvs = tvs')) ∧ weakCT ctMap' ctMap ∧ weakS tenvS' tenvS ⇒
      type_v tvs' ctMap' tenvS' v t)
-/
theorem type_v_weakening :
  ∀ tvs ctMap tenvS v t, typeSoundInvariants.type_v ctMap tenvS tvs v t → (∀ tvs' ctMap' tenvS', (tvs = 0 ∨ tvs =
    tvs') ∧ weakening.weakCT ctMap' ctMap ∧ weakening.weakS tenvS' tenvS → typeSoundInvariants.type_v ctMap'
    tenvS' tvs' v t) := by sorry

/- HOL4:
 !ctMap tenvS tenv env ctMap' tenvS'.
  weakCT ctMap' ctMap ∧
  weakS tenvS' tenvS ∧
  type_all_env ctMap tenvS env tenv
  ⇒
  type_all_env ctMap' tenvS' env tenv
-/
theorem type_all_env_weakening :
  ∀ ctMap tenvS tenv env ctMap' tenvS', weakening.weakCT ctMap' ctMap ∧ weakening.weakS tenvS' tenvS ∧
    typeSoundInvariants.type_all_env ctMap tenvS env tenv → typeSoundInvariants.type_all_env ctMap' tenvS' env
    tenv := by sorry

/- HOL4:
 !ctMap tenvS st sv ctMap' tenvS'.
  type_sv ctMap tenvS sv st ∧
  weakCT ctMap' ctMap ∧
  weakS tenvS' tenvS
  ⇒
  type_sv ctMap' tenvS' sv st
-/
theorem type_sv_weakening :
  ∀ ctMap tenvS st sv ctMap' tenvS', typeSoundInvariants.type_sv ctMap tenvS sv st ∧ weakening.weakCT ctMap' ctMap
    ∧ weakening.weakS tenvS' tenvS → typeSoundInvariants.type_sv ctMap' tenvS' sv st := by sorry

/- HOL4:
 !ctMap tenvS st ctMap'.
  type_s ctMap tenvS st ∧
  weakCT ctMap' ctMap
  ⇒
  type_s ctMap' tenvS st
-/
theorem type_s_weakening :
  ∀ ctMap tenvS st ctMap', typeSoundInvariants.type_s ctMap st tenvS ∧ weakening.weakCT ctMap' ctMap →
    typeSoundInvariants.type_s ctMap' st tenvS := by sorry

/- HOL4:
   !tenv1 tenv2 tenv3.
    tenv_val_ok tenv1.v ∧
    weak_tenv tenv2 tenv3 ⇒
    weak_tenv (extend_dec_tenv tenv1 tenv2) (extend_dec_tenv tenv1 tenv3)
-/
theorem weak_tenv_extend_dec_tenv :
  ∀ tenv1 tenv2 tenv3, typeSoundInvariants.tenv_val_ok tenv1.v ∧ typeSystem.weak_tenv tenv2 tenv3 →
    typeSystem.weak_tenv (typeSystem.extend_dec_tenv tenv1 tenv2) (typeSystem.extend_dec_tenv tenv1 tenv3) := by sorry

/- HOL4:
   tenv_ok tenv1 /\ weak tenv2 tenv3
    ==> weak (extend_dec_tenv tenv1 tenv2) (extend_dec_tenv tenv1 tenv3)
-/
theorem weak_extend_dec_tenv :
  typeSoundInvariants.tenv_ok tenv1 ∧ weakening.weak tenv2 tenv3 → weakening.weak (typeSystem.extend_dec_tenv
    tenv1 tenv2) (typeSystem.extend_dec_tenv tenv1 tenv3) := by sorry

/- HOL4:
 (!check tenv d decls tenv'.
  type_d check tenv d decls tenv' ⇒
  dopen_free_dec d ⇒
  !tenv''.
  check = F ∧
  tenv_ok tenv'' ∧
  weak tenv'' tenv
  ⇒
  type_d check tenv'' d decls tenv') ∧
 (!check tenv d decls tenv'.
  type_ds check tenv d decls tenv' ⇒
  EVERY dopen_free_dec d ⇒
  !tenv''.
  check = F ∧
  tenv_ok tenv'' ∧
  weak tenv'' tenv
  ⇒
  type_ds check tenv'' d decls tenv')
-/
theorem type_d_weakening :
  (∀ check tenv d decls tenv', typeSystem.type_d check tenv d decls tenv' → ast.dopen_free_dec d → (∀ tenv'',
    (check ↔ False) ∧ typeSoundInvariants.tenv_ok tenv'' ∧ weakening.weak tenv'' tenv → typeSystem.type_d check
    tenv'' d decls tenv')) ∧ (∀ check tenv d decls tenv', typeSystem.type_ds check tenv d decls tenv' → list.EVERY
    ast.dopen_free_dec d → (∀ tenv'', (check ↔ False) ∧ typeSoundInvariants.tenv_ok tenv'' ∧ weakening.weak tenv''
    tenv → typeSystem.type_ds check tenv'' d decls tenv')) := by sorry

end weakening
