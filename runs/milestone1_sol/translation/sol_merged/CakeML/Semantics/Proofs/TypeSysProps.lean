import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Semantics.Proofs.SemanticPrimitivesProps

namespace typeSysProps

open ast typeSystem semanticPrimitives

/- HOL4: Definition type_pes_def:
  type_pes tvs tvs' tenv tenvE pes t1 t2 ⇔
    (∀(p,e)::set pes.
      ∃bindings.
        ALL_DISTINCT (pat_bindings p) ∧
        type_p tvs tenv p t1 bindings ∧
        type_e tenv (bind_var_list tvs' bindings tenvE) e t2)
End -/
def type_pes (k k' : Nat) (tenv : type_env) (localEnv : tenv_val_exp)
    (pes : List (pat × exp)) (t₁ t₂ : t) : Prop :=
  ∀ pair ∈ pes, ∃ bindings,
    (pat_bindings pair.1).Nodup ∧ type_p k tenv pair.1 t₁ bindings ∧
    type_e tenv (bind_var_list k' bindings localEnv) pair.2 t₂

/- HOL4: Definition deBruijn_subst_tenvE_def:
(deBruijn_subst_tenvE targs Empty = Empty) ∧
(deBruijn_subst_tenvE targs (Bind_tvar tvs env) =
  Bind_tvar tvs (deBruijn_subst_tenvE targs env)) ∧
(deBruijn_subst_tenvE targs (Bind_name x tvs t env) =
  Bind_name x tvs (deBruijn_subst (tvs + num_tvs env)
                                  (MAP (deBruijn_inc 0 (tvs + num_tvs env)) targs)
                                  t)
       (deBruijn_subst_tenvE targs env))
End -/
def deBruijn_subst_tenvE (args : List t) : tenv_val_exp → tenv_val_exp
  | .Empty => .Empty
  | .Bind_tvar k env => .Bind_tvar k (deBruijn_subst_tenvE args env)
  | .Bind_name n k ty env =>
    let depth := k + num_tvs env
    .Bind_name n k (deBruijn_subst depth (args.map (deBruijn_inc 0 depth)) ty)
      (deBruijn_subst_tenvE args env)

/- HOL4: Definition db_merge_def:
(db_merge Empty e = e) ∧
(db_merge (Bind_tvar tvs e1) e2 = Bind_tvar tvs (db_merge e1 e2)) ∧
(db_merge (Bind_name x tvs t e1) e2 = Bind_name x tvs t (db_merge e1 e2))
End -/
def db_merge : tenv_val_exp → tenv_val_exp → tenv_val_exp
  | .Empty, e => e
  | .Bind_tvar k e, e' => .Bind_tvar k (db_merge e e')
  | .Bind_name n k ty e, e' => .Bind_name n k ty (db_merge e e')

/- HOL4: type_def_to_ctMap_def specifies only the paired empty and cons cases. -/
noncomputable opaque type_def_to_ctMapOutside :
    tenv_abbrev → Nat → List (α × β × List (conN × List ast_t)) → List γ →
      List (stamp × α × List t × γ) := fun _ _ _ _ => bool.ARB

/- HOL4: Definition type_def_to_ctMap_def:
  (type_def_to_ctMap tenvT next_stamp [] [] = []) ∧
  (type_def_to_ctMap tenvT next_stamp ((tvs,tn,ctors)::tds) (id::ids) =
    type_def_to_ctMap tenvT (next_stamp + 1) tds ids ++
    REVERSE
      (MAPi (\pos (cn,ts).
        (TypeStamp cn next_stamp pos, (tvs, MAP (type_name_subst tenvT) ts, id)))
        ctors))
End -/
noncomputable def type_def_to_ctMap (env : tenv_abbrev) (n : Nat) :
    List (α × β × List (conN × List ast_t)) → List γ → List (stamp × α × List t × γ)
  | [], [] => []
  | (vars, _, cs) :: ds, tid :: ids =>
    type_def_to_ctMap env (n + 1) ds ids ++
      (cs.zipIdx.map fun ((cn, ts), pos) =>
        (stamp.TypeStamp cn n pos, vars, ts.map (type_name_subst env), tid)).reverse
  | ds, ids => type_def_to_ctMapOutside env n ds ids

open typeSoundInvariants «namespace» finite_map pred_set list

/- HOL4: (!b tenv d tids tenv'.
   type_d b tenv d tids tenv' ==>
     DISJOINT tids (set (Tlist_num::Tbool_num::prim_type_nums))) /\
  (!b tenv ds tids tenv'.
   type_ds b tenv ds tids tenv' ==>
     DISJOINT tids (set (Tlist_num::Tbool_num::prim_type_nums))) -/
theorem type_d_tids_disjoint:
    (∀ b tenv d tids tenv', type_d b tenv d tids tenv' →
      DISJOINT tids (list.set (Tlist_num :: Tbool_num :: prim_type_nums))) ∧
    (∀ b tenv ds tids tenv', type_ds b tenv ds tids tenv' →
      DISJOINT tids (list.set (Tlist_num :: Tbool_num :: prim_type_nums))) := by sorry

/- HOL4: !(tenv : type_env).
  <| v := tenv.v; c := tenv.c; t := tenv.t |> = tenv -/
theorem unchanged_tenv :
    ∀ tenv : type_env, { v := tenv.v, c := tenv.c, t := tenv.t : type_env } = tenv := by sorry

/- HOL4: !tenv1 tenv2 tenv3.
    extend_dec_tenv tenv1 (extend_dec_tenv tenv2 tenv3)
    =
    extend_dec_tenv (extend_dec_tenv tenv1 tenv2) tenv3 -/
theorem extend_dec_tenv_assoc :
    ∀ tenv1 tenv2 tenv3,
      extend_dec_tenv tenv1 (extend_dec_tenv tenv2 tenv3) =
        extend_dec_tenv (extend_dec_tenv tenv1 tenv2) tenv3 := by sorry

/- HOL4: tenv_val_ok nsEmpty -/
theorem tenv_val_ok_nsEmpty {μ : Type} {ν : Type} [Nonempty μ] [Nonempty ν] :
    nsAll (fun _ (tvs, ty) => check_freevars tvs [] ty)
      (nsEmpty : «namespace».«namespace» μ ν (Nat × t)) := by sorry

/- HOL4: tenv_ctor_ok nsEmpty -/
theorem tenv_ctor_ok_nsEmpty {μ : Type} {ν : Type} {α : Type} [Nonempty μ] [Nonempty ν] [Nonempty α] :
    nsAll (fun _ (tvs, ts, _) => EVERY (check_freevars 0 tvs) ts)
      (nsEmpty : «namespace».«namespace» μ ν (List tvarN × List t × α)) := by sorry

/- HOL4: tenv_abbrev_ok nsEmpty -/
theorem tenv_abbrev_ok_nsEmpty {μ : Type} {ν : Type} [Nonempty μ] [Nonempty ν] :
    nsAll (fun _ (tvs, ty) => check_freevars 0 tvs ty)
      (nsEmpty : «namespace».«namespace» μ ν (List tvarN × t)) := by sorry

/- HOL4: tenv_ok <| v := nsEmpty; c := nsEmpty; t := nsEmpty |> -/
theorem tenv_ok_empty :
    tenv_ok { v := nsEmpty, c := nsEmpty, t := nsEmpty } := by sorry

/- HOL4: !tvs tvs' tenv tenvE p e pes t1 t2.
    type_pes tvs tvs' tenv tenvE ((p,e)::pes) t1 t2 ⇔
    (ALL_DISTINCT (pat_bindings p) ∧
     (?bindings.
         type_p tvs tenv p t1 bindings ∧
         type_e tenv (bind_var_list tvs' bindings tenvE) e t2) ∧
     type_pes tvs tvs' tenv tenvE pes t1 t2) -/
theorem type_pes_cons :
    ∀ tvs tvs' tenv tenvE p e pes t1 t2,
      type_pes tvs tvs' tenv tenvE ((p, e) :: pes) t1 t2 ↔
        (pat_bindings p).Nodup ∧
        (∃ bindings, type_p tvs tenv p t1 bindings ∧
          type_e tenv (bind_var_list tvs' bindings tenvE) e t2) ∧
        type_pes tvs tvs' tenv tenvE pes t1 t2 := by sorry

/- HOL4: (!tvs tvs' t. check_freevars tvs tvs' t ⇒
  !tvs''. tvs'' ≥ tvs ⇒ check_freevars tvs'' tvs' t) -/
theorem check_freevars_add :
    ∀ tvs tvs' ty, check_freevars tvs tvs' ty →
      ∀ tvs'', tvs'' ≥ tvs → check_freevars tvs'' tvs' ty := by sorry

/- HOL4: !dbmax tvs t tvs' ts.
  LENGTH tvs = LENGTH ts ∧
  check_freevars dbmax tvs t ∧
  EVERY (check_freevars dbmax tvs') ts
  ⇒
  check_freevars dbmax tvs' (type_subst (alist_to_fmap (ZIP (tvs,ts))) t) -/
theorem check_freevars_subst_single :
    ∀ dbmax tvs ty tvs' (ts : List t), tvs.length = ts.length ∧
      check_freevars dbmax tvs ty ∧ EVERY (check_freevars dbmax tvs') ts →
      check_freevars dbmax tvs' (typeSystem.type_subst (alist.alist_to_fmap (tvs.zip ts)) ty) := by sorry

/- HOL4: !dbmax tvs tvs' ts ts'.
  (LENGTH tvs = LENGTH ts) ∧
  EVERY (check_freevars dbmax tvs) ts' ∧
  EVERY (check_freevars dbmax tvs') ts
  ⇒
  EVERY (check_freevars dbmax tvs') (MAP (type_subst (alist_to_fmap (ZIP (tvs,ts)))) ts') -/
theorem check_freevars_subst_list :
    ∀ dbmax (tvs tvs' : List tvarN) (ts ts' : List t), tvs.length = ts.length ∧
      EVERY (check_freevars dbmax tvs) ts' ∧ EVERY (check_freevars dbmax tvs') ts →
      EVERY (check_freevars dbmax tvs') (ts'.map (typeSystem.type_subst (alist.alist_to_fmap (tvs.zip ts)))) := by sorry

/- HOL4: (!t sk. deBruijn_inc sk 0 t = t) ∧
 (!ts sk. MAP (deBruijn_inc sk 0) ts = ts) -/
theorem deBruijn_inc0:
    (∀ ty sk, deBruijn_inc sk 0 ty = ty) ∧
    (∀ (ts : List t) sk, ts.map (deBruijn_inc sk 0) = ts) := by sorry

/- HOL4: !sk i2 t i1.
  deBruijn_inc sk i1 (deBruijn_inc sk i2 t) = deBruijn_inc sk (i1 + i2) t -/
theorem deBruijn_inc_deBruijn_inc :
    ∀ sk i2 ty i1, deBruijn_inc sk i1 (deBruijn_inc sk i2 ty) = deBruijn_inc sk (i1 + i2) ty := by sorry

/- HOL4: !sk i2 t i1.
  deBruijn_inc sk i1 (deBruijn_inc 0 (sk + i2) t) = deBruijn_inc 0 (i1 + (sk + i2)) t -/
theorem deBuijn_inc_lem1 :
    ∀ sk i2 ty i1, deBruijn_inc sk i1 (deBruijn_inc 0 (sk + i2) ty) = deBruijn_inc 0 (i1 + (sk + i2)) ty := by sorry

/- HOL4: !s t ts tvs inc sk.
  (LENGTH tvs = LENGTH ts) ∧
  (s = alist_to_fmap (ZIP (tvs,ts))) ∧
  check_freevars 0 tvs t ⇒
  (deBruijn_inc sk inc (type_subst s t) =
   type_subst (alist_to_fmap (ZIP (tvs, MAP (deBruijn_inc sk inc) ts))) t) -/
theorem type_subst_deBruijn_inc_single :
    ∀ s ty (ts : List t) (tvs : List tvarN) inc sk,
      tvs.length = ts.length ∧ s = alist.alist_to_fmap (tvs.zip ts) ∧ check_freevars 0 tvs ty →
      deBruijn_inc sk inc (typeSystem.type_subst s ty) =
        typeSystem.type_subst (alist.alist_to_fmap (tvs.zip (ts.map (deBruijn_inc sk inc)))) ty := by sorry

/- HOL4: !ts' ts tvs inc sk.
  (LENGTH tvs = LENGTH ts) ∧
  EVERY (check_freevars 0 tvs) ts' ⇒
  (MAP (deBruijn_inc sk inc) (MAP (type_subst (alist_to_fmap (ZIP (tvs,ts)))) ts') =
   MAP (type_subst (alist_to_fmap (ZIP (tvs, MAP (deBruijn_inc sk inc) ts)))) ts') -/
theorem type_subst_deBruijn_inc_list :
    ∀ (ts' ts : List t) (tvs : List tvarN) inc sk,
      tvs.length = ts.length ∧ EVERY (check_freevars 0 tvs) ts' →
      (ts'.map (typeSystem.type_subst (alist.alist_to_fmap (tvs.zip ts)))).map (deBruijn_inc sk inc) =
        ts'.map (typeSystem.type_subst (alist.alist_to_fmap (tvs.zip (ts.map (deBruijn_inc sk inc))))) := by sorry

/- HOL4: !tvs tvs' t. check_freevars tvs tvs' t ⇒
  !n n'. check_freevars (n+tvs) tvs' (deBruijn_inc n' n t) -/
theorem check_freevars_deBruijn_inc :
    ∀ tvs tvs' ty, check_freevars tvs tvs' ty →
      ∀ n n', check_freevars (n + tvs) tvs' (deBruijn_inc n' n ty) := by sorry

/- HOL4: ∀skip tvs t.
  (check_freevars skip [] t ∨ check_freevars skip [] (deBruijn_inc skip tvs t))
  ⇒
  (deBruijn_inc skip tvs t = t) -/
theorem nil_deBruijn_inc :
    ∀ skip tvs ty, check_freevars skip [] ty ∨ check_freevars skip [] (deBruijn_inc skip tvs ty) →
      deBruijn_inc skip tvs ty = ty := by sorry

/- HOL4: !tvs tvs' t ts n.
  check_freevars tvs tvs' t ∧
  EVERY (check_freevars tvs tvs') ts
  ⇒
  check_freevars tvs tvs' (deBruijn_subst 0 ts t) -/
theorem deBruijn_subst_check_freevars {α : Type u} [Nonempty α] :
    ∀ tvs tvs' ty ts (_ : α), check_freevars tvs tvs' ty ∧ EVERY (check_freevars tvs tvs') ts →
      check_freevars tvs tvs' (deBruijn_subst 0 ts ty) := by sorry

/- HOL4: !tvs tvs' t ts n tvs''.
  check_freevars (LENGTH ts) tvs' t ∧
  EVERY (check_freevars tvs tvs') ts
  ⇒
  check_freevars tvs tvs' (deBruijn_subst 0 ts t) -/
theorem deBruijn_subst_check_freevars2 {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
    ∀ tvs tvs' ty (ts : List t) (_ : α) (_ : β),
      check_freevars ts.length tvs' ty ∧ EVERY (check_freevars tvs tvs') ts →
      check_freevars tvs tvs' (deBruijn_subst 0 ts ty) := by sorry

/- HOL4: ∀tvs tvs2 t.
  check_freevars tvs tvs2 t ⇒
  ∀tvs' targs tvs1.
  tvs = LENGTH targs + tvs' ∧
  EVERY (check_freevars (tvs1 + tvs') tvs2) targs
  ⇒
  check_freevars (tvs1 + tvs') tvs2
     (deBruijn_subst 0 targs (deBruijn_inc (LENGTH targs) tvs1 t)) -/
theorem check_freevars_subst_inc :
    ∀ tvs tvs2 ty, check_freevars tvs tvs2 ty →
      ∀ tvs' (targs : List t) tvs1,
        tvs = targs.length + tvs' ∧ EVERY (check_freevars (tvs1 + tvs') tvs2) targs →
        check_freevars (tvs1 + tvs') tvs2 (deBruijn_subst 0 targs (deBruijn_inc targs.length tvs1 ty)) := by sorry

/- HOL4: ∀tvs tvs2 t.
  check_freevars tvs tvs2 t ⇒
  ∀tvs' targs tvs1.
  tvs = LENGTH targs + tvs' ∧
  EVERY (check_freevars (tvs1 + tvs') tvs2) targs
  ⇒
  check_freevars (tvs1 + tvs') tvs2 (deBruijn_subst 0 targs t) -/
theorem check_freevars_subst :
    ∀ tvs tvs2 ty, check_freevars tvs tvs2 ty →
      ∀ tvs' (targs : List t) tvs1,
        tvs = targs.length + tvs' ∧ EVERY (check_freevars (tvs1 + tvs') tvs2) targs →
        check_freevars (tvs1 + tvs') tvs2 (deBruijn_subst 0 targs ty) := by sorry

/- HOL4: !s t tvs tvs' ts ts' inc.
  (LENGTH tvs = LENGTH ts) ∧
  check_freevars 0 tvs t ∧
  (s = alist_to_fmap (ZIP (tvs,ts))) ⇒
  (deBruijn_subst inc ts' (type_subst (alist_to_fmap (ZIP (tvs,ts))) t) =
   type_subst (alist_to_fmap (ZIP (tvs,MAP (deBruijn_subst inc ts') ts))) t) -/
theorem type_subst_deBruijn_subst_single {α : Type u} [Nonempty α] :
    ∀ s ty (tvs : List tvarN) (_ : α) (ts ts' : List t) inc,
      tvs.length = ts.length ∧ check_freevars 0 tvs ty ∧ s = alist.alist_to_fmap (tvs.zip ts) →
      deBruijn_subst inc ts' (typeSystem.type_subst (alist.alist_to_fmap (tvs.zip ts)) ty) =
        typeSystem.type_subst (alist.alist_to_fmap (tvs.zip (ts.map (deBruijn_subst inc ts')))) ty := by sorry

/- HOL4: !t tvs tvs' ts ts' ts'' inc.
  (LENGTH tvs = LENGTH ts) ∧
  EVERY (check_freevars 0 tvs) ts'' ⇒
  (MAP (deBruijn_subst inc ts') (MAP (type_subst (alist_to_fmap (ZIP (tvs,ts)))) ts'') =
   MAP (type_subst (alist_to_fmap (ZIP (tvs,MAP (deBruijn_subst inc ts') ts)))) ts'') -/
theorem type_subst_deBruijn_subst_list {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
    ∀ (_ : α) (tvs : List tvarN) (_ : β) (ts ts' ts'' : List t) inc,
      tvs.length = ts.length ∧ EVERY (check_freevars 0 tvs) ts'' →
      (ts''.map (typeSystem.type_subst (alist.alist_to_fmap (tvs.zip ts)))).map (deBruijn_subst inc ts') =
        ts''.map (typeSystem.type_subst (alist.alist_to_fmap (tvs.zip (ts.map (deBruijn_subst inc ts'))))) := by sorry

/- HOL4: !l tvs' t.
  check_freevars l tvs' t ⇒
  !targs n1 tvs.
    (l = n1 + (LENGTH targs)) ∧
    EVERY (check_freevars tvs tvs') targs
     ⇒
     check_freevars (n1 + tvs) tvs'
       (deBruijn_subst n1 (MAP (deBruijn_inc 0 n1) targs) t) -/
theorem check_freevars_lem :
    ∀ l tvs' ty, check_freevars l tvs' ty →
      ∀ (targs : List t) n1 tvs, l = n1 + targs.length ∧ EVERY (check_freevars tvs tvs') targs →
        check_freevars (n1 + tvs) tvs' (deBruijn_subst n1 (targs.map (deBruijn_inc 0 n1)) ty) := by sorry

/- HOL4: ∀skip tvs t. check_freevars skip [] t ⇒ (deBruijn_subst skip tvs t = t) -/
theorem nil_deBruijn_subst :
    ∀ skip tvs ty, check_freevars skip [] ty → deBruijn_subst skip tvs ty = ty := by sorry

/- HOL4: (!t sk targs targs' tvs'.
  check_freevars (LENGTH targs) [] t ⇒
  (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs') (deBruijn_subst 0 targs t) =
   deBruijn_subst 0 (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs) t)) ∧
 (!ts sk targs targs' tvs'.
  EVERY (check_freevars (LENGTH targs) []) ts ⇒
  (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) (MAP (deBruijn_subst 0 targs) ts) =
  (MAP (deBruijn_subst 0 (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs)) ts))) -/
theorem deBruijn_subst2 {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
    (∀ ty sk (targs targs' : List t) (_ : α), check_freevars targs.length [] ty →
      deBruijn_subst sk (targs'.map (deBruijn_inc 0 sk)) (deBruijn_subst 0 targs ty) =
        deBruijn_subst 0 (targs.map (deBruijn_subst sk (targs'.map (deBruijn_inc 0 sk)))) ty) ∧
    (∀ (ts : List t) sk (targs targs' : List t) (_ : β), EVERY (check_freevars targs.length []) ts →
      (ts.map (deBruijn_subst 0 targs)).map (deBruijn_subst sk (targs'.map (deBruijn_inc 0 sk))) =
        ts.map (deBruijn_subst 0 (targs.map (deBruijn_subst sk (targs'.map (deBruijn_inc 0 sk)))))) := by sorry

/- HOL4: ∀tvs tvs2 t.
  check_freevars tvs tvs2 t ⇒
  ∀tvs' targs n.
  (tvs = n + LENGTH targs) ∧
  EVERY (check_freevars tvs' tvs2) targs
  ⇒
  check_freevars (n + tvs') tvs2
     (deBruijn_subst n (MAP (deBruijn_inc 0 n) targs) t) -/
theorem type_e_subst_lem3 :
    ∀ tvs tvs2 ty, check_freevars tvs tvs2 ty →
      ∀ tvs' (targs : List t) n, tvs = n + targs.length ∧ EVERY (check_freevars tvs' tvs2) targs →
        check_freevars (n + tvs') tvs2 (deBruijn_subst n (targs.map (deBruijn_inc 0 n)) ty) := by sorry

/- HOL4: (!t n inc n' targs.
   deBruijn_inc n inc
         (deBruijn_subst (n + n') (MAP (deBruijn_inc 0 (n + n')) targs) t) =
   deBruijn_subst (n + inc + n') (MAP (deBruijn_inc 0 (n + inc + n')) targs)
         (deBruijn_inc n inc t)) ∧
 (!ts n inc n' targs.
   MAP (deBruijn_inc n inc)
         (MAP (deBruijn_subst (n + n') (MAP (deBruijn_inc 0 (n + n')) targs)) ts) =
   MAP (deBruijn_subst (n + inc + n') (MAP (deBruijn_inc 0 (n + inc + n')) targs))
         (MAP (deBruijn_inc n inc) ts)) -/
theorem type_e_subst_lem5:
    (∀ ty n inc n' (targs : List t),
      deBruijn_inc n inc (deBruijn_subst (n + n') (targs.map (deBruijn_inc 0 (n + n'))) ty) =
        deBruijn_subst (n + inc + n') (targs.map (deBruijn_inc 0 (n + inc + n'))) (deBruijn_inc n inc ty)) ∧
    (∀ (ts : List t) n inc n' (targs : List t),
      (ts.map (deBruijn_subst (n + n') (targs.map (deBruijn_inc 0 (n + n'))))).map (deBruijn_inc n inc) =
        (ts.map (deBruijn_inc n inc)).map (deBruijn_subst (n + inc + n') (targs.map (deBruijn_inc 0 (n + inc + n'))))) := by sorry

/- HOL4: (!t ts inc.
  deBruijn_subst 0 ts (deBruijn_inc 0 (inc + LENGTH ts) t)
  =
  deBruijn_inc 0 inc t) ∧
 (!ts' ts inc.
  MAP (deBruijn_subst 0 ts) (MAP (deBruijn_inc 0 (inc + LENGTH ts)) ts')
  =
  MAP (deBruijn_inc 0 inc) ts') -/
theorem subst_inc_cancel:
    (∀ ty (ts : List t) inc, deBruijn_subst 0 ts (deBruijn_inc 0 (inc + ts.length) ty) = deBruijn_inc 0 inc ty) ∧
    (∀ (ts' ts : List t) inc,
      (ts'.map (deBruijn_inc 0 (inc + ts.length))).map (deBruijn_subst 0 ts) = ts'.map (deBruijn_inc 0 inc)) := by sorry

/- HOL4: (!t sk targs targs' tvs' tvs''.
  (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs') (deBruijn_subst 0 targs t) =
   deBruijn_subst 0 (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs)
     (deBruijn_subst (LENGTH targs + sk) (MAP (deBruijn_inc 0 (LENGTH targs + sk)) targs') t))) ∧
 (!ts sk targs targs' tvs' tvs''.
  (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) (MAP (deBruijn_subst 0 targs) ts) =
  (MAP (deBruijn_subst 0 (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs))
       (MAP (deBruijn_subst (LENGTH targs + sk) (MAP (deBruijn_inc 0 (LENGTH targs + sk)) targs')) ts)))) -/
theorem type_e_subst_lem7 {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
    [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] :
    (∀ ty sk (targs targs' : List t) (_ : α) (_ : β),
      deBruijn_subst sk (targs'.map (deBruijn_inc 0 sk)) (deBruijn_subst 0 targs ty) =
        deBruijn_subst 0 (targs.map (deBruijn_subst sk (targs'.map (deBruijn_inc 0 sk))))
          (deBruijn_subst (targs.length + sk) (targs'.map (deBruijn_inc 0 (targs.length + sk))) ty)) ∧
    (∀ (ts : List t) sk (targs targs' : List t) (_ : γ) (_ : δ),
      (ts.map (deBruijn_subst 0 targs)).map (deBruijn_subst sk (targs'.map (deBruijn_inc 0 sk))) =
        (ts.map (deBruijn_subst (targs.length + sk) (targs'.map (deBruijn_inc 0 (targs.length + sk))))).map
          (deBruijn_subst 0 (targs.map (deBruijn_subst sk (targs'.map (deBruijn_inc 0 sk)))))) := by sorry

/- HOL4: (!t n. check_freevars n [] t ⇒ (deBruijn_subst 0 (MAP Tvar_db (COUNT_LIST n)) t = t)) ∧
 (!ts n. EVERY (check_freevars n []) ts ⇒ (MAP (deBruijn_subst 0 (MAP Tvar_db (COUNT_LIST n))) ts = ts)) -/
theorem deBruijn_subst_id:
    (∀ ty n, check_freevars n [] ty → deBruijn_subst 0 ((List.range n).map t.Tvar_db) ty = ty) ∧
    (∀ (ts : List t) n, EVERY (check_freevars n []) ts →
      ts.map (deBruijn_subst 0 ((List.range n).map t.Tvar_db)) = ts) := by sorry

/- HOL4: !skip targs t tvs.
  skip = 0 ∧
  EVERY (check_freevars tvs []) targs ∧
  check_freevars (LENGTH targs) [] t
  ⇒
  check_freevars tvs [] (deBruijn_subst skip targs t) -/
theorem deBruijn_subst_freevars :
    ∀ skip (targs : List t) ty tvs, skip = 0 ∧
      EVERY (check_freevars tvs []) targs ∧ check_freevars targs.length [] ty →
      check_freevars tvs [] (deBruijn_subst skip targs ty) := by sorry

/- HOL4: !tenvT tn tvs t.
  tenv_abbrev_ok tenvT ∧
  nsLookup tenvT tn = SOME (tvs,t)
  ⇒
  check_freevars 0 tvs t -/
theorem tenv_abbrev_ok_lookup {μ : Type} {ν : Type} [Nonempty μ] [Nonempty ν] :
    ∀ (tenvT : «namespace».«namespace» μ ν (List tvarN × t)) tn tvs ty,
      nsAll (fun _ (vs, u) => check_freevars 0 vs u) tenvT ∧ nsLookup tenvT tn = some (tvs, ty) →
      check_freevars 0 tvs ty := by sorry

/- HOL4: !tvs t dbmax tenvT.
  tenv_abbrev_ok tenvT ∧
  check_type_names tenvT t ∧
  check_freevars_ast tvs t
  ⇒
  check_freevars dbmax tvs (type_name_subst tenvT t) -/
theorem check_freevars_type_name_subst :
    ∀ tvs ty dbmax tenvT, tenv_abbrev_ok tenvT ∧ check_type_names tenvT ty ∧ check_freevars_ast tvs ty →
      check_freevars dbmax tvs (type_name_subst tenvT ty) := by sorry

/- HOL4: !tenvT1 tenvT2.
  tenv_abbrev_ok tenvT1 ∧ tenv_abbrev_ok tenvT2
  ⇒
  tenv_abbrev_ok (nsAppend tenvT1 tenvT2) -/
theorem tenv_abbrev_ok_merge {μ : Type} {ν : Type} [Nonempty μ] [Nonempty ν] :
    ∀ (tenvT1 tenvT2 : «namespace».«namespace» μ ν (List tvarN × t)),
      nsAll (fun _ (vs, u) => check_freevars 0 vs u) tenvT1 ∧
      nsAll (fun _ (vs, u) => check_freevars 0 vs u) tenvT2 →
      nsAll (fun _ (vs, u) => check_freevars 0 vs u) (nsAppend tenvT1 tenvT2) := by sorry

/- HOL4: !ctMap mn id. type_ctor ctMap (Long mn id) = type_ctor ctMap id -/
theorem type_ctor_long {μ : Type u} {ν : Type v} {κ : Type w} {α : Type x} {β : Type y} {γ : Type z}
    [Nonempty μ] [Nonempty ν] [Nonempty κ] [Nonempty α] [Nonempty β] [Nonempty γ] :
    ∀ (m : fmap κ (α × List β × γ)) (mn : μ) (name : «namespace».id μ ν),
      (fun (_ : «namespace».id μ ν) (rs : Nat × κ) (entry : α × List β × γ) =>
        FLOOKUP m rs.2 = some entry ∧ entry.2.1.length = rs.1) (.Long mn name) =
      (fun (_ : «namespace».id μ ν) (rs : Nat × κ) (entry : α × List β × γ) =>
        FLOOKUP m rs.2 = some entry ∧ entry.2.1.length = rs.1) name := by sorry

/- HOL4: !tenvC1 tenvC2.
    tenv_ctor_ok tenvC1 ∧ tenv_ctor_ok tenvC2
    ⇒
    tenv_ctor_ok (nsAppend tenvC1 tenvC2) -/
theorem tenv_ctor_ok_merge {μ : Type} {ν : Type} {α : Type} [Nonempty μ] [Nonempty ν] [Nonempty α] :
    ∀ (tenvC1 tenvC2 : «namespace».«namespace» μ ν (List tvarN × List t × α)),
      nsAll (fun _ (vs, ts, _) => EVERY (check_freevars 0 vs) ts) tenvC1 ∧
      nsAll (fun _ (vs, ts, _) => EVERY (check_freevars 0 vs) ts) tenvC2 →
      nsAll (fun _ (vs, ts, _) => EVERY (check_freevars 0 vs) ts) (nsAppend tenvC1 tenvC2) := by sorry

/- HOL4: !tenvC cn tvs ts tn.
    tenv_ctor_ok tenvC ∧ nsLookup tenvC cn = SOME (tvs,ts,tn)
    ⇒
    EVERY (check_freevars 0 tvs) ts -/
theorem tenv_ctor_ok_lookup {μ : Type} {ν : Type} {α : Type} [Nonempty μ] [Nonempty ν] [Nonempty α] :
    ∀ (tenvC : «namespace».«namespace» μ ν (List tvarN × List t × α)) cn tvs ts tn,
      nsAll (fun _ (vs, us, _) => EVERY (check_freevars 0 vs) us) tenvC ∧ nsLookup tenvC cn = some (tvs, ts, tn) →
      EVERY (check_freevars 0 tvs) ts := by sorry

/- HOL4: (!tvs e1 e2. db_merge (bind_tvar tvs e1) e2 = bind_tvar tvs (db_merge e1 e2)) ∧
   (!tvs e. num_tvs (bind_tvar tvs e) = tvs + num_tvs e) ∧
   (!tvs e. num_tvs (Bind_tvar tvs e) = tvs + num_tvs e) ∧
   (!tvs n t e. num_tvs (Bind_name n tvs t e) = num_tvs e) ∧
   (!tvs e. num_tvs Empty = 0) ∧
   (!n inc tvs e. tveLookup n inc (bind_tvar tvs e) = tveLookup n (inc+tvs) e) ∧
   (!tvs e. tenv_val_exp_ok (bind_tvar tvs e) ⇔ tenv_val_exp_ok e) ∧
   (!targs tvs e.
     deBruijn_subst_tenvE targs (bind_tvar tvs e) =
     bind_tvar tvs (deBruijn_subst_tenvE targs e)) -/
theorem bind_tvar_rewrites {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
    (∀ tvs e1 e2, db_merge (bind_tvar tvs e1) e2 = bind_tvar tvs (db_merge e1 e2)) ∧
    (∀ tvs e, num_tvs (bind_tvar tvs e) = tvs + num_tvs e) ∧
    (∀ tvs e, num_tvs (.Bind_tvar tvs e) = tvs + num_tvs e) ∧
    (∀ tvs n ty e, num_tvs (.Bind_name n tvs ty e) = num_tvs e) ∧
    (∀ (_ : α) (_ : β), num_tvs .Empty = 0) ∧
    (∀ n inc tvs e, tveLookup n inc (bind_tvar tvs e) = tveLookup n (inc + tvs) e) ∧
    (∀ tvs e, tenv_val_exp_ok (bind_tvar tvs e) ↔ tenv_val_exp_ok e) ∧
    (∀ targs tvs e, deBruijn_subst_tenvE targs (bind_tvar tvs e) = bind_tvar tvs (deBruijn_subst_tenvE targs e)) := by sorry

/- HOL4: !x. bind_tvar 0 x = x -/
theorem bind_tvar0 :
    ∀ x, bind_tvar 0 x = x := by sorry

/- HOL4: !n inc e.
 tveLookup n inc (deBruijn_subst_tenvE targs e) = NONE ⇔
 tveLookup n inc e = NONE -/
theorem tveLookup_subst_none (targs : List t) : ∀ n inc e,
    tveLookup n inc (deBruijn_subst_tenvE targs e) = none ↔ tveLookup n inc e = none := by sorry

/- HOL4: !n inc e1 e2.
  tveLookup n inc (db_merge e1 e2) = NONE
  ⇔
  tveLookup n inc e1 = NONE ∧ tveLookup n (num_tvs e1 + inc) e2 = NONE -/
theorem tveLookup_db_merge_none :
    ∀ n inc e1 e2, tveLookup n inc (db_merge e1 e2) = none ↔
      tveLookup n inc e1 = none ∧ tveLookup n (num_tvs e1 + inc) e2 = none := by sorry

/- HOL4: !n inc e.
  tveLookup n inc e = NONE
  ⇔
  tveLookup n 0 e = NONE -/
theorem tveLookup_inc_none :
    ∀ n inc e, tveLookup n inc e = none ↔ tveLookup n 0 e = none := by sorry

/- HOL4: !n tvs tenvE tvs' t.
    tenv_val_exp_ok tenvE ∧
    num_tvs tenvE = 0 ∧
    tveLookup n tvs tenvE = SOME (tvs',t)
    ⇒
    check_freevars tvs' [] t -/
theorem tveLookup_freevars :
    ∀ n tvs tenvE tvs' ty,
      tenv_val_exp_ok tenvE ∧ num_tvs tenvE = 0 ∧ tveLookup n tvs tenvE = some (tvs', ty) →
        check_freevars tvs' [] ty := by sorry

/- HOL4: !x tvs tvs' bindings tenvE.
    tveLookup x tvs (bind_var_list tvs' bindings tenvE)
    =
    case ALOOKUP bindings x of
    | SOME t => SOME (tvs',deBruijn_inc tvs' tvs t)
    | NONE => tveLookup x tvs tenvE -/
theorem tveLookup_bvl :
    ∀ x tvs tvs' bindings tenvE, tveLookup x tvs (bind_var_list tvs' bindings tenvE) =
      match alist.ALOOKUP bindings x with
      | some ty => some (tvs', deBruijn_inc tvs' tvs ty)
      | none => tveLookup x tvs tenvE := by sorry

/- HOL4: !n te1 te2 te3.
  bind_var_list n (te1++te2) te3 = bind_var_list n te1 (bind_var_list n te2 te3) -/
theorem bind_var_list_append :
    ∀ n te1 te2 te3, bind_var_list n (te1 ++ te2) te3 = bind_var_list n te1 (bind_var_list n te2 te3) := by sorry

/- HOL4: !tvs env tenvE. num_tvs (bind_var_list tvs env tenvE) = num_tvs tenvE -/
theorem num_tvs_bind_var_list :
    ∀ tvs env tenvE, num_tvs (bind_var_list tvs env tenvE) = num_tvs tenvE := by sorry

/- HOL4: !tenvE env.
  tenv_val_exp_ok tenvE ∧ EVERY (check_freevars (num_tvs tenvE) []) (MAP SND env)
  ⇒
  tenv_val_exp_ok (bind_var_list 0 env tenvE) -/
theorem tenv_val_exp_ok_bvl :
    ∀ tenvE (env : List (varN × t)),
      tenv_val_exp_ok tenvE ∧ EVERY (check_freevars (num_tvs tenvE) []) (env.map Prod.snd) →
      tenv_val_exp_ok (bind_var_list 0 env tenvE) := by sorry

/- HOL4: ∀n e targs tvs t inc.
    tveLookup n inc e = SOME (tvs,t)
    ⇒
    tveLookup n inc (deBruijn_subst_tenvE targs e) =
      SOME (tvs, deBruijn_subst (tvs+inc+num_tvs e) (MAP (deBruijn_inc 0 (tvs+inc+num_tvs e)) targs) t) -/
theorem tveLookup_subst_some :
    ∀ n e (targs : List t) tvs ty inc,
      tveLookup n inc e = some (tvs, ty) →
      tveLookup n inc (deBruijn_subst_tenvE targs e) =
        some (tvs, deBruijn_subst (tvs + inc + num_tvs e)
          (targs.map (deBruijn_inc 0 (tvs + inc + num_tvs e))) ty) := by sorry

/- HOL4: !e1 e2. num_tvs (db_merge e1 e2) = num_tvs e1 + num_tvs e2 -/
theorem num_tvs_db_merge :
    ∀ e1 e2, num_tvs (db_merge e1 e2) = num_tvs e1 + num_tvs e2 := by sorry

/- HOL4: !targs tenvE. num_tvs (deBruijn_subst_tenvE targs tenvE) = num_tvs tenvE -/
theorem num_tvs_deBruijn_subst_tenvE :
    ∀ targs tenvE, num_tvs (deBruijn_subst_tenvE targs tenvE) = num_tvs tenvE := by sorry

/- HOL4: !n inc e tvs t inc2.
   tveLookup n inc e = SOME (tvs, t)
   ⇒
   ?t'. (t = deBruijn_inc tvs inc t') ∧
        (tveLookup n inc2 e = SOME (tvs, deBruijn_inc tvs inc2 t')) -/
theorem tveLookup_inc_some :
    ∀ n inc e tvs ty inc2, tveLookup n inc e = some (tvs, ty) →
      ∃ ty', ty = deBruijn_inc tvs inc ty' ∧ tveLookup n inc2 e = some (tvs, deBruijn_inc tvs inc2 ty') := by sorry

/- HOL4: !x inc tenv tvs t inc2.
  (tveLookup x inc tenv = SOME (tvs,t))
  ⇒
  (tveLookup x (inc2 + inc) tenv = SOME (tvs, deBruijn_inc tvs inc2 t)) -/
theorem tveLookup_add_inc :
    ∀ x inc tenv tvs ty inc2, tveLookup x inc tenv = some (tvs, ty) →
      tveLookup x (inc2 + inc) tenv = some (tvs, deBruijn_inc tvs inc2 ty) := by sorry

/- HOL4: !tenvE targs n t inc.
    EVERY (check_freevars (inc + num_tvs tenvE) []) targs ∧
    tveLookup n inc tenvE = SOME (LENGTH targs,t) ∧
    tenv_val_exp_ok tenvE
    ⇒
    check_freevars (inc + num_tvs tenvE) [] (deBruijn_subst 0 targs t) -/
theorem tveLookup_freevars_subst :
    ∀ tenvE (targs : List t) n ty inc,
      EVERY (check_freevars (inc + num_tvs tenvE) []) targs ∧
        tveLookup n inc tenvE = some (targs.length, ty) ∧ tenv_val_exp_ok tenvE →
      check_freevars (inc + num_tvs tenvE) [] (deBruijn_subst 0 targs ty) := by sorry

/- HOL4: !e1 e2. tenv_val_exp_ok (db_merge e1 e2) ⇒ tenv_val_exp_ok e2 -/
theorem tenv_val_exp_ok_db_merge :
    ∀ e1 e2, tenv_val_exp_ok (db_merge e1 e2) → tenv_val_exp_ok e2 := by sorry

/- HOL4: !e n inc t tvs.
  tenv_val_exp_ok e ∧
  tveLookup n inc e = SOME (tvs, t)
  ⇒
  check_freevars (tvs+inc+num_tvs e) [] t -/
theorem tveLookup_freevars_local :
    ∀ e n inc ty tvs, tenv_val_exp_ok e ∧ tveLookup n inc e = some (tvs, ty) →
      check_freevars (tvs + inc + num_tvs e) [] ty := by sorry

/- HOL4: !tvs l tenv n t.
  tenv_val_exp_ok tenv ∧
  num_tvs tenv = 0
  ⇒
  (tveLookup n tvs tenv = SOME (l,t)
   ⇔
   tveLookup n 0 tenv = SOME (l,t)) -/
theorem tveLookup_no_tvs :
    ∀ tvs l tenv n ty, tenv_val_exp_ok tenv ∧ num_tvs tenv = 0 →
      (tveLookup n tvs tenv = some (l, ty) ↔ tveLookup n 0 tenv = some (l, ty)) := by sorry

/- HOL4: !tenv1 tenv2 tvs.
  deBruijn_subst_tenvE targs (bind_var_list tvs tenv1 tenv2)
  =
  bind_var_list tvs
          (MAP (\(x,t). (x, deBruijn_subst (tvs + num_tvs tenv2) (MAP (deBruijn_inc 0 (tvs + num_tvs tenv2)) targs) t)) tenv1)
          (deBruijn_subst_tenvE targs tenv2) -/
theorem deBruijn_subst_E_bvl (targs : List t) :
    ∀ (tenv1 : List (varN × t)) tenv2 tvs,
      deBruijn_subst_tenvE targs (bind_var_list tvs tenv1 tenv2) =
        bind_var_list tvs (tenv1.map (fun (x, ty) =>
          (x, deBruijn_subst (tvs + num_tvs tenv2)
            (targs.map (deBruijn_inc 0 (tvs + num_tvs tenv2))) ty)))
          (deBruijn_subst_tenvE targs tenv2) := by sorry

/- HOL4: !tenv1 tenv2 tenv3 tvs.
  db_merge (bind_var_list tvs tenv1 tenv2) tenv3
  =
  bind_var_list tvs tenv1 (db_merge tenv2 tenv3) -/
theorem db_merge_bvl :
    ∀ tenv1 tenv2 tenv3 tvs, db_merge (bind_var_list tvs tenv1 tenv2) tenv3 =
      bind_var_list tvs tenv1 (db_merge tenv2 tenv3) := by sorry

/- HOL4: !n inc tenvE1 tenvE2 tvs t.
    tveLookup n inc (db_merge tenvE1 tenvE2) = SOME (tvs,t)
    ⇔
    tveLookup n inc tenvE1 = SOME (tvs,t) ∨
    (tveLookup n inc tenvE1 = NONE ∧
     tveLookup n (num_tvs tenvE1 + inc) tenvE2 = SOME (tvs, t)) -/
theorem tveLookup_db_merge_some :
    ∀ n inc tenvE1 tenvE2 tvs ty, tveLookup n inc (db_merge tenvE1 tenvE2) = some (tvs, ty) ↔
      tveLookup n inc tenvE1 = some (tvs, ty) ∨
      (tveLookup n inc tenvE1 = none ∧ tveLookup n (num_tvs tenvE1 + inc) tenvE2 = some (tvs, ty)) := by sorry

/- HOL4: type_op op ts t3 ⇔
  (∃a ty. op = Arith a ty ∧ EVERY (λarg. arg = t_of ty) ts ∧ t3 = t_of ty ∧ supported_arith a ty = SOME (LENGTH ts)) ∨
  (∃ty1 ty2. op = FromTo ty1 ty2 ∧ ts = [t_of ty1] ∧ t3 = t_of ty2 ∧ supported_conversion ty1 ty2) ∨
  (∃t1'. op = Equality ∧ ts = [t1'; t1'] ∧ t3 = Tapp [] Tbool_num) ∨
  (∃t1''. op = PolyCompare ∧ ts = [t1''; t1''] ∧ t3 = Tapp [] Tint_num) ∨
  (∃t1'³'. op = PtrEq ∧ ts = [t1'³'; t1'³'] ∧ t3 = Tapp [] Tbool_num) ∨
  (∃test ty'. op = Test test ty' ∧ ts = [t_of ty'; t_of ty'] ∧ t3 = Tapp [] Tbool_num ∧ supported_test test ty') ∨
  (∃t2. op = Opapp ∧ ts = [Tapp [t2; t3] Tfn_num; t2]) ∨
  (∃t2'⁵'. op = Opassign ∧ ts = [Tapp [t2'⁵'] Tref_num; t2'⁵'] ∧ t3 = Tapp [] Ttup_num) ∨
  (∃t1'⁷'. op = Opref ∧ ts = [t1'⁷'] ∧ t3 = Tapp [t1'⁷'] Tref_num) ∨ op = Opderef ∧ ts = [Tapp [t3] Tref_num] ∨
  op = Aw8alloc ∧ ts = [Tapp [] Tint_num; Tapp [] Tword8_num] ∧ t3 = Tapp [] Tword8array_num ∨
  op = Aw8sub ∧ ts = [Tapp [] Tword8array_num; Tapp [] Tint_num] ∧ t3 = Tapp [] Tword8_num ∨
  op = Aw8length ∧ ts = [Tapp [] Tword8array_num] ∧ t3 = Tapp [] Tint_num ∨
  op = Aw8ScanEq ∧ ts = [Tapp [] Tint_num; Tapp [] Tint_num; Tapp [] Tword8_num; Tapp [] Tword8array_num] ∧
  t3 = Tapp [] Tint_num ∨
  op = Aw8ScanNeq ∧ ts = [Tapp [] Tint_num; Tapp [] Tint_num; Tapp [] Tword8_num; Tapp [] Tword8array_num] ∧
  t3 = Tapp [] Tint_num ∨
  op = Aw8update ∧ ts = [Tapp [] Tword8array_num; Tapp [] Tint_num; Tapp [] Tword8_num] ∧ t3 = Tapp [] Ttup_num ∨
  op = Aw8subBit ∧ ts = [Tapp [] Tword8array_num; Tapp [] Tint_num] ∧ t3 = Tapp [] Tbool_num ∨
  op = Aw8updateBit ∧ ts = [Tapp [] Tword8array_num; Tapp [] Tint_num; Tapp [] Tbool_num] ∧ t3 = Tapp [] Ttup_num ∨
  op = CopyStrStr ∧ ts = [Tapp [] Tstring_num; Tapp [] Tint_num; Tapp [] Tint_num] ∧ t3 = Tapp [] Tstring_num ∨
  op = CopyStrAw8 ∧
  ts = [Tapp [] Tstring_num; Tapp [] Tint_num; Tapp [] Tint_num; Tapp [] Tword8array_num; Tapp [] Tint_num] ∧
  t3 = Tapp [] Ttup_num ∨
  op = CopyAw8Str ∧ ts = [Tapp [] Tword8array_num; Tapp [] Tint_num; Tapp [] Tint_num] ∧ t3 = Tapp [] Tstring_num ∨
  op = CopyAw8Aw8 ∧
  ts = [Tapp [] Tword8array_num; Tapp [] Tint_num; Tapp [] Tint_num; Tapp [] Tword8array_num; Tapp [] Tint_num] ∧
  t3 = Tapp [] Ttup_num ∨
  (∃a. op = CopyVecVec ∧ ts = [Tapp [a] Tvector_num; Tapp [] Tint_num; Tapp [] Tint_num] ∧ t3 = Tapp [a] Tvector_num) ∨
  (∃a. op = CopyVecArr ∧
       ts = [Tapp [a] Tvector_num; Tapp [] Tint_num; Tapp [] Tint_num; Tapp [a] Tarray_num; Tapp [] Tint_num] ∧
       t3 = Tapp [] Ttup_num) ∨
  (∃a. op = CopyArrVec ∧ ts = [Tapp [a] Tarray_num; Tapp [] Tint_num; Tapp [] Tint_num] ∧ t3 = Tapp [a] Tvector_num) ∨
  (∃a. op = CopyArrArr ∧
       ts = [Tapp [a] Tarray_num; Tapp [] Tint_num; Tapp [] Tint_num; Tapp [a] Tarray_num; Tapp [] Tint_num] ∧
       t3 = Tapp [] Ttup_num) ∨ op = Implode ∧ ts = [Tapp [Tapp [] Tchar_num] Tlist_num] ∧ t3 = Tapp [] Tstring_num ∨
  op = Explode ∧ ts = [Tapp [] Tstring_num] ∧ t3 = Tapp [Tapp [] Tchar_num] Tlist_num ∨
  op = Strsub ∧ ts = [Tapp [] Tstring_num; Tapp [] Tint_num] ∧ t3 = Tapp [] Tchar_num ∨
  op = Strlen ∧ ts = [Tapp [] Tstring_num] ∧ t3 = Tapp [] Tint_num ∨
  op = StrScanEq ∧ ts = [Tapp [] Tint_num; Tapp [] Tint_num; Tapp [] Tchar_num; Tapp [] Tstring_num] ∧
  t3 = Tapp [] Tint_num ∨
  op = StrScanNeq ∧ ts = [Tapp [] Tint_num; Tapp [] Tint_num; Tapp [] Tchar_num; Tapp [] Tstring_num] ∧
  t3 = Tapp [] Tint_num ∨ op = Strcat ∧ ts = [Tapp [Tapp [] Tstring_num] Tlist_num] ∧ t3 = Tapp [] Tstring_num ∨
  (∃t1'³²'. op = VfromList ∧ ts = [Tapp [t1'³²'] Tlist_num] ∧ t3 = Tapp [t1'³²'] Tvector_num) ∨
  op = Vsub ∧ ts = [Tapp [t3] Tvector_num; Tapp [] Tint_num] ∨
  (∃t1'³⁴'. op = Vlength ∧ ts = [Tapp [t1'³⁴'] Tvector_num] ∧ t3 = Tapp [] Tint_num) ∨
  (∃t2'²⁵'. op = Aalloc ∧ ts = [Tapp [] Tint_num; t2'²⁵'] ∧ t3 = Tapp [t2'²⁵'] Tarray_num) ∨
  (∃t2. op = AallocEmpty ∧ ts = [Tapp [] Ttup_num] ∧ t3 = Tapp [t2] Tarray_num) ∨
  op = Asub ∧ ts = [Tapp [t3] Tarray_num; Tapp [] Tint_num] ∨
  (∃t1'³⁸'. op = Alength ∧ ts = [Tapp [t1'³⁸'] Tarray_num] ∧ t3 = Tapp [] Tint_num) ∨
  (∃t3'¹⁴'. op = Aupdate ∧ ts = [Tapp [t3'¹⁴'] Tarray_num; Tapp [] Tint_num; t3'¹⁴'] ∧ t3 = Tapp [] Ttup_num) ∨
  (∃t1'⁴²'. op = ListAppend ∧ ts = [Tapp [t1'⁴²'] Tlist_num; Tapp [t1'⁴²'] Tlist_num] ∧ t3 = Tapp [t1'⁴²'] Tlist_num) ∨
  op = ConfigGC ∧ ts = [Tapp [] Tint_num; Tapp [] Tint_num] ∧ t3 = Tapp [] Ttup_num ∨
  ∃n. op = FFI n ∧ ts = [Tapp [] Tstring_num; Tapp [] Tword8array_num] ∧ t3 = Tapp [] Ttup_num -/
theorem type_op_cases (op : ast.op) (ts : List t) (t3 : t) :
    type_op op ts t3 ↔
    (∃ a ty, op = .Arith a ty ∧ EVERY (fun arg => arg = t_of ty) ts ∧
      t3 = t_of ty ∧ supported_arith a ty = some ts.length) ∨
    (∃ ty1 ty2, op = .FromTo ty1 ty2 ∧ ts = [t_of ty1] ∧ t3 = t_of ty2 ∧ supported_conversion ty1 ty2) ∨
    (∃ t1', op = .Equality ∧ ts = [t1', t1'] ∧ t3 = Tbool) ∨
    (∃ t1'', op = .PolyCompare ∧ ts = [t1'', t1''] ∧ t3 = Tint) ∨
    (∃ t1'', op = .PtrEq ∧ ts = [t1'', t1''] ∧ t3 = Tbool) ∨
    (∃ test ty', op = .Test test ty' ∧ ts = [t_of ty', t_of ty'] ∧ t3 = Tbool ∧ supported_test test ty') ∨
    (∃ t2, op = .Opapp ∧ ts = [Tfn t2 t3, t2]) ∨
    (∃ t2'', op = .Opassign ∧ ts = [Tref t2'', t2''] ∧ t3 = Ttup []) ∨
    (∃ t1'', op = .Opref ∧ ts = [t1''] ∧ t3 = Tref t1'') ∨ op = .Opderef ∧ ts = [Tref t3] ∨
    op = .Aw8alloc ∧ ts = [Tint, Tword8] ∧ t3 = Tword8array ∨
    op = .Aw8sub ∧ ts = [Tword8array, Tint] ∧ t3 = Tword8 ∨
    op = .Aw8length ∧ ts = [Tword8array] ∧ t3 = Tint ∨
    op = .Aw8ScanEq ∧ ts = [Tint, Tint, Tword8, Tword8array] ∧
    t3 = Tint ∨
    op = .Aw8ScanNeq ∧ ts = [Tint, Tint, Tword8, Tword8array] ∧
    t3 = Tint ∨
    op = .Aw8update ∧ ts = [Tword8array, Tint, Tword8] ∧ t3 = Ttup [] ∨
    op = .Aw8subBit ∧ ts = [Tword8array, Tint] ∧ t3 = Tbool ∨
    op = .Aw8updateBit ∧ ts = [Tword8array, Tint, Tbool] ∧ t3 = Ttup [] ∨
    op = .CopyStrStr ∧ ts = [Tstring, Tint, Tint] ∧ t3 = Tstring ∨
    op = .CopyStrAw8 ∧
    ts = [Tstring, Tint, Tint, Tword8array, Tint] ∧
    t3 = Ttup [] ∨
    op = .CopyAw8Str ∧ ts = [Tword8array, Tint, Tint] ∧ t3 = Tstring ∨
    op = .CopyAw8Aw8 ∧
    ts = [Tword8array, Tint, Tint, Tword8array, Tint] ∧
    t3 = Ttup [] ∨
    (∃ a, op = .CopyVecVec ∧ ts = [Tvector a, Tint, Tint] ∧ t3 = Tvector a) ∨
    (∃ a, op = .CopyVecArr ∧
         ts = [Tvector a, Tint, Tint, Tarray a, Tint] ∧
         t3 = Ttup []) ∨
    (∃ a, op = .CopyArrVec ∧ ts = [Tarray a, Tint, Tint] ∧ t3 = Tvector a) ∨
    (∃ a, op = .CopyArrArr ∧
         ts = [Tarray a, Tint, Tint, Tarray a, Tint] ∧
         t3 = Ttup []) ∨ op = .Implode ∧ ts = [Tlist (Tchar)] ∧ t3 = Tstring ∨
    op = .Explode ∧ ts = [Tstring] ∧ t3 = Tlist (Tchar) ∨
    op = .Strsub ∧ ts = [Tstring, Tint] ∧ t3 = Tchar ∨
    op = .Strlen ∧ ts = [Tstring] ∧ t3 = Tint ∨
    op = .StrScanEq ∧ ts = [Tint, Tint, Tchar, Tstring] ∧
    t3 = Tint ∨
    op = .StrScanNeq ∧ ts = [Tint, Tint, Tchar, Tstring] ∧
    t3 = Tint ∨ op = .Strcat ∧ ts = [Tlist (Tstring)] ∧ t3 = Tstring ∨
    (∃ t1'', op = .VfromList ∧ ts = [Tlist t1''] ∧ t3 = Tvector t1'') ∨
    op = .Vsub ∧ ts = [Tvector t3, Tint] ∨
    (∃ t1'', op = .Vlength ∧ ts = [Tvector t1''] ∧ t3 = Tint) ∨
    (∃ t2'', op = .Aalloc ∧ ts = [Tint, t2''] ∧ t3 = Tarray t2'') ∨
    (∃ t2, op = .AallocEmpty ∧ ts = [Ttup []] ∧ t3 = Tarray t2) ∨
    op = .Asub ∧ ts = [Tarray t3, Tint] ∨
    (∃ t1'', op = .Alength ∧ ts = [Tarray t1''] ∧ t3 = Tint) ∨
    (∃ t3'', op = .Aupdate ∧ ts = [Tarray t3'', Tint, t3''] ∧ t3 = Ttup []) ∨
    (∃ t1'', op = .ListAppend ∧ ts = [Tlist t1'', Tlist t1''] ∧ t3 = Tlist t1'') ∨
    op = .ConfigGC ∧ ts = [Tint, Tint] ∧ t3 = Ttup [] ∨
    ∃ n, op = .FFI n ∧ ts = [Tstring, Tword8array] ∧ t3 = Ttup [] := by sorry

/- HOL4: ∀tvs tenvC ps ts tenv.
  type_ps tvs tenvC ps ts tenv ⇒ (LENGTH ps = LENGTH ts) -/
theorem type_ps_length :
    ∀ tvs tenvC (ps : List pat) (ts : List t) tenv, type_ps tvs tenvC ps ts tenv → ps.length = ts.length := by sorry

/- HOL4: (!tvs tenvC p t env'.
   type_p tvs tenvC p t env' ⇒
   check_freevars tvs [] t ∧
   EVERY (check_freevars tvs []) (MAP SND env')) ∧
 (!tvs tenvC ps ts env'.
   type_ps tvs tenvC ps ts env' ⇒
   EVERY (check_freevars tvs []) ts ∧
   EVERY (check_freevars tvs []) (MAP SND env')) -/
theorem type_p_freevars:
    (∀ tvs tenvC p ty (env' : List (varN × t)), type_p tvs tenvC p ty env' →
      check_freevars tvs [] ty ∧ EVERY (check_freevars tvs []) (env'.map Prod.snd)) ∧
    (∀ tvs tenvC ps ts (env' : List (varN × t)), type_ps tvs tenvC ps ts env' →
      EVERY (check_freevars tvs []) ts ∧ EVERY (check_freevars tvs []) (env'.map Prod.snd)) := by sorry

/- HOL4: (!n tenv p t new_bindings. type_p n tenv p t new_bindings ⇒
    !targs' inc tvs targs.
    tenv_abbrev_ok tenv.t ∧
    tenv_ctor_ok tenv.c ∧
    (n = inc + LENGTH targs) ∧
    EVERY (check_freevars tvs []) targs ∧
    (targs' = MAP (deBruijn_inc 0 inc) targs)
    ⇒
    type_p (inc + tvs) tenv
           p
           (deBruijn_subst inc targs' t)
           (MAP (\(x,t). (x, deBruijn_subst inc targs' t)) new_bindings)) ∧
 (!n tenv ps ts new_bindings. type_ps n tenv ps ts new_bindings ⇒
    !targs' inc targs tvs.
    tenv_abbrev_ok tenv.t ∧
    tenv_ctor_ok tenv.c ∧
    (n = inc + LENGTH targs) ∧
    EVERY (check_freevars tvs []) targs ∧
    (targs' = MAP (deBruijn_inc 0 inc) targs)
    ⇒
    type_ps (inc +  tvs) tenv
           ps
           (MAP (deBruijn_subst inc targs') ts)
           (MAP (\(x,t). (x, deBruijn_subst inc targs' t)) new_bindings)) -/
theorem type_p_subst:
    (∀ n (tenv : type_env) p ty (new_bindings : List (varN × t)), type_p n tenv p ty new_bindings →
      ∀ targs' inc tvs (targs : List t),
        tenv_abbrev_ok tenv.t ∧ tenv_ctor_ok tenv.c ∧ n = inc + targs.length ∧
          EVERY (check_freevars tvs []) targs ∧ targs' = targs.map (deBruijn_inc 0 inc) →
        type_p (inc + tvs) tenv p (deBruijn_subst inc targs' ty)
          (new_bindings.map (fun (x, ty) => (x, deBruijn_subst inc targs' ty)))) ∧
    (∀ n (tenv : type_env) ps (ts : List t) (new_bindings : List (varN × t)),
      type_ps n tenv ps ts new_bindings →
      ∀ targs' inc (targs : List t) tvs,
        tenv_abbrev_ok tenv.t ∧ tenv_ctor_ok tenv.c ∧ n = inc + targs.length ∧
          EVERY (check_freevars tvs []) targs ∧ targs' = targs.map (deBruijn_inc 0 inc) →
        type_ps (inc + tvs) tenv ps (ts.map (deBruijn_subst inc targs'))
          (new_bindings.map (fun (x, ty) => (x, deBruijn_subst inc targs' ty)))) := by sorry

/- HOL4: (!tvs tenvC p t bindings. type_p tvs tenvC p t bindings ⇒
    !tenv'. tenv_val_exp_ok tenv' ⇒ tenv_val_exp_ok (bind_var_list tvs bindings tenv')) ∧
   (!tvs tenvC ps ts bindings. type_ps tvs tenvC ps ts bindings ⇒
    !tenv'. tenv_val_exp_ok tenv' ⇒ tenv_val_exp_ok (bind_var_list tvs bindings tenv')) -/
theorem type_p_bvl:
    (∀ tvs tenvC p ty bindings, type_p tvs tenvC p ty bindings →
      ∀ tenv', tenv_val_exp_ok tenv' → tenv_val_exp_ok (bind_var_list tvs bindings tenv')) ∧
    (∀ tvs tenvC ps ts bindings, type_ps tvs tenvC ps ts bindings →
      ∀ tenv', tenv_val_exp_ok tenv' → tenv_val_exp_ok (bind_var_list tvs bindings tenv')) := by sorry

/- HOL4: (!tvs tenv p t bindings.
   type_p tvs tenv p t bindings ⇒
   ∀tenvV. type_p tvs (tenv with v := tenvV) p t bindings) ∧
 (!tvs tenv ps ts bindings.
   type_ps tvs tenv ps ts bindings ⇒
   ∀tenvV. type_ps tvs (tenv with v := tenvV) ps ts bindings) -/
theorem type_p_tenvV_indep0:
    (∀ tvs (tenv : type_env) p ty bindings, type_p tvs tenv p ty bindings →
      ∀ tenvV, type_p tvs { tenv with v := tenvV } p ty bindings) ∧
    (∀ tvs (tenv : type_env) ps ts bindings, type_ps tvs tenv ps ts bindings →
      ∀ tenvV, type_ps tvs { tenv with v := tenvV } ps ts bindings) := by sorry

/- HOL4: (!p tvs tenv t bindings tenvV.
  type_p tvs tenv p t bindings = type_p tvs (tenv with v := tenvV) p t bindings) ∧
 (!ps tvs tenv t bindings tenvV.
  type_ps tvs tenv ps t bindings = type_ps tvs (tenv with v := tenvV) ps t bindings) -/
theorem type_p_tenvV_indep:
    (∀ p tvs (tenv : type_env) ty bindings tenvV,
      type_p tvs tenv p ty bindings ↔ type_p tvs { tenv with v := tenvV } p ty bindings) ∧
    (∀ ps tvs (tenv : type_env) ts bindings tenvV,
      type_ps tvs tenv ps ts bindings ↔ type_ps tvs { tenv with v := tenvV } ps ts bindings) := by sorry

/- HOL4: !es ts tenv tenvE. type_es tenv tenvE es ts = LIST_REL (type_e tenv tenvE) es ts -/
theorem type_es_list_rel :
    ∀ es ts tenv tenvE, type_es tenv tenvE es ts ↔ LIST_REL (type_e tenv tenvE) es ts := by sorry

/- HOL4: ∀tenv tenvE es ts.
  type_es tenv tenvE es ts ⇒ (LENGTH es = LENGTH ts) -/
theorem type_es_length :
    ∀ tenv tenvE (es : List exp) (ts : List t), type_es tenv tenvE es ts → es.length = ts.length := by sorry

/- HOL4: !funs tenv tenvE env.
  type_funs tenv tenvE funs env ⇒
  MAP FST funs = MAP FST env -/
theorem type_funs_MAP_FST :
    ∀ (funs : List (varN × varN × exp)) tenv tenvE (env : List (varN × t)),
      type_funs tenv tenvE funs env → funs.map Prod.fst = env.map Prod.fst := by sorry

/- HOL4: !funs tenv env tvs bindings tenvE.
    type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs tenvE)) funs env ∧
    tenv_val_exp_ok tenvE
    ⇒
    tenv_val_exp_ok (bind_var_list tvs env tenvE) -/
theorem tenv_val_exp_ok_bvl_tvs :
    ∀ funs tenv env tvs bindings tenvE,
      type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs tenvE)) funs env ∧ tenv_val_exp_ok tenvE →
      tenv_val_exp_ok (bind_var_list tvs env tenvE) := by sorry

/- HOL4: !funs env tenv bindings tenv_val tenvE.
    type_funs tenv (bind_var_list 0 bindings tenvE) funs env ∧
    tenv_val_exp_ok tenvE
    ⇒
    tenv_val_exp_ok (bind_var_list 0 env tenvE) -/
theorem tenv_val_exp_ok_bvl_funs {α : Type u} [Nonempty α] :
    ∀ funs env tenv bindings (_ : α) tenvE,
      type_funs tenv (bind_var_list 0 bindings tenvE) funs env ∧ tenv_val_exp_ok tenvE →
      tenv_val_exp_ok (bind_var_list 0 env tenvE) := by sorry

/- HOL4: ∀tenvE. tenv_val_exp_ok tenvE ⇒
    tenv_val_exp_ok (tveMask hidden tenvE) -/
theorem tenv_val_exp_ok_tveMask (hidden : varN → Prop) :
    ∀ tenvE, tenv_val_exp_ok tenvE → tenv_val_exp_ok (tveMask hidden tenvE) := by sorry

/- HOL4: (!tenv tenvE e t.
   type_e tenv tenvE e t ⇒
   tenv_val_exp_ok tenvE ∧ tenv_val_ok tenv.v ⇒
   check_freevars (num_tvs tenvE) [] t) ∧
 (!tenv tenvE es ts.
   type_es tenv tenvE es ts ⇒
   tenv_val_exp_ok tenvE ∧ tenv_val_ok tenv.v ⇒
   EVERY (check_freevars (num_tvs tenvE) []) ts) ∧
 (!tenv tenvE funs env.
   type_funs tenv tenvE funs env ⇒
   tenv_val_exp_ok tenvE ∧ tenv_val_ok tenv.v ⇒
   EVERY (check_freevars (num_tvs tenvE) []) (MAP SND env)) -/
theorem type_e_freevars:
    (∀ (tenv : type_env) tenvE e ty, type_e tenv tenvE e ty →
      tenv_val_exp_ok tenvE ∧ tenv_val_ok tenv.v → check_freevars (num_tvs tenvE) [] ty) ∧
    (∀ (tenv : type_env) tenvE es ts, type_es tenv tenvE es ts →
      tenv_val_exp_ok tenvE ∧ tenv_val_ok tenv.v → EVERY (check_freevars (num_tvs tenvE) []) ts) ∧
    (∀ (tenv : type_env) tenvE funs (env : List (varN × t)), type_funs tenv tenvE funs env →
      tenv_val_exp_ok tenvE ∧ tenv_val_ok tenv.v →
      EVERY (check_freevars (num_tvs tenvE) []) (env.map Prod.snd)) := by sorry

/- HOL4: ∀tenvE1 tenvE2.
    tveMask hidden (db_merge tenvE1 tenvE2) =
    db_merge (tveMask hidden tenvE1) (tveMask hidden tenvE2) -/
theorem tveMask_db_merge (hidden : varN → Prop) :
    ∀ tenvE1 tenvE2, tveMask hidden (db_merge tenvE1 tenvE2) =
      db_merge (tveMask hidden tenvE1) (tveMask hidden tenvE2) := by sorry

/- HOL4: ∀tenvE.
    tveMask hidden (deBruijn_subst_tenvE targs tenvE) =
    deBruijn_subst_tenvE targs (tveMask hidden tenvE) -/
theorem tveMask_deBruijn_subst_tenvE (hidden : varN → Prop) (targs : List t) :
    ∀ tenvE, tveMask hidden (deBruijn_subst_tenvE targs tenvE) =
      deBruijn_subst_tenvE targs (tveMask hidden tenvE) := by sorry

/- HOL4: !tenv tenv'. tenv_ok tenv ∧ tenv_ok tenv' ⇒ tenv_ok (extend_dec_tenv tenv tenv') -/
theorem extend_dec_tenv_ok :
    ∀ tenv tenv', tenv_ok tenv ∧ tenv_ok tenv' → tenv_ok (extend_dec_tenv tenv tenv') := by sorry

/- HOL4: !tenv path opened.
    tenv_ok tenv ∧ open_tenv path tenv = SOME opened ⇒
    tenv_ok opened -/
theorem tenv_ok_open_tenv :
    ∀ tenv path opened, tenv_ok tenv ∧ open_tenv path tenv = some opened → tenv_ok opened := by sorry

/- HOL4: deBruijn_subst skip targs (t_of ty) = t_of ty -/
theorem deBruijn_subst_t_of (skip : Nat) (targs : List t) (ty : prim_type) : deBruijn_subst skip targs (t_of ty) = t_of ty := by sorry

/- HOL4: type_op op ts t ⇒
  type_op op (MAP (deBruijn_subst skip targs) ts)
    (deBruijn_subst skip targs t) -/
theorem type_op_subst (op : ast.op) (ts : List t) (ty : t) (skip : Nat) (targs : List t) :
    type_op op ts ty → type_op op (ts.map (deBruijn_subst skip targs)) (deBruijn_subst skip targs ty) := by sorry

/- HOL4: (∀n tenv sa t. type_shape n tenv sa t ⇒
     ∀inc tvs targs.
       tenv_abbrev_ok tenv.t ∧ tenv_ctor_ok tenv.c ∧
       n = inc + LENGTH targs ∧ EVERY (check_freevars tvs []) targs ⇒
       type_shape (inc + tvs) tenv sa
         (deBruijn_subst inc (MAP (deBruijn_inc 0 inc) targs) t)) ∧
  (∀n tenv sas ts. type_shapes n tenv sas ts ⇒
     ∀inc tvs targs.
       tenv_abbrev_ok tenv.t ∧ tenv_ctor_ok tenv.c ∧
       n = inc + LENGTH targs ∧ EVERY (check_freevars tvs []) targs ⇒
       type_shapes (inc + tvs) tenv sas
         (MAP (deBruijn_subst inc (MAP (deBruijn_inc 0 inc) targs)) ts)) -/
theorem type_shape_subst:
    (∀ n (tenv : type_env) sa ty, type_shape n tenv sa ty →
      ∀ inc tvs (targs : List t),
        tenv_abbrev_ok tenv.t ∧ tenv_ctor_ok tenv.c ∧ n = inc + targs.length ∧
          EVERY (check_freevars tvs []) targs →
        type_shape (inc + tvs) tenv sa (deBruijn_subst inc (targs.map (deBruijn_inc 0 inc)) ty)) ∧
    (∀ n (tenv : type_env) sas (ts : List t), type_shapes n tenv sas ts →
      ∀ inc tvs (targs : List t),
        tenv_abbrev_ok tenv.t ∧ tenv_ctor_ok tenv.c ∧ n = inc + targs.length ∧
          EVERY (check_freevars tvs []) targs →
        type_shapes (inc + tvs) tenv sas (ts.map (deBruijn_subst inc (targs.map (deBruijn_inc 0 inc))))) := by sorry

/- HOL4: (!tenv tenvE e t. type_e tenv tenvE e t ⇒
    !tenvE1 targs tvs targs' tenvE2.
      num_tvs tenvE2 = 0 ∧
      tenv_abbrev_ok tenv.t ∧
      tenv_ctor_ok tenv.c ∧
      tenv_val_ok tenv.v ∧
      tenv_val_exp_ok tenvE ∧
      EVERY (check_freevars tvs []) targs ∧
      tenvE = db_merge tenvE1 (bind_tvar (LENGTH targs) tenvE2) ∧
      targs' = MAP (deBruijn_inc 0 (num_tvs tenvE1)) targs
      ⇒
      type_e tenv (db_merge (deBruijn_subst_tenvE targs tenvE1) (bind_tvar tvs tenvE2))
                   e
                   (deBruijn_subst (num_tvs tenvE1) targs' t)) ∧
 (!tenv tenvE es ts. type_es tenv tenvE es ts ⇒
    !tenvE1 targs tvs targs' tenvE2.
      num_tvs tenvE2 = 0 ∧
      tenv_abbrev_ok tenv.t ∧
      tenv_ctor_ok tenv.c ∧
      tenv_val_ok tenv.v ∧
      tenv_val_exp_ok tenvE ∧
      EVERY (check_freevars tvs []) targs ∧
      tenvE = db_merge tenvE1 (bind_tvar (LENGTH targs) tenvE2) ∧
      targs' = MAP (deBruijn_inc 0 (num_tvs tenvE1)) targs
      ⇒
      type_es tenv (db_merge (deBruijn_subst_tenvE targs tenvE1) (bind_tvar tvs tenvE2))
                  es
                  (MAP (deBruijn_subst (num_tvs tenvE1) targs') ts)) ∧
 (!tenv tenvE funs env. type_funs tenv tenvE funs env ⇒
    !tenvE1 targs tvs targs' tenvE2.
      num_tvs tenvE2 = 0 ∧
      tenv_abbrev_ok tenv.t ∧
      tenv_ctor_ok tenv.c ∧
      tenv_val_ok tenv.v ∧
      tenv_val_exp_ok tenvE ∧
      EVERY (check_freevars tvs []) targs ∧
      tenvE = db_merge tenvE1 (bind_tvar (LENGTH targs) tenvE2) ∧
      targs' = MAP (deBruijn_inc 0 (num_tvs tenvE1)) targs
      ⇒
      type_funs tenv (db_merge (deBruijn_subst_tenvE targs tenvE1) (bind_tvar tvs tenvE2))
                      funs
                      (MAP (\(x,t). (x, deBruijn_subst (num_tvs tenvE1) targs' t)) env)) -/
theorem type_e_subst:
    (∀ (tenv : type_env) tenvE e ty, type_e tenv tenvE e ty →
      ∀ tenvE1 (targs : List t) tvs targs' tenvE2,
        num_tvs tenvE2 = 0 ∧ tenv_abbrev_ok tenv.t ∧ tenv_ctor_ok tenv.c ∧
          tenv_val_ok tenv.v ∧ tenv_val_exp_ok tenvE ∧ EVERY (check_freevars tvs []) targs ∧
          tenvE = db_merge tenvE1 (bind_tvar targs.length tenvE2) ∧
          targs' = targs.map (deBruijn_inc 0 (num_tvs tenvE1)) →
        type_e tenv (db_merge (deBruijn_subst_tenvE targs tenvE1) (bind_tvar tvs tenvE2))
          e (deBruijn_subst (num_tvs tenvE1) targs' ty)) ∧
    (∀ (tenv : type_env) tenvE es (ts : List t), type_es tenv tenvE es ts →
      ∀ tenvE1 (targs : List t) tvs targs' tenvE2,
        num_tvs tenvE2 = 0 ∧ tenv_abbrev_ok tenv.t ∧ tenv_ctor_ok tenv.c ∧
          tenv_val_ok tenv.v ∧ tenv_val_exp_ok tenvE ∧ EVERY (check_freevars tvs []) targs ∧
          tenvE = db_merge tenvE1 (bind_tvar targs.length tenvE2) ∧
          targs' = targs.map (deBruijn_inc 0 (num_tvs tenvE1)) →
        type_es tenv (db_merge (deBruijn_subst_tenvE targs tenvE1) (bind_tvar tvs tenvE2))
          es (ts.map (deBruijn_subst (num_tvs tenvE1) targs'))) ∧
    (∀ (tenv : type_env) tenvE funs (env : List (varN × t)), type_funs tenv tenvE funs env →
      ∀ tenvE1 (targs : List t) tvs targs' tenvE2,
        num_tvs tenvE2 = 0 ∧ tenv_abbrev_ok tenv.t ∧ tenv_ctor_ok tenv.c ∧
          tenv_val_ok tenv.v ∧ tenv_val_exp_ok tenvE ∧ EVERY (check_freevars tvs []) targs ∧
          tenvE = db_merge tenvE1 (bind_tvar targs.length tenvE2) ∧
          targs' = targs.map (deBruijn_inc 0 (num_tvs tenvE1)) →
        type_funs tenv (db_merge (deBruijn_subst_tenvE targs tenvE1) (bind_tvar tvs tenvE2))
          funs (env.map (fun (x, ty) => (x, deBruijn_subst (num_tvs tenvE1) targs' ty)))) := by sorry

/- HOL4: ∀tenv tenvE funs bindings tvs t n.
    type_funs tenv tenvE funs bindings ∧
    ALOOKUP bindings n = SOME t
    ⇒
    ∃t1 t2. (t = Tfn t1 t2) ∧ check_freevars (num_tvs tenvE) [] (Tfn t1 t2) -/
theorem type_funs_Tfn {α : Type u} [Nonempty α] :
    ∀ tenv tenvE funs bindings (_ : α) ty n,
      type_funs tenv tenvE funs bindings ∧ alist.ALOOKUP bindings n = some ty →
      ∃ t1 t2, ty = Tfn t1 t2 ∧ check_freevars (num_tvs tenvE) [] (Tfn t1 t2) := by sorry

/- HOL4: ∀fn tenvE funs bindings n e tenv.
  MEM (fn,n,e) funs ∧
  type_funs tenv tenvE funs bindings
  ⇒
  (∃t. ALOOKUP bindings fn = SOME t) -/
theorem type_funs_lookup :
    ∀ fn tenvE (funs : List (varN × varN × exp)) bindings n e tenv,
      (fn, n, e) ∈ funs ∧ type_funs tenv tenvE funs bindings →
      ∃ ty, alist.ALOOKUP bindings fn = some ty := by sorry

/- HOL4: ∀fn env funs bindings e tenv tenvE t.
  ALOOKUP bindings fn = SOME t ∧
  type_funs tenv tenvE funs bindings
  ⇒
  (∃n e. find_recfun fn funs = SOME (n,e)) -/
theorem type_funs_find_recfun {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
    ∀ fn (_ : α) funs bindings (_ : β) tenv tenvE ty,
      alist.ALOOKUP bindings fn = some ty ∧ type_funs tenv tenvE funs bindings →
      ∃ n e, find_recfun fn funs = some (n, e) := by sorry

/- HOL4: ∀fn funs n e tenv tenvE bindings tvs t1 t2.
    find_recfun fn funs = SOME (n,e) ∧
    type_funs tenv tenvE funs bindings ∧
    ALOOKUP bindings fn = SOME (Tfn t1 t2)
    ⇒
    type_e tenv (Bind_name n 0 t1 tenvE) e t2 ∧
    check_freevars (num_tvs tenvE) [] (Tfn t1 t2) -/
theorem type_recfun_lookup {α : Type u} [Nonempty α] :
    ∀ fn funs n e tenv tenvE bindings (_ : α) t1 t2,
      find_recfun fn funs = some (n, e) ∧ type_funs tenv tenvE funs bindings ∧
        alist.ALOOKUP bindings fn = some (Tfn t1 t2) →
      type_e tenv (.Bind_name n 0 t1 tenvE) e t2 ∧ check_freevars (num_tvs tenvE) [] (Tfn t1 t2) := by sorry

/- HOL4: ∀tenv tenvE funs bindings .
  type_funs tenv tenvE funs bindings
  ⇒
  ALL_DISTINCT (MAP (λ(x,y,z). x) funs) -/
theorem type_funs_distinct :
    ∀ tenv tenvE (funs : List (varN × varN × exp)) bindings,
      type_funs tenv tenvE funs bindings → (funs.map (fun (x, _, _) => x)).Nodup := by sorry

/- HOL4: !funs env tenv tenvE tvs bindings.
    num_tvs tenvE = 0 ∧
    type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs tenvE)) funs env
    ⇒
    tenv_val_exp_ok (bind_var_list tvs env Empty) -/
theorem type_funs_tenv_exp_ok :
    ∀ funs env tenv tenvE tvs bindings,
      num_tvs tenvE = 0 ∧ type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs tenvE)) funs env →
      tenv_val_exp_ok (bind_var_list tvs env .Empty) := by sorry

/- HOL4: ∀tenv tenvE e t targs tvs targs'.
  type_e tenv (Bind_name x 0 t1 (bind_tvar (LENGTH targs) tenvE)) e t ∧
  num_tvs tenvE = 0 ∧
  tenv_abbrev_ok tenv.t ∧
  tenv_ctor_ok tenv.c ∧
  tenv_val_ok tenv.v ∧
  tenv_val_exp_ok (bind_tvar (LENGTH targs) tenvE) ∧
  EVERY (check_freevars tvs []) targs ∧
  check_freevars (LENGTH targs) [] t1
  ⇒
  type_e tenv (Bind_name x 0 (deBruijn_subst 0 targs t1) (bind_tvar tvs tenvE)) e (deBruijn_subst 0 targs t) -/
theorem type_e_subst_lem {α : Type u} [Nonempty α] (x : varN) (t1 : t) :
    ∀ (tenv : type_env) tenvE e ty (targs : List t) tvs (_ : α),
      type_e tenv (.Bind_name x 0 t1 (bind_tvar targs.length tenvE)) e ty ∧
        num_tvs tenvE = 0 ∧ tenv_abbrev_ok tenv.t ∧ tenv_ctor_ok tenv.c ∧ tenv_val_ok tenv.v ∧
        tenv_val_exp_ok (bind_tvar targs.length tenvE) ∧
        EVERY (check_freevars tvs []) targs ∧ check_freevars targs.length [] t1 →
      type_e tenv (.Bind_name x 0 (deBruijn_subst 0 targs t1) (bind_tvar tvs tenvE))
        e (deBruijn_subst 0 targs ty) := by sorry

/- HOL4: !tenvT next tds ids stamp x.
    MEM (stamp,x) (type_def_to_ctMap tenvT next tds ids) ∧
    LENGTH tds = LENGTH ids
    ⇒
    ?cn i pos. stamp = TypeStamp cn i pos ∧ next ≤ i ∧ i < next + LENGTH tds -/
theorem mem_type_def_to_ctMap {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ] :
    ∀ tenvT next (tds : List (α × β × List (conN × List ast_t))) (ids : List γ) s x,
      (s, x) ∈ type_def_to_ctMap tenvT next tds ids ∧ tds.length = ids.length →
      ∃ cn i pos, s = .TypeStamp cn i pos ∧ next ≤ i ∧ i < next + tds.length := by sorry

/- HOL4: (?x. y = f x ∧ x ∈ FRANGE g) ⇒ y ∈ FRANGE (f o_f g) -/
theorem o_f_FRANGE2 {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ]
    (f : β → γ) (g : fmap α β) (y : γ) :
    (∃ x, y = f x ∧ x ∈ FRANGE g) → y ∈ FRANGE (o_f f g) := by sorry

/- HOL4: !ctMap1 ctMap2.
    DISJOINT (FRANGE ((SND o SND) o_f ctMap1)) (FRANGE ((SND o SND) o_f ctMap2)) ∧
    ctMap_ok ctMap1 ∧ ctMap_ok ctMap2 ⇒
    ctMap_ok (FUNION ctMap1 ctMap2) -/
theorem ctMap_ok_merge_imp :
    ∀ ctMap1 ctMap2,
      DISJOINT (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap1))
        (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap2)) ∧
        ctMap_ok ctMap1 ∧ ctMap_ok ctMap2 → ctMap_ok (FUNION ctMap1 ctMap2) := by sorry

/- HOL4: !ctMap cn tvs ts ti tn.
  ctMap_ok ctMap ∧ (FLOOKUP ctMap tn = SOME (tvs,ts,ti))
  ⇒
  EVERY (check_freevars 0 tvs) ts -/
theorem ctMap_ok_lookup {α : Type u} [Nonempty α] :
    ∀ m (_ : α) tvs ts ti tn, ctMap_ok m ∧ FLOOKUP m tn = some (tvs, ts, ti) →
      EVERY (check_freevars 0 tvs) ts := by sorry

/- HOL4: !tenvT next tds tids.
    ALOOKUP (type_def_to_ctMap tenvT next tds tids) k = SOME x ∧
    LENGTH tds = LENGTH tids
    ⇒
    MEM (SND (SND x)) tids -/
theorem type_def_to_ctMap_mem {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ]
    (k : stamp) (x : α × List t × γ) :
    ∀ tenvT next (tds : List (α × β × List (conN × List ast_t))) (tids : List γ),
      alist.ALOOKUP (type_def_to_ctMap tenvT next tds tids) k = some x ∧ tds.length = tids.length →
      x.2.2 ∈ tids := by sorry

/- HOL4: LENGTH tds = LENGTH tids /\
  ctMap SUBMAP
    (FUNION (FEMPTY |++ REVERSE (type_def_to_ctMap tenvT next tds tids)) ctMap)
  ==>
  preserves_datatype_signatures (set tids) ctMap
    (FUNION (FEMPTY |++ REVERSE (type_def_to_ctMap tenvT next tds tids)) ctMap) -/
theorem type_def_to_ctMap_preserves {α : Type u} [Nonempty α] (tds : List (List tvarN × α × List (conN × List ast_t)))
    (tids : List type_ident) (m : ctMap) (tenvT : tenv_abbrev) (next : Nat) :
    tds.length = tids.length ∧
      SUBMAP m (FUNION (FUPDATE_LIST FEMPTY (type_def_to_ctMap tenvT next tds tids).reverse) m) →
    preserves_datatype_signatures (list.set tids) m
      (FUNION (FUPDATE_LIST FEMPTY (type_def_to_ctMap tenvT next tds tids).reverse) m) := by sorry

/- HOL4: DISJOINT (set tids) (FRANGE ((SND o SND) o_f ctMap)) /\
  MEM ti tids ==>
  datatype_signature
    (FUNION (FEMPTY |++ REVERSE (type_def_to_ctMap tenvT next tds tids)) ctMap)
    ti =
  datatype_signature (FEMPTY |++ REVERSE (type_def_to_ctMap tenvT next tds tids)) ti -/
theorem type_def_to_ctMap_new_signature {α : Type u} [Nonempty α] (tds : List (List tvarN × α × List (conN × List ast_t)))
    (tids : List type_ident) (m : ctMap) (tenvT : tenv_abbrev) (next : Nat) (ti : type_ident) :
    DISJOINT (list.set tids) (FRANGE (o_f (Prod.snd ∘ Prod.snd) m)) ∧ ti ∈ tids →
    datatype_signature (FUNION (FUPDATE_LIST FEMPTY (type_def_to_ctMap tenvT next tds tids).reverse) m) ti =
      datatype_signature (FUPDATE_LIST FEMPTY (type_def_to_ctMap tenvT next tds tids).reverse) ti := by sorry

/- HOL4: !m a1 a2. m |++ a1 |++ a2 = FEMPTY |++ a2 ⊌ (m |++ a1) -/
theorem fupdate2_union {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
    ∀ (m : fmap α β) a1 a2, FUPDATE_LIST (FUPDATE_LIST m a1) a2 =
      FUNION (FUPDATE_LIST FEMPTY a2) (FUPDATE_LIST m a1) := by sorry

/- HOL4: !tenvT next tds tids.
    ALL_DISTINCT tids ∧
    DISJOINT (set tids) (set prim_type_nums) ∧
    LENGTH tds = LENGTH tids ∧
    check_ctor_tenv tenvT tds ∧
    tenv_abbrev_ok tenvT
    ⇒
    ctMap_ok
      (FEMPTY |++
        REVERSE (type_def_to_ctMap tenvT next tds tids)) -/
theorem ctMap_ok_type_defs :
    ∀ tenvT (tds : type_def) (tids : List type_ident) next,
      tids.Nodup ∧ DISJOINT (list.set tids) (list.set prim_type_nums) ∧
        tds.length = tids.length ∧ check_ctor_tenv tenvT tds ∧ tenv_abbrev_ok tenvT →
      ctMap_ok (FUPDATE_LIST FEMPTY (type_def_to_ctMap tenvT next tds tids).reverse) := by sorry

/- HOL4: !l v. ALL_DISTINCT (MAP (\(x,y). x) l) ⇒ ALL_DISTINCT (MAP (\(x,y). (x, v)) l) -/
theorem all_distinct_map_fst_lemma {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ] :
    ∀ (l : List (α × β)) (v : γ), (l.map (fun (x, _) => x)).Nodup → (l.map (fun (x, _) => (x, v))).Nodup := by sorry

/- HOL4: ∀tenvT1 env tenvT2.
   EVERY (λ(cn,ts). EVERY (check_type_names tenvT1) ts ⇒
                    EVERY (check_type_names tenvT2) ts)
         (FLAT (MAP (SND o SND) env)) ∧
   check_ctor_tenv tenvT1 env ⇒
   check_ctor_tenv tenvT2 env -/
theorem check_ctor_tenv_change_tenvT :
    ∀ tenvT1 (env : type_def) tenvT2,
      EVERY (fun (_, ts) => EVERY (check_type_names tenvT1) ts → EVERY (check_type_names tenvT2) ts)
        (env.map (Prod.snd ∘ Prod.snd) |>.flatten) ∧ check_ctor_tenv tenvT1 env →
      check_ctor_tenv tenvT2 env := by sorry

/- HOL4: ∀tenvT tds.
     check_ctor_tenv tenvT tds ⇔
     EVERY check_dup_ctors tds ∧
     EVERY (ALL_DISTINCT o FST) tds ∧
     EVERY (λ(tvs,tn,ctors).
       EVERY (λ(cn,ts). EVERY (check_freevars_ast tvs) ts ∧
                        EVERY (check_type_names tenvT) ts) ctors) tds ∧
    ALL_DISTINCT (MAP (FST o SND) tds) -/
theorem check_ctor_tenv_EVERY :
    ∀ tenvT (tds : type_def), check_ctor_tenv tenvT tds ↔
      EVERY check_dup_ctors tds ∧ EVERY (List.Nodup ∘ Prod.fst) tds ∧
      EVERY (fun (tvs, _, ctors) =>
        EVERY (fun (_, ts) => EVERY (check_freevars_ast tvs) ts ∧ EVERY (check_type_names tenvT) ts) ctors) tds ∧
      (tds.map (Prod.fst ∘ Prod.snd)).Nodup := by sorry

/- HOL4: !tenvE tenvV n tvs t tvs2.
    check_freevars tvs2 [] t ∧
    tveLookup n tvs tenvE = SOME (tvs2,t) ⇒
    nsLookup (add_tenvE tenvE tenvV) (Short n) = SOME (tvs2,t) -/
theorem nsLookup_add_tenvE1 {μ : Type} [Nonempty μ] :
    ∀ tenvE (tenvV : «namespace».«namespace» μ varN (Nat × t)) n tvs ty tvs2,
      check_freevars tvs2 [] ty ∧ tveLookup n tvs tenvE = some (tvs2, ty) →
      nsLookup (nsBindList (namespace_CASE (add_tenvE tenvE nsEmpty) (fun xs _ => xs)) tenvV)
        (.Short n) = some (tvs2, ty) := by sorry

/- HOL4: !tenvE tenvV n tvs t tvs2.
    tveLookup n tvs tenvE = NONE ∧
    nsLookup tenvV (Short n) = SOME (tvs2,t) ⇒
    nsLookup (add_tenvE tenvE tenvV) (Short n) = SOME (tvs2,t) -/
theorem nsLookup_add_tenvE2 {μ : Type} [Nonempty μ] :
    ∀ tenvE (tenvV : «namespace».«namespace» μ varN (Nat × t)) n tvs ty tvs2,
      tveLookup n tvs tenvE = none ∧ nsLookup tenvV (.Short n) = some (tvs2, ty) →
      nsLookup (nsBindList (namespace_CASE (add_tenvE tenvE nsEmpty) (fun xs _ => xs)) tenvV)
        (.Short n) = some (tvs2, ty) := by sorry

/- HOL4: !tenvE tenvV n t tvs2 mn.
    nsLookup tenvV (Long mn n) = SOME (tvs2,t) ⇒
    nsLookup (add_tenvE tenvE tenvV) (Long mn n) = SOME (tvs2,t) -/
theorem nsLookup_add_tenvE3 {μ : Type} [Nonempty μ] :
    ∀ tenvE (tenvV : «namespace».«namespace» μ varN (Nat × t)) n ty tvs2 mn,
      nsLookup tenvV (.Long mn n) = some (tvs2, ty) →
      nsLookup (nsBindList (namespace_CASE (add_tenvE tenvE nsEmpty) (fun xs _ => xs)) tenvV)
        (.Long mn n) = some (tvs2, ty) := by sorry

/- HOL4: !tenvE tenvV.
    num_tvs tenvE = 0 ∧
    tenv_val_exp_ok tenvE ∧
    tenv_val_ok tenvV
    ⇒
    tenv_val_ok (add_tenvE tenvE tenvV) -/
theorem tenv_val_ok_add_tenvE {μ : Type} [Nonempty μ] :
    ∀ tenvE (tenvV : «namespace».«namespace» μ varN (Nat × t)),
      num_tvs tenvE = 0 ∧ tenv_val_exp_ok tenvE ∧
        nsAll (fun _ (tvs, ty) => check_freevars tvs [] ty) tenvV →
      nsAll (fun _ (tvs, ty) => check_freevars tvs [] ty)
        (nsBindList (namespace_CASE (add_tenvE tenvE nsEmpty) (fun xs _ => xs)) tenvV) := by sorry

/- HOL4: !tenvE tenvV. nsAppend (add_tenvE tenvE nsEmpty) tenvV = add_tenvE tenvE tenvV -/
theorem add_tenvE_nsAppend {μ : Type} [Nonempty μ] :
    ∀ tenvE (tenvV : «namespace».«namespace» μ varN (Nat × t)),
      let bindings := namespace_CASE (add_tenvE tenvE nsEmpty) (fun xs _ => xs)
      nsAppend (alist_to_ns bindings) tenvV = nsBindList bindings tenvV := by sorry

/- HOL4: !n bindings tenvE tenvV.
    add_tenvE (bind_var_list n bindings tenvE) tenvV =
    nsBindList (MAP (\(x,t). (x, (n, t))) bindings) (add_tenvE tenvE tenvV) -/
theorem add_tenvE_bvl {μ : Type} [Nonempty μ] :
    ∀ n (bindings : List (varN × t)) tenvE (tenvV : «namespace».«namespace» μ varN (Nat × t)),
      nsBindList (namespace_CASE (add_tenvE (bind_var_list n bindings tenvE) nsEmpty) (fun xs _ => xs)) tenvV =
      nsBindList (bindings.map (fun (x, ty) => (x, n, ty)))
        (nsBindList (namespace_CASE (add_tenvE tenvE nsEmpty) (fun xs _ => xs)) tenvV) := by sorry

/- HOL4: !tvs tenvC tenvS v t. type_v tvs tenvC tenvS v t ⇒ check_freevars tvs [] t -/
theorem type_v_freevars :
    ∀ tvs tenvC tenvS v ty, type_v tenvC tenvS tvs v ty → check_freevars tvs [] ty := by sorry

/- HOL4: (\(x,y). P x y) = (\xy. P (FST xy) (SND xy)) -/
theorem remove_lambda_prod {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ] (P : α → β → γ) :
    (fun (x, y) => P x y) = (fun xy : α × β => P xy.1 xy.2) := by sorry

/- HOL4: !tvs ctMap tenvS v t.
     type_v tvs ctMap tenvS v t ⇒
     tvs = LENGTH targs ∧
     ctMap_ok ctMap ∧
     EVERY (check_freevars tvs' []) targs ∧
     check_freevars (LENGTH targs) [] t
     ⇒
     type_v tvs' ctMap tenvS v (deBruijn_subst 0 targs t) -/
theorem type_subst (targs : List t) (tvs' : Nat) :
    ∀ tvs m tenvS v ty, type_v m tenvS tvs v ty →
      tvs = targs.length ∧ ctMap_ok m ∧ EVERY (check_freevars tvs' []) targs ∧
        check_freevars targs.length [] ty →
      type_v m tenvS tvs' v (deBruijn_subst 0 targs ty) := by sorry

/- HOL4: !tenvT tds tis.
 LENGTH tds = LENGTH tis ∧
 check_ctor_tenv tenvT tds ∧
 tenv_abbrev_ok tenvT
 ⇒
 tenv_ctor_ok (build_ctor_tenv tenvT tds tis) -/
theorem check_ctor_tenv_ok {μ : Type} {α : Type} [Nonempty μ] [Nonempty α] :
    ∀ tenvT (tds : type_def) (tis : List α),
      tds.length = tis.length ∧ check_ctor_tenv tenvT tds ∧ tenv_abbrev_ok tenvT →
      let built : «namespace».«namespace» μ conN (List tvarN × List t × α) :=
        (tds.zip tis).foldr (fun ((tvs, _, ctors), ti) env =>
          nsAppend env (alist_to_ns ((ctors.map (fun (cn, ts) =>
            (cn, tvs, ts.map (type_name_subst tenvT), ti))).reverse))) nsEmpty
      nsAll (fun _ (tvs, ts, _) => EVERY (check_freevars 0 tvs) ts) built := by sorry

/- HOL4: ∀ga g h tenvT tds ids.
  LENGTH tds = LENGTH ids
  ∧ (∀x. MEM x (MAP SND (FLAT (MAP (SND o SND) tds))) ⇒
         MAP (type_name_subst tenvT) (ga x) = (g (MAP (type_name_subst tenvT) x)))
  ⇒
  nsMap (λ(tvs,ts,tid). (tvs, g ts, h tid)) (build_ctor_tenv tenvT tds ids) =
  build_ctor_tenv tenvT (MAP (I ## I ## MAP (I ## ga)) tds) (MAP h ids) -/
theorem nsMap_build_ctor_tenv {α : Type} {β : Type} {γ : Type} {δ : Type} {ε : Type} {μ : Type}
    [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] [Nonempty μ] :
    ∀ (ga : List ast_t → List ast_t) (g : List t → List t) (h : δ → ε)
      (tenvT : tenv_abbrev) (tds : List (α × β × List (γ × List ast_t))) (ids : List δ),
      tds.length = ids.length ∧
        (∀ xs, xs ∈ ((tds.map (Prod.snd ∘ Prod.snd)).flatten.map Prod.snd) →
          (ga xs).map (type_name_subst tenvT) = g (xs.map (type_name_subst tenvT))) →
      let before : «namespace».«namespace» μ γ (α × List t × δ) :=
        (tds.zip ids).foldr (fun ((tvs, _, ctors), ti) env =>
          nsAppend env (alist_to_ns ((ctors.map (fun (cn, ts) =>
            (cn, tvs, ts.map (type_name_subst tenvT), ti))).reverse))) nsEmpty
      let mapped := tds.map (Prod.map _root_.id (Prod.map _root_.id (List.map (Prod.map _root_.id ga))))
      let after : «namespace».«namespace» μ γ (α × List t × ε) :=
        (mapped.zip (ids.map h)).foldr (fun ((tvs, _, ctors), ti) env =>
          nsAppend env (alist_to_ns ((ctors.map (fun (cn, ts) =>
            (cn, tvs, ts.map (type_name_subst tenvT), ti))).reverse))) nsEmpty
      nsMap (fun (tvs, ts, tid) => (tvs, g ts, h tid)) before = after := by sorry

/- HOL4: (!check tenv d tdecs new_tenv.
  type_d check tenv d tdecs new_tenv
  ⇒
  type_d F tenv d tdecs new_tenv) ∧
 (!check tenv d tdecs new_tenv.
  type_ds check tenv d tdecs new_tenv
  ⇒
  type_ds F tenv d tdecs new_tenv) -/
theorem type_d_check_uniq:
    (∀ check tenv d tdecs new_tenv, type_d check tenv d tdecs new_tenv →
      type_d False tenv d tdecs new_tenv) ∧
    (∀ check tenv d tdecs new_tenv, type_ds check tenv d tdecs new_tenv →
      type_ds False tenv d tdecs new_tenv) := by sorry

/- HOL4: (∀check tenv d tdecs tenv'.
   type_d check tenv d tdecs tenv' ⇒
   tenv_ok tenv
   ⇒
   tenv_ok tenv') ∧
  (∀check tenv d tdecs tenv'.
   type_ds check tenv d tdecs tenv' ⇒
   tenv_ok tenv
   ⇒
   tenv_ok tenv') -/
theorem type_d_tenv_ok_helper:
    (∀ check tenv d tdecs tenv', type_d check tenv d tdecs tenv' → tenv_ok tenv → tenv_ok tenv') ∧
    (∀ check tenv d tdecs tenv', type_ds check tenv d tdecs tenv' → tenv_ok tenv → tenv_ok tenv') := by sorry

/- HOL4: ∀check tenv d tdecs tenv'.
   type_d check tenv d tdecs tenv' ∧
   tenv_ok tenv
   ⇒
   tenv_ok (extend_dec_tenv tenv' tenv) -/
theorem type_d_tenv_ok :
    ∀ check tenv d tdecs tenv', type_d check tenv d tdecs tenv' ∧ tenv_ok tenv →
      tenv_ok (extend_dec_tenv tenv' tenv) := by sorry

/- HOL4: !check tenv decls r.
  type_ds check tenv [] decls r ⇔
  decls = {} ∧ r = <| v := nsEmpty; c:= nsEmpty; t := nsEmpty |> -/
theorem type_ds_empty :
    ∀ check tenv decls r, type_ds check tenv [] decls r ↔
      decls = ∅ ∧ r = { v := nsEmpty, c := nsEmpty, t := nsEmpty } := by sorry

/- HOL4: !check tenv d decls r.
  type_ds check tenv [d] decls r ⇔ type_d check tenv d decls r -/
theorem type_ds_sing :
    ∀ check tenv d decls r, type_ds check tenv [d] decls r ↔ type_d check tenv d decls r := by sorry

end typeSysProps
