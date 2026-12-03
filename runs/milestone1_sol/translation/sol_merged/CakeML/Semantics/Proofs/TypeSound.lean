import CakeML.Semantics.Semantics
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.Proofs.Weakening
import CakeML.Semantics.Proofs.PrimSemEnv

namespace typeSound

open finite_map

/- HOL4: Definition store_type_extension_def:
  store_type_extension tenvS1 tenvS2 =
  ?tenvS'. (tenvS2 = FUNION tenvS' tenvS1) ∧
           (!l. (FLOOKUP tenvS' l = NONE) ∨ (FLOOKUP tenvS1 l = NONE))
End -/
def store_type_extension (s₁ s₂ : fmap α β) : Prop :=
  ∃ extra, s₂ = FUNION extra s₁ ∧ (∀ l, FLOOKUP extra l = none ∨ FLOOKUP s₁ l = none)

open ast semanticPrimitives typeSystem typeSoundInvariants weakening typeSysProps pred_set
open «namespace» (nsLookup nsLookupMod nsOpen nsBind nsAppend nsAll2 nsLift nsEmpty alist_to_ns)

/- HOL4: !R l1 l2. LIST_REL (LIST_REL R) l1 l2 ⇒ LIST_REL R (FLAT l1) (FLAT l2) -/
theorem list_rel_flat (R : α → β → Prop) (l1 : List (List α)) (l2 : List (List β)) :
    list.LIST_REL (list.LIST_REL R) l1 l2 → list.LIST_REL R l1.flatten l2.flatten := by sorry

/- HOL4: (\ (x,y,z). x) = FST -/
theorem fst_triple :
    (fun ((x, _, _) : α × β × γ) => x) = Prod.fst := by sorry

/- HOL4: !s1 s2 f. DISJOINT (IMAGE f s1) (IMAGE f s2) ⇒ DISJOINT s1 s2 -/
theorem disjoint_image (s1 s2 : Set α) (f : α → β) :
    DISJOINT (IMAGE f s1) (IMAGE f s2) → DISJOINT s1 s2 := by sorry

/- HOL4: !l. LENGTH l = 1 ⇔ ?x. l = [x] -/
theorem sing_list (l : List α) : l.length = 1 ↔ ∃ x, l = [x] := by sorry

/- HOL4: EVERY (\x. f x y) l = LIST_REL (\x y. f x y) l (REPLICATE (LENGTH l) y) -/
theorem EVERY_LIST_REL_local (f : α → β → Prop) (y : β) (l : List α) :
    list.EVERY (fun x => f x y) l ↔ list.LIST_REL (fun x y => f x y) l (List.replicate l.length y) := by sorry

/- HOL4: !tenv x. tenv with v := tenv.v = tenv -/
theorem v_unchanged (tenv : type_env) (_ : α) : {tenv with v := tenv.v} = tenv := by sorry

/- HOL4: check_dup_ctors (tvs,tn,condefs) = ALL_DISTINCT (MAP FST condefs) -/
theorem check_dup_ctors_thm (tvs : List tvarN) (tn : typeN) (condefs : List (conN × List ast_t)) :
    check_dup_ctors (tvs, tn, condefs) ↔ (condefs.map Prod.fst).Nodup := by sorry

/- HOL4: (type_v tvs ctMap tenvS v Tint ∧ ctMap_ok ctMap ⇒ (∃n. v = Litv (IntLit n))) ∧
  (type_v tvs ctMap tenvS v Tchar ∧ ctMap_ok ctMap ⇒ (∃c. v = Litv (Char c))) ∧
  (type_v tvs ctMap tenvS v Tstring ∧ ctMap_ok ctMap ⇒ (∃s. v = Litv (StrLit s))) ∧
  (type_v tvs ctMap tenvS v Tword8 ∧ ctMap_ok ctMap ⇒ (∃n. v = Litv (Word8 n))) ∧
  (type_v tvs ctMap tenvS v Tword64 ∧ ctMap_ok ctMap ⇒ (∃n. v = Litv (Word64 n))) /\
  (type_v tvs ctMap tenvS v Tdouble /\ ctMap_ok ctMap ==> ∃n. v = Litv (Float64 n)) ∧
  (type_v tvs ctMap tenvS v (Ttup ts) ∧ ctMap_ok ctMap ⇒
   (∃vs. v = Conv NONE vs ∧ LENGTH ts = LENGTH vs)) ∧
  (type_v tvs ctMap tenvS v (Tfn t1 t2) ∧ ctMap_ok ctMap ⇒
   (∃env n e. v = Closure env n e) ∨
   (∃env funs n. v = Recclosure env funs n)) ∧
  (type_v tvs ctMap tenvS v (Tref t1) ∧ ctMap_ok ctMap ∧ type_s ctMap envS tenvS ⇒
   (∃n v2. v = Loc T n ∧ store_lookup n envS = SOME (Refv v2) ∧
           type_v 0 ctMap tenvS v2 t1)) ∧
  (type_v tvs ctMap tenvS v Tword8array ∧ ctMap_ok ctMap ∧ type_s ctMap envS tenvS ⇒
   (∃n ws. v = Loc T n ∧ store_lookup n envS = SOME (W8array ws) ∧
           FLOOKUP tenvS n = SOME W8array_t)) ∧
  (type_v tvs ctMap tenvS v (Tarray t) ∧ ctMap_ok ctMap ∧ type_s ctMap envS tenvS ⇒
   (∃n vs. v = Loc T n ∧ store_lookup n envS = SOME (Varray vs) ∧
           EVERY (\v. type_v 0 ctMap tenvS v t) vs ∧
           FLOOKUP tenvS n = SOME (Varray_t t))) ∧
  (type_v tvs ctMap tenvS v (Tvector t) ∧ ctMap_ok ctMap ⇒
   (?vs. v = Vectorv vs ∧ EVERY (\v. type_v tvs ctMap tenvS v t) vs)) -/
theorem prim_canonical_values_thm (m : ctMap) (x : v) :
    (type_v m tenvS tvs x Tint ∧ ctMap_ok m → ∃ n, x = .Litv (.IntLit n)) ∧
    (type_v m tenvS tvs x Tchar ∧ ctMap_ok m → ∃ c, x = .Litv (.Char c)) ∧
    (type_v m tenvS tvs x Tstring ∧ ctMap_ok m → ∃ s, x = .Litv (.StrLit s)) ∧
    (type_v m tenvS tvs x Tword8 ∧ ctMap_ok m → ∃ n, x = .Litv (.Word8 n)) ∧
    (type_v m tenvS tvs x Tword64 ∧ ctMap_ok m → ∃ n, x = .Litv (.Word64 n)) ∧
    (type_v m tenvS tvs x Tdouble ∧ ctMap_ok m → ∃ n, x = .Litv (.Float64 n)) ∧
    (type_v m tenvS tvs x (Ttup ts) ∧ ctMap_ok m →
      ∃ vs, x = .Conv none vs ∧ ts.length = vs.length) ∧
    (type_v m tenvS tvs x (Tfn t1 t2) ∧ ctMap_ok m →
      (∃ env n e, x = .Closure env n e) ∨ (∃ env funs n, x = .Recclosure env funs n)) ∧
    (type_v m tenvS tvs x (Tref t1) ∧ ctMap_ok m ∧ type_s m envS tenvS →
      ∃ n v2, x = .Loc true n ∧ store_lookup n envS = some (.Refv v2) ∧ type_v m tenvS 0 v2 t1) ∧
    (type_v m tenvS tvs x Tword8array ∧ ctMap_ok m ∧ type_s m envS tenvS →
      ∃ n ws, x = .Loc true n ∧ store_lookup n envS = some (.W8array ws) ∧ FLOOKUP tenvS n = some .W8array_t) ∧
    (type_v m tenvS tvs x (Tarray ty) ∧ ctMap_ok m ∧ type_s m envS tenvS →
      ∃ n vs, x = .Loc true n ∧ store_lookup n envS = some (.Varray vs) ∧
      list.EVERY (fun v => type_v m tenvS 0 v ty) vs ∧ FLOOKUP tenvS n = some (.Varray_t ty)) ∧
    (type_v m tenvS tvs x (Tvector ty) ∧ ctMap_ok m →
      ∃ vs, x = .Vectorv vs ∧ list.EVERY (fun v => type_v m tenvS tvs v ty) vs) := by sorry

/- HOL4: !ctMap tvs tenvS t3.
    ctMap_ok ctMap ∧
    ctMap_has_lists ctMap ∧
    type_v tvs ctMap tenvS v (Tlist t3)
    ⇒
    ?vs. v_to_list v = SOME vs ∧
         EVERY (\v. type_v tvs ctMap tenvS v t3) vs ∧
         (t3 = Tchar ⇒ ?vs. v_to_char_list v = SOME vs) ∧
         (t3 = Tstring ⇒ ∃str. vs_to_string vs = SOME str) -/
theorem has_lists_v_to_list (x : v) :
    ∀ m tvs tenvS t3, ctMap_ok m ∧ ctMap_has_lists m ∧ type_v m tenvS tvs x (Tlist t3) →
    ∃ vs, v_to_list x = some vs ∧ list.EVERY (fun v => type_v m tenvS tvs v t3) vs ∧
      (t3 = Tchar → ∃ cs, v_to_char_list x = some cs) ∧
      (t3 = Tstring → ∃ str, vs_to_string vs = some str) := by sorry

/- HOL4: (type_v tvs ctMap tenvS v Tbool ∧ ctMap_ok ctMap ∧ ctMap_has_bools ctMap ⇒
   (∃b. v = Boolv b)) /\
  (type_v tvs ctMap tenvS v (Tlist t) ∧ ctMap_ok ctMap ∧ ctMap_has_lists ctMap ⇒
   ?vs.
     v_to_list v = SOME vs ∧
     EVERY (\v. type_v tvs ctMap tenvS v t) vs ∧
     (t = Tchar ⇒ ?vs. v_to_char_list v = SOME vs) ∧
     (t = Tstring ⇒ ∃str. vs_to_string vs = SOME str)) ∧
  (type_v tvs ctMap tenvS v (Tapp ts ti) ∧
   ctMap_ok ctMap ∧
   FLOOKUP ctMap stamp = SOME (tvs',ts',ti) ⇒
   (?cn n pos vs. same_type stamp (TypeStamp cn n pos) ∧
     v = Conv (SOME (TypeStamp cn n pos)) vs) ∨
   (?n vs. same_type stamp (ExnStamp n) ∧ v = Conv (SOME (ExnStamp n)) vs)) -/
theorem ctor_canonical_values_thm (m : ctMap) (x : v) :
    (type_v m tenvS tvs x Tbool ∧ ctMap_ok m ∧ ctMap_has_bools m → ∃ b, x = Boolv b) ∧
    (type_v m tenvS tvs x (Tlist ty) ∧ ctMap_ok m ∧ ctMap_has_lists m →
      ∃ vs, v_to_list x = some vs ∧ list.EVERY (fun v => type_v m tenvS tvs v ty) vs ∧
      (ty = Tchar → ∃ cs, v_to_char_list x = some cs) ∧
      (ty = Tstring → ∃ str, vs_to_string vs = some str)) ∧
    (type_v m tenvS tvs x (.Tapp ts ti) ∧ ctMap_ok m ∧ FLOOKUP m stmp = some (tvs', ts', ti) →
      (∃ cn n pos vs, same_type stmp (.TypeStamp cn n pos) ∧ x = .Conv (some (.TypeStamp cn n pos)) vs) ∨
      (∃ n vs, same_type stmp (.ExnStamp n) ∧ x = .Conv (some (.ExnStamp n)) vs)) := by sorry

/- HOL4: !t. same_type t t -/
theorem same_type_refl (t : stamp) : same_type t t := by sorry

/- HOL4: (!v1 v2 tvs ctMap cns tenvS t.
     ctMap_ok ctMap ∧
     type_v tvs ctMap tenvS v1 t ∧
     type_v tvs ctMap tenvS v2 t
     ⇒
     do_eq v1 v2 ≠ Eq_type_error) ∧
  (!vs1 vs2 tvs ctMap cns tenvS ts.
     ctMap_ok ctMap ∧
     LIST_REL (type_v tvs ctMap tenvS) vs1 ts ∧
     LIST_REL (type_v tvs ctMap tenvS) vs2 ts
     ⇒
     do_eq_list vs1 vs2 ≠ Eq_type_error) -/
theorem eq_same_type :
    (∀ v1 v2 tvs m (_ : α) tenvS ty, ctMap_ok m ∧ type_v m tenvS tvs v1 ty ∧ type_v m tenvS tvs v2 ty →
      do_eq v1 v2 ≠ .Eq_type_error) ∧
    (∀ vs1 vs2 tvs m (_ : β) tenvS ts, ctMap_ok m ∧
      list.LIST_REL (type_v m tenvS tvs) vs1 ts ∧ list.LIST_REL (type_v m tenvS tvs) vs2 ts →
      do_eq_list vs1 vs2 ≠ .Eq_type_error) := by sorry

/- HOL4: ∀ctMap envC tenvC.
    nsAll2 (type_ctor ctMap) envC tenvC ⇒
    ∀cn tvs ts tn ti.
      (nsLookup tenvC cn = SOME (tvs,ts,ti) ⇒
       ?cn' stamp.
         nsLookup envC cn = SOME (LENGTH ts,stamp) ∧
         FLOOKUP ctMap stamp = SOME (tvs, ts, ti)) ∧
      (nsLookup tenvC cn = NONE ⇒ nsLookup envC cn = NONE) -/
theorem type_env_conv_thm [Nonempty β] (m : ctMap) (envC : env_ctor) (tenvC : tenv_ctor) :
    nsAll2 (type_ctor m) envC tenvC →
    ∀ (cn : «namespace».id modN conN) (tvs : List tvarN) (ts : List t) (_ : α) (ti : type_ident),
      (nsLookup tenvC cn = some (tvs, ts, ti) →
        ∃ (_ : β) (stmp : stamp), nsLookup envC cn = some (ts.length, stmp) ∧ FLOOKUP m stmp = some (tvs, ts, ti)) ∧
      (nsLookup tenvC cn = none → nsLookup envC cn = none) := by sorry

/- HOL4: !tenv tenvE funs tenv'.
    type_funs tenv tenvE funs tenv'
    ⇒
    MAP FST funs = MAP FST tenv' -/
theorem type_funs_fst (tenv : type_env) (tenvE : tenv_val_exp) (funs : List (varN × varN × exp))
    (tenv' : List (varN × t)) :
    type_funs tenv tenvE funs tenv' → funs.map Prod.fst = tenv'.map Prod.fst := by sorry

/- HOL4: ∀fn funs funs' ctMap tenv bindings tenvE env tenvS tvs bindings'.
    ALL_DISTINCT (MAP FST funs') ∧
    tenv_ok tenv ∧
    type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
    tenv_val_exp_ok tenvE ∧
    num_tvs tenvE = 0 ∧
    (!fn t. (ALOOKUP bindings fn = SOME t) ⇒ (ALOOKUP bindings' fn = SOME t)) ∧
    type_funs tenv (bind_var_list 0 bindings' (bind_tvar tvs tenvE)) funs' bindings' ∧
    type_funs tenv (bind_var_list 0 bindings' (bind_tvar tvs tenvE)) funs bindings
    ⇒
    LIST_REL (λ(x,y) (x',y'). x = x' ∧ (λ(tvs,t). type_v tvs ctMap tenvS y t) y')
             (MAP (λ(fn,n,e). (fn,Recclosure env funs' fn)) funs)
             (MAP (λ(x,t). (x,tvs,t)) bindings) -/
theorem type_recfun_env_help (_ : α) :
    ∀ funs funs' m (tenv : type_env) bindings tenvE env tenvS tvs bindings',
    (funs'.map Prod.fst).Nodup ∧ tenv_ok tenv ∧
    type_all_env m tenvS env {tenv with v := add_tenvE tenvE tenv.v} ∧
    tenv_val_exp_ok tenvE ∧ num_tvs tenvE = 0 ∧
    (∀ n ty, alist.ALOOKUP bindings n = some ty → alist.ALOOKUP bindings' n = some ty) ∧
    type_funs tenv (bind_var_list 0 bindings' (bind_tvar tvs tenvE)) funs' bindings' ∧
    type_funs tenv (bind_var_list 0 bindings' (bind_tvar tvs tenvE)) funs bindings →
    list.LIST_REL (fun (x, u) (x', k, ty) => x = x' ∧ type_v m tenvS k u ty)
      (funs.map fun (n, _, _) => (n, v.Recclosure env funs' n))
      (bindings.map fun (x, ty) => (x, tvs, ty)) := by sorry

/- HOL4: ∀funs ctMap tenvS tvs tenv tenvE env bindings.
    tenv_ok tenv ∧
    type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
    tenv_val_exp_ok tenvE ∧
    num_tvs tenvE = 0 ∧
    type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs tenvE)) funs bindings ∧
    ALL_DISTINCT (MAP FST funs)
    ⇒
    LIST_REL (λ(x,y) (x',y'). x = x' ∧ (λ(tvs,t). type_v tvs ctMap tenvS y t) y')
             (MAP (λ(fn,n,e). (fn,Recclosure env funs fn)) funs)
             (MAP (λ(x,t). (x,tvs,t)) bindings) -/
theorem type_recfun_env :
    ∀ funs m tenvS tvs (tenv : type_env) tenvE env bindings,
    tenv_ok tenv ∧ type_all_env m tenvS env {tenv with v := add_tenvE tenvE tenv.v} ∧
    tenv_val_exp_ok tenvE ∧ num_tvs tenvE = 0 ∧
    type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs tenvE)) funs bindings ∧
    (funs.map Prod.fst).Nodup →
    list.LIST_REL (fun (x, u) (x', k, ty) => x = x' ∧ type_v m tenvS k u ty)
      (funs.map fun (n, _, _) => (n, v.Recclosure env funs n))
      (bindings.map fun (x, ty) => (x, tvs, ty)) := by sorry

/- HOL4: ctMap_has_bools ctMap ⇒ type_v tvs ctMap tenvS (Boolv b) Tbool -/
theorem type_v_Boolv (m : ctMap) :
    ctMap_has_bools m → type_v m tenvS tvs (Boolv b) Tbool := by sorry

/- HOL4: (\ (x,y). P x y) = (\xy. P (FST xy) (SND xy)) -/
theorem remove_lambda_prod (P : α → β → γ) :
    (fun ((x, y) : α × β) => P x y) = (fun xy => P xy.1 xy.2) := by sorry

/- HOL4: !ctMap tenvS vs ts t.
    ctMap_ok ctMap ∧
    type_op Opapp ts t ∧
    LIST_REL (type_v 0 ctMap tenvS) vs ts
    ⇒
    ?env e tenv tenvE.
      tenv_ok tenv ∧
      tenv_val_exp_ok tenvE ∧
      num_tvs tenvE = 0 ∧
      type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
      type_e tenv tenvE e t ∧
      do_opapp vs = SOME (env,e) -/
theorem opapp_type_sound (m : ctMap) (tenvS : tenv_store) (vs : List v) (ts : List t) (ty : t) :
    ctMap_ok m ∧ type_op .Opapp ts ty ∧ list.LIST_REL (type_v m tenvS 0) vs ts →
    ∃ (env : sem_env v) (e : exp) (tenv : type_env) (tenvE : tenv_val_exp),
      tenv_ok tenv ∧ tenv_val_exp_ok tenvE ∧ num_tvs tenvE = 0 ∧
      type_all_env m tenvS env {tenv with v := add_tenvE tenvE tenv.v} ∧
      type_e tenv tenvE e ty ∧ do_opapp vs = some (env, e) := by sorry

/- HOL4: !tenvS1 tenvS2.
    store_type_extension tenvS1 tenvS2 ⇒ weakS tenvS2 tenvS1 -/
theorem store_type_extension_weakS (tenvS1 tenvS2 : fmap α β) :
    store_type_extension tenvS1 tenvS2 → weakS tenvS2 tenvS1 := by sorry

/- HOL4: !tenvS. store_type_extension tenvS tenvS -/
theorem store_type_extension_refl (tenvS : fmap α β) : store_type_extension tenvS tenvS := by sorry

/- HOL4: !s1 s2 s3.
    store_type_extension s1 s2 ∧ store_type_extension s2 s3 ⇒
    store_type_extension s1 s3 -/
theorem store_type_extension_trans (s1 s2 s3 : fmap α β) :
    store_type_extension s1 s2 ∧ store_type_extension s2 s3 → store_type_extension s1 s3 := by sorry

/- HOL4: !ctMap tenvS store sv st l.
    type_s ctMap store tenvS ∧
    FLOOKUP tenvS l = SOME st ∧
    type_sv ctMap tenvS sv st
    ⇒
    ?store'.
      store_assign l sv store = SOME store' ∧
      type_s ctMap store' tenvS -/
theorem store_assign_type_sound (m : ctMap) (tenvS : tenv_store) (s : store v) (sv : store_v v) (st : store_t) (l : Nat) :
    type_s m s tenvS ∧ FLOOKUP tenvS l = some st ∧ type_sv m tenvS sv st →
    ∃ s', store_assign l sv s = some s' ∧ type_s m s' tenvS := by sorry

/- HOL4: !ctMap tenvS store sv st.
    ctMap_ok ctMap ∧
    type_s ctMap store tenvS ∧
    type_sv ctMap tenvS sv st
    ⇒
    ?store' tenvS' n.
      store_type_extension tenvS tenvS' ∧
      store_alloc sv store = (store', n) ∧
      type_s ctMap store' tenvS' ∧
      FLOOKUP tenvS' n = SOME st -/
theorem store_alloc_type_sound (m : ctMap) (tenvS : tenv_store) (s : store v) (sv : store_v v) (st : store_t) :
    ctMap_ok m ∧ type_s m s tenvS ∧ type_sv m tenvS sv st →
    ∃ s' tenvS' n, store_type_extension tenvS tenvS' ∧ store_alloc sv s = (s', n) ∧
      type_s m s' tenvS' ∧ FLOOKUP tenvS' n = some st := by sorry

/- HOL4: !x xs t.
    type_v n ctMap tenvS x t /\
    v_to_list x = SOME xs ==>
    type_v n ctMap tenvS (list_to_v xs) t -/
theorem type_v_list_to_v (m : ctMap) :
    ∀ x xs ty, type_v m tenvS n x ty ∧ v_to_list x = some xs → type_v m tenvS n (list_to_v xs) ty := by sorry

/- HOL4: !xs ys t.
    ctMap_has_lists ctMap /\
    type_v 0 ctMap tenvS (list_to_v xs) (Tapp [t] Tlist_num) /\
    type_v 0 ctMap tenvS (list_to_v ys) (Tapp [t] Tlist_num)
    ==>
    type_v 0 ctMap tenvS (list_to_v (xs ++ ys)) (Tapp [t] Tlist_num) -/
theorem type_v_list_to_v_APPEND (m : ctMap) :
    ∀ xs ys ty, ctMap_has_lists m ∧ type_v m tenvS 0 (list_to_v xs) (.Tapp [ty] Tlist_num) ∧
    type_v m tenvS 0 (list_to_v ys) (.Tapp [ty] Tlist_num) →
    type_v m tenvS 0 (list_to_v (xs ++ ys)) (.Tapp [ty] Tlist_num) := by sorry

/- HOL4: do_eq (Boolv b) (Boolv b') = Eq_val (b = b') -/
theorem do_eq_Boolv (b b' : Bool) :
    do_eq (Boolv b) (Boolv b') = .Eq_val (decide (b = b')) := by sorry

/- HOL4: (type_v tvs ctMap tenvS v Tbool ∧ ctMap_ok ctMap ∧ ctMap_has_bools ctMap ⇒
  (∃b. v = Boolv b)) -/
theorem prim_canonical_Boolv_thm (m : ctMap) (x : v) :
    type_v m tenvS tvs x Tbool ∧ ctMap_ok m ∧ ctMap_has_bools m → ∃ b, x = Boolv b := by sorry

/- HOL4: type_v tvs ctMap tenvS v (Tapp [] Tbool_num) ∧
  ctMap_ok ctMap ∧
  ctMap_has_bools ctMap ⇒
  v = Boolv T ∨ v = Boolv F -/
theorem prim_canonical_Boolv_cases (m : ctMap) (x : v) :
    type_v m tenvS tvs x (.Tapp [] Tbool_num) ∧ ctMap_ok m ∧ ctMap_has_bools m →
    x = Boolv true ∨ x = Boolv false := by sorry

/- HOL4: !ctMap tenvS vs op ts t store (ffi : 'ffi ffi_state).
   good_ctMap ctMap ∧
   op ≠ Opapp ∧
   op ≠ PtrEq ∧
   type_s ctMap store tenvS ∧
   type_op op ts t ∧
   check_freevars 0 [] t ∧
   LIST_REL (type_v 0 ctMap tenvS) vs (REVERSE ts)
 ⇒
 ?tenvS' store' ffi' r.
   store_type_extension tenvS tenvS' ∧
   type_s ctMap store' tenvS' ∧
   do_app (store,ffi) op (REVERSE vs) = SOME ((store', ffi'), r) ∧
   case r of
   | Rval v => type_v 0 ctMap tenvS' v t
   | Rerr (Rraise v) => type_v 0 ctMap tenvS' v Texn
   | Rerr (Rabort(Rffi_error _)) => T
   | Rerr (Rabort _) => F -/
theorem op_type_sound (m : ctMap) (tenvS : tenv_store) (vs : List v) (o : op)
    (ts : List t) (ty : t) (s : store v) (f : ffi.ffi_state σ) :
    good_ctMap m ∧ o ≠ .Opapp ∧ o ≠ .PtrEq ∧ type_s m s tenvS ∧ type_op o ts ty ∧
    check_freevars 0 [] ty ∧ list.LIST_REL (type_v m tenvS 0) vs ts.reverse →
    ∃ tenvS' s' f' r, store_type_extension tenvS tenvS' ∧ type_s m s' tenvS' ∧
      do_app (s, f) o vs.reverse = some ((s', f'), r) ∧
      match r with
      | .Rval x => type_v m tenvS' 0 x ty
      | .Rerr (.Rraise x) => type_v m tenvS' 0 x Texn
      | .Rerr (.Rabort (.Rffi_error _)) => True
      | .Rerr (.Rabort _) => False := by sorry

/- HOL4: !envC cn vs tvs ts ctMap tenvS ts' tn tenvC tvs' tenvE l.
 nsAll2 (type_ctor ctMap) envC tenvC ∧
 do_con_check envC (SOME cn) l ∧
 num_tvs tenvE = 0 ∧
 EVERY (check_freevars (num_tvs (bind_tvar tvs tenvE)) []) ts' ∧
 LENGTH tvs' = LENGTH ts' ∧
 LIST_REL (type_v tvs ctMap tenvS) vs
   (REVERSE (MAP (type_subst (alist_to_fmap (ZIP (tvs',ts')))) ts)) ∧
 nsLookup tenvC cn = SOME (tvs',ts,tn)
 ⇒
 ?v.
   build_conv envC (SOME cn) (REVERSE vs) = SOME v ∧
   type_v tvs ctMap tenvS v (Tapp ts' tn) -/
theorem build_conv_type_sound :
    ∀ envC cn vs tvs ts m tenvS ts' tn tenvC tvs' tenvE l,
    nsAll2 (type_ctor m) envC tenvC ∧ do_con_check envC (some cn) l ∧ num_tvs tenvE = 0 ∧
    list.EVERY (check_freevars (num_tvs (bind_tvar tvs tenvE)) []) ts' ∧ tvs'.length = ts'.length ∧
    list.LIST_REL (type_v m tenvS tvs) vs
      (ts.map (type_subst (alist.alist_to_fmap (tvs'.zip ts')))).reverse ∧
    nsLookup tenvC cn = some (tvs', ts, tn) →
    ∃ x, build_conv envC (some cn) vs.reverse = some x ∧ type_v m tenvS tvs x (.Tapp ts' tn) := by sorry

/- HOL4: !stamp1 stamp2.
    same_ctor stamp1 stamp2 ∧
    same_type stamp1 stamp2
    ⇒
    stamp1 = stamp2 -/
theorem same_ctor_and_same_tid (stamp1 stamp2 : stamp) :
    same_ctor stamp1 stamp2 ∧ same_type stamp1 stamp2 → stamp1 = stamp2 := by sorry

/- HOL4: (∀(cenv : env_ctor) st p v bindings tenv ctMap tbindings t new_tbindings tenvS tvs.
   ctMap_ok ctMap ∧
   nsAll2 (type_ctor ctMap) cenv tenv.c ∧
   type_v tvs ctMap tenvS v t ∧
   type_p tvs tenv p t new_tbindings ∧
   type_s ctMap st tenvS ∧
   LIST_REL (λ(x,v) (x',t). x = x' ∧ type_v tvs ctMap tenvS v t) bindings tbindings
   ⇒
   pmatch cenv st p v bindings = No_match ∨
   (?bindings'.
     pmatch cenv st p v bindings = Match bindings' ∧
     LIST_REL (\ (x,v) (x',t). x = x' ∧ type_v tvs ctMap tenvS v t) bindings'
       (new_tbindings ++ tbindings))) ∧
  (∀(cenv : env_ctor) st ps vs bindings tenv ctMap tbindings new_tbindings ts tenvS tvs.
   ctMap_ok ctMap ∧
   nsAll2 (type_ctor ctMap) cenv tenv.c ∧
   LIST_REL (type_v tvs ctMap tenvS) vs ts ∧
   type_ps tvs tenv ps ts new_tbindings ∧
   type_s ctMap st tenvS ∧
   LIST_REL (λ(x,v) (x',t). x = x' ∧ type_v tvs ctMap tenvS v t) bindings tbindings
   ⇒
   pmatch_list cenv st ps vs bindings = No_match ∨
   (?bindings'.
     pmatch_list cenv st ps vs bindings = Match bindings' ∧
     LIST_REL (\ (x,v) (x',t). x = x' ∧ type_v tvs ctMap tenvS v t) bindings'
       (new_tbindings ++ tbindings))) -/
theorem pat_type_sound :
    (∀ (cenv : env_ctor) st p x bindings (tenv : type_env) m tbindings ty new_tbindings tenvS tvs,
      ctMap_ok m ∧ nsAll2 (type_ctor m) cenv tenv.c ∧ type_v m tenvS tvs x ty ∧
      type_p tvs tenv p ty new_tbindings ∧ type_s m st tenvS ∧
      list.LIST_REL (fun (n, u) (n', t) => n = n' ∧ type_v m tenvS tvs u t) bindings tbindings →
      pmatch cenv st p x bindings = .No_match ∨
      (∃ bindings', pmatch cenv st p x bindings = .Match bindings' ∧
        list.LIST_REL (fun (n, u) (n', t) => n = n' ∧ type_v m tenvS tvs u t) bindings'
          (new_tbindings ++ tbindings))) ∧
    (∀ (cenv : env_ctor) st ps vs bindings (tenv : type_env) m tbindings new_tbindings ts tenvS tvs,
      ctMap_ok m ∧ nsAll2 (type_ctor m) cenv tenv.c ∧
      list.LIST_REL (type_v m tenvS tvs) vs ts ∧
      type_ps tvs tenv ps ts new_tbindings ∧ type_s m st tenvS ∧
      list.LIST_REL (fun (n, u) (n', t) => n = n' ∧ type_v m tenvS tvs u t) bindings tbindings →
      pmatch_list cenv st ps vs bindings = .No_match ∨
      (∃ bindings', pmatch_list cenv st ps vs bindings = .Match bindings' ∧
        list.LIST_REL (fun (n, u) (n', t) => n = n' ∧ type_v m tenvS tvs u t) bindings'
          (new_tbindings ++ tbindings))) := by sorry

/- HOL4: !n tvs tenvE targs t ctMap tenvS env tenv.
    lookup_var n (bind_tvar tvs tenvE) tenv = SOME (LENGTH targs, t) ∧
    ctMap_ok ctMap ∧
    tenv_val_exp_ok tenvE ∧
    num_tvs tenvE = 0 ∧
    EVERY (check_freevars tvs []) targs ∧
    type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v)
    ⇒
    ?v. nsLookup env.v n = SOME v ∧ type_v tvs ctMap tenvS v (deBruijn_subst 0 targs t) -/
theorem lookup_var_sound (n : «namespace».id modN varN) (tvs : Nat) (tenvE : tenv_val_exp)
    (targs : List t) (ty : t) (m : ctMap) (tenvS : tenv_store) (env : sem_env v) (tenv : type_env) :
    lookup_var n (bind_tvar tvs tenvE) tenv = some (targs.length, ty) ∧
    ctMap_ok m ∧ tenv_val_exp_ok tenvE ∧ num_tvs tenvE = 0 ∧
    list.EVERY (check_freevars tvs []) targs ∧
    type_all_env m tenvS env {tenv with v := add_tenvE tenvE tenv.v} →
    ∃ x, nsLookup env.v n = some x ∧ type_v m tenvS tvs x (deBruijn_subst 0 targs ty) := by sorry

/- HOL4: EVERY (\x. type_v tvs ctMap tenv x t') vs =
  EVERY (\x. type_v tvs ctMap tenv (FST x) (SND x)) (ZIP (vs, REPLICATE (LENGTH vs) t')) -/
theorem EVERY_REPLICATE (m : ctMap) (vs : List v) (ty : t) :
    list.EVERY (fun x => type_v m tenv tvs x ty) vs ↔
    list.EVERY (fun (x, t') => type_v m tenv tvs x t') (vs.zip (List.replicate vs.length ty)) := by sorry

/- HOL4: EVERY (\ v. type_v n ctMap tenvS v t) vs =
  LIST_REL (type_v n ctMap tenvS) vs (REPLICATE (LENGTH vs) t) -/
theorem EVERY_LIST_REL (m : ctMap) (vs : List v) (ty : t) :
    list.EVERY (fun x => type_v m tenvS n x ty) vs ↔
    list.LIST_REL (type_v m tenvS n) vs (List.replicate vs.length ty) := by sorry

/- HOL4: type_all_env ctMap tenvS env1 tenv1
    /\ type_all_env ctMap tenvS env2 tenv2
    ==> type_all_env ctMap tenvS (extend_dec_env env1 env2)
        (extend_dec_tenv tenv1 tenv2) -/
theorem type_all_env_extend (m : ctMap) :
    type_all_env m tenvS env1 tenv1 ∧ type_all_env m tenvS env2 tenv2 →
    type_all_env m tenvS (extend_dec_env env1 env2) (extend_dec_tenv tenv1 tenv2) := by sorry

/- HOL4: nsAll2 (type_ctor ctMap) envC tenvC ∧
   nsOpen path tenvC = SOME openedT ⇒
   ∃openedE.
     nsOpen path envC = SOME openedE ∧
     nsAll2 (type_ctor ctMap) openedE openedT -/
theorem type_ctor_nsAll2_before_open (m : ctMap) (envC : env_ctor) (tenvC : tenv_ctor) :
    nsAll2 (type_ctor m) envC tenvC ∧ nsOpen path tenvC = some openedT →
    ∃ openedE, nsOpen path envC = some openedE ∧ nsAll2 (type_ctor m) openedE openedT := by sorry

/- HOL4: nsAll2 (λi v (tvs,t). type_v tvs ctMap tenvS v t) envV tenvV ∧
   nsOpen path tenvV = SOME openedT ⇒
   ∃openedE.
     nsOpen path envV = SOME openedE ∧
     nsAll2 (λi v (tvs,t). type_v tvs ctMap tenvS v t) openedE openedT -/
theorem type_v_nsAll2_before_open (m : ctMap) (envV : env_val) (tenvV : tenv_val) :
    nsAll2 (fun _ x (tvs, ty) => type_v m tenvS tvs x ty) envV tenvV ∧
    nsOpen path tenvV = some openedT →
    ∃ openedE, nsOpen path envV = some openedE ∧
      nsAll2 (fun _ x (tvs, ty) => type_v m tenvS tvs x ty) openedE openedT := by sorry

/- HOL4: type_all_env ctMap tenvS env tenv ∧
   open_tenv path tenv = SOME openedT ⇒
   ∃openedE.
     open_dec_env path env = SOME openedE ∧
     type_all_env ctMap tenvS openedE openedT -/
theorem type_all_env_before_open (m : ctMap) :
    type_all_env m tenvS env tenv ∧ open_tenv path tenv = some openedT →
    ∃ openedE, open_dec_env path env = some openedE ∧ type_all_env m tenvS openedE openedT := by sorry

/- HOL4: ∀tenvE tenvV. nsOpen path (add_tenvE tenvE tenvV) = nsOpen path tenvV -/
theorem nsOpen_add_tenvE (path : List modN) (tenvE : tenv_val_exp) (tenvV : tenv_val) :
    nsOpen path (add_tenvE tenvE tenvV) = nsOpen path tenvV := by sorry

/- HOL4: nsLookup (nsAppend opened (nsBind name value base)) id =
  if IS_SOME (nsLookup opened (Short name)) then
    nsLookup (nsAppend opened base) id
  else nsLookup (nsBind name value (nsAppend opened base)) id -/
theorem nsLookup_nsAppend_bind_mask (opened base : «namespace».«namespace» μ ν α)
    (name : ν) (value : α) (n : «namespace».id μ ν) :
    nsLookup (nsAppend opened (nsBind name value base)) n =
    if (nsLookup opened (.Short name)).isSome then
      nsLookup (nsAppend opened base) n
    else nsLookup (nsBind name value (nsAppend opened base)) n := by sorry

/- HOL4: ∀tenvE base opened id.
    nsLookup
      (add_tenvE (tveMask (λn. IS_SOME (nsLookup opened (Short n))) tenvE)
        (nsAppend opened base)) id =
    nsLookup (nsAppend opened (add_tenvE tenvE base)) id -/
theorem nsLookup_add_tenvE_mask_append (tenvE : tenv_val_exp) (base opened : tenv_val)
    (n : «namespace».id modN varN) :
    nsLookup (add_tenvE (tveMask (fun n => (nsLookup opened (.Short n)).isSome) tenvE)
      (nsAppend opened base)) n = nsLookup (nsAppend opened (add_tenvE tenvE base)) n := by sorry

/- HOL4: nsLookupMod (add_tenvE tenvE base) path = NONE ⇔
  nsLookupMod base path = NONE -/
theorem nsLookupMod_add_tenvE_none (tenvE : tenv_val_exp) (base : tenv_val) (path : List modN) :
    nsLookupMod (add_tenvE tenvE base) path = none ↔ nsLookupMod base path = none := by sorry

/- HOL4: nsAll2 R env
    (add_tenvE (tveMask (λn. IS_SOME (nsLookup opened (Short n))) tenvE)
      (nsAppend opened base)) ⇔
  nsAll2 R env (nsAppend opened (add_tenvE tenvE base)) -/
theorem nsAll2_add_tenvE_mask_append (R : «namespace».id modN varN → α → (Nat × t) → Prop)
    (env : «namespace».«namespace» modN varN α) (tenvE : tenv_val_exp) (base opened : tenv_val) :
    nsAll2 R env (add_tenvE (tveMask (fun n => (nsLookup opened (.Short n)).isSome) tenvE)
      (nsAppend opened base)) ↔ nsAll2 R env (nsAppend opened (add_tenvE tenvE base)) := by sorry

/- HOL4: type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
  open_tenv path tenv = SOME openedT ⇒
  ∃openedE.
    open_dec_env path env = SOME openedE ∧
    type_all_env ctMap tenvS (extend_dec_env openedE env)
      ((extend_dec_tenv openedT tenv) with v :=
        add_tenvE (tveMask (λn. IS_SOME (nsLookup openedT.v (Short n))) tenvE)
          (extend_dec_tenv openedT tenv).v) -/
theorem type_all_env_open_mask (m : ctMap) (tenv : type_env) :
    type_all_env m tenvS env {tenv with v := add_tenvE tenvE tenv.v} ∧
    open_tenv path tenv = some openedT →
    ∃ openedE, open_dec_env path env = some openedE ∧
    type_all_env m tenvS (extend_dec_env openedE env)
      (type_env.v_fupd
        (add_tenvE (tveMask (fun n => (nsLookup openedT.v (.Short n)).isSome) tenvE))
        (extend_dec_tenv openedT tenv)) := by sorry

/- HOL4: ∀n vs env.
    pmatch_list envC st (REPLICATE n Pany) vs env =
    if LENGTH vs = n then Match env else Match_type_error -/
theorem pmatch_list_REPLICATE_Pany (envC : env_ctor) (st : store v) (n : Nat)
    (vs : List v) (env : List (varN × v)) :
    pmatch_list envC st (List.replicate n .Pany) vs env =
    if vs.length = n then .Match env else .Match_type_error := by sorry

/- HOL4: pmatch envC st (Pcon (SOME cn) (REPLICATE n Pany)) v [] =
  pmatch envC [] (Pcon (SOME cn) (REPLICATE n Pany)) v [] -/
theorem pmatch_ConsA_store (envC : env_ctor) (st : store v) (x : v) :
    pmatch envC st (.Pcon (some cn) (List.replicate n .Pany)) x [] =
    pmatch envC [] (.Pcon (some cn) (List.replicate n .Pany)) x [] := by sorry

/- HOL4: type_v tvs ctMap tenvS v (t_of ty) ∧ ctMap_ok ctMap ∧ ctMap_has_bools ctMap ⇒
  check_type ty v -/
theorem type_v_t_of_check_type (m : ctMap) (x : v) :
    type_v m tenvS tvs x (t_of ty) ∧ ctMap_ok m ∧ ctMap_has_bools m → check_type ty x := by sorry

/- HOL4: (∀tvs tenv sa t. type_shape tvs tenv sa t ⇒
     ∀cenv ctMap tenvS st v.
       ctMap_ok ctMap ∧ ctMap_has_bools ctMap ∧ ctMap_has_lists ctMap ∧
       nsAll2 (type_ctor ctMap) cenv tenv.c ∧ type_s ctMap st tenvS ∧
       type_v tvs ctMap tenvS v t ⇒
       check_shape cenv sa v) ∧
  (∀tvs tenv sas ts. type_shapes tvs tenv sas ts ⇒
     ∀cenv ctMap tenvS st vs.
       ctMap_ok ctMap ∧ ctMap_has_bools ctMap ∧ ctMap_has_lists ctMap ∧
       nsAll2 (type_ctor ctMap) cenv tenv.c ∧ type_s ctMap st tenvS ∧
       LIST_REL (type_v tvs ctMap tenvS) vs ts ⇒
       check_shapes cenv sas vs) -/
theorem shape_type_sound :
    (∀ tvs (tenv : type_env) sa ty, type_shape tvs tenv sa ty →
      ∀ cenv m tenvS st x, ctMap_ok m ∧ ctMap_has_bools m ∧ ctMap_has_lists m ∧
      nsAll2 (type_ctor m) cenv tenv.c ∧ type_s m st tenvS ∧ type_v m tenvS tvs x ty →
      check_shape cenv sa x) ∧
    (∀ tvs (tenv : type_env) sas ts, type_shapes tvs tenv sas ts →
      ∀ cenv m tenvS st vs, ctMap_ok m ∧ ctMap_has_bools m ∧ ctMap_has_lists m ∧
      nsAll2 (type_ctor m) cenv tenv.c ∧ type_s m st tenvS ∧ list.LIST_REL (type_v m tenvS tvs) vs ts →
      check_shapes cenv sas vs) := by sorry

/- HOL4: (!(s:'ffi semanticPrimitives$state) env es r s' tenv tenvE ts tvs tenvS.
    evaluate s env es = (s', r) ∧
    tenv_ok tenv ∧
    tenv_val_exp_ok tenvE ∧
    good_ctMap ctMap ∧
    num_tvs tenvE = 0 ∧
    type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
    type_s ctMap s.refs tenvS ∧
    (tvs ≠ 0 ⇒ EVERY is_value es) ∧
    type_es tenv (bind_tvar tvs tenvE) es ts
    ⇒
    ∃tenvS'.
      type_s ctMap s'.refs tenvS' ∧
      store_type_extension tenvS tenvS' ∧
      s'.next_type_stamp = s.next_type_stamp ∧
      s'.next_exn_stamp = s.next_exn_stamp ∧
      case r of
         | Rval vs => LIST_REL (type_v tvs ctMap tenvS') vs ts
         | Rerr (Rraise v) => type_v 0 ctMap tenvS' v Texn
         | Rerr (Rabort Rtimeout_error) => T
         | Rerr (Rabort (Rffi_error _)) => T
         | Rerr (Rabort Rtype_error) => F) ∧
 (!(s:'ffi semanticPrimitives$state) env v pes err_v r s' tenv tenvE t1 t2 tvs tenvS.
    evaluate_match s env v pes err_v = (s', r) ∧
    tenv_ok tenv ∧
    tenv_val_exp_ok tenvE ∧
    good_ctMap ctMap ∧
    num_tvs tenvE = 0 ∧
    type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
    type_s ctMap s.refs tenvS ∧
    type_v tvs ctMap tenvS v t1 ∧
    type_v 0 ctMap tenvS err_v Texn ∧
    type_pes tvs tvs tenv tenvE pes t1 t2
    ⇒
    ∃tenvS'.
      type_s ctMap s'.refs tenvS' ∧
      store_type_extension tenvS tenvS' ∧
      s'.next_type_stamp = s.next_type_stamp ∧
      s'.next_exn_stamp = s.next_exn_stamp ∧
      case r of
         | Rval vs => type_v tvs ctMap tenvS' (HD vs) t2
         | Rerr (Rraise v) => type_v 0 ctMap tenvS' v Texn
         | Rerr (Rabort Rtimeout_error) => T
         | Rerr (Rabort (Rffi_error _)) => T
         | Rerr (Rabort Rtype_error) => F) -/
theorem exp_type_sound (m : ctMap) :
    (∀ (s : state σ) env es r s' (tenv : type_env) tenvE ts tvs tenvS,
      evaluate.evaluate s env es = (s', r) ∧ tenv_ok tenv ∧ tenv_val_exp_ok tenvE ∧
      good_ctMap m ∧ num_tvs tenvE = 0 ∧
      type_all_env m tenvS env {tenv with v := add_tenvE tenvE tenv.v} ∧
      type_s m s.refs tenvS ∧ (tvs ≠ 0 → list.EVERY is_value es) ∧
      type_es tenv (bind_tvar tvs tenvE) es ts →
      ∃ tenvS', type_s m s'.refs tenvS' ∧ store_type_extension tenvS tenvS' ∧
        s'.next_type_stamp = s.next_type_stamp ∧ s'.next_exn_stamp = s.next_exn_stamp ∧
        match r with
        | .Rval vs => list.LIST_REL (type_v m tenvS' tvs) vs ts
        | .Rerr (.Rraise x) => type_v m tenvS' 0 x Texn
        | .Rerr (.Rabort .Rtimeout_error) => True
        | .Rerr (.Rabort (.Rffi_error _)) => True
        | .Rerr (.Rabort .Rtype_error) => False) ∧
    (∀ (s : state σ) env x pes err_v r s' (tenv : type_env) tenvE t1 t2 tvs tenvS,
      evaluate.evaluate_match s env x pes err_v = (s', r) ∧ tenv_ok tenv ∧
      tenv_val_exp_ok tenvE ∧ good_ctMap m ∧ num_tvs tenvE = 0 ∧
      type_all_env m tenvS env {tenv with v := add_tenvE tenvE tenv.v} ∧
      type_s m s.refs tenvS ∧ type_v m tenvS tvs x t1 ∧ type_v m tenvS 0 err_v Texn ∧
      type_pes tvs tvs tenv tenvE pes t1 t2 →
      ∃ tenvS', type_s m s'.refs tenvS' ∧ store_type_extension tenvS tenvS' ∧
        s'.next_type_stamp = s.next_type_stamp ∧ s'.next_exn_stamp = s.next_exn_stamp ∧
        match r with
        | .Rval vs => type_v m tenvS' tvs (list.HD vs) t2
        | .Rerr (.Rraise x) => type_v m tenvS' 0 x Texn
        | .Rerr (.Rabort .Rtimeout_error) => True
        | .Rerr (.Rabort (.Rffi_error _)) => True
        | .Rerr (.Rabort .Rtype_error) => False) := by sorry

/- HOL4: !tenvT (tds : type_def) (tids : type_ident list) next (ctMap : ctMap).
    EVERY (λ(_, _, ctors). ALL_DISTINCT (MAP FST ctors)) tds ∧
    LENGTH tds = LENGTH tids ⇒
    nsAll2
      (type_ctor (ctMap |++ REVERSE (type_def_to_ctMap tenvT next tds tids)))
      (build_tdefs next tds : env_ctor)
      (build_ctor_tenv tenvT tds tids) -/
theorem build_tdefs_build_tenv (tenvT : tenv_abbrev) (tds : type_def) (tids : List type_ident)
    (next : Nat) (m : ctMap) :
    list.EVERY (fun (_, _, ctors) => (ctors.map Prod.fst).Nodup) tds ∧ tds.length = tids.length →
    nsAll2 (type_ctor (FUPDATE_LIST m (type_def_to_ctMap tenvT next tds tids).reverse))
      (build_tdefs next tds : env_ctor) (build_ctor_tenv tenvT tds tids) := by sorry

/- HOL4: type_sound_invariant st env ctMap tenvS (tids1 ∪ tids2) tenv
   ⇒
   type_sound_invariant st env ctMap tenvS tids1 tenv -/
theorem type_sound_invariant_union (st : state σ) (m : ctMap) :
    type_sound_invariant st env m tenvS (UNION tids1 tids2) tenv →
    type_sound_invariant st env m tenvS tids1 tenv := by sorry

/- HOL4: !tenvT tds. check_ctor_tenv tenvT tds ⇒ EVERY check_dup_ctors tds -/
theorem check_ctor_tenv_dups (tenvT : tenv_abbrev) (tds : type_def) :
    check_ctor_tenv tenvT tds → list.EVERY check_dup_ctors tds := by sorry

/- HOL4: type_sound_invariant st env ctMap tenvS {} tenv ∧
   open_tenv path tenv = SOME openedT ⇒
   ∃openedE.
     open_dec_env path env = SOME openedE ∧
     type_all_env ctMap tenvS openedE openedT ∧
     type_sound_invariant st (extend_dec_env openedE env)
       ctMap tenvS {} (extend_dec_tenv openedT tenv) -/
theorem dopen_type_sound_invariant (st : state σ) (m : ctMap) :
    type_sound_invariant st env m tenvS ∅ tenv ∧ open_tenv path tenv = some openedT →
    ∃ openedE, open_dec_env path env = some openedE ∧ type_all_env m tenvS openedE openedT ∧
    type_sound_invariant st (extend_dec_env openedE env) m tenvS ∅ (extend_dec_tenv openedT tenv) := by sorry

/- HOL4: (!tenv tenvE e t.
   type_e tenv tenvE e t ⇒
   ∀envc.
   nsAll2 (type_ctor ctMap) envc tenv.c ⇒
   check_exp_constructors envc e) ∧
 (!tenv tenvE es ts.
   type_es tenv tenvE es ts ⇒
   ∀envc.
   nsAll2 (type_ctor ctMap) envc tenv.c ⇒
   EVERY (check_exp_constructors envc) es) ∧
 (!tenv tenvE funs env.
   type_funs tenv tenvE funs env ⇒
   ∀envc.
   nsAll2 (type_ctor ctMap) envc tenv.c ⇒
   EVERY (λ(f,n,e). check_exp_constructors envc e) funs) -/
theorem type_e_con_check (m : ctMap) :
    (∀ (tenv : type_env) tenvE e ty, type_e tenv tenvE e ty →
      ∀ envc, nsAll2 (type_ctor m) envc tenv.c → check_exp_constructors envc e) ∧
    (∀ (tenv : type_env) tenvE es ts, type_es tenv tenvE es ts →
      ∀ envc, nsAll2 (type_ctor m) envc tenv.c → list.EVERY (check_exp_constructors envc) es) ∧
    (∀ (tenv : type_env) tenvE funs env, type_funs tenv tenvE funs env →
      ∀ envc, nsAll2 (type_ctor m) envc tenv.c →
        list.EVERY (fun (_, _, e) => check_exp_constructors envc e) funs) := by sorry

/- HOL4: ALL_DISTINCT type_identities /\
  DISJOINT (set type_identities) (set (Tlist_num :: Tbool_num :: prim_type_nums)) /\
  LENGTH type_identities = LENGTH tds /\
  tenvT = alist_to_ns
    (MAP2 (\(tvs,tn,ctors) ti. (tn,(tvs,Tapp (MAP Tvar tvs) ti)))
      tds type_identities) /\
  check_ctor_tenv (nsAppend tenvT tenv.t) tds /\
  type_sound_invariant (st:'ffi semanticPrimitives$state) env ctMap tenvS
    (set type_identities) tenv
  ==>
  let allocated = FEMPTY |++ REVERSE
        (type_def_to_ctMap (nsAppend tenvT tenv.t) st.next_type_stamp tds type_identities);
      ctMap' = FUNION allocated ctMap;
      env' = <|v := nsEmpty; c := build_tdefs st.next_type_stamp tds|>;
      tenv' = <|v := nsEmpty;
        c := build_ctor_tenv (nsAppend tenvT tenv.t) tds type_identities; t := tenvT|>
  in
    weakCT ctMap' ctMap /\
    FRANGE ((SND o SND) o_f ctMap') DIFF FRANGE ((SND o SND) o_f ctMap)
      SUBSET set type_identities /\
    preserves_datatype_signatures (set type_identities) ctMap ctMap' /\
    (!ti. MEM ti type_identities ==>
      datatype_signature ctMap' ti = datatype_signature allocated ti) /\
    type_all_env ctMap' tenvS env' tenv' /\
    type_sound_invariant (st with next_type_stamp := st.next_type_stamp + LENGTH tds)
      (extend_dec_env env' env) ctMap' tenvS {} (extend_dec_tenv tenv' tenv) -/
theorem datatype_allocation_type_sound (st : state σ) (m : ctMap) (tenv : type_env) :
    type_identities.Nodup ∧
    DISJOINT (list.set type_identities) (list.set (Tlist_num :: Tbool_num :: prim_type_nums)) ∧
    type_identities.length = tds.length ∧
    tenvT = alist_to_ns (list.MAP2 (fun (tvs, tn, _) ti => (tn, (tvs, t.Tapp (tvs.map t.Tvar) ti))) tds type_identities) ∧
    check_ctor_tenv (nsAppend tenvT tenv.t) tds ∧
    type_sound_invariant st env m tenvS (list.set type_identities) tenv →
    let allocated := FUPDATE_LIST FEMPTY (type_def_to_ctMap (nsAppend tenvT tenv.t) st.next_type_stamp tds type_identities).reverse
    let m' := FUNION allocated m
    let env' : sem_env v := ⟨nsEmpty, build_tdefs st.next_type_stamp tds⟩
    let tenv' : type_env := ⟨nsEmpty, build_ctor_tenv (nsAppend tenvT tenv.t) tds type_identities, tenvT⟩
    weakCT m' m ∧
    SUBSET (DIFF (FRANGE (o_f (Prod.snd ∘ Prod.snd) m')) (FRANGE (o_f (Prod.snd ∘ Prod.snd) m))) (list.set type_identities) ∧
    preserves_datatype_signatures (list.set type_identities) m m' ∧
    (∀ ti, ti ∈ type_identities → datatype_signature m' ti = datatype_signature allocated ti) ∧
    type_all_env m' tenvS env' tenv' ∧
    type_sound_invariant {st with next_type_stamp := st.next_type_stamp + tds.length}
      (extend_dec_env env' env) m' tenvS ∅ (extend_dec_tenv tenv' tenv) := by sorry

/- HOL4: ALL_DISTINCT type_identities /\
  DISJOINT (set type_identities) (set (Tlist_num :: Tbool_num :: prim_type_nums)) /\
  LENGTH type_identities = LENGTH tds /\
  tenvT = alist_to_ns
    (MAP2 (\(tvs,tn,ctors) ti. (tn,(tvs,Tapp (MAP Tvar tvs) ti)))
      tds type_identities) /\
  check_ctor_tenv (nsAppend tenvT tenv.t) tds /\
  type_sound_invariant (st:'ffi semanticPrimitives$state) env ctMap tenvS {} tenv /\
  DISJOINT (set type_identities) (FRANGE ((SND o SND) o_f ctMap)) /\
  tenv_ok target_tenv /\
  target_tenv.c = nsAppend
    (build_ctor_tenv (nsAppend tenvT tenv.t) tds type_identities) tenv.c /\
  target_tenv.v = tenv.v
  ==>
  let allocated = FEMPTY |++ REVERSE
        (type_def_to_ctMap (nsAppend tenvT tenv.t) st.next_type_stamp tds type_identities);
      ctMap' = FUNION allocated ctMap;
      env' = <|v := nsEmpty; c := build_tdefs st.next_type_stamp tds|>;
      tenv' = <|v := nsEmpty;
        c := build_ctor_tenv (nsAppend tenvT tenv.t) tds type_identities; t := tenvT|>
  in
    weakCT ctMap' ctMap /\
    FRANGE ((SND o SND) o_f ctMap') DIFF FRANGE ((SND o SND) o_f ctMap)
      SUBSET set type_identities /\
    preserves_datatype_signatures (set type_identities) ctMap ctMap' /\
    (!ti. MEM ti type_identities ==>
      datatype_signature ctMap' ti = datatype_signature allocated ti) /\
    type_all_env ctMap' tenvS env' tenv' /\
    type_sound_invariant (st with next_type_stamp := st.next_type_stamp + LENGTH tds)
      (extend_dec_env env' env) ctMap' tenvS {} target_tenv -/
theorem datatype_allocation_type_sound_retarget (st : state σ) (m : ctMap) (tenv target_tenv : type_env) :
    type_identities.Nodup ∧
    DISJOINT (list.set type_identities) (list.set (Tlist_num :: Tbool_num :: prim_type_nums)) ∧
    type_identities.length = tds.length ∧
    tenvT = alist_to_ns (list.MAP2 (fun (tvs, tn, _) ti => (tn, (tvs, t.Tapp (tvs.map t.Tvar) ti))) tds type_identities) ∧
    check_ctor_tenv (nsAppend tenvT tenv.t) tds ∧
    type_sound_invariant st env m tenvS ∅ tenv ∧
    DISJOINT (list.set type_identities) (FRANGE (o_f (Prod.snd ∘ Prod.snd) m)) ∧ tenv_ok target_tenv ∧
    target_tenv.c = nsAppend (build_ctor_tenv (nsAppend tenvT tenv.t) tds type_identities) tenv.c ∧
    target_tenv.v = tenv.v →
    let allocated := FUPDATE_LIST FEMPTY (type_def_to_ctMap (nsAppend tenvT tenv.t) st.next_type_stamp tds type_identities).reverse
    let m' := FUNION allocated m
    let env' : sem_env v := ⟨nsEmpty, build_tdefs st.next_type_stamp tds⟩
    let tenv' : type_env := ⟨nsEmpty, build_ctor_tenv (nsAppend tenvT tenv.t) tds type_identities, tenvT⟩
    weakCT m' m ∧
    SUBSET (DIFF (FRANGE (o_f (Prod.snd ∘ Prod.snd) m')) (FRANGE (o_f (Prod.snd ∘ Prod.snd) m))) (list.set type_identities) ∧
    preserves_datatype_signatures (list.set type_identities) m m' ∧
    (∀ ti, ti ∈ type_identities → datatype_signature m' ti = datatype_signature allocated ti) ∧
    type_all_env m' tenvS env' tenv' ∧
    type_sound_invariant {st with next_type_stamp := st.next_type_stamp + tds.length}
      (extend_dec_env env' env) m' tenvS ∅ target_tenv := by sorry

/- HOL4: type_all_env ctMap tenvS body_env body_tenv ==>
  type_all_env ctMap tenvS
    <|v := nsLift mn body_env.v; c := nsLift mn body_env.c|>
    (tenvLift mn body_tenv) -/
theorem type_all_env_module (m : ctMap) (body_env : sem_env v) (body_tenv : type_env) :
    type_all_env m tenvS body_env body_tenv →
    type_all_env m tenvS ⟨nsLift mn body_env.v, nsLift mn body_env.c⟩ (tenvLift mn body_tenv) := by sorry

/- HOL4: ∀(st:'ffi semanticPrimitives$state) env ds st' r ctMap tenvS tenv tids tenv'.
   evaluate_decs st env ds = (st',r) ∧
   type_ds F tenv ds tids tenv' ∧
   type_sound_invariant st env ctMap tenvS tids tenv
   ⇒
   ∃ctMap' tenvS'.
     weakCT ctMap' ctMap ∧
     preserves_datatype_signatures tids ctMap ctMap' ∧
     FRANGE ((SND o SND) o_f ctMap') DIFF FRANGE ((SND o SND) o_f ctMap) ⊆ tids ∧
     store_type_extension tenvS tenvS' ∧
     case r of
     | Rval env' =>
       type_all_env ctMap' tenvS' env' tenv' ∧
       type_sound_invariant st' (extend_dec_env env' env)
         ctMap' tenvS' {} (extend_dec_tenv tenv' tenv)
     | Rerr (Rraise err_v) =>
       type_v 0 ctMap' tenvS' err_v Texn ∧
       type_sound_invariant st' env ctMap' tenvS' {} tenv
     | Rerr (Rabort Rtype_error) => F
     | Rerr (Rabort Rtimeout_error) => T
     | Rerr (Rabort(Rffi_error _)) => T -/
theorem decs_type_sound_no_check :
    ∀ (st : state σ) env ds st' r m tenvS tenv tids tenv',
    evaluate.evaluate_decs st env ds = (st', r) ∧ type_ds False tenv ds tids tenv' ∧
    type_sound_invariant st env m tenvS tids tenv →
    ∃ m' tenvS', weakCT m' m ∧ preserves_datatype_signatures tids m m' ∧
    SUBSET (DIFF (FRANGE (o_f (Prod.snd ∘ Prod.snd) m')) (FRANGE (o_f (Prod.snd ∘ Prod.snd) m))) tids ∧
    store_type_extension tenvS tenvS' ∧
    match r with
    | .Rval env' => type_all_env m' tenvS' env' tenv' ∧
      type_sound_invariant st' (extend_dec_env env' env) m' tenvS' ∅ (extend_dec_tenv tenv' tenv)
    | .Rerr (.Rraise err_v) => type_v m' tenvS' 0 err_v Texn ∧
      type_sound_invariant st' env m' tenvS' ∅ tenv
    | .Rerr (.Rabort .Rtype_error) => False
    | .Rerr (.Rabort .Rtimeout_error) => True
    | .Rerr (.Rabort (.Rffi_error _)) => True := by sorry

/- HOL4: ∀(st:'ffi semanticPrimitives$state) env ds extra_checks st' r ctMap tenvS tenv tids tenv'.
   evaluate_decs st env ds = (st',r) ∧
   type_ds extra_checks tenv ds tids tenv' ∧
   type_sound_invariant st env ctMap tenvS tids tenv
   ⇒
   ∃ctMap' tenvS'.
     weakCT ctMap' ctMap ∧
     preserves_datatype_signatures tids ctMap ctMap' ∧
     FRANGE ((SND o SND) o_f ctMap') DIFF FRANGE ((SND o SND) o_f ctMap) ⊆ tids ∧
     store_type_extension tenvS tenvS' ∧
     case r of
     | Rval env' =>
       type_all_env ctMap' tenvS' env' tenv' ∧
       type_sound_invariant st' (extend_dec_env env' env)
         ctMap' tenvS' {} (extend_dec_tenv tenv' tenv)
     | Rerr (Rraise err_v) =>
       type_v 0 ctMap' tenvS' err_v Texn ∧
       type_sound_invariant st' env ctMap' tenvS' {} tenv
     | Rerr (Rabort Rtype_error) => F
     | Rerr (Rabort (Rffi_error _)) => T
     | Rerr (Rabort Rtimeout_error) => T -/
theorem decs_type_sound :
    ∀ (st : state σ) env ds extra_checks st' r m tenvS tenv tids tenv',
    evaluate.evaluate_decs st env ds = (st', r) ∧ type_ds extra_checks tenv ds tids tenv' ∧
    type_sound_invariant st env m tenvS tids tenv →
    ∃ m' tenvS', weakCT m' m ∧ preserves_datatype_signatures tids m m' ∧
    SUBSET (DIFF (FRANGE (o_f (Prod.snd ∘ Prod.snd) m')) (FRANGE (o_f (Prod.snd ∘ Prod.snd) m))) tids ∧
    store_type_extension tenvS tenvS' ∧
    match r with
    | .Rval env' => type_all_env m' tenvS' env' tenv' ∧
      type_sound_invariant st' (extend_dec_env env' env) m' tenvS' ∅ (extend_dec_tenv tenv' tenv)
    | .Rerr (.Rraise err_v) => type_v m' tenvS' 0 err_v Texn ∧
      type_sound_invariant st' env m' tenvS' ∅ tenv
    | .Rerr (.Rabort .Rtype_error) => False
    | .Rerr (.Rabort (.Rffi_error _)) => True
    | .Rerr (.Rabort .Rtimeout_error) => True := by sorry

/- HOL4: ∀(st:'ffi semanticPrimitives$state) env tops r checks ctMap tenvS tenv new_tenv tids.
   semantics_prog st env tops r ∧
   type_ds checks tenv tops tids new_tenv ∧
   type_sound_invariant st env ctMap tenvS tids tenv ⇒
   r ≠ Fail -/
theorem semantics_type_sound :
    ∀ (st : state σ) env tops r checks m tenvS tenv new_tenv tids,
    semantics.semantics_prog st env tops r ∧ type_ds checks tenv tops tids new_tenv ∧
    type_sound_invariant st env m tenvS tids tenv → r ≠ .Fail := by sorry

end typeSound
