import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace

namespace namespaceProps

open «namespace» (id mk_id)

/- HOL4: Definition alist_rel_restr_def:
  (alist_rel_restr R l1 l2 [] ⇔ T) ∧
  (alist_rel_restr R l1 l2 (k1::keys) ⇔
    case ALOOKUP l1 k1 of
    | NONE => F
    | SOME v1 =>
      case ALOOKUP l2 k1 of
      | NONE => F
      | SOME v2 => R k1 v1 v2 ∧ alist_rel_restr R l1 l2 keys) -/
def alist_rel_restr (r : κ → α → β → Prop) (a : List (κ × α)) (b : List (κ × β))
    (keys : List κ) : Prop :=
  ∀ k ∈ keys, ∃ u v, alist.ALOOKUP a k = some u ∧ alist.ALOOKUP b k = some v ∧ r k u v

/- HOL4: Definition alistSub_def:
  alistSub R e1 e2 ⇔ alist_rel_restr R e1 e2 (MAP FST e1) -/
def alistSub (r : κ → α → β → Prop) (a : List (κ × α)) (b : List (κ × β)) : Prop :=
  alist_rel_restr r a b (a.map Prod.fst)

/- HOL4: Definition nsSub_compute_def:
  nsSub_compute path R (Bind e1V e1M) (Bind e2V e2M) ⇔
    alistSub (\k v1 v2. R (mk_id (REVERSE path) k) v1 v2) e1V e2V ∧
    alistSub (\k v1 v2. nsSub_compute (k::path) R v1 v2) e1M e2M -/
def nsSub_compute (path : List μ) (r : id μ ν → α → β → Prop)
    (e₁ : «namespace».«namespace» μ ν α) (e₂ : «namespace».«namespace» μ ν β) : Prop :=
  match e₁, e₂ with
  | .Bind a am, .Bind b bm =>
    alistSub (fun k u v => r (mk_id path.reverse k) u v) a b ∧
    (∀ k ∈ am.map Prod.fst, ∃
      child : {p : μ × «namespace».«namespace» μ ν α // p ∈ am},
      child.val.1 = k ∧ alist.ALOOKUP am k = some child.val.2 ∧
      ∃ other, alist.ALOOKUP bm k = some other ∧ nsSub_compute (k :: path) r child.val.2 other)
termination_by sizeOf e₁
decreasing_by exact «namespace».Aux.child_size_lt child

open Classical

/- HOL4:
   !a b c d. mk_id a b = mk_id c d ⇔ (a = c) ∧ (b = d)
-/
theorem mk_id_11 :
  ∀ (a : List μ) (b : ν) c d, «namespace».mk_id a b = «namespace».mk_id c d ↔ a = c ∧ b = d := by sorry

/- HOL4:
   !mn x. id_to_mods (mk_id mn x) = mn
-/
theorem id_to_mods_mk_id :
  ∀ (mn : List μ) (x : ν), «namespace».id_to_mods («namespace».mk_id mn x) = mn := by sorry

/- HOL4:
   !mn x. id_to_n (mk_id mn x) = x
-/
theorem id_to_namemods_mk_id :
  ∀ (mn : List μ) (x : ν), «namespace».id_to_n («namespace».mk_id mn x) = x := by sorry

/- HOL4:
   !id. ?p n. id = mk_id p n
-/
theorem mk_id_surj :
  ∀ (id : «namespace».id μ ν), ∃ p n, id = «namespace».mk_id p n := by sorry

/- HOL4:
   !id. mk_id (id_to_mods id) (id_to_n id) = id
-/
theorem mk_id_thm :
  ∀ (id : «namespace».id μ ν), «namespace».mk_id («namespace».id_to_mods id) («namespace».id_to_n id) = id := by sorry

/- HOL4:
   (!id x. P id x ⇒ Q id x) ⇒ nsAll P e ⇒ nsAll Q e
-/
theorem nsAll_mono {P : «namespace».id μ ν → α → Prop} :
  (∀ id x, P id x → Q id x) → «namespace».nsAll P e → «namespace».nsAll Q e := by sorry

/- HOL4:
   (!x y z. R1 x y z ⇒ R2 x y z) ⇒ (nsSub R1 e1 e2 ⇒ nsSub R2 e1 e2)
-/
theorem nsSub_mono {R1 : «namespace».id μ ν → α → β → Prop} :
  (∀ x y z, R1 x y z → R2 x y z) → «namespace».nsSub R1 e1 e2 → «namespace».nsSub R2 e1 e2 := by sorry

/- HOL4:
   (!x y z. nsLookup e1 x = SOME y ∧ nsLookup e2 x = SOME z ∧ R1 x y z ⇒ R2 x y z) ⇒ (nsSub R1 e1 e2 ⇒ nsSub R2 e1 e2)
-/
theorem nsSub_mono2 {R1 : «namespace».id μ ν → α → β → Prop} :
  (∀ x y z, «namespace».nsLookup e1 x = some y ∧ «namespace».nsLookup e2 x = some z ∧ R1 x y z → R2 x y z) →
    «namespace».nsSub R1 e1 e2 → «namespace».nsSub R2 e1 e2 := by sorry

/- HOL4:
   (!x y z. R1 x y z ⇒ R2 x y z) ⇒ nsAll2 R1 e1 e2 ⇒ nsAll2 R2 e1 e2
-/
theorem nsAll2_mono {R1 : «namespace».id μ ν → α → β → Prop} :
  (∀ x y z, R1 x y z → R2 x y z) → «namespace».nsAll2 R1 e1 e2 → «namespace».nsAll2 R2 e1 e2 := by sorry

/- HOL4:
   !id. nsLookup nsEmpty id = NONE
-/
theorem nsLookup_nsEmpty :
  ∀ (id : «namespace».id μ ν), «namespace».nsLookup («namespace».nsEmpty : «namespace».«namespace» μ ν α) id =
    none := by sorry

/- HOL4:
   !x y. nsLookupMod nsEmpty (x::y) = NONE
-/
theorem nsLookupMod_nsEmpty :
  ∀ x y, «namespace».nsLookupMod («namespace».nsEmpty : «namespace».«namespace» μ ν α) (x :: y) = none := by sorry

/- HOL4:
   nsOpen [] env = NONE
-/
theorem nsOpen_nil {env : «namespace».«namespace» μ ν α} :
  «namespace».nsOpen [] env = none := by sorry

/- HOL4:
   nsOpen (mn::path) env = nsLookupMod env (mn::path)
-/
theorem nsOpen_cons {env : «namespace».«namespace» μ ν α} :
  «namespace».nsOpen (mn :: path) env = «namespace».nsLookupMod env (mn :: path) := by sorry

/- HOL4:
   nsOpen path env = SOME opened ⇔
   path ≠ [] ∧ nsLookupMod env path = SOME opened
-/
theorem nsOpen_eq_some {env : «namespace».«namespace» μ ν α} :
  «namespace».nsOpen path env = some opened ↔ path ≠ [] ∧ «namespace».nsLookupMod env path = some opened := by sorry

/- HOL4:
   nsLookupMod env (path ++ suffix) =
   case nsLookupMod env path of
   | NONE => NONE
   | SOME opened => nsLookupMod opened suffix
-/
theorem nsLookupMod_append {env : «namespace».«namespace» μ ν α} :
  «namespace».nsLookupMod env (path ++ suffix) = (match «namespace».nsLookupMod env path with | none => none | some opened => «namespace».nsLookupMod opened suffix) := by sorry

/- HOL4:
   ∀env path opened id.
   nsLookupMod env path = SOME opened ⇒
   nsLookup env (mk_id (path ++ id_to_mods id) (id_to_n id)) =
     nsLookup opened id
-/
theorem nsLookup_after_nsLookupMod :
  ∀ (env : «namespace».«namespace» μ ν α) path opened id, «namespace».nsLookupMod env path = some opened →
    «namespace».nsLookup env («namespace».mk_id (path ++ «namespace».id_to_mods id) («namespace».id_to_n id)) =
    «namespace».nsLookup opened id := by sorry

/- HOL4:
   nsLookupMod env path = SOME opened ⇒
   nsLookupMod opened suffix = nsLookupMod env (path ++ suffix)
-/
theorem nsLookupMod_after_nsLookupMod {env : «namespace».«namespace» μ ν α} :
  «namespace».nsLookupMod env path = some opened → «namespace».nsLookupMod opened suffix = «namespace».nsLookupMod
    env (path ++ suffix) := by sorry

/- HOL4:
   nsLookupMod env path = SOME opened ∧ nsAll P env ⇒
   nsAll
     (λid v. P (mk_id (path ++ id_to_mods id) (id_to_n id)) v)
     opened
-/
theorem nsAll_after_nsLookupMod {env : «namespace».«namespace» μ ν α} :
  «namespace».nsLookupMod env path = some opened ∧ «namespace».nsAll P env → «namespace».nsAll (fun id v => P
    («namespace».mk_id (path ++ «namespace».id_to_mods id) («namespace».id_to_n id)) v) opened := by sorry

/- HOL4:
   nsOpen path env = SOME opened ⇒
   nsLookup opened id =
     nsLookup env (mk_id (path ++ id_to_mods id) (id_to_n id))
-/
theorem nsLookup_after_nsOpen {env : «namespace».«namespace» μ ν α} {nameId : «namespace».id μ ν} :
  «namespace».nsOpen path env = some opened → «namespace».nsLookup opened nameId = «namespace».nsLookup env
    («namespace».mk_id (path ++ «namespace».id_to_mods nameId) («namespace».id_to_n nameId)) := by sorry

/- HOL4:
   nsOpen path env = SOME opened ⇒
   nsLookupMod opened suffix = nsLookupMod env (path ++ suffix)
-/
theorem nsLookupMod_after_nsOpen {env : «namespace».«namespace» μ ν α} :
  «namespace».nsOpen path env = some opened → «namespace».nsLookupMod opened suffix = «namespace».nsLookupMod env
    (path ++ suffix) := by sorry

/- HOL4:
   nsOpen path env = SOME opened ∧ nsAll P env ⇒
   nsAll
     (λid v. P (mk_id (path ++ id_to_mods id) (id_to_n id)) v)
     opened
-/
theorem nsAll_after_nsOpen {env : «namespace».«namespace» μ ν α} :
  «namespace».nsOpen path env = some opened ∧ «namespace».nsAll P env → «namespace».nsAll (fun id v => P
    («namespace».mk_id (path ++ «namespace».id_to_mods id) («namespace».id_to_n id)) v) opened := by sorry

/- HOL4:
   nsOpen path env1 = SOME opened1 ∧
   (∀p. nsLookupMod env1 p = NONE ⇔ nsLookupMod env2 p = NONE) ⇒
   ∃opened2. nsOpen path env2 = SOME opened2
-/
theorem nsOpen_some_from_same_mod_domain {env1 : «namespace».«namespace» μ ν α} {env2 : «namespace».«namespace» μ ξ β} :
  «namespace».nsOpen path env1 = some opened1 ∧ (∀ p, «namespace».nsLookupMod env1 p = none ↔
    «namespace».nsLookupMod env2 p = none) → (∃ opened2, «namespace».nsOpen path env2 = some opened2) := by sorry

/- HOL4:
   nsAll2 R env1 env2 ∧ nsOpen path env1 = SOME opened1 ⇒
   ∃opened2.
     nsOpen path env2 = SOME opened2 ∧
     nsAll2
       (λid. R (mk_id (path ++ id_to_mods id) (id_to_n id)))
       opened1 opened2
-/
theorem nsAll2_after_nsOpen {R : «namespace».id μ ν → α → β → Prop} :
  «namespace».nsAll2 R env1 env2 ∧ «namespace».nsOpen path env1 = some opened1 → (∃ opened2, «namespace».nsOpen
    path env2 = some opened2 ∧ «namespace».nsAll2 (fun id => R («namespace».mk_id (path ++ «namespace».id_to_mods
    id) («namespace».id_to_n id))) opened1 opened2) := by sorry

/- HOL4:
   nsAll2 R env1 env2 ⇒ nsAll2 (λid y x. R id x y) env2 env1
-/
theorem nsAll2_flip {R : «namespace».id μ ν → α → β → Prop} :
  «namespace».nsAll2 R env1 env2 → «namespace».nsAll2 (fun id y x => R id x y) env2 env1 := by sorry

/- HOL4:
   nsAll2 R env1 env2 ∧ nsOpen path env2 = SOME opened2 ⇒
   ∃opened1.
     nsOpen path env1 = SOME opened1 ∧
     nsAll2
       (λid. R (mk_id (path ++ id_to_mods id) (id_to_n id)))
       opened1 opened2
-/
theorem nsAll2_before_nsOpen {R : «namespace».id μ ν → α → β → Prop} :
  «namespace».nsAll2 R env1 env2 ∧ «namespace».nsOpen path env2 = some opened2 → (∃ opened1, «namespace».nsOpen
    path env1 = some opened1 ∧ «namespace».nsAll2 (fun id => R («namespace».mk_id (path ++ «namespace».id_to_mods
    id) («namespace».id_to_n id))) opened1 opened2) := by sorry

/- HOL4:
   !env. nsAppend env nsEmpty = env ∧ nsAppend nsEmpty env = env
-/
theorem nsAppend_nsEmpty :
  ∀ (env : «namespace».«namespace» μ ν α), «namespace».nsAppend env «namespace».nsEmpty = env ∧
    «namespace».nsAppend «namespace».nsEmpty env = env := by sorry

/- HOL4:
   alist_to_ns [] = nsEmpty
-/
theorem alist_to_ns_nil :
  «namespace».alist_to_ns [] = («namespace».nsEmpty : «namespace».«namespace» μ ν α) := by sorry

/- HOL4:
   !r env. nsSub r nsEmpty env
-/
theorem nsSub_nsEmpty :
  ∀ (r : «namespace».id μ ν → α → β → Prop) env, «namespace».nsSub r «namespace».nsEmpty env := by sorry

/- HOL4:
   !f. nsAll f nsEmpty
-/
theorem nsAll_nsEmpty :
  ∀ (f : «namespace».id μ ν → α → Prop), «namespace».nsAll f «namespace».nsEmpty := by sorry

/- HOL4:
   !f. nsAll2 f nsEmpty nsEmpty
-/
theorem nsAll2_nsEmpty :
  ∀ (f : «namespace».id μ ν → α → β → Prop), «namespace».nsAll2 f «namespace».nsEmpty «namespace».nsEmpty := by sorry

/- HOL4:
   nsDom nsEmpty = {}
-/
theorem nsDom_nsEmpty :
  «namespace».nsDom («namespace».nsEmpty : «namespace».«namespace» μ ν α) = ∅ := by sorry

/- HOL4:
   nsDomMod nsEmpty = {[]}
-/
theorem nsDomMod_nsEmpty :
  «namespace».nsDomMod («namespace».nsEmpty : «namespace».«namespace» μ ν α) = (pred_set.INSERT [] ∅) := by sorry

/- HOL4:
   !f. nsMap f nsEmpty = nsEmpty
-/
theorem nsMap_nsEmpty :
  ∀ (f : α → β), «namespace».nsMap f («namespace».nsEmpty : «namespace».«namespace» μ ν α) = «namespace».nsEmpty := by sorry

/- HOL4:
   !x y env. nsBind x y env ≠ nsEmpty
-/
theorem nsBind_nsEmpty :
  ∀ x y (env : «namespace».«namespace» μ ν α), «namespace».nsBind x y env ≠ «namespace».nsEmpty := by sorry

/- HOL4:
   nsLookup (Bind v []) k = SOME x ⇔
   ∃y. k = Short y ∧ ALOOKUP v y = SOME x
-/
theorem nsLookup_Bind_v_some {k : «namespace».id μ ν} {x : α} :
  «namespace».nsLookup («namespace».«namespace».Bind v []) k = some x ↔ (∃ y, k = «namespace».id.Short y ∧
    alist.ALOOKUP v y = some x) := by sorry

/- HOL4:
   !k v l. alist_to_ns ((k,v)::l) = nsBind k v (alist_to_ns l)
-/
theorem alist_to_ns_cons :
  ∀ (k : ν) (v : α) l, («namespace».alist_to_ns ((k, v) :: l) : «namespace».«namespace» μ ν α) =
    «namespace».nsBind k v («namespace».alist_to_ns l) := by sorry

/- HOL4:
   !k v e1 e2. nsAppend (nsBind k v e1) e2 = nsBind k v (nsAppend e1 e2)
-/
theorem nsAppend_nsBind :
  ∀ k v (e1 : «namespace».«namespace» μ ν α) e2, «namespace».nsAppend («namespace».nsBind k v e1) e2 =
    «namespace».nsBind k v («namespace».nsAppend e1 e2) := by sorry

/- HOL4:
   !al1 al2. nsAppend (alist_to_ns al1) (alist_to_ns al2) = alist_to_ns (al1 ++ al2)
-/
theorem nsAppend_alist_to_ns :
  ∀ (al1 : List (ν × α)) al2, «namespace».nsAppend («namespace».alist_to_ns al1) («namespace».alist_to_ns al2) =
    («namespace».alist_to_ns (al1 ++ al2) : «namespace».«namespace» μ ν α) := by sorry

/- HOL4:
   !e1 e2 e3. nsAppend e1 (nsAppend e2 e3) = nsAppend (nsAppend e1 e2) e3
-/
theorem nsAppend_assoc :
  ∀ (e1 : «namespace».«namespace» μ ν α) e2 e3, «namespace».nsAppend e1 («namespace».nsAppend e2 e3) =
    «namespace».nsAppend («namespace».nsAppend e1 e2) e3 := by sorry

/- HOL4:
   (!n v e. nsLookup (nsBind n v e) (Short n) = SOME v) ∧
   (!n n' v e. n ≠ Short n' ⇒ nsLookup (nsBind n' v e) n = nsLookup e n)
-/
theorem nsLookup_nsBind :
  (∀ n v (e : «namespace».«namespace» μ ν α), «namespace».nsLookup («namespace».nsBind n v e)
    («namespace».id.Short n) = some v) ∧ (∀ n n' v (e : «namespace».«namespace» ξ ζ β), n ≠ «namespace».id.Short
    n' → «namespace».nsLookup («namespace».nsBind n' v e) n = «namespace».nsLookup e n) := by sorry

/- HOL4:
   !n x e. nsAppend (nsSing n x) e = nsBind n x e
-/
theorem nsAppend_nsSing :
  ∀ n x (e : «namespace».«namespace» μ ν α), «namespace».nsAppend («namespace».nsSing n x) e = «namespace».nsBind
    n x e := by sorry

/- HOL4:
   !n v id. nsLookup (nsSing n v) id = if id = Short n then SOME v else NONE
-/
theorem nsLookup_nsSing :
  ∀ n (v : α) (id : «namespace».id μ ν), «namespace».nsLookup («namespace».nsSing n v) id = (if id =
    «namespace».id.Short n then some v else none) := by sorry

/- HOL4:
   !R n v. nsAll R (nsSing n v) ⇔ R (Short n) v
-/
theorem nsAll_nsSing :
  ∀ (R : «namespace».id μ ν → α → Prop) n v, «namespace».nsAll R («namespace».nsSing n v) ↔ R
    («namespace».id.Short n) v := by sorry

/- HOL4:
   !R n1 v1 n2 v2. nsAll2 R (nsSing n1 v1) (nsSing n2 v2) ⇔ n1 = n2 ∧ R (Short n1) v1 v2
-/
theorem nsAll2_nsSing :
  ∀ (R : «namespace».id μ ν → α → β → Prop) n1 v1 n2 v2, «namespace».nsAll2 R («namespace».nsSing n1 v1)
    («namespace».nsSing n2 v2) ↔ n1 = n2 ∧ R («namespace».id.Short n1) v1 v2 := by sorry

/- HOL4:
   !f x v. nsMap f (nsSing x v) = nsSing x (f v)
-/
theorem nsMap_nsSing :
  ∀ (f : α → β) (x : ν) v, «namespace».nsMap f ((«namespace».nsSing x v : «namespace».«namespace» μ ν α)) =
    «namespace».nsSing x (f v) := by sorry

/- HOL4:
   !n1 n2 v. nsLookupMod (nsSing n2 v) n1 = if n1 = [] then SOME (nsSing n2 v) else NONE
-/
theorem nsLookupMod_nsSing :
  ∀ (n1 : List μ) (n2 : ν) (v : α), «namespace».nsLookupMod («namespace».nsSing n2 v) n1 = (if n1 = [] then some
    («namespace».nsSing n2 v) else none) := by sorry

/- HOL4:
   !x y n x' y' n'. nsBind x y n = nsBind x' y' n' ⇔ x = x' ∧ y = y' ∧ n = n'
-/
theorem nsBind_11 :
  ∀ x y (n : «namespace».«namespace» μ ν α) x' y' n', «namespace».nsBind x y n = «namespace».nsBind x' y' n' ↔ x =
    x' ∧ y = y' ∧ n = n' := by sorry

/- HOL4:
   !x y n. nsDom (nsBind x y n) = Short x INSERT nsDom n
-/
theorem nsDom_nsBind :
  ∀ x y (n : «namespace».«namespace» μ ν α), «namespace».nsDom («namespace».nsBind x y n) = pred_set.INSERT
    («namespace».id.Short x) («namespace».nsDom n) := by sorry

/- HOL4:
   !x y. nsDom (nsSing x y) = {Short x}
-/
theorem nsDom_nsSing :
  ∀ (x : ν) (y : α), «namespace».nsDom ((«namespace».nsSing x y : «namespace».«namespace» μ ν α)) =
    (pred_set.INSERT («namespace».id.Short x) ∅) := by sorry

/- HOL4:
   !x y n. nsDomMod (nsBind x y n) = nsDomMod n
-/
theorem nsDomMod_nsBind :
  ∀ x y (n : «namespace».«namespace» μ ν α), «namespace».nsDomMod («namespace».nsBind x y n) =
    «namespace».nsDomMod n := by sorry

/- HOL4:
   !x y. nsDomMod (nsSing x y) = {[]}
-/
theorem nsDomMod_nsSing :
  ∀ (x : ν) (y : α), «namespace».nsDomMod ((«namespace».nsSing x y : «namespace».«namespace» μ ν α)) =
    (pred_set.INSERT [] ∅) := by sorry

/- HOL4:
   !l x y. nsLookupMod (alist_to_ns l) (x::y) = NONE
-/
theorem nsLookupMod_alist_to_ns :
  ∀ (l : List (ν × α)) (x : μ) y, «namespace».nsLookupMod («namespace».alist_to_ns l) (x :: y) = none := by sorry

/- HOL4:
   !l1 l2. alist_to_ns l1 = alist_to_ns l2 ⇔ l1 = l2
-/
theorem alist_to_ns_11 :
  ∀ (l1 : List (ν × α)) l2, («namespace».alist_to_ns l1 : «namespace».«namespace» μ ν α) = «namespace».alist_to_ns
    l2 ↔ l1 = l2 := by sorry

/- HOL4:
   !n v t.
    nsLookup n v = SOME t
    ⇒
    ?m. nsLookupMod n (id_to_mods v) = SOME m ∧ nsLookup m (Short (id_to_n v)) = SOME t
-/
theorem nsLookup_to_nsLookupMod :
  ∀ (n : «namespace».«namespace» μ ν α) v t, «namespace».nsLookup n v = some t → (∃ m, «namespace».nsLookupMod n
    («namespace».id_to_mods v) = some m ∧ «namespace».nsLookup m («namespace».id.Short («namespace».id_to_n v)) =
    some t) := by sorry

/- HOL4:
   !l id v. nsLookup (alist_to_ns l) id = SOME v ⇔ ?x'. id = Short x' ∧ ALOOKUP l x' = SOME v
-/
theorem nsLookup_alist_to_ns_some :
  ∀ (l : List (ν × α)) (id : «namespace».id μ ν) v, «namespace».nsLookup («namespace».alist_to_ns l) id = some v ↔
    (∃ x', id = «namespace».id.Short x' ∧ alist.ALOOKUP l x' = some v) := by sorry

/- HOL4:
   !l id. nsLookup (alist_to_ns l) id = NONE ⇔ !x'. id = Short x' ⇒ ALOOKUP l x' = NONE
-/
theorem nsLookup_alist_to_ns_none :
  ∀ (l : List (ν × α)) (id : «namespace».id μ ν), «namespace».nsLookup («namespace».alist_to_ns l) id = none ↔ (∀
    x', id = «namespace».id.Short x' → alist.ALOOKUP l x' = none) := by sorry

/- HOL4:
   !l. nsDom (alist_to_ns l) = set (MAP (Short o FST) l)
-/
theorem nsDom_alist_to_ns :
  ∀ (l : List (ν × α)), «namespace».nsDom ((«namespace».alist_to_ns l : «namespace».«namespace» μ ν α)) = list.set
    (List.map («namespace».id.Short ∘ Prod.fst) l) := by sorry

/- HOL4:
   !mn e id.
    nsLookup (nsLift mn e) id =
    case id of
    | Long mn' id' =>
      if mn = mn' then
        nsLookup e id'
      else
        NONE
    | Short _ => NONE
-/
theorem nsLookup_nsLift :
  ∀ mn (e : «namespace».«namespace» μ ν α) id, «namespace».nsLookup («namespace».nsLift mn e) id = (match id with
    | «namespace».id.Long mn' id' => (if mn = mn' then «namespace».nsLookup e id' else none) |
    «namespace».id.Short _ => none) := by sorry

/- HOL4:
   !mn e path.
    nsLookupMod (nsLift mn e) path =
    case path of
    | [] => SOME (nsLift mn e)
    | (mn'::path') =>
      if mn = mn' then
        nsLookupMod e path'
      else
        NONE
-/
theorem nsLookupMod_nsLift :
  ∀ mn (e : «namespace».«namespace» μ ν α) path, «namespace».nsLookupMod («namespace».nsLift mn e) path = (match
    path with | [] => some («namespace».nsLift mn e) | mn' :: path' => (if mn = mn' then «namespace».nsLookupMod e
    path' else none)) := by sorry

/- HOL4:
   !m ns ns' m' id n.
   nsLookup (nsAppend (nsLift m ns) ns') (Short n) = nsLookup ns' (Short n) ∧
   nsLookup (nsAppend (nsLift m ns) ns') (Long m' id) =
     if m = m' then nsLookup ns id else nsLookup ns' (Long m' id)
-/
theorem nsLookup_nsLift_append :
  ∀ m (ns : «namespace».«namespace» μ ν α) ns' m' id n, «namespace».nsLookup («namespace».nsAppend
    («namespace».nsLift m ns) ns') («namespace».id.Short n) = «namespace».nsLookup ns' («namespace».id.Short n) ∧
    «namespace».nsLookup («namespace».nsAppend («namespace».nsLift m ns) ns') («namespace».id.Long m' id) = (if m
    = m' then «namespace».nsLookup ns id else «namespace».nsLookup ns' («namespace».id.Long m' id)) := by sorry

/- HOL4:
   ∀e1 id e2.
    nsLookup (nsAppend e1 e2) id = NONE
    ⇔
    (nsLookup e1 id = NONE ∧
     (nsLookup e2 id = NONE ∨
      ?p1 p2 e3. p1 ≠ [] ∧ id_to_mods id = p1++p2 ∧ nsLookupMod e1 p1 = SOME e3))
-/
theorem nsLookup_nsAppend_none :
  ∀ (e1 : «namespace».«namespace» μ ν α) id e2, «namespace».nsLookup («namespace».nsAppend e1 e2) id = none ↔
    «namespace».nsLookup e1 id = none ∧ («namespace».nsLookup e2 id = none ∨ (∃ p1 p2 e3, p1 ≠ [] ∧
    «namespace».id_to_mods id = p1 ++ p2 ∧ «namespace».nsLookupMod e1 p1 = some e3)) := by sorry

/- HOL4:
   ∀e1 id e2 v.
    nsLookup (nsAppend e1 e2) id = SOME v
    ⇔
    nsLookup e1 id = SOME v ∨
    (nsLookup e1 id = NONE ∧ nsLookup e2 id = SOME v ∧
     !p1 p2. p1 ≠ [] ∧ id_to_mods id = p1++p2 ⇒ nsLookupMod e1 p1 = NONE)
-/
theorem nsLookup_nsAppend_some :
  ∀ (e1 : «namespace».«namespace» μ ν α) id e2 v, «namespace».nsLookup («namespace».nsAppend e1 e2) id = some v ↔
    «namespace».nsLookup e1 id = some v ∨ «namespace».nsLookup e1 id = none ∧ «namespace».nsLookup e2 id = some v
    ∧ (∀ p1 p2, p1 ≠ [] ∧ «namespace».id_to_mods id = p1 ++ p2 → «namespace».nsLookupMod e1 p1 = none) := by sorry

/- HOL4:
   !l. nsAppend (alist_to_ns l) e = nsBindList l e
-/
theorem nsAppend_to_nsBindList {e : «namespace».«namespace» μ ν α} :
  ∀ l, «namespace».nsAppend («namespace».alist_to_ns l) e = «namespace».nsBindList l e := by sorry

/- HOL4:
   !e1 e2 path.
    nsLookupMod (nsAppend e1 e2) path = NONE
    ⇔
    (nsLookupMod e1 path = NONE ∧
     (nsLookupMod e2 path = NONE ∨
      ?p1 p2 e3. p1 ≠ [] ∧ path = p1++p2 ∧ nsLookupMod e1 p1 = SOME e3))
-/
theorem nsLookupMod_nsAppend_none :
  ∀ (e1 : «namespace».«namespace» μ ν α) e2 path, «namespace».nsLookupMod («namespace».nsAppend e1 e2) path = none
    ↔ «namespace».nsLookupMod e1 path = none ∧ («namespace».nsLookupMod e2 path = none ∨ (∃ p1 p2 e3, p1 ≠ [] ∧
    path = p1 ++ p2 ∧ «namespace».nsLookupMod e1 p1 = some e3)) := by sorry

/- HOL4:
   !e1 e2 path.
    (nsLookupMod (nsAppend e1 e2) path = SOME x
     ⇔
     if path = [] then x = nsAppend e1 e2 else
     nsLookupMod e1 path = SOME x ∨
      (nsLookupMod e2 path = SOME x ∧
      !p1 p2. p1 ≠ [] ∧ path = p1++p2 ⇒ nsLookupMod e1 p1 = NONE))
-/
theorem nsLookupMod_nsAppend_some :
  ∀ (e1 : «namespace».«namespace» μ ν α) e2 path, «namespace».nsLookupMod («namespace».nsAppend e1 e2) path = some
    x ↔ (if path = [] then x = «namespace».nsAppend e1 e2 else «namespace».nsLookupMod e1 path = some x ∨
    «namespace».nsLookupMod e2 path = some x ∧ (∀ p1 p2, p1 ≠ [] ∧ path = p1 ++ p2 → «namespace».nsLookupMod e1 p1
    = none)) := by sorry

/- HOL4:
   !x y. nsDom (nsAppend (alist_to_ns x) y) = set (MAP (Short o FST) x) ∪ nsDom y
-/
theorem nsDom_nsAppend_alist :
  ∀ x (y : «namespace».«namespace» μ ν α), «namespace».nsDom («namespace».nsAppend («namespace».alist_to_ns x) y)
    = pred_set.UNION (list.set (List.map («namespace».id.Short ∘ Prod.fst) x)) («namespace».nsDom y) := by sorry

/- HOL4:
   !e. nsAll (\n x. T) e
-/
theorem eALL_T :
  ∀ (e : «namespace».«namespace» μ ν α), «namespace».nsAll (fun n x => True) e := by sorry

/- HOL4:
   !env x P v. nsAll P env ∧ nsLookup env x = SOME v ⇒ P x v
-/
theorem nsLookup_nsAll :
  ∀ (env : «namespace».«namespace» μ ν α) x P v, «namespace».nsAll P env ∧ «namespace».nsLookup env x = some v → P
    x v := by sorry

/- HOL4:
   !f e1 e2. nsAll f e1 ∧ nsAll f e2 ⇒ nsAll f (nsAppend e1 e2)
-/
theorem nsAll_nsAppend :
  ∀ f (e1 : «namespace».«namespace» μ ν α) e2, «namespace».nsAll f e1 ∧ «namespace».nsAll f e2 → «namespace».nsAll
    f («namespace».nsAppend e1 e2) := by sorry

/- HOL4:
   !P x v e. P (Short x) v ∧ nsAll P e ⇒ nsAll P (nsBind x v e)
-/
theorem nsAll_nsBind :
  ∀ P x v (e : «namespace».«namespace» μ ν α), P («namespace».id.Short x) v ∧ «namespace».nsAll P e →
    «namespace».nsAll P («namespace».nsBind x v e) := by sorry

/- HOL4:
   !P x v e. (x = NONE ∨ ?n. x = SOME n ∧ P (Short n) v) ∧ nsAll P e ⇒ nsAll P (nsOptBind x v e)
-/
theorem nsAll_nsOptBind :
  ∀ P x v (e : «namespace».«namespace» μ ν α), (x = none ∨ (∃ n, x = some n ∧ P («namespace».id.Short n) v)) ∧
    «namespace».nsAll P e → «namespace».nsAll P («namespace».nsOptBind x v e) := by sorry

/- HOL4:
   !R l. EVERY (λ(n,v). R (Short n) v) l ⇒ nsAll R (alist_to_ns l)
-/
theorem nsAll_alist_to_ns :
  ∀ (R : «namespace».id μ ν → α → Prop) l, list.EVERY (fun | (n, v) => R («namespace».id.Short n) v) l →
    «namespace».nsAll R («namespace».alist_to_ns l) := by sorry

/- HOL4:
   !R mn e. nsAll R (nsLift mn e) ⇔ nsAll (\id. R (Long mn id)) e
-/
theorem nsAll_nsLift :
  ∀ (R : «namespace».id μ ν → α → Prop) mn e, «namespace».nsAll R («namespace».nsLift mn e) ↔ «namespace».nsAll
    (fun id => R («namespace».id.Long mn id)) e := by sorry

/- HOL4:
   !P n1 n2. nsAll P (nsAppend n1 n2) ⇒ nsAll P n1
-/
theorem nsAll_nsAppend_left :
  ∀ P (n1 : «namespace».«namespace» μ ν α) n2, «namespace».nsAll P («namespace».nsAppend n1 n2) →
    «namespace».nsAll P n1 := by sorry

/- HOL4:
   !P Q e1 e2. nsSub (\id x y. P id x y ∧ Q id x y) e1 e2 ⇔ nsSub P e1 e2 ∧
  nsSub Q e1 e2
-/
theorem nsSub_conj :
  ∀ (P : «namespace».id μ ν → α → β → Prop) Q e1 e2, «namespace».nsSub (fun id x y => P id x y ∧ Q id x y) e1 e2 ↔
    «namespace».nsSub P e1 e2 ∧ «namespace».nsSub Q e1 e2 := by sorry

/- HOL4:
   !P R. (!n x. P n x ⇒ R n x x) ⇒ !e. nsAll P e ⇒ nsSub R e e
-/
theorem nsSub_refl :
  ∀ (P : «namespace».id μ ν → α → Prop) R, (∀ n x, P n x → R n x x) → (∀ e, «namespace».nsAll P e →
    «namespace».nsSub R e e) := by sorry

/- HOL4:
   !R x v1 v2 e1 e2.
     R (Short x) v1 v2 ∧ nsSub R e1 e2 ⇒ nsSub R (nsBind x v1 e1) (nsBind x v2 e2)
-/
theorem nsSub_nsBind :
  ∀ (R : «namespace».id μ ν → α → β → Prop) x v1 v2 e1 e2, R («namespace».id.Short x) v1 v2 ∧ «namespace».nsSub R
    e1 e2 → «namespace».nsSub R («namespace».nsBind x v1 e1) («namespace».nsBind x v2 e2) := by sorry

/- HOL4:
   !R e1 e2 e2'. nsSub R e1 e1 ∧ nsSub R e2 e2' ⇒ nsSub R (nsAppend e1 e2) (nsAppend e1 e2')
-/
theorem nsSub_nsAppend2 :
  ∀ R (e1 : «namespace».«namespace» μ ν α) e2 e2', «namespace».nsSub R e1 e1 ∧ «namespace».nsSub R e2 e2' →
    «namespace».nsSub R («namespace».nsAppend e1 e2) («namespace».nsAppend e1 e2') := by sorry

/- HOL4:
   !R mn e1 e1' e2 e2'.
    nsSub (\id. R (Long mn id)) e1 e1' ∧
    nsSub R e2 e2'
    ⇒
    nsSub R (nsAppend (nsLift mn e1) e2) (nsAppend (nsLift mn e1') e2')
-/
theorem nsSub_nsAppend_lift :
  ∀ (R : «namespace».id μ ν → α → β → Prop) mn e1 e1' e2 e2', «namespace».nsSub (fun id => R («namespace».id.Long
    mn id)) e1 e1' ∧ «namespace».nsSub R e2 e2' → «namespace».nsSub R («namespace».nsAppend («namespace».nsLift mn
    e1) e2) («namespace».nsAppend («namespace».nsLift mn e1') e2') := by sorry

/- HOL4:
   !R e1 e2 keys.
    alist_rel_restr R e1 e2 keys ⇔
      !k. MEM k keys ⇒ ?v1 v2. ALOOKUP e1 k = SOME v1 ∧ ALOOKUP e2 k = SOME v2 ∧ R k v1 v2
-/
theorem alist_rel_restr_thm :
  ∀ (R : ν → α → β → Prop) e1 e2 keys, namespaceProps.alist_rel_restr R e1 e2 keys ↔ (∀ k, List.Mem k keys → (∃ v1
    v2, alist.ALOOKUP e1 k = some v1 ∧ alist.ALOOKUP e2 k = some v2 ∧ R k v1 v2)) := by sorry

/- HOL4:
   !l1 l2 l1' l2' R R'.
    l1 = l1' ∧ l2 = l2' ∧ (!n x y. ALOOKUP l1' n = SOME x ∧ ALOOKUP l2' n = SOME y ⇒ R n x y = R' n x y) ⇒
    (alistSub R l1 l2 ⇔ alistSub R' l1' l2')
-/
theorem alistSub_cong :
  ∀ l1 l2 l1' l2' (R : ν → α → β → Prop) R', l1 = l1' ∧ l2 = l2' ∧ (∀ n x y, alist.ALOOKUP l1' n = some x ∧
    alist.ALOOKUP l2' n = some y → R n x y = R' n x y) → namespaceProps.alistSub R l1 l2 ↔ namespaceProps.alistSub
    R' l1' l2' := by sorry

/- HOL4:
   !e p k. nsLookup (FOLDR nsLift e p) (mk_id p k) = nsLookup e (Short k)
-/
theorem nsLookup_FOLDR_nsLift :
  ∀ (e : «namespace».«namespace» μ ν α) p k, «namespace».nsLookup (List.foldr «namespace».nsLift e p)
    («namespace».mk_id p k) = «namespace».nsLookup e («namespace».id.Short k) := by sorry

/- HOL4:
   !e p id v.
    nsLookup (FOLDR nsLift e p) id = SOME v ⇔
    (p = [] ∧ nsLookup e id = SOME v) ∨
    (p ≠ [] ∧ ?p2 n. id = mk_id (p++p2) n ∧ nsLookup e (mk_id p2 n) = SOME v)
-/
theorem nsLookup_FOLDR_nsLift_some :
  ∀ (e : «namespace».«namespace» μ ν α) p id v, «namespace».nsLookup (List.foldr «namespace».nsLift e p) id = some
    v ↔ p = [] ∧ «namespace».nsLookup e id = some v ∨ p ≠ [] ∧ (∃ p2 n, id = «namespace».mk_id (p ++ p2) n ∧
    «namespace».nsLookup e («namespace».mk_id p2 n) = some v) := by sorry

/- HOL4:
   !e p1 p2. nsLookupMod (FOLDR nsLift e p1) p2 = NONE ⇔
    (IS_PREFIX p1 p2 ∨ IS_PREFIX p2 p1) ⇒
    ?p3. p2 = p1++p3 ∧ nsLookupMod e p3 = NONE
-/
theorem nsLookupMod_FOLDR_nsLift_none :
  ∀ (e : «namespace».«namespace» μ ν α) p1 p2, «namespace».nsLookupMod (List.foldr «namespace».nsLift e p1) p2 =
    none ↔ (List.IsPrefix p2 p1 ∨ List.IsPrefix p1 p2 → (∃ p3, p2 = p1 ++ p3 ∧ «namespace».nsLookupMod e p3 =
    none)) := by sorry

/- HOL4:
   !P Q e1 e2. nsAll2 (\id x y. P id x y ∧ Q id x y) e1 e2 ⇔ nsAll2 P e1 e2 ∧ nsAll2 Q e1 e2
-/
theorem nsAll2_conj :
  ∀ (P : «namespace».id μ ν → α → β → Prop) Q e1 e2, «namespace».nsAll2 (fun id x y => P id x y ∧ Q id x y) e1 e2
    ↔ «namespace».nsAll2 P e1 e2 ∧ «namespace».nsAll2 Q e1 e2 := by sorry

/- HOL4:
   !R e1 e2 n v1.
    nsLookup e1 n = SOME v1 ∧
    nsAll2 R e1 e2
    ⇒
    ?v2. nsLookup e2 n = SOME v2 ∧ R n v1 v2
-/
theorem nsAll2_nsLookup1 :
  ∀ (R : «namespace».id μ ν → α → β → Prop) e1 e2 n v1, «namespace».nsLookup e1 n = some v1 ∧ «namespace».nsAll2 R
    e1 e2 → (∃ v2, «namespace».nsLookup e2 n = some v2 ∧ R n v1 v2) := by sorry

/- HOL4:
   !R e1 e2 n v2.
    nsLookup e2 n = SOME v2 ∧
    nsAll2 R e1 e2
    ⇒
    ?v1. nsLookup e1 n = SOME v1 ∧ R n v1 v2
-/
theorem nsAll2_nsLookup2 :
  ∀ (R : «namespace».id μ ν → α → β → Prop) e1 e2 n v2, «namespace».nsLookup e2 n = some v2 ∧ «namespace».nsAll2 R
    e1 e2 → (∃ v1, «namespace».nsLookup e1 n = some v1 ∧ R n v1 v2) := by sorry

/- HOL4:
   !R e1 e2 n.
    nsAll2 R e1 e2
    ⇒
    (nsLookup e1 n = NONE ⇔ nsLookup e2 n = NONE)
-/
theorem nsAll2_nsLookup_none :
  ∀ (R : «namespace».id μ ν → α → β → Prop) e1 e2 n, «namespace».nsAll2 R e1 e2 → «namespace».nsLookup e1 n = none
    ↔ «namespace».nsLookup e2 n = none := by sorry

/- HOL4:
   !R x v1 v2 e1 e2.
     R (Short x) v1 v2 ∧ nsAll2 R e1 e2 ⇒ nsAll2 R (nsBind x v1 e1) (nsBind x v2 e2)
-/
theorem nsAll2_nsBind :
  ∀ (R : «namespace».id μ ν → α → β → Prop) x v1 v2 e1 e2, R («namespace».id.Short x) v1 v2 ∧ «namespace».nsAll2 R
    e1 e2 → «namespace».nsAll2 R («namespace».nsBind x v1 e1) («namespace».nsBind x v2 e2) := by sorry

/- HOL4:
   !R l1 l2 e1 e2.
     LIST_REL (\(x,y) (x',y'). x = x' ∧ R (Short x) y y') l1 l2 ∧ nsAll2 R e1 e2
     ⇒
     nsAll2 R (nsBindList l1 e1) (nsBindList l2 e2)
-/
theorem nsAll2_nsBindList :
  ∀ (R : «namespace».id μ ν → α → β → Prop) l1 l2 e1 e2, list.LIST_REL (fun | (x, y) => (fun | (x', y') => x = x' ∧ R («namespace».id.Short x) y y')) l1 l2 ∧ «namespace».nsAll2 R e1 e2 → «namespace».nsAll2 R («namespace».nsBindList l1 e1) («namespace».nsBindList l2 e2) := by sorry

/- HOL4:
   !R e1 e1' e2 e2'.
    nsAll2 R e1 e2 ∧ nsAll2 R e1' e2' ⇒ nsAll2 R (nsAppend e1 e1') (nsAppend e2 e2')
-/
theorem nsAll2_nsAppend :
  ∀ (R : «namespace».id μ ν → α → β → Prop) e1 e1' e2 e2', «namespace».nsAll2 R e1 e2 ∧ «namespace».nsAll2 R e1'
    e2' → «namespace».nsAll2 R («namespace».nsAppend e1 e1') («namespace».nsAppend e2 e2') := by sorry

/- HOL4:
   !R l1 l2. LIST_REL (\(x,y) (x',y'). x = x' ∧ R (Short x) y y') l1 l2 ⇒ nsAll2 R (alist_to_ns l1) (alist_to_ns l2)
-/
theorem nsAll2_alist_to_ns :
  ∀ (R : «namespace».id μ ν → α → β → Prop) l1 l2, list.LIST_REL (fun | (x, y) => (fun | (x', y') => x = x' ∧ R («namespace».id.Short x) y y')) l1 l2 → «namespace».nsAll2 R («namespace».alist_to_ns l1) («namespace».alist_to_ns l2) := by sorry

/- HOL4:
   !R mn e1 e2. nsAll2 R (nsLift mn e1) (nsLift mn e2) ⇔ nsAll2 (\id. R (Long mn id)) e1 e2
-/
theorem nsAll2_nsLift :
  ∀ (R : «namespace».id μ ν → α → β → Prop) mn e1 e2, «namespace».nsAll2 R («namespace».nsLift mn e1)
    («namespace».nsLift mn e2) ↔ «namespace».nsAll2 (fun id => R («namespace».id.Long mn id)) e1 e2 := by sorry

/- HOL4:
   !f l. nsMap f (alist_to_ns l) = alist_to_ns (MAP (\(k,v). (k, f v)) l)
-/
theorem nsMap_alist_to_ns :
  ∀ (f : α → β) (l : List (ν × α)), «namespace».nsMap f ((«namespace».alist_to_ns l : «namespace».«namespace» μ ν
    α)) = «namespace».alist_to_ns (List.map (fun | (k, v) => (k, f v)) l) := by sorry

/- HOL4:
   ∀g e f. nsMap f (nsMap g e) = nsMap (f o g) e
-/
theorem nsMap_compose :
  ∀ (g : α → β) (e : «namespace».«namespace» μ ν α) (f : β → γ), «namespace».nsMap f («namespace».nsMap g e) =
    «namespace».nsMap (f ∘ g) e := by sorry

/- HOL4:
   ∀ns. nsMap I ns = ns
-/
theorem nsMap_I :
  ∀ (ns : «namespace».«namespace» μ ν α), «namespace».nsMap _root_.id ns = ns := by sorry

/- HOL4:
   !n1 n2 f. nsMap f (nsAppend n1 n2) = nsAppend (nsMap f n1) (nsMap f n2)
-/
theorem nsMap_nsAppend :
  ∀ (n1 : «namespace».«namespace» μ ν α) n2 (f : α → β), «namespace».nsMap f («namespace».nsAppend n1 n2) =
    «namespace».nsAppend («namespace».nsMap f n1) («namespace».nsMap f n2) := by sorry

/- HOL4:
   !n x f. nsLookupMod (nsMap f n) x = OPTION_MAP (nsMap f) (nsLookupMod n x)
-/
theorem nsLookupMod_nsMap :
  ∀ (n : «namespace».«namespace» μ ν α) x (f : α → β), «namespace».nsLookupMod («namespace».nsMap f n) x =
    option.OPTION_MAP («namespace».nsMap f) («namespace».nsLookupMod n x) := by sorry

/- HOL4:
   nsOpen path (nsMap f env) = OPTION_MAP (nsMap f) (nsOpen path env)
-/
theorem nsOpen_nsMap {env : «namespace».«namespace» μ ν α} {f : α → β} :
  «namespace».nsOpen path («namespace».nsMap f env) = option.OPTION_MAP («namespace».nsMap f) («namespace».nsOpen
    path env) := by sorry

/- HOL4:
   !n x f. nsLookup (nsMap f n) x = OPTION_MAP f (nsLookup n x)
-/
theorem nsLookup_nsMap :
  ∀ (n : «namespace».«namespace» μ ν α) x (f : α → β), «namespace».nsLookup («namespace».nsMap f n) x =
    option.OPTION_MAP f («namespace».nsLookup n x) := by sorry

/- HOL4:
   !f n P. nsAll P (nsMap f n) ⇔ nsAll (\x y. P x (f y)) n
-/
theorem nsAll_nsMap :
  ∀ (f : α → β) (n : «namespace».«namespace» μ ν α) P, «namespace».nsAll P («namespace».nsMap f n) ↔
    «namespace».nsAll (fun x y => P x (f y)) n := by sorry

/- HOL4:
   !f n mn. nsLift mn (nsMap f n) = nsMap f (nsLift mn n)
-/
theorem nsLift_nsMap :
  ∀ (f : α → β) (n : «namespace».«namespace» μ ν α) mn, «namespace».nsLift mn («namespace».nsMap f n) =
    «namespace».nsMap f («namespace».nsLift mn n) := by sorry

/- HOL4:
   !R f n1 n2.
    nsSub R (nsMap f n1) (nsMap f n2) ⇔ nsSub (\id x y. R id (f x) (f y)) n1 n2
-/
theorem nsSub_nsMap :
  ∀ R (f : α → β) (n1 : «namespace».«namespace» μ ν α) n2, «namespace».nsSub R («namespace».nsMap f n1)
    («namespace».nsMap f n2) ↔ «namespace».nsSub (fun id x y => R id (f x) (f y)) n1 n2 := by sorry

/- HOL4:
   !x n. x ∈ nsDom n ⇔ ?v. nsLookup n x = SOME v
-/
theorem nsLookup_nsDom :
  ∀ x (n : «namespace».«namespace» μ ν α), x ∈ «namespace».nsDom n ↔ (∃ v, «namespace».nsLookup n x = some v) := by sorry

/- HOL4:
   !l. nsDomMod (alist_to_ns l) = {[]}
-/
theorem nsDomMod_alist_to_ns :
  ∀ (l : List (ν × α)), «namespace».nsDomMod ((«namespace».alist_to_ns l : «namespace».«namespace» μ ν α)) =
    (pred_set.INSERT [] ∅) := by sorry

/- HOL4:
  (?x. y = SOME x) ⇔ y ≠ NONE
-/
theorem «lemma» {y : Option α} :
  (∃ x, y = some x) ↔ y ≠ none := by sorry

/- HOL4:
   !n1 n2 n3 n4.
    nsDom n1 = nsDom n3 ∧
    nsDom n2 = nsDom n4 ∧
    nsDomMod n1 = nsDomMod n3 ∧
    nsDomMod n2 = nsDomMod n4
    ⇒
    nsDom (nsAppend n1 n2) = nsDom (nsAppend n3 n4) ∧
    nsDomMod (nsAppend n1 n2) = nsDomMod (nsAppend n3 n4)
-/
theorem nsDom_nsAppend_equal :
  ∀ (n1 : «namespace».«namespace» μ ν α) n2 (n3 : «namespace».«namespace» μ ν β) n4, «namespace».nsDom n1 =
    «namespace».nsDom n3 ∧ «namespace».nsDom n2 = «namespace».nsDom n4 ∧ «namespace».nsDomMod n1 =
    «namespace».nsDomMod n3 ∧ «namespace».nsDomMod n2 = «namespace».nsDomMod n4 → «namespace».nsDom
    («namespace».nsAppend n1 n2) = «namespace».nsDom («namespace».nsAppend n3 n4) ∧ «namespace».nsDomMod
    («namespace».nsAppend n1 n2) = «namespace».nsDomMod («namespace».nsAppend n3 n4) := by sorry

/- HOL4:
   !mn n. nsDom (nsLift mn n) = IMAGE (Long mn) (nsDom n)
-/
theorem nsDom_nsLift :
  ∀ mn (n : «namespace».«namespace» μ ν α), «namespace».nsDom («namespace».nsLift mn n) = pred_set.IMAGE
    («namespace».id.Long mn) («namespace».nsDom n) := by sorry

/- HOL4:
   !mn n. nsDomMod (nsLift mn n) = [] INSERT IMAGE (CONS mn) (nsDomMod n)
-/
theorem nsDomMod_nsLift :
  ∀ mn (n : «namespace».«namespace» μ ν α), «namespace».nsDomMod («namespace».nsLift mn n) = pred_set.INSERT []
    (pred_set.IMAGE (List.cons mn) («namespace».nsDomMod n)) := by sorry

/- HOL4:
   !n1 n2.nsDomMod n1 = {[]} ⇒ nsDom (nsAppend n1 n2) = nsDom n1 ∪ nsDom n2
-/
theorem nsDom_nsAppend_flat :
  ∀ (n1 : «namespace».«namespace» μ ν α) n2, «namespace».nsDomMod n1 = (pred_set.INSERT [] ∅) → «namespace».nsDom
    («namespace».nsAppend n1 n2) = pred_set.UNION («namespace».nsDom n1) («namespace».nsDom n2) := by sorry

/- HOL4:
   !n1 n2.nsDomMod n1 = {[]} ⇒ nsDomMod (nsAppend n1 n2) = nsDomMod n2
-/
theorem nsDomMod_nsAppend_flat :
  ∀ (n1 : «namespace».«namespace» μ ν α) n2, «namespace».nsDomMod n1 = (pred_set.INSERT [] ∅) →
    «namespace».nsDomMod («namespace».nsAppend n1 n2) = «namespace».nsDomMod n2 := by sorry

/- HOL4:
  nsBindList [] env = env ∧
  nsBindList ((name,value)::bindings) env = nsBind name value (nsBindList bindings env)
-/
theorem nsBindList_clauses {env : «namespace».«namespace» μ ν α} :
  «namespace».nsBindList [] env = env ∧ «namespace».nsBindList ((name, value) :: bindings) env =
    «namespace».nsBind name value («namespace».nsBindList bindings env) := by sorry

/- HOL4:
  nsBindList (bindings ++ locals) env =
  nsBindList bindings (nsBindList locals env)
-/
theorem nsBindList_append {env : «namespace».«namespace» μ ν α} :
  «namespace».nsBindList (bindings ++ locals) env = «namespace».nsBindList bindings («namespace».nsBindList locals
    env) := by sorry

/- HOL4:
  ∀bindings name env.
    nsLookup (nsBindList bindings env) (Short name) =
    case ALOOKUP bindings name of NONE => nsLookup env (Short name)
                               | SOME v => SOME v
-/
theorem nsBindList_short_lookup :
  ∀ bindings name (env : «namespace».«namespace» μ ν α), «namespace».nsLookup («namespace».nsBindList bindings env) («namespace».id.Short name) = (match alist.ALOOKUP bindings name with | none => «namespace».nsLookup env («namespace».id.Short name) | some v => some v) := by sorry

/- HOL4:
  ∀bindings env m name.
    nsLookup (nsBindList bindings env) (Long m name) =
    nsLookup env (Long m name)
-/
theorem nsBindList_long_lookup :
  ∀ bindings (env : «namespace».«namespace» μ ν α) m name, «namespace».nsLookup («namespace».nsBindList bindings
    env) («namespace».id.Long m name) = «namespace».nsLookup env («namespace».id.Long m name) := by sorry

/- HOL4:
  ALOOKUP locals fresh = NONE ⇒
  nsLookup (nsBindList locals (nsBind fresh value globals)) id =
    nsLookup (nsBind fresh value (nsBindList locals globals)) id
-/
theorem nsBindList_global_bind_commute_lookup {globals : «namespace».«namespace» μ ν α} {nameId : «namespace».id μ ν} :
  alist.ALOOKUP locals fresh = none → «namespace».nsLookup («namespace».nsBindList locals («namespace».nsBind
    fresh value globals)) nameId = «namespace».nsLookup («namespace».nsBind fresh value («namespace».nsBindList
    locals globals)) nameId := by sorry

/- HOL4:
  ∀bindings bindings' env env' id.
    LIST_REL (λ(x,v) (y,w). x = y ∧ R v w) bindings bindings' ∧
    OPTREL R (nsLookup env id) (nsLookup env' id) ⇒
    OPTREL R (nsLookup (nsBindList bindings env) id)
             (nsLookup (nsBindList bindings' env') id)
-/
theorem nsBindList_LIST_REL_lookup :
  ∀ bindings bindings' (env : «namespace».«namespace» μ ν α) (env' : «namespace».«namespace» μ ν β) id,
    list.LIST_REL (fun | (x, v) => (fun | (y, w) => x = y ∧ R v w)) bindings bindings' ∧ option.OPTREL R
    («namespace».nsLookup env id) («namespace».nsLookup env' id) → option.OPTREL R («namespace».nsLookup
    («namespace».nsBindList bindings env) id) («namespace».nsLookup («namespace».nsBindList bindings' env') id) := by sorry

/- HOL4:
  LIST_REL (λ(x,v) (y,w). x = y ∧ R v w) bindings bindings' ⇒
  OPTREL R (ALOOKUP bindings name) (ALOOKUP bindings' name)
-/
theorem ALOOKUP_LIST_REL_OPTREL {name : ν} {R : α → β → Prop} :
  list.LIST_REL (fun | (x, v) => (fun | (y, w) => x = y ∧ R v w)) bindings bindings' → option.OPTREL R
    (alist.ALOOKUP bindings name) (alist.ALOOKUP bindings' name) := by sorry

/- HOL4:
  EVERY (λentry. R (SND entry) (SND entry)) bindings ∧
  EVERY (λentry. ∀id.
    OPTREL R (nsLookup (SND entry) id) (nsLookup (SND entry) id)) modules ⇒
  ∀id. OPTREL R (nsLookup (Bind bindings modules) id)
    (nsLookup (Bind bindings modules) id)
-/
theorem namespace_lookup_self_rel {bindings : List (ν × α)} {modules : List (μ × «namespace».«namespace» μ ν α)} :
  list.EVERY (fun entry => R (Prod.snd entry) (Prod.snd entry)) bindings ∧ list.EVERY (fun entry => ∀ id,
    option.OPTREL R («namespace».nsLookup (Prod.snd entry) id) («namespace».nsLookup (Prod.snd entry) id)) modules
    → (∀ id, option.OPTREL R («namespace».nsLookup («namespace».«namespace».Bind bindings modules) id)
    («namespace».nsLookup («namespace».«namespace».Bind bindings modules) id)) := by sorry

/- HOL4:
  ∀ns id v. nsLookup ns id = SOME v ⇒ v ∈ namespaceSET3 ns
-/
theorem nsLookup_namespaceSET3 :
  ∀ (ns : «namespace».«namespace» μ ν α) id v, «namespace».nsLookup ns id = some v → v ∈ «namespace».namespaceSET3
    ns := by sorry

end namespaceProps
