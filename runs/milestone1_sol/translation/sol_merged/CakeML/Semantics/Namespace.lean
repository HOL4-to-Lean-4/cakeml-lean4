import CakeML.Prelude.Hol

namespace «namespace»

open pred_set

/- HOL4: Type alist = ``: ('k # 'v) list`` -/
abbrev alist (κ : Type u) (ν : Type v) := List (κ × ν)

/- HOL4: Datatype:
  id = Short 'n | Long 'm id -/
inductive id (μ : Type u) (ν : Type v) where
  | Short : ν → id μ ν
  | Long : μ → id μ ν → id μ ν
  deriving DecidableEq

instance [Nonempty ν] : Nonempty (id μ ν) :=
  ‹Nonempty ν›.elim fun n => ⟨.Short n⟩

/- HOL4: id_CONS packs the Short and Long alternatives. -/
def id_CONS : Sum ν (μ × id μ ν) → id μ ν
  | .inl n => .Short n
  | .inr (m, i) => .Long m i

/- HOL4: id_CASE (Short n) f g = f n and id_CASE (Long m i) f g = g m i. -/
def id_CASE (i : id μ ν) (f : ν → α) (g : μ → id μ ν → α) : α :=
  match i with | .Short n => f n | .Long m j => g m j

/- HOL4: id_size f g (Short n) = 1 + g n and
   id_size f g (Long m i) = 1 + (f m + id_size f g i). -/
def id_size (f : μ → Nat) (g : ν → Nat) : id μ ν → Nat
  | .Short n => 1 + g n
  | .Long m i => 1 + (f m + id_size f g i)

/- HOL4: idMAP f g (Short n) = Short (g n) and
   idMAP f g (Long m i) = Long (f m) (idMAP f g i). -/
def idMAP (f : μ → μ') (g : ν → ν') : id μ ν → id μ' ν'
  | .Short n => .Short (g n)
  | .Long m i => .Long (f m) (idMAP f g i)

/- HOL4: idSET1 (Short n) = ∅ and idSET1 (Long m i) = m INSERT idSET1 i. -/
def idSET1 : id μ ν → Set μ
  | .Short _ => ∅
  | .Long m i => INSERT m (idSET1 i)

/- HOL4: idSET2 (Short n) = {n} and idSET2 (Long m i) = idSET2 i. -/
def idSET2 : id μ ν → Set ν
  | .Short n => INSERT n ∅
  | .Long _ i => idSET2 i

/- HOL4: idREL R1 R2 x y ⇔ ∃z. (∀p. p ∈ idSET1 z ⇒ R1 (FST p) (SND p)) ∧
   (∀p. p ∈ idSET2 z ⇒ R2 (FST p) (SND p)) ∧ idMAP FST FST z = x ∧ idMAP SND SND z = y. -/
def idREL (r₁ : μ → μ' → Prop) (r₂ : ν → ν' → Prop) (x : id μ ν) (y : id μ' ν') : Prop :=
  ∃ z : id (μ × μ') (ν × ν'),
    (∀ p, p ∈ idSET1 z → r₁ p.1 p.2) ∧ (∀ p, p ∈ idSET2 z → r₂ p.1 p.2) ∧
    idMAP Prod.fst Prod.fst z = x ∧ idMAP Prod.snd Prod.snd z = y

/- HOL4: Definition mk_id_def:
  mk_id [] n = Short n ∧
  mk_id (mn::mns) n = Long mn (mk_id mns n) -/
def mk_id : List μ → ν → id μ ν
  | [], n => .Short n
  | m :: ms, n => .Long m (mk_id ms n)

/- HOL4: Definition id_to_n_def:
 id_to_n (Short n) = n ∧
 id_to_n (Long _ id) = id_to_n id -/
def id_to_n : id μ ν → ν
  | .Short n => n
  | .Long _ i => id_to_n i

/- HOL4: Definition id_to_mods_def:
  id_to_mods (Short _) = [] ∧
  id_to_mods (Long mn id) = mn::id_to_mods id -/
def id_to_mods : id μ ν → List μ
  | .Short _ => []
  | .Long m i => m :: id_to_mods i

/- HOL4: Datatype:
  namespace =
    Bind (('n,'v) alist) (('m,namespace) alist) -/
inductive «namespace» (μ ν υ : Type u) where
  | Bind : List (ν × υ) → List (μ × «namespace» μ ν υ) → «namespace» μ ν υ

instance : Inhabited («namespace» μ ν υ) := ⟨.Bind [] []⟩

/- HOL4: namespace_CONS packages the fields of Bind. -/
def namespace_CONS (p : alist ν υ × alist μ («namespace» μ ν υ)) : «namespace» μ ν υ :=
  .Bind p.1 p.2

/- HOL4: namespace_CASE (Bind a b) f = f a b. -/
def namespace_CASE (e : «namespace» μ ν υ)
    (f : alist ν υ → alist μ («namespace» μ ν υ) → α) : α :=
  match e with | .Bind a b => f a b

namespace Aux

theorem child_size_lt {a : alist ν υ} {b : alist μ («namespace» μ ν υ)}
    (p : {p : μ × «namespace» μ ν υ // p ∈ b}) :
    sizeOf p.val.2 < sizeOf («namespace».Bind a b) := by
  obtain ⟨⟨m, e⟩, hm⟩ := p
  have h := List.sizeOf_lt_of_mem hm
  change sizeOf e < sizeOf («namespace».Bind a b)
  simp only [Prod.mk.sizeOf_spec, «namespace».Bind.sizeOf_spec] at *
  omega

end Aux

/- HOL4: namespaceMAP f1 f2 f3 (Bind a b) = Bind (MAP (f2 ## f3) a) (MAP (f1 ## namespaceMAP f1 f2 f3) b). -/
def namespaceMAP (f₁ : μ → μ') (f₂ : ν → ν') (f₃ : υ → υ')
    (e : «namespace» μ ν υ) : «namespace» μ' ν' υ' :=
  match e with
  | .Bind a b =>
    .Bind (a.map fun (n, x) => (f₂ n, f₃ x))
      (b.attach.map fun p => (f₁ p.val.1, namespaceMAP f₁ f₂ f₃ p.val.2))
termination_by sizeOf e
decreasing_by exact Aux.child_size_lt p

/- HOL4: namespace_size f0 f1 f2 (Bind a b) =
   1 + (list_size (pair_size f1 f2) a + list_size (pair_size f0 (namespace_size f0 f1 f2)) b). -/
def namespace_size (f₁ : μ → Nat) (f₂ : ν → Nat) (f₃ : υ → Nat) (e : «namespace» μ ν υ) : Nat :=
  match e with
  | .Bind a b =>
    1 + (list.list_size (fun (n, v) => 1 + f₂ n + f₃ v) a +
         list.list_size (fun p => 1 + f₁ p.val.1 + namespace_size f₁ f₂ f₃ p.val.2) b.attach)
termination_by sizeOf e
decreasing_by exact Aux.child_size_lt p

/- HOL4: namespaceSET1 (Bind a b) =
  BIGUNION (IMAGE setFST (set b)) ∪ BIGUNION (IMAGE namespaceSET1 (BIGUNION (IMAGE setSND (set b)))). -/
def namespaceSET1 (e : «namespace» μ ν υ) : Set μ :=
  match e with
  | .Bind _ b => fun m => (∃ p ∈ b, p.1 = m) ∨ ∃ p : {p // p ∈ b}, namespaceSET1 p.val.2 m
termination_by sizeOf e
decreasing_by exact Aux.child_size_lt p

/- HOL4: namespaceSET2 (Bind a b) =
  BIGUNION (IMAGE setFST (set a)) ∪ BIGUNION (IMAGE namespaceSET2 (BIGUNION (IMAGE setSND (set b)))). -/
def namespaceSET2 (e : «namespace» μ ν υ) : Set ν :=
  match e with
  | .Bind a b => fun n => (∃ p ∈ a, p.1 = n) ∨ ∃ p : {p // p ∈ b}, namespaceSET2 p.val.2 n
termination_by sizeOf e
decreasing_by exact Aux.child_size_lt p

/- HOL4: namespaceSET3 (Bind a b) =
  BIGUNION (IMAGE setSND (set a)) ∪ BIGUNION (IMAGE namespaceSET3 (BIGUNION (IMAGE setSND (set b)))). -/
def namespaceSET3 (e : «namespace» μ ν υ) : Set υ :=
  match e with
  | .Bind a b => fun v => (∃ p ∈ a, p.2 = v) ∨ ∃ p : {p // p ∈ b}, namespaceSET3 p.val.2 v
termination_by sizeOf e
decreasing_by exact Aux.child_size_lt p

/- HOL4: namespaceREL R1 R2 R3 x y ⇔
   ∃z. (∀p. p ∈ namespaceSET1 z ⇒ R1 (FST p) (SND p)) ∧
       (∀p. p ∈ namespaceSET2 z ⇒ R2 (FST p) (SND p)) ∧
       (∀p. p ∈ namespaceSET3 z ⇒ R3 (FST p) (SND p)) ∧
       namespaceMAP FST FST FST z = x ∧ namespaceMAP SND SND SND z = y. -/
def namespaceREL (r₁ : μ → μ' → Prop) (r₂ : ν → ν' → Prop) (r₃ : υ → υ' → Prop)
    (x : «namespace» μ ν υ) (y : «namespace» μ' ν' υ') : Prop :=
  ∃ z : «namespace» (μ × μ') (ν × ν') (υ × υ'),
    (∀ p, p ∈ namespaceSET1 z → r₁ p.1 p.2) ∧ (∀ p, p ∈ namespaceSET2 z → r₂ p.1 p.2) ∧
    (∀ p, p ∈ namespaceSET3 z → r₃ p.1 p.2) ∧
    namespaceMAP Prod.fst Prod.fst Prod.fst z = x ∧ namespaceMAP Prod.snd Prod.snd Prod.snd z = y

/- HOL4: Definition nsLookup_def:
  nsLookup ((Bind v m):('m,'n,'v)namespace) (Short n) =
    ALOOKUP v n ∧
  nsLookup (Bind v m) (Long mn id) =
    case ALOOKUP m mn of
    | NONE => NONE
    | SOME env => nsLookup env id -/
noncomputable def nsLookup : «namespace» μ ν υ → id μ ν → Option υ
  | .Bind a _, .Short n => _root_.alist.ALOOKUP a n
  | .Bind _ b, .Long m i => (_root_.alist.ALOOKUP b m).bind fun e => nsLookup e i

/- HOL4: Definition nsLookupMod_def:
  nsLookupMod e [] = SOME (e:('m,'n,'v)namespace) ∧
  nsLookupMod (Bind v m) (mn::path) =
  case ALOOKUP m mn of NONE => NONE | SOME env => nsLookupMod env path -/
noncomputable def nsLookupMod : «namespace» μ ν υ → List μ → Option («namespace» μ ν υ)
  | e, [] => some e
  | .Bind _ b, m :: ms => (_root_.alist.ALOOKUP b m).bind fun e => nsLookupMod e ms

/- HOL4: Definition nsOpen_def:
  nsOpen path (env:('m,'n,'v)namespace) =
    if NULL path then NONE else nsLookupMod env path -/
noncomputable def nsOpen (path : List μ) (env : «namespace» μ ν υ) : Option («namespace» μ ν υ) :=
  if path.isEmpty then none else nsLookupMod env path

/- HOL4: Definition nsEmpty_def:
  nsEmpty = Bind [] [] -/
def nsEmpty : «namespace» μ ν υ := .Bind [] []

/- HOL4: Definition nsAppend_def:
  nsAppend (Bind v1 m1) (Bind v2 m2) = Bind (v1 ++ v2) (m1 ++ m2) -/
def nsAppend : «namespace» μ ν υ → «namespace» μ ν υ → «namespace» μ ν υ
  | .Bind a b, .Bind c d => .Bind (a ++ c) (b ++ d)

/- HOL4: Definition nsLift_def:
  nsLift mn env = Bind [] [(mn,env)] -/
def nsLift (m : μ) (e : «namespace» μ ν υ) : «namespace» μ ν υ := .Bind [] [(m, e)]

/- HOL4: Definition alist_to_ns_def:
  alist_to_ns a = Bind a [] -/
def alist_to_ns (a : alist ν υ) : «namespace» μ ν υ := .Bind a []

/- HOL4: Definition nsBind_def:
  nsBind k x (Bind v m) = Bind ((k,x)::v) m -/
def nsBind (n : ν) (v : υ) : «namespace» μ ν υ → «namespace» μ ν υ
  | .Bind a b => .Bind ((n, v) :: a) b

/- HOL4: Definition nsBindList_def:
  nsBindList l e = FOLDR (λ(x,v) e. nsBind x v e) e l -/
def nsBindList (xs : alist ν υ) (e : «namespace» μ ν υ) : «namespace» μ ν υ :=
  xs.foldr (fun (n, v) e => nsBind n v e) e

/- HOL4: Definition nsOptBind_def:
  nsOptBind n x env = case n of NONE => env | SOME n => nsBind n x env -/
def nsOptBind (n : Option ν) (v : υ) (env : «namespace» μ ν υ) : «namespace» μ ν υ :=
  match n with | none => env | some k => nsBind k v env

/- HOL4: Definition nsSing_def:
  nsSing n x = Bind [(n,x)] [] -/
def nsSing (n : ν) (v : υ) : «namespace» μ ν υ := .Bind [(n, v)] []

/- HOL4: Definition nsSub_def:
  nsSub r env1 env2 ⇔
     (∀id v1.
        nsLookup env1 id = SOME v1 ⇒
        ∃v2. nsLookup env2 id = SOME v2 ∧ r id v1 v2) ∧
     ∀path. nsLookupMod env2 path = NONE ⇒ nsLookupMod env1 path = NONE -/
def nsSub (r : id μ ν → υ → σ → Prop) (e₁ : «namespace» μ ν υ) (e₂ : «namespace» μ ν σ) : Prop :=
  (∀ i v, nsLookup e₁ i = some v → ∃ w, nsLookup e₂ i = some w ∧ r i v w) ∧
  ∀ path, nsLookupMod e₂ path = none → nsLookupMod e₁ path = none

/- HOL4: Definition nsAll_def:
  nsAll f env ⇔ ∀id v. nsLookup env id = SOME v ⇒ f id v -/
def nsAll (f : id μ ν → υ → Prop) (e : «namespace» μ ν υ) : Prop :=
  ∀ i v, nsLookup e i = some v → f i v

/- HOL4: Definition nsAll2_def:
  nsAll2 r env1 env2 ⇔
    nsSub r env1 env2 ∧ nsSub (λx y z. r x z y) env2 env1 -/
def nsAll2 (r : id μ ν → υ → σ → Prop) (e₁ : «namespace» μ ν υ) (e₂ : «namespace» μ ν σ) : Prop :=
  nsSub r e₁ e₂ ∧ nsSub (fun i w v => r i v w) e₂ e₁

/- HOL4: Definition nsDom_def:
  nsDom (env:('m,'n,'v)namespace) =
     {n | (v,n) | v ∈ 𝕌(:φ) ∧ n ∈ 𝕌(:(ν, ξ) id) ∧ nsLookup env n = SOME v} -/
def nsDom (e : «namespace» μ ν υ) : Set (id μ ν) := fun n => ∃ v, nsLookup e n = some v

/- HOL4: Definition nsDomMod_def:
  nsDomMod (env:('m,'n,'v)namespace) =
     {n | (v,n) | v ∈ 𝕌(:(ν, ξ, φ) namespace) ∧ n ∈ 𝕌(:ν list) ∧
                  nsLookupMod env n = SOME v} -/
def nsDomMod (e : «namespace» μ ν υ) : Set (List μ) := fun n => ∃ v, nsLookupMod e n = some v

/- HOL4: Definition nsMap_def:
  nsMap (f:'v -> 'w) ((Bind v m):('m,'n,'v)namespace) =
    Bind (MAP (λ(n,x). (n,f x)) v) (MAP (λ(mn,e). (mn,nsMap f e)) m) -/
def nsMap (f : υ → σ) (e : «namespace» μ ν υ) : «namespace» μ ν σ :=
  namespaceMAP (fun m => m) (fun n => n) f e

end «namespace»
