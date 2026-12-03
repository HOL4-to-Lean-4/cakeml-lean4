import CakeML.Prelude.Hol

namespace finite_map

open pred_set

/- HOL4: finite_map$fmap is an extensional finite partial function. -/
def fmap (α : Type u) (β : Type v) :=
  {f : α → Option β // FINITE (fun x => (f x).isSome = true)}

/- HOL4: finite_map$FEMPTY is the finite map with empty domain. -/
def FEMPTY : fmap α β := ⟨fun _ => none, ⟨[], fun _ h => by contradiction⟩⟩
instance : Nonempty (fmap α β) := ⟨FEMPTY⟩

/- HOL4: finite_map$FLOOKUP returns NONE on keys outside the domain. -/
def FLOOKUP (m : fmap α β) (k : α) : Option β := m.val k

/- HOL4: finite_map$FDOM returns the set of keys in a finite map. -/
def FDOM (m : fmap α β) : Set α := fun x => (m.val x).isSome = true

/- HOL4: finite_map$FRANGE f = {v | ∃k. FLOOKUP f k = SOME v} -/
def FRANGE (m : fmap α β) : Set β := fun v => ∃ k, FLOOKUP m k = some v

/- HOL4: finite_map$FEVERY P f tests P on each key and value in f. -/
def FEVERY (p : α × β → Prop) (m : fmap α β) : Prop :=
  ∀ k v, FLOOKUP m k = some v → p (k, v)

/- HOL4: finite_map$o_f maps a function over the range of a finite map. -/
def o_f (f : β → γ) (m : fmap α β) : fmap α γ :=
  ⟨fun k => (FLOOKUP m k).map f, by
    obtain ⟨keys, hkeys⟩ := m.property
    refine ⟨keys, fun k hk => hkeys k ?_⟩
    simpa [FLOOKUP] using hk⟩

/- HOL4: finite_map$SUBMAP requires agreement with the second map throughout
  the domain of the first. -/
def SUBMAP (m n : fmap α β) : Prop :=
  ∀ k v, FLOOKUP m k = some v → FLOOKUP n k = some v

/- HOL4: finite_map$FUNION is left-biased union. -/
def FUNION (m n : fmap α β) : fmap α β :=
  ⟨fun k => FLOOKUP m k <|> FLOOKUP n k, by
    obtain ⟨mk, hm⟩ := m.property
    obtain ⟨nk, hn⟩ := n.property
    refine ⟨mk ++ nk, fun k hk => List.mem_append.mpr ?_⟩
    cases h : FLOOKUP m k with
    | none =>
      right
      apply hn
      change (FLOOKUP n k).isSome = true
      change (FLOOKUP m k <|> FLOOKUP n k).isSome = true at hk
      simpa [h] using hk
    | some v =>
      left
      apply hm
      change (FLOOKUP m k).isSome = true
      simp [h]⟩

/- HOL4: finite_map$DRESTRICT retains only the keys in the supplied set. -/
noncomputable def DRESTRICT (m : fmap α β) (s : Set α) : fmap α β := by
  classical
  refine ⟨fun k => if k ∈ s then FLOOKUP m k else none, ?_⟩
  obtain ⟨keys, hkeys⟩ := m.property
  refine ⟨keys, ?_⟩
  intro k hk
  change (if k ∈ s then FLOOKUP m k else none).isSome = true at hk
  by_cases h : k ∈ s
  · exact hkeys k (by simpa [h] using hk)
  · simp [h] at hk

/- HOL4: finite_map$FUN_FMAP is unspecified when the supplied set is infinite. -/
noncomputable opaque funFmapInfinite : (α → β) → Set α → fmap α β := fun _ _ => bool.ARB

/- HOL4: finite_map$FUN_FMAP restricts a function to a finite set of keys. -/
noncomputable def FUN_FMAP (f : α → β) (s : Set α) : fmap α β := by
  classical
  exact if h : FINITE s then
    ⟨fun k => if k ∈ s then some (f k) else none, by
      obtain ⟨keys, hkeys⟩ := h
      refine ⟨keys, fun k hk => hkeys k ?_⟩
      change (if k ∈ s then some (f k) else none).isSome = true at hk
      by_cases h : k ∈ s
      · exact h
      · simp [h] at hk⟩
  else funFmapInfinite f s

/- HOL4: finite_map$fmap_size kz vz fm = SIGMA (λk. kz k + vz (fm ' k)) (FDOM fm). -/
noncomputable def fmap_size (kz : α → Nat) (vz : β → Nat) (m : fmap α β) : Nat := by
  classical
  let keys := Classical.choose m.property
  let count := fun k => (FLOOKUP m k).elim 0 (fun v => kz k + vz v)
  exact (keys.eraseDups.map count).sum

/- HOL4: finite_map$FUPDATE f (k,v) updates the value assigned to k. -/
noncomputable def FUPDATE (m : fmap α β) (p : α × β) : fmap α β := by
  classical
  refine ⟨fun x => if x = p.1 then some p.2 else m.val x, ?_⟩
  obtain ⟨ks, hks⟩ := m.property
  refine ⟨p.1 :: ks, fun x hx => ?_⟩
  by_cases heq : x = p.1
  · exact List.mem_cons.mpr (Or.inl heq)
  · apply List.mem_cons.mpr
    right
    apply hks x
    change (m.val x).isSome = true
    change (if x = p.1 then some p.2 else m.val x).isSome = true at hx
    simpa [heq] using hx

/- HOL4: finite_map$FUPDATE_LIST applies each update from left to right. -/
noncomputable def FUPDATE_LIST (m : fmap α β) (ps : List (α × β)) : fmap α β :=
  ps.foldl FUPDATE m

/- HOL4: sum$OUTL (INR one) is unspecified. -/
noncomputable opaque outlUnit {β : Type v} [Nonempty β] : β := bool.ARB

/- HOL4: finite_map$FAPPLY is function application to a key in the domain. -/
noncomputable def FAPPLY {α : Type u} {β : Type v} [Nonempty β] (m : fmap α β) (k : α) : β :=
  (FLOOKUP m k).getD outlUnit

/- HOL4: finite_map$MAP_KEYS specifies the domain but leaves values unspecified
    when the key function is noninjective on the input domain. -/
noncomputable opaque mapKeysCollision [Nonempty γ] : (α → β) → fmap α γ → β → γ :=
  fun _ _ _ => bool.ARB

/- HOL4: finite_map$MAP_KEYS maps the domain by f and preserves values when
    INJ f (FDOM fm) UNIV. -/
noncomputable def MAP_KEYS [Nonempty α] [Nonempty γ] (f : α → β) (m : fmap α γ) : fmap β γ := by
  classical
  let s := FDOM m
  let keys := IMAGE f s
  exact if INJ f s UNIV then
    FUN_FMAP (fun k => FAPPLY m (LINV f s k)) keys
  else FUN_FMAP (mapKeysCollision f m) keys

end finite_map

namespace alist

/- HOL4: alist$alist_to_fmap s = FOLDR (λ(k,v) f. f |+ (k,v)) FEMPTY s -/
noncomputable def alist_to_fmap (s : List (α × β)) : finite_map.fmap α β :=
  s.foldr (fun p f => finite_map.FUPDATE f p) finite_map.FEMPTY

end alist

namespace sptree

open pred_set

/- HOL4: sptree$spt = LN | LS 'a | BN spt spt | BS spt 'a spt -/
inductive spt (α : Type u) where
  | LN
  | LS (a : α)
  | BN (left right : spt α)
  | BS (left : spt α) (a : α) (right : spt α)
  deriving Inhabited

open spt

/- HOL4: sptree$lookup k LN = NONE /\
  lookup k (LS a) = (if k = 0 then SOME a else NONE) /\
  lookup k (BN t1 t2) =
    (if k = 0 then NONE else lookup ((k - 1) DIV 2) (if EVEN k then t1 else t2)) /\
  lookup k (BS t1 a t2) =
    (if k = 0 then SOME a else lookup ((k - 1) DIV 2) (if EVEN k then t1 else t2)) -/
def lookup (k : Nat) : spt α → Option α
  | LN => none
  | LS a => if k = 0 then some a else none
  | BN l r => if k = 0 then none else if k % 2 = 0 then lookup ((k - 1) / 2) l
              else lookup ((k - 1) / 2) r
  | BS l a r => if k = 0 then some a else if k % 2 = 0 then lookup ((k - 1) / 2) l
                else lookup ((k - 1) / 2) r
termination_by structural t => t

/- HOL4: sptree$insert updates the value at a natural number index. -/
def insert (k : Nat) (a : α) (t : spt α) : spt α :=
  match t with
  | LN => if k = 0 then LS a else if k % 2 = 0 then BN (insert ((k - 1) / 2) a LN) LN
          else BN LN (insert ((k - 1) / 2) a LN)
  | LS x => if k = 0 then LS a else if k % 2 = 0 then BS (insert ((k - 1) / 2) a LN) x LN
            else BS LN x (insert ((k - 1) / 2) a LN)
  | BN l r => if k = 0 then BS l a r else if k % 2 = 0 then BN (insert ((k - 1) / 2) a l) r
              else BN l (insert ((k - 1) / 2) a r)
  | BS l x r => if k = 0 then BS l a r else if k % 2 = 0 then BS (insert ((k - 1) / 2) a l) x r
                else BS l x (insert ((k - 1) / 2) a r)
termination_by k
decreasing_by all_goals omega

/- HOL4: sptree$domain is the set of occupied indices. -/
def domain : spt α → Set Nat
  | LN => ∅
  | LS _ => INSERT 0 ∅
  | BN l r => UNION (IMAGE (fun n => 2 * n + 2) (domain l)) (IMAGE (fun n => 2 * n + 1) (domain r))
  | BS l _ r => INSERT 0
      (UNION (IMAGE (fun n => 2 * n + 2) (domain l)) (IMAGE (fun n => 2 * n + 1) (domain r)))

/- HOL4: sptree$isEmpty is the overload λt. t = LN. -/
def isEmpty (t : spt α) : Prop := t = .LN

/- HOL4: sptree$map preserves tree shape and applies f at every occupied index. -/
def map (f : α → β) : spt α → spt β
  | .LN => .LN
  | .LS x => .LS (f x)
  | .BN l r => .BN (map f l) (map f r)
  | .BS l x r => .BS (map f l) (f x) (map f r)

/- HOL4: sptree$fromList inserts elements at their consecutive list indices. -/
def fromList (xs : List α) : spt α :=
  xs.zipIdx.foldl (fun acc (x, n) => insert n x acc) .LN

/- HOL4: sptree$size counts the occupied nodes. -/
def size : spt α → Nat
  | .LN => 0
  | .LS _ => 1
  | .BN l r => size l + size r
  | .BS l _ r => size l + size r + 1

/- HOL4: sptree$fromAList [] = LN ∧ fromAList ((k,v)::xs) = insert k v (fromAList xs). -/
def fromAList : List (Nat × α) → spt α
  | [] => .LN
  | (k, v) :: xs => insert k v (fromAList xs)

private def collectEntries (base stride : Nat) (acc : List (Nat × α)) :
    spt α → List (Nat × α)
  | .LN => acc
  | .LS a => (base, a) :: acc
  | .BN l r =>
    let acc := collectEntries (base + 2 * stride) (2 * stride) acc l
    collectEntries (base + stride) (2 * stride) acc r
  | .BS l a r =>
    let acc := collectEntries (base + 2 * stride) (2 * stride) acc l
    collectEntries (base + stride) (2 * stride) ((base, a) :: acc) r
termination_by structural t => t

/- HOL4: sptree$toAList = foldi (λk v a. (k,v)::a) 0 []. -/
def toAList (t : spt α) : List (Nat × α) := collectEntries 0 1 [] t

/- HOL4: sptree$toSortedAList spt = spts_to_alist 0 [(1,spt)] [].
   Its equations specify exactly the occupied entries in ascending key order. -/
def toSortedAList (t : spt α) : List (Nat × α) :=
  (toAList t).mergeSort (fun x y => x.1 ≤ y.1)

/- HOL4: sptree$toListA visits the left branch, any root value and then the right branch. -/
def toListA (acc : List α) : spt α → List α
  | .LN => acc
  | .LS x => x :: acc
  | .BN l r => toListA (toListA acc r) l
  | .BS l x r => toListA (x :: toListA acc r) l
termination_by structural t => t

/- HOL4: sptree$toList m = toListA [] m. -/
def toList (t : spt α) : List α := toListA [] t

/- HOL4: sptree$alist_insert inserts zipped key-value pairs from right to left. -/
def alist_insert (ks : List Nat) (xs : List α) (t : spt α) : spt α :=
  (ks.zip xs).foldr (fun (k, x) acc => insert k x acc) t

/- HOL4: sptree$mk_BN LN LN = LN ∧ mk_BN l r = BN l r otherwise. -/
def mk_BN : spt α → spt α → spt α
  | .LN, .LN => .LN
  | l, r => .BN l r

/- HOL4: sptree$mk_BS LN x LN = LS x ∧ mk_BS l x r = BS l x r otherwise. -/
def mk_BS : spt α → α → spt α → spt α
  | .LN, x, .LN => .LS x
  | l, x, r => .BS l x r

/- HOL4: sptree$delete_def removes a key, using mk_BN and mk_BS when descending
   into a child. Deletion at a BS root keeps the two children in BN. -/
def delete (k : Nat) (t : spt α) : spt α :=
  match t with
  | .LN => .LN
  | .LS a => if k = 0 then .LN else .LS a
  | .BN l r =>
    if k = 0 then .BN l r
    else if k % 2 = 0 then mk_BN (delete ((k - 1) / 2) l) r
    else mk_BN l (delete ((k - 1) / 2) r)
  | .BS l a r =>
    if k = 0 then .BN l r
    else if k % 2 = 0 then mk_BS (delete ((k - 1) / 2) l) a r
    else mk_BS l a (delete ((k - 1) / 2) r)
termination_by structural t

/- HOL4: sptree$subspt t1 t2 ⇔ ∀x y. lookup x t1 = SOME y ⇒ lookup x t2 = SOME y. -/
def subspt (t₁ t₂ : spt α) : Prop :=
  ∀ k v, lookup k t₁ = some v → lookup k t₂ = some v

/- HOL4: sptree$union combines two trees, preferring the first value at shared indices. -/
def union : spt α → spt α → spt α
  | .LN, t => t
  | t, .LN => t
  | .LS x, .LS _ => .LS x
  | .LS x, .BN l r | .LS x, .BS l _ r => .BS l x r
  | .BN l r, .LS x | .BS l x r, .LS _ => .BS l x r
  | .BN l r, .BN l' r' => .BN (union l l') (union r r')
  | .BN l r, .BS l' x r' | .BS l x r, .BN l' r' | .BS l x r, .BS l' _ r' =>
    .BS (union l l') x (union r r')

/- HOL4: sptree$inter retains the values of the first tree at indices in both trees. -/
def inter : spt α → spt β → spt α
  | .LS x, .LS _ | .LS x, .BS _ _ _ | .BS _ x _, .LS _ => .LS x
  | .BN l r, .BN l' r' | .BN l r, .BS l' _ r' | .BS l _ r, .BN l' r' =>
    mk_BN (inter l l') (inter r r')
  | .BS l x r, .BS l' _ r' => mk_BS (inter l l') x (inter r r')
  | _, _ => .LN

end sptree
