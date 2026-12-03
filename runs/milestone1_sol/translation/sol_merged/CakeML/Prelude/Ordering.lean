import CakeML.Prelude.Hol

namespace toto

/- HOL4: toto$TotOrd c requires equality detection, reversal and transitivity. -/
def TotOrd (c : α → α → Ordering) : Prop :=
  (∀ x y, c x y = .eq ↔ x = y) ∧
  (∀ x y, c x y = .gt ↔ c y x = .lt) ∧
  ∀ x y z, c x y = .lt → c y z = .lt → c x z = .lt

/- HOL4: toto$TO_of_LinearOrder r x y =
    if x = y then EQUAL else if r x y then LESS else GREATER. -/
noncomputable def TO_of_LinearOrder (r : α → α → Prop) (x y : α) : Ordering := by
  classical
  exact if x = y then .eq else if r x y then .lt else .gt

end toto

namespace comparison

/- HOL4: comparison$good_cmp requires reflexive and symmetric Equal, opposite
   Less and Greater, and composition of Equal and Less. -/
def good_cmp (c : α → α → Ordering) : Prop :=
  (∀ x, c x x = .eq) ∧
  (∀ x y, c x y = .eq → c y x = .eq) ∧
  (∀ x y, c x y = .gt ↔ c y x = .lt) ∧
  (∀ x y z, c x y = .eq → c y z = .lt → c x z = .lt) ∧
  (∀ x y z, c x y = .lt → c y z = .eq → c x z = .lt) ∧
  (∀ x y z, c x y = .eq → c y z = .eq → c x z = .eq) ∧
  ∀ x y z, c x y = .lt → c y z = .lt → c x z = .lt

/- HOL4: comparison$num_cmp is the overload of ternaryComparisons$num_compare. -/
def num_cmp (x y : Nat) : Ordering := compare x y

/- HOL4: comparison$pair_cmp is the overload of ternaryComparisons$pair_compare. -/
def pair_cmp (f : α → α → Ordering) (g : β → β → Ordering) (x y : α × β) : Ordering :=
  match f x.1 y.1 with
  | .eq => g x.2 y.2
  | ord => ord

/- HOL4: comparison list_cmp is ternaryComparisons$list_compare. -/
def list_cmp (c : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match c x y with
    | .eq => list_cmp c xs ys
    | o => o

end comparison

namespace sorting

/- HOL4: sorting$SORTED tests the relation on consecutive pairs. -/
def SORTED (r : α → α → Prop) : List α → Prop
  | [] | [_] => True
  | x :: y :: rest => r x y ∧ SORTED r (y :: rest)

/- HOL4: sorting$SORTS f R ⇔ ∀l. PERM l (f R l) ∧ SORTED R (f R l). -/
def SORTS (f : (α → α → Prop) → List α → List α) (r : α → α → Prop) : Prop :=
  ∀ xs, List.Perm xs (f r xs) ∧ SORTED r (f r xs)

/- HOL4: sorting$PART P [] l1 l2 = (l1,l2). PART P (h::rst) l1 l2 =
    if P h then PART P rst (h::l1) l2 else PART P rst l1 (h::l2). -/
noncomputable def PART (p : α → Prop) (xs yes no : List α) : List α × List α := by
  classical
  exact xs.foldl (fun (passing, failing) x =>
    if p x then (x :: passing, failing) else (passing, x :: failing)) (yes, no)

/- HOL4: sorting$PARTITION P l = PART P l [] []. -/
noncomputable def PARTITION (p : α → Prop) (xs : List α) : List α × List α := PART p xs [] []

end sorting

namespace bag

/- HOL4: bag uses functions into natural-number multiplicities. -/
abbrev bag (α : Type u) := α → Nat

/- HOL4: bag$BAG_UNION b c = λx. b x + c x. -/
def BAG_UNION (b c : bag α) : bag α := fun x => b x + c x

/- HOL4: bag$BAG_ALL_DISTINCT b ⇔ ∀e. b e ≤ 1. -/
def BAG_ALL_DISTINCT (b : bag α) : Prop := ∀ x, b x ≤ 1

/- HOL4: bag$BAG_DISJOINT compares the supports of the two bags. -/
def BAG_DISJOINT (b c : bag α) : Prop := ∀ x, b x ≠ 0 → c x = 0

end bag

namespace container

/- HOL4: container$LIST_TO_BAG records the number of occurrences of each element. -/
noncomputable def LIST_TO_BAG (xs : List α) : bag.bag α := by
  classical
  exact fun x => (xs.filter fun y => decide (x = y)).length

end container
