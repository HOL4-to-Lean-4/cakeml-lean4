import CakeML.Prelude.Hol

namespace mergesort

/- HOL4: mergesort$sort2_tail neg R x y =
    if R x y <> neg then [x;y] else [y;x] -/
noncomputable def sort2_tail (neg : Bool) (r : α → α → Prop) (x y : α) : List α := by
  classical
  exact if decide (r x y) != neg then [x,y] else [y,x]

/- HOL4: mergesort$sort3_tail tests the three pairwise comparisons in order. -/
noncomputable def sort3_tail (neg : Bool) (r : α → α → Prop) (x y z : α) : List α := by
  classical
  let before := fun a b => decide (r a b) != neg
  exact if before x y then
    if before y z then [x,y,z] else if before x z then [x,z,y] else [z,x,y]
  else if before y z then
    if before x z then [y,x,z] else [y,z,x]
  else [z,y,x]

/- HOL4: mergesort$merge_tail neg R merges with comparison R x y <> neg into a reversed accumulator. -/
noncomputable def merge_tail (neg : Bool) (r : α → α → Prop) (left right acc : List α) : List α := by
  classical
  exact match left, right with
  | [], ys => ys.reverseAux acc
  | xs, [] => xs.reverseAux acc
  | x :: xs, y :: ys =>
    if decide (r x y) != neg then merge_tail neg r xs (y :: ys) (x :: acc)
    else merge_tail neg r (x :: xs) ys (y :: acc)
termination_by left.length + right.length

/- HOL4: mergesort$sort2 compares x and y to choose between [x;y] and [y;x]. -/
noncomputable def sort2 (r : α → α → Prop) (x y : α) : List α := sort2_tail false r x y

/- HOL4: mergesort$sort3 sorts three elements via the comparisons of x, y and z. -/
noncomputable def sort3 (r : α → α → Prop) (x y z : α) : List α := sort3_tail false r x y z

/- HOL4: mergesort$merge R (x::xs) (y::ys) =
    if R x y then x::merge R xs (y::ys) else y::merge R (x::xs) ys.
    An empty argument returns the other argument. -/
noncomputable def merge (r : α → α → Prop) (xs ys : List α) : List α :=
  (merge_tail false r xs ys []).reverse

/- HOL4: mergesort$mergesortN_tail handles prefixes of lengths zero through three directly;
   larger prefixes split at DIV2 n and merge two oppositely sorted sublists. -/
noncomputable def mergesortN_tail (neg : Bool) (r : α → α → Prop) (n : Nat) (xs : List α) : List α :=
  if h : n ≤ 3 then
    match xs.take n with
    | [] => []
    | [x] => [x]
    | [x,y] => sort2_tail neg r x y
    | x :: y :: z :: _ => sort3_tail neg r x y z
  else
    let mid := n / 2
    merge_tail (!neg) r (mergesortN_tail (!neg) r mid xs)
      (mergesortN_tail (!neg) r (n - mid) (xs.drop mid)) []
termination_by n
decreasing_by all_goals omega

/- HOL4: mergesort$mergesort_tail R l = mergesortN_tail F R (LENGTH l) l -/
noncomputable def mergesort_tail (r : α → α → Prop) (xs : List α) : List α :=
  mergesortN_tail false r xs.length xs

end mergesort
