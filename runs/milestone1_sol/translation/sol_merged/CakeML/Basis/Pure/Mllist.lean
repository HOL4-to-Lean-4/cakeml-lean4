import CakeML.Prelude.Mergesort
import CakeML.Prelude.Ordering

namespace mllist

/- HOL4: Definition intersperse_def:
  intersperse _ []        = [] ∧
  intersperse _ [x]       = [x] ∧
  intersperse sep (x::xs) = x::sep::intersperse sep xs -/
def intersperse (sep : α) : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: ys => x :: sep :: intersperse sep (y :: ys)

/- HOL4: Definition sort_def:
  sort = mergesort$mergesort_tail -/
noncomputable def sort (r : α → α → Prop) (xs : List α) : List α :=
  mergesort.mergesort_tail r xs

/- HOL4: Definition getItem_def:
  (getItem [] = NONE) /\
  (getItem (h::t) = SOME(h, t)) -/
def getItem : List α → Option (α × List α)
  | [] => none
  | h :: t => some (h, t)

/- HOL4: Definition nth_def:
  nth l i = EL i l -/
noncomputable def nth {α : Type u} [Nonempty α] (l : List α) (i : Nat) : α := list.EL i l

/- HOL4: Definition take_def:
  take l i = TAKE i l -/
def take (l : List α) (i : Nat) : List α := l.take i

/- HOL4: Definition drop_def:
  drop l i = DROP i l -/
def drop (l : List α) (i : Nat) : List α := l.drop i

/- HOL4: Definition takeUntil_def:
  (takeUntil p [] = []) /\
  (takeUntil p (x::xs) = if p x then [] else x :: takeUntil p xs) -/
noncomputable def takeUntil (p : α → Prop) (xs : List α) : List α := by
  classical
  exact xs.takeWhile fun x => decide (¬p x)

/- HOL4: Definition dropUntil_def:
  (dropUntil p [] = []) /\
  (dropUntil p (x::xs) = if p x then x::xs else dropUntil p xs) -/
noncomputable def dropUntil (p : α → Prop) (xs : List α) : List α := by
  classical
  exact xs.dropWhile fun x => decide (¬p x)

/- HOL4: Definition mapi_def:
  (mapi f (n: num) [] = []) /\
  (mapi f n (h::t) = (let y = f n h in (y::(mapi f (n + 1) t)))) -/
def mapi (f : Nat → α → β) (n : Nat) : List α → List β
  | [] => []
  | h :: t => f n h :: mapi f (n + 1) t

/- HOL4: Definition partition_aux_def:
  (partition_aux f [] pos neg =
    (REVERSE pos, REVERSE neg)) /\
    (partition_aux f (h::t) pos neg = if f h then partition_aux f t (h::pos) neg
      else partition_aux f t pos (h::neg)) -/
noncomputable def partition_aux (p : α → Prop) (xs pos neg : List α) : List α × List α := by
  classical
  exact match xs with
  | [] => (pos.reverse, neg.reverse)
  | h :: t => if p h then partition_aux p t (h :: pos) neg else partition_aux p t pos (h :: neg)
termination_by xs.length

/- HOL4: Definition partition_def:
  partition (f : 'a -> bool) l = partition_aux f l [] [] -/
noncomputable def partition (p : α → Prop) (xs : List α) : List α × List α :=
  partition_aux p xs [] []

/- HOL4: Definition foldl_def:
  (foldl f e [] = e) /\
  (foldl f e (h::t) = foldl f (f h e) t) -/
def foldl (f : α → β → β) (e : β) (xs : List α) : β := xs.foldl (fun a x => f x a) e

/- HOL4: Definition foldli_aux_def:
  (foldli_aux f e n [] = e) /\
  (foldli_aux f e n (h::t) = foldli_aux f (f n h e) (SUC n) t) -/
def foldli_aux (f : Nat → α → β → β) (e : β) (n : Nat) : List α → β
  | [] => e
  | h :: t => foldli_aux f (f n h e) (n + 1) t

/- HOL4: Definition foldli_def:
  foldli f e l = foldli_aux f e 0 l -/
def foldli (f : Nat → α → β → β) (e : β) (l : List α) : β := foldli_aux f e 0 l

/- HOL4: Definition tabulate_aux_def:
  tabulate_aux n m f acc =
    let b = (n >= m) in
    if b then REVERSE acc
    else
      let v = f n in
      let n = n+1n in
      let acc = v::acc in
      tabulate_aux n m f acc -/
def tabulate_aux (n m : Nat) (f : Nat → α) (acc : List α) : List α :=
  acc.reverse ++ List.ofFn (n := m - n) (fun i => f (n + i.val))

/- HOL4: Definition tabulate_def:
  tabulate n f = let l = [] in tabulate_aux 0 n f l -/
def tabulate (n : Nat) (f : Nat → α) : List α := tabulate_aux 0 n f []

/- HOL4: Definition collate_def:
  (collate f [] [] = EQUAL) /\
  (collate f [] (h::t) = LESS) /\
  (collate f (h::t) [] = GREATER) /\
  (collate f (h1::t1) (h2::t2) =
    if f h1 h2 = EQUAL
      then collate f t1 t2
    else f h1 h2) -/
def collate (f : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | h₁ :: t₁, h₂ :: t₂ =>
    match f h₁ h₂ with
    | .eq => collate f t₁ t₂
    | o => o

/- HOL4: Definition cpn_to_reln_def:
  cpn_to_reln f x1 x2 = (f x1 x2 = LESS) -/
def cpn_to_reln (f : α → α → Ordering) (a b : α) : Prop := f a b = .lt

/- HOL4: Definition LENGTH_AUX_def:
  (LENGTH_AUX [] n = (n:num)) /\
  (LENGTH_AUX (x::xs) n = LENGTH_AUX xs (n+1)) -/
def LENGTH_AUX (l : List α) (n : Nat) : Nat := l.length + n

/- HOL4: Definition map_rev'_def:
  map_rev' f [] acc = acc ∧
  map_rev' f (x :: xs) acc = map_rev' f xs (f x :: acc) -/
def map_rev' (f : α → β) (xs : List α) (acc : List β) : List β :=
  xs.foldl (fun out x => f x :: out) acc

/- HOL4: Definition map_rev_def:
  map_rev f xs = map_rev' f xs [] -/
def map_rev (f : α → β) (xs : List α) : List β := map_rev' f xs []

/- HOL4: Definition filter_rev'_def:
  filter_rev' P [] acc = acc ∧
  filter_rev' P (h::t) acc = if P h then filter_rev' P t (h::acc) else filter_rev' P t acc -/
noncomputable def filter_rev' (p : α → Prop) (xs acc : List α) : List α := by
  classical
  exact xs.foldl (fun out x => if p x then x :: out else out) acc

/- HOL4: Definition filter_rev_def:
  filter_rev P xs = filter_rev' P xs [] -/
noncomputable def filter_rev (p : α → Prop) (xs : List α) : List α := filter_rev' p xs []

/- HOL4: Definition flat_rev'_def:
  flat_rev' [] acc = acc ∧
  flat_rev' (x::xs) acc = flat_rev' xs (REV x acc) -/
def flat_rev' (xs : List (List α)) (acc : List α) : List α :=
  xs.foldl (fun out x => x.reverseAux out) acc

/- HOL4: Definition flat_rev_def:
  flat_rev xs = flat_rev' xs [] -/
def flat_rev (xs : List (List α)) : List α := flat_rev' xs []

/- HOL4: !negate R xs ys acc. MEM x (merge_tail negate R xs ys acc) = ((MEM x xs) \/ (MEM x ys) \/ (MEM x acc)) -/
theorem merge_tail_MEM (x : α) (negate : Bool) (R : α → α → Prop) (xs ys acc : List α) :
    x ∈ mergesort.merge_tail negate R xs ys acc ↔ x ∈ xs ∨ x ∈ ys ∨ x ∈ acc := by sorry

/- HOL4: !negate R length lst. (MEM x (mergesortN_tail negate R length lst) <=> MEM x (TAKE length lst)) -/
theorem mergesortN_tail_MEM (x : α) (negate : Bool) (R : α → α → Prop) (length : Nat) (lst : List α) :
    x ∈ mergesort.mergesortN_tail negate R length lst ↔ x ∈ lst.take length := by sorry

/- HOL4: !negate R x y z. sort3_tail negate R x y z = (if negate then REVERSE(sort3 R x y z) else sort3 R x y z) -/
theorem sort3_tail_sort3 (negate : Bool) (R : α → α → Prop) (x y z : α) :
    mergesort.sort3_tail negate R x y z = if negate then (mergesort.sort3 R x y z).reverse else mergesort.sort3 R x y z := by sorry

/- HOL4: !negate R x y. sort2_tail negate R x y = (if negate then REVERSE(sort2 R x y) else sort2 R x y) -/
theorem sort2_tail_sort2 (negate : Bool) (R : α → α → Prop) (x y : α) :
    mergesort.sort2_tail negate R x y = if negate then (mergesort.sort2 R x y).reverse else mergesort.sort2 R x y := by sorry

/- HOL4: !negate R xs ys acc. merge_tail negate R xs ys acc = (if negate then REVERSE (merge (\x y. ¬ R x y) xs ys) ++ acc else REVERSE (merge R xs ys) ++ acc) -/
theorem mergetail_merge (negate : Bool) (R : α → α → Prop) (xs ys acc : List α) :
    mergesort.merge_tail negate R xs ys acc =
      if negate then (mergesort.merge (fun x y => ¬ R x y) xs ys).reverse ++ acc
      else (mergesort.merge R xs ys).reverse ++ acc := by sorry

/- HOL4: ∀negate R xs ys acc acc'. merge_tail negate R xs ys (acc ++ acc') = (merge_tail negate R xs ys acc) ++ acc' -/
theorem merge_tail_acc (negate : Bool) (R : α → α → Prop) (xs ys acc acc' : List α) :
    mergesort.merge_tail negate R xs ys (acc ++ acc') = mergesort.merge_tail negate R xs ys acc ++ acc' := by sorry

/- HOL4: ∀R l. MEM x (mergesort$mergesort_tail R l) ⇔ MEM x l -/
theorem mergesort_tail_MEM (x : α) (R : α → α → Prop) (l : List α) :
    x ∈ mergesort.mergesort_tail R l ↔ x ∈ l := by sorry

/- HOL4: !negate R xs ys acc. PERM (xs++ys++acc) (merge_tail negate R xs ys acc) -/
theorem merge_tail_PERM (negate : Bool) (R : α → α → Prop) (xs ys acc : List α) :
    List.Perm (xs ++ ys ++ acc) (mergesort.merge_tail negate R xs ys acc) := by sorry

/- HOL4: !neg R x y. PERM [x;y] (sort2_tail neg R x y) -/
theorem sort2_tail_PERM (negate : Bool) (R : α → α → Prop) (x y : α) :
    List.Perm [x, y] (mergesort.sort2_tail negate R x y) := by sorry

/- HOL4: !neg R x y z. PERM [x;y;z] (sort3_tail neg R x y z) -/
theorem sort3_tail_PERM (negate : Bool) (R : α → α → Prop) (x y z : α) :
    List.Perm [x, y, z] (mergesort.sort3_tail negate R x y z) := by sorry

/- HOL4: !neg R len l. PERM (TAKE len l) (mergesortN_tail neg R len l) -/
theorem mergesortN_tail_PERM (negate : Bool) (R : α → α → Prop) (len : Nat) (l : List α) :
    List.Perm (l.take len) (mergesort.mergesortN_tail negate R len l) := by sorry

/- HOL4: !R l. sort R l = mergesort$mergesort_tail R l -/
theorem sort_thm (R : α → α → Prop) (l : List α) : sort R l = mergesort.mergesort_tail R l := by sorry

/- HOL4: !R L. transitive R ∧ total R ==> sorting$SORTED R (sort R L) -/
theorem sort_SORTED (R : α → α → Prop) (L : List α) (h : relation.transitive R ∧ relation.total R) :
    sorting.SORTED R (sort R L) := by sorry

/- HOL4: !R L. MEM x (sort R L) ⇔ MEM x L -/
theorem sort_MEM (x : α) (R : α → α → Prop) (L : List α) : x ∈ sort R L ↔ x ∈ L := by sorry

/- HOL4: !R L. sorting$PERM L (sort R L) -/
theorem sort_PERM (R : α → α → Prop) (L : List α) : List.Perm L (sort R L) := by sorry

/- HOL4: !R l. LENGTH (sort R l) = LENGTH l -/
theorem sort_LENGTH (R : α → α → Prop) (l : List α) : (sort R l).length = l.length := by sorry

/- HOL4: !R. (transitive R /\ total R) ==> SORTS sort R -/
theorem sort_SORTS (R : α → α → Prop) (h : relation.transitive R ∧ relation.total R) : sorting.SORTS sort R := by sorry

/- HOL4: set (sort R ls) = set ls -/
theorem sort_set (R : α → α → Prop) (ls : List α) : list.set (sort R ls) = list.set ls := by sorry

/- HOL4: ∀f l x. MAPi (\a. f (a + x)) l = mapi f x l -/
theorem MAPI_thm_gen (f : Nat → α → β) (l : List α) (x : Nat) :
    indexedLists.MAPi (fun a => f (a + x)) l = mapi f x l := by sorry

/- HOL4: !f l. MAPi f l = mapi f 0 l -/
theorem MAPI_thm (f : Nat → α → β) (l : List α) : indexedLists.MAPi f l = mapi f 0 l := by sorry

/- HOL4: !f l. mapPartial f l = MAP THE (FILTER IS_SOME (MAP f l)) -/
theorem mapPartial_thm [Nonempty β] (f : α → Option β) (l : List α) :
    List.filterMap f l = (list.FILTER (fun o => o.isSome = true) (l.map f)).map option.THE := by sorry

/- HOL4: !x y. OPTION_MAP SND (INDEX_FIND x f l) = OPTION_MAP SND (INDEX_FIND y f l) -/
theorem index_find_thm (f : α → Prop) (l : List α) (x y : Nat) :
    option.OPTION_MAP Prod.snd (list.INDEX_FIND x f l) = option.OPTION_MAP Prod.snd (list.INDEX_FIND y f l) := by sorry

/- HOL4: (FIND f [] = NONE) ∧ (∀h t. FIND f (h::t) = if f h then SOME h else FIND f t) -/
theorem FIND_thm (f : α → Prop) :
    list.FIND f [] = none ∧ ∀ h t, list.FIND f (h :: t) = @ite _ (f h) (Classical.propDecidable _) (some h) (list.FIND f t) := by sorry

/- HOL4: ∀f l l1 l2. partition_aux f l l1 l2 = (REVERSE l1++(FILTER f l), REVERSE l2++(FILTER ($~ o f) l)) -/
theorem partition_aux_thm (f : α → Prop) (l l1 l2 : List α) :
    partition_aux f l l1 l2 = (l1.reverse ++ list.FILTER f l, l2.reverse ++ list.FILTER (fun x => ¬ f x) l) := by sorry

/- HOL4: !f l. FST (partition f l) = FILTER f l -/
theorem partition_pos_thm (f : α → Prop) (l : List α) : (partition f l).1 = list.FILTER f l := by sorry

/- HOL4: !f l. SND (partition f l) = FILTER ($~ o f) l -/
theorem partition_neg_thm (f : α → Prop) (l : List α) : (partition f l).2 = list.FILTER (fun x => ¬ f x) l := by sorry

/- HOL4: ∀l f e n. foldli_aux f e n l = FOLDRi (\n'. f (LENGTH l + n - (SUC n'))) e (REVERSE l) -/
theorem foldli_aux_thm (l : List α) (f : Nat → α → β → β) (e : β) (n : Nat) :
    foldli_aux f e n l = indexedLists.FOLDRi (fun n' => f (l.length + n - (n' + 1))) e l.reverse := by sorry

/- HOL4: ∀xs x f. FOLDL f x xs = foldl (λx acc. f acc x) x xs -/
theorem foldl_intro (xs : List α) (x : β) (f : β → α → β) : xs.foldl f x = foldl (fun x acc => f acc x) x xs := by sorry

/- HOL4: !f e l. foldli f e l = FOLDRi (\n. f (LENGTH l - (SUC n))) e (REVERSE l) -/
theorem foldli_thm (f : Nat → α → β → β) (e : β) (l : List α) :
    foldli f e l = indexedLists.FOLDRi (fun n => f (l.length - (n + 1))) e l.reverse := by sorry

/- HOL4: ∀n m f acc. tabulate_aux n m f acc = REVERSE acc ++ GENLIST (f o FUNPOW SUC n) (m-n) -/
theorem tabulate_aux_GENLIST (n m : Nat) (f : Nat → α) (acc : List α) :
    tabulate_aux n m f acc = acc.reverse ++ list.GENLIST (f ∘ combin.FUNPOW Nat.succ n) (m - n) := by sorry

/- HOL4: !n. tabulate n f = GENLIST f n -/
theorem tabulate_GENLIST (f : Nat → α) (n : Nat) : tabulate n f = list.GENLIST f n := by sorry

/- HOL4: !l. (!x. MEM x l ==> (f x x = EQUAL)) ==> (collate f l l = EQUAL) -/
theorem collate_equal_thm (f : α → α → Ordering) (l : List α) (h : ∀ x, x ∈ l → f x x = .eq) : collate f l l = .eq := by sorry

/- HOL4: !f l1 l2. (!x. f x x = EQUAL) ∧ (l1 ≠ l2) /\ (l1 ≼ l2) ==> (collate f l1 l2 = LESS) -/
theorem collate_short_thm (f : α → α → Ordering) (l1 l2 : List α)
    (h : (∀ x, f x x = .eq) ∧ l1 ≠ l2 ∧ List.IsPrefix l1 l2) : collate f l1 l2 = .lt := by sorry

/- HOL4: !f l1 l2. (!x. f x x = EQUAL) ∧ (l1 ≠ l2) /\ (l2 ≼ l1) ==> (collate f l1 l2 = GREATER) -/
theorem collate_long_thm (f : α → α → Ordering) (l1 l2 : List α)
    (h : (∀ x, f x x = .eq) ∧ l1 ≠ l2 ∧ List.IsPrefix l2 l1) : collate f l1 l2 = .gt := by sorry

/- HOL4: !f l1 l2. (!x1 x2. (f x1 x2 = EQUAL) <=>
    (x1 = x2)) ==> (cpn_to_reln (collate f) l1 l2 = LLEX (cpn_to_reln f) l1 l2) -/
theorem collate_cpn_reln_thm (f : α → α → Ordering) (l1 l2 : List α)
    (h : ∀ x1 x2, f x1 x2 = .eq ↔ x1 = x2) :
    cpn_to_reln (collate f) l1 l2 ↔ list.LLEX (cpn_to_reln f) l1 l2 := by sorry

/- HOL4: LENGTH xs = LENGTH_AUX xs 0 -/
theorem LENGTH_AUX_THM (xs : List α) : xs.length = LENGTH_AUX xs 0 := by sorry

/- HOL4: (∀cmp. list_cmp cmp [] [] = Equal) ∧ (∀v9 v8 cmp. list_cmp cmp [] (v8::v9) = Less) ∧
  (∀v5 v4 cmp. list_cmp cmp (v4::v5) [] = Greater) ∧
  ∀y x l2 l1 cmp.
    list_cmp cmp (x::l1) (y::l2) = case cmp x y of Less => Less | Equal => list_cmp cmp l1 l2 | Greater => Greater -/
theorem list_compare_def {α : Type u} {β : Type v} :
    let list_cmp (cmp : α → β → Ordering) (xs : List α) (ys : List β) :=
      comparison.list_cmp
        (fun x y => match x, y with
          | Sum.inl a, Sum.inr b => cmp a b
          | _, _ => .eq)
        (xs.map Sum.inl) (ys.map Sum.inr)
    (∀ cmp, list_cmp cmp [] [] = .eq) ∧
    (∀ ys y cmp, list_cmp cmp [] (y :: ys) = .lt) ∧
    (∀ xs x cmp, list_cmp cmp (x :: xs) [] = .gt) ∧
    (∀ y x ys xs cmp,
      list_cmp cmp (x :: xs) (y :: ys) =
        match cmp x y with
        | .lt => .lt
        | .eq => list_cmp cmp xs ys
        | .gt => .gt) := by sorry

/- HOL4: ∀acc. map_rev' f xs acc = (map_rev' f xs []) ⧺ acc -/
theorem map_rev'_lemma (f : α → β) (xs : List α) (acc : List β) : map_rev' f xs acc = map_rev' f xs [] ++ acc := by sorry

/- HOL4: map_rev f xs = REVERSE (MAP f xs) -/
theorem map_rev_thm (f : α → β) (xs : List α) : map_rev f xs = (xs.map f).reverse := by sorry

/- HOL4: ∀acc. filter_rev' P xs acc = (filter_rev' P xs []) ⧺ acc -/
theorem filter_rev'_lemma (P : α → Prop) (xs acc : List α) : filter_rev' P xs acc = filter_rev' P xs [] ++ acc := by sorry

/- HOL4: filter_rev f xs = REVERSE (FILTER f xs) -/
theorem filter_rev_thm (f : α → Prop) (xs : List α) : filter_rev f xs = (list.FILTER f xs).reverse := by sorry

/- HOL4: ∀acc. flat_rev' l acc = (flat_rev' l []) ⧺ acc -/
theorem flat_rev'_lemma (l : List (List α)) (acc : List α) : flat_rev' l acc = flat_rev' l [] ++ acc := by sorry

/- HOL4: flat_rev xs = REVERSE (FLAT xs) -/
theorem flat_rev_thm (xs : List (List α)) : flat_rev xs = (xs.flatten).reverse := by sorry

end mllist
