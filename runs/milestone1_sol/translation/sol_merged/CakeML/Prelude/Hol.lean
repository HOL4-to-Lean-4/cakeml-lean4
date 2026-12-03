import Std

namespace bool

/- HOL4: bool$ARB is an unspecified polymorphic constant. -/
noncomputable opaque ARB {α : Type u} [Nonempty α] : α := Classical.choice ‹Nonempty α›

/- HOL4: bool$SELECT selects a witness when one exists. -/
noncomputable def SELECT {α : Type u} [Nonempty α] (p : α → Prop) : α := by
  classical
  exact if h : ∃ a, p a then Classical.choose h else Classical.choice ‹Nonempty α›

/- HOL4: bool$TYPE_DEFINITION P rep requires rep to be injective with range P. -/
def TYPE_DEFINITION (p : α → Prop) (rep : β → α) : Prop :=
  (∀ x y, rep x = rep y → x = y) ∧ (∀ x, p x ↔ ∃ y, x = rep y)

/- HOL4: bool$DATATYPE = λx. T. -/
def DATATYPE (_ : α) : Prop := True

end bool

namespace pred_set

/- HOL4: pred_set$IN applies a set predicate to an element. -/
abbrev Set (α : Type u) := α → Prop

/- HOL4: bool$IN x s ⇔ s x. -/
def IN (x : α) (s : Set α) : Prop := s x

instance : Membership α (Set α) := ⟨fun s x => s x⟩
instance : EmptyCollection (Set α) := ⟨fun _ => False⟩

/- HOL4: pred_set$UNIV = λx. T -/
def UNIV : Set α := fun _ => True

/- HOL4: pred_set$INSERT x s = λy. y = x ∨ y ∈ s -/
def INSERT (x : α) (s : Set α) : Set α := fun y => y = x ∨ y ∈ s

/- HOL4: pred_set$UNION s t = λx. x ∈ s ∨ x ∈ t -/
def UNION (s t : Set α) : Set α := fun x => x ∈ s ∨ x ∈ t

/- HOL4: pred_set$INTER s t = λx. x ∈ s ∧ x ∈ t -/
def INTER (s t : Set α) : Set α := fun x => x ∈ s ∧ x ∈ t

/- HOL4: pred_set$DIFF s t = λx. x ∈ s ∧ x ∉ t -/
def DIFF (s t : Set α) : Set α := fun x => x ∈ s ∧ x ∉ t

/- HOL4: pred_set$SUBSET s t ⇔ ∀x. x ∈ s ⇒ x ∈ t -/
def SUBSET (s t : Set α) : Prop := ∀ x, x ∈ s → x ∈ t

/- HOL4: pred_set$DISJOINT s t ⇔ s ∩ t = ∅ -/
def DISJOINT (s t : Set α) : Prop := ∀ x, x ∈ s → x ∉ t

/- HOL4: pred_set$IMAGE f s = {f x | x ∈ s} -/
def IMAGE (f : α → β) (s : Set α) : Set β := fun y => ∃ x, x ∈ s ∧ f x = y

/- HOL4: pred_set$BIGUNION s = {x | ∃t. t ∈ s ∧ x ∈ t} -/
def BIGUNION (s : Set (Set α)) : Set α := fun x => ∃ t, t ∈ s ∧ x ∈ t

/- HOL4: bnfPrelims BIMG is the overload (o) BIGUNION o IMAGE. -/
def BIMG (f : α → Set β) (s : Set α) : Set β := BIGUNION (IMAGE f s)

/- HOL4: pred_set$FINITE is finiteness of a predicate set. -/
def FINITE (s : Set α) : Prop := ∃ xs : List α, ∀ x, x ∈ s → x ∈ xs

/- HOL4: pred_set$INFINITE s ⇔ ¬FINITE s. -/
def INFINITE (s : Set α) : Prop := ¬FINITE s

/- HOL4: pred_set$COMPL s = {x | x ∉ s}. -/
def COMPL (s : Set α) : Set α := fun x => x ∉ s

/- HOL4: pred_set$INJ f s t checks that f maps s into t and is injective on s. -/
def INJ (f : α → β) (s : Set α) (t : Set β) : Prop :=
  (∀ x, x ∈ s → f x ∈ t) ∧
  ∀ x y, x ∈ s → y ∈ s → f x = f y → x = y

/- HOL4: pred_set$SURJ f s t checks that f maps s onto t. -/
def SURJ (f : α → β) (s : Set α) (t : Set β) : Prop :=
  (∀ x, x ∈ s → f x ∈ t) ∧
  ∀ y, y ∈ t → ∃ x, x ∈ s ∧ f x = y

/- HOL4: pred_set$BIJ f s t ⇔ INJ f s t ∧ SURJ f s t. -/
def BIJ (f : α → β) (s : Set α) (t : Set β) : Prop := INJ f s t ∧ SURJ f s t

/- HOL4: pred_set$PERMUTES f s ⇔ BIJ f s s. -/
def PERMUTES (f : α → α) (s : Set α) : Prop := BIJ f s s

/- HOL4: pred_set$CARD specifies cardinality for finite sets. -/
noncomputable opaque cardInfinite : Set α → Nat := fun _ => bool.ARB

private noncomputable def foldFinite (s : Set α) (onFinite : List α → Nat)
    (onInfinite : Nat) : Nat := by
  classical
  exact if h : ∃ xs : List α, xs.Nodup ∧ ∀ x, x ∈ xs ↔ x ∈ s then
    onFinite (Classical.choose h)
  else onInfinite

/- HOL4: pred_set$CARD counts the elements of a finite set. -/
noncomputable def CARD (s : Set α) : Nat := foldFinite s List.length (cardInfinite s)

/- HOL4: pred_set$SUM_IMAGE f s = ITSET (λe acc. f e + acc) s 0. -/
noncomputable def SUM_IMAGE (f : α → Nat) (s : Set α) : Nat :=
  foldFinite s (fun xs => (xs.map f).sum) bool.ARB

/- HOL4: pred_set$SUM_SET = SUM_IMAGE I. -/
noncomputable def SUM_SET (s : Set Nat) : Nat := SUM_IMAGE id s

end pred_set

namespace cardinalityCore

/- HOL4: cardinalityCore$cardleq s t ⇔ ∃f. INJ f s t. -/
def cardleq (s : pred_set.Set α) (t : pred_set.Set β) : Prop :=
  ∃ f, pred_set.INJ f s t

end cardinalityCore

namespace relation

/- HOL4: relation$RC R x y ⇔ x = y ∨ R x y. -/
def RC (r : α → α → Prop) (x y : α) : Prop := x = y ∨ r x y

/- HOL4: relation$reflexive R ⇔ ∀x. R x x. -/
def reflexive (r : α → α → Prop) : Prop := ∀ x, r x x

/- HOL4: relation$irreflexive R ⇔ ∀x. ¬R x x. -/
def irreflexive (r : α → α → Prop) : Prop := ∀ x, ¬r x x

/- HOL4: relation$antisymmetric R ⇔ ∀x y. R x y ∧ R y x ⇒ x = y. -/
def antisymmetric (r : α → α → Prop) : Prop :=
  ∀ x y, r x y → r y x → x = y

/- HOL4: relation$transitive R ⇔ ∀x y z. R x y ∧ R y z ⇒ R x z. -/
def transitive (r : α → α → Prop) : Prop := ∀ x y z, r x y → r y z → r x z

/- HOL4: relation$total R ⇔ ∀x y. R x y ∨ R y x. -/
def total (r : α → α → Prop) : Prop := ∀ x y, r x y ∨ r y x

/- HOL4: relation$trichotomous R ⇔ ∀x y. R x y ∨ R y x ∨ x = y. -/
def trichotomous (r : α → α → Prop) : Prop := ∀ x y, r x y ∨ r y x ∨ x = y

/- HOL4: relation$StrongOrder R ⇔ irreflexive R ∧ transitive R. -/
def StrongOrder (r : α → α → Prop) : Prop := irreflexive r ∧ transitive r

/- HOL4: relation$StrongLinearOrder R ⇔ StrongOrder R ∧ trichotomous R. -/
def StrongLinearOrder (r : α → α → Prop) : Prop := StrongOrder r ∧ trichotomous r

/- HOL4: relation$WF R ⇔ ∀B. (∃w. B w) ⇒ ∃min. B min ∧ ∀b. R b min ⇒ ¬B b. -/
def WF (r : α → α → Prop) : Prop :=
  ∀ b : α → Prop, (∃ x, b x) → ∃ m, b m ∧ ∀ x, r x m → ¬b x

end relation

namespace pair

/- HOL4: pair$pair_CASE (x,y) f = f x y. -/
abbrev pair_CASE (p : α × β) (f : α → β → γ) : γ := f p.1 p.2

/- HOL4: pair$pair_size f g (x,y) = 1 + (f x + g y). -/
def pair_size (f : α → Nat) (g : β → Nat) (p : α × β) : Nat :=
  1 + (f p.1 + g p.2)

/- HOL4: pair$setFST (x,y) = {x}. -/
def setFST (p : α × β) : pred_set.Set α := pred_set.INSERT p.1 ∅

/- HOL4: pair$setSND (x,y) = {y}. -/
def setSND (p : α × β) : pred_set.Set β := pred_set.INSERT p.2 ∅

end pair

namespace bool

/- HOL4: bool$bool_size is zero for both Boolean values. -/
def bool_size (_ : Bool) : Nat := 0

end bool

namespace list

/- HOL4: list$list_CASE [] n c = n ∧ list_CASE (x::xs) n c = c x xs. -/
abbrev list_CASE (xs : List α) (n : β) (c : α → List α → β) : β :=
  xs.casesOn n c

/- HOL4: list$LIST_REL relates lists of equal length pointwise. -/
inductive LIST_REL (r : α → β → Prop) : List α → List β → Prop where
  | nil : LIST_REL r [] []
  | cons : r a b → LIST_REL r xs ys → LIST_REL r (a :: xs) (b :: ys)

/- HOL4: list$HD has no equation at []. -/
noncomputable opaque hdNil {α : Type u} [Nonempty α] : α := Classical.choice ‹Nonempty α›

/- HOL4: list$HD (h::t) = h -/
noncomputable def HD {α : Type u} [Nonempty α] : List α → α
  | [] => hdNil
  | h :: _ => h

/- HOL4: list$EL 0 l = HD l /\ EL (SUC n) l = EL n (TL l) -/
noncomputable def EL {α : Type u} [Nonempty α] (n : Nat) (xs : List α) : α :=
  (xs[n]?).getD hdNil

/- HOL4: list$LAST has no equation at []. -/
noncomputable opaque lastNil {α : Type u} [Nonempty α] : α := Classical.choice ‹Nonempty α›

/- HOL4: list$LAST (h::t) = if t = [] then h else LAST t -/
noncomputable def LAST {α : Type u} [Nonempty α] (xs : List α) : α :=
  xs.getLast?.getD lastNil

/- HOL4: list$FRONT [] = [] /\ FRONT (h::t) = if t = [] then [] else h::FRONT t -/
def FRONT : List α → List α
  | [] | [_] => []
  | x :: y :: ys => x :: FRONT (y :: ys)

/- HOL4: list$SNOC appends one element at the end of a list. -/
def SNOC (x : α) (xs : List α) : List α := xs ++ [x]

/- HOL4: list$LUPDATE replaces the element at index n in a list. -/
def LUPDATE (x : α) (n : Nat) (xs : List α) : List α := xs.set n x

/- HOL4: list$LIST_TO_SET maps a list to its membership predicate. -/
def set (xs : List α) : pred_set.Set α := fun x => x ∈ xs

/- HOL4: list$LLEX R [] l ⇔ l ≠ []. LLEX R (x::xs) [] ⇔ F.
    LLEX R (x::xs) (y::ys) ⇔ R x y ∨ (x = y ∧ LLEX R xs ys). -/
def LLEX (r : α → α → Prop) : List α → List α → Prop
  | _, [] => False
  | [], _ :: _ => True
  | x :: xs, y :: ys => r x y ∨ (x = y ∧ LLEX r xs ys)

/- HOL4: list$list_size f [] = 0 /\ list_size f (h::t) = 1 + f h + list_size f t -/
def list_size (f : α → Nat) : List α → Nat
  | [] => 0
  | h :: t => 1 + f h + list_size f t

/- HOL4: list$list_CONS (INL ()) = [] ∧ list_CONS (INR (h,t)) = h::t. -/
def list_CONS : Sum Unit (α × List α) → List α
  | .inl _ => []
  | .inr (x, xs) => x :: xs

/- HOL4: list$EVERY tests every element of the list. -/
def EVERY (p : α → Prop) (xs : List α) : Prop := ∀ x ∈ xs, p x

/- HOL4: list$ZIP takes a pair of lists. -/
def ZIP (xs : List α × List β) : List (α × β) := xs.1.zip xs.2

/- HOL4: list$oEL returns the element at the index, or NONE outside the list. -/
def oEL (n : Nat) (xs : List α) : Option α := xs[n]?

/- HOL4: list$GENLIST f n applies f to the natural numbers below n in order. -/
def GENLIST (f : Nat → α) (n : Nat) : List α := (List.range n).map f

/- HOL4: list$MAP2 applies f to pairs until one list runs out. -/
def MAP2 (f : α → β → γ) (xs : List α) (ys : List β) : List γ := List.zipWith f xs ys

/- HOL4: list$FILTER retains elements satisfying a predicate. -/
noncomputable def FILTER (p : α → Prop) (xs : List α) : List α := by
  classical
  exact xs.filter (fun x => decide (p x))

/- HOL4: list$INDEX_FIND finds the first matching element and its index. -/
noncomputable def INDEX_FIND (n : Nat) (p : α → Prop) : List α → Option (Nat × α)
  | [] => none
  | h :: t => @ite _ (p h) (Classical.propDecidable _)
      (some (n, h)) (INDEX_FIND (n + 1) p t)

/- HOL4: list$FIND P = OPTION_MAP SND ∘ INDEX_FIND 0 P. -/
noncomputable def FIND (p : α → Prop) (xs : List α) : Option α := (INDEX_FIND 0 p xs).map Prod.snd

/- HOL4: list$INDEX_OF x = OPTION_MAP FST o INDEX_FIND 0 ($= x). -/
noncomputable def INDEX_OF (x : α) (xs : List α) : Option Nat :=
  (INDEX_FIND 0 (x = ·) xs).map Prod.fst

/- HOL4: list$OPT_MMAP traverses a list, failing when any application is NONE. -/
abbrev OPT_MMAP (f : α → Option β) (xs : List α) : Option (List β) := xs.mapM f

/- HOL4: list$LRC R [] x y ⇔ x = y, and LRC R (h::t) x y ⇔ x = h ∧ ∃z. R x z ∧ LRC R t z y. -/
def LRC (r : α → α → Prop) : List α → α → α → Prop
  | [], x, y => x = y
  | h :: t, x, y => x = h ∧ ∃ z, r x z ∧ LRC r t z y

end list

namespace rich_list

/- HOL4: rich_list$SPLITP splits at the first matching element. -/
noncomputable def SPLITP (p : α → Prop) : List α → List α × List α
  | [] => ([], [])
  | x :: xs => @ite _ (p x) (Classical.propDecidable _) ([], x :: xs)
      (let (before, after) := SPLITP p xs; (x :: before, after))

/- HOL4: rich_list$SPLITL P = SPLITP ((~) o P). -/
noncomputable def SPLITL (p : α → Prop) (xs : List α) : List α × List α :=
  SPLITP (fun x => ¬p x) xs

/- HOL4: rich_list$LASTN n xs = REVERSE (TAKE n (REVERSE xs)). -/
def LASTN (n : Nat) (xs : List α) : List α := (xs.reverse.take n).reverse

/- HOL4: rich_list$COUNT_LIST enumerates the natural numbers below n. -/
abbrev COUNT_LIST := List.range

/- HOL4: rich_list$MAX_LIST [] = 0 ∧ MAX_LIST (h::t) = MAX h (MAX_LIST t). -/
def MAX_LIST : List Nat → Nat
  | [] => 0
  | x :: xs => max x (MAX_LIST xs)

/- HOL4: rich_list$SEG has no equation at a positive length on an empty input. -/
noncomputable opaque segNil : Nat → Nat → List α := fun _ _ => bool.ARB

/- HOL4: rich_list$SEG 0 k l = [] ∧ SEG (SUC m) 0 (x::l) = x::SEG m 0 l ∧
  SEG (SUC m) (SUC k) (x::l) = SEG (SUC m) k l. -/
noncomputable def SEG : Nat → Nat → List α → List α
  | 0, _, _ => []
  | n + 1, k, [] => segNil (n + 1) k
  | n + 1, 0, x :: xs => x :: SEG n 0 xs
  | n + 1, k + 1, _ :: xs => SEG (n + 1) k xs

end rich_list

namespace indexedLists

/- HOL4: indexedLists$MAPi indexes elements starting at zero. -/
def MAPi (f : Nat → α → β) (xs : List α) : List β :=
  xs.zipIdx.map (fun (x, n) => f n x)

/- HOL4: indexedLists$FOLDRi folds from the right with the original indices. -/
def FOLDRi (f : Nat → α → β → β) (b : β) (xs : List α) : β :=
  xs.zipIdx.foldr (fun (x, n) a => f n x a) b

end indexedLists

namespace arithmetic

/- HOL4: arithmetic$EVEN recognizes even natural numbers. -/
def EVEN (n : Nat) : Prop := n % 2 = 0

end arithmetic

namespace option

/- HOL4: option$option_CASE NONE n s = n ∧ option_CASE (SOME x) n s = s x. -/
abbrev option_CASE (o : Option α) (n : β) (s : α → β) : β :=
  o.casesOn n s

/- HOL4: option$option_size f NONE = 0 ∧ option_size f (SOME x) = 1 + f x. -/
def option_size (f : α → Nat) : Option α → Nat
  | none => 0
  | some x => 1 + f x

/- HOL4: option$OPTION_GUARD T = SOME () ∧ OPTION_GUARD F = NONE. -/
noncomputable def OPTION_GUARD (p : Prop) : Option Unit :=
  @ite _ p (Classical.propDecidable p) (some ()) none

/- HOL4: option$OPTION_IGNORE_BIND m1 m2 = OPTION_BIND m1 (K m2). -/
def OPTION_IGNORE_BIND (o : Option α) (p : Option β) : Option β := o.bind (fun _ => p)

/- HOL4: option$OPTION_CHOICE returns the first successful option. -/
def OPTION_CHOICE (o p : Option α) : Option α := o <|> p

/- HOL4: option$OPTION_MAP has the mapping function before the option. -/
def OPTION_MAP (f : α → β) (o : Option α) : Option β := o.map f

/- HOL4: option$OPTION_MAP2 fails if either argument is NONE. -/
def OPTION_MAP2 (f : α → β → γ) (x : Option α) (y : Option β) : Option γ :=
  x.bind fun a => y.map (f a)

/- HOL4: option$OPTION_ALL P NONE ⇔ T, and OPTION_ALL P (SOME x) ⇔ P x. -/
def OPTION_ALL (p : α → Prop) : Option α → Prop
  | none => True
  | some x => p x

/- HOL4: option$OPTREL relates NONE to NONE and lifts R on SOME values. -/
def OPTREL (r : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some x, some y => r x y
  | _, _ => False

/- HOL4: option$some returns NONE for an empty predicate and otherwise
  SOME of its selected witness. -/
noncomputable def someSuch (p : α → Prop) : Option α := by
  classical
  exact if h : ∃ a, p a then some (Classical.choose h) else none

/- HOL4: option$THE has no equation at NONE. -/
noncomputable opaque theNone {α : Type u} [Nonempty α] : α := Classical.choice ‹Nonempty α›

/- HOL4: option$THE (SOME x) = x -/
noncomputable def THE {α : Type u} [Nonempty α] (o : Option α) : α := o.getD theNone

end option

namespace pred_set

/- HOL4: pred_set$LINV_OPT f s y chooses a preimage in s when one exists. -/
noncomputable def LINV_OPT (f : α → β) (s : Set α) (y : β) : Option α :=
  option.someSuch (fun x => x ∈ s ∧ f x = y)

/- HOL4: pred_set$LINV f s y = THE (LINV_OPT f s y). -/
noncomputable def LINV [Nonempty α] (f : α → β) (s : Set α) (y : β) : α :=
  option.THE (LINV_OPT f s y)

end pred_set

namespace patternMatches

/- HOL4: patternMatches$PMATCH_ROW pat guard rhs i =
  OPTION_MAP rhs (some v. pat v = i ∧ guard v). -/
noncomputable def PMATCH_ROW (pat : α → β) (guard : α → Prop) (rhs : α → γ) (i : β) : Option γ :=
  (option.someSuch (fun v => pat v = i ∧ guard v)).map rhs

/- HOL4: patternMatches$PMATCH_INCOMPLETE = ARB. -/
noncomputable abbrev PMATCH_INCOMPLETE {α : Type u} [Nonempty α] : α := bool.ARB

/- HOL4: patternMatches$PMATCH v [] = PMATCH_INCOMPLETE.
    PMATCH v (r::rs) = option_CASE (r v) (PMATCH v rs) I. -/
noncomputable def PMATCH {α : Type u} {β : Type v} [Nonempty β] (v : α) : List (α → Option β) → β
  | [] => PMATCH_INCOMPLETE
  | row :: rows => match row v with
    | none => PMATCH v rows
    | some y => y

end patternMatches

namespace sum

/- HOL4: sum$setL gives the singleton on INL and the empty set on INR. -/
def setL : Sum α β → pred_set.Set α
  | .inl a => pred_set.INSERT a ∅
  | .inr _ => ∅

/- HOL4: sum$setR gives the singleton on INR and the empty set on INL. -/
def setR : Sum α β → pred_set.Set β
  | .inl _ => ∅
  | .inr a => pred_set.INSERT a ∅

end sum

namespace alist

/- HOL4: alist$ALOOKUP [] k = NONE /\
    ALOOKUP ((k',v)::t) k = if k' = k then SOME v else ALOOKUP t k -/
noncomputable def ALOOKUP (xs : List (α × β)) (k : α) : Option β := by
  classical
  exact (xs.find? fun p => decide (p.1 = k)).map Prod.snd

/- HOL4: alist$AFUPDKEY updates the value at the first matching key. -/
noncomputable def AFUPDKEY (k : α) (f : β → β) : List (α × β) → List (α × β)
  | [] => []
  | (key, value) :: rest =>
    @ite _ (k = key) (Classical.propDecidable _)
      ((k, f value) :: rest) ((key, value) :: AFUPDKEY k f rest)

end alist

namespace combin

/- HOL4: combin$FUNPOW iterates a function a given number of times. -/
def FUNPOW (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (FUNPOW f n x)

/- HOL4: combin$UPDATE (x,y) f z = if z = x then y else f z -/
noncomputable def UPDATE (x : α) (y : β) (f : α → β) (z : α) : β := by
  classical
  exact if z = x then y else f z

end combin

namespace While

/- HOL4: While$LEAST is unspecified when the predicate has no witness. -/
noncomputable opaque leastEmpty : Nat := bool.ARB

namespace Aux

theorem exists_least (p : Nat → Prop) (h : ∃ n, p n) :
    ∃ n, p n ∧ ∀ m, m < n → ¬p m := by
  classical
  obtain ⟨w, hw⟩ := h
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases hsmall : ∃ m, m < w ∧ p m
    · obtain ⟨m, hm, hp⟩ := hsmall
      exact ih m hm hp
    · exact ⟨w, hw, fun m hm hp => hsmall ⟨m, hm, hp⟩⟩

end Aux

/- HOL4: While$LEAST P = WHILE ($~ o P) SUC 0 -/
noncomputable def LEAST (p : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ n, p n then Classical.choose (Aux.exists_least p h) else leastEmpty

/- HOL4: While$OLEAST P = if (∃n. P n) then SOME (LEAST P) else NONE. -/
noncomputable def OLEAST (p : Nat → Prop) : Option Nat :=
  @ite _ (∃ n, p n) (Classical.propDecidable _) (some (LEAST p)) none

end While

namespace llist

/- HOL4: llist$llist may be finite or infinite. -/
def llist (α : Type u) :=
  {f : Nat → Option α // ∀ i, f i = none → f (i + 1) = none}

/- HOL4: llist$LNIL is the empty lazy list. -/
def LNIL : llist α := ⟨fun _ => none, fun _ _ => rfl⟩
instance : Nonempty (llist α) := ⟨LNIL⟩

/- HOL4: llist$LCONS appends a head to a lazy list. -/
def LCONS (a : α) (xs : llist α) : llist α :=
  ⟨fun | 0 => some a | n + 1 => xs.val n,
    fun i h => match i with
      | 0 => by contradiction
      | j + 1 => xs.property j h⟩

/- HOL4: llist$fromList [] = LNIL ∧ fromList (a::xs) = LCONS a (fromList xs) -/
def fromList : List α → llist α
  | [] => LNIL
  | a :: xs => LCONS a (fromList xs)

/- HOL4: llist$LPREFIX is the lazy-list prefix relation. -/
def LPREFIX (xs ys : llist α) : Prop :=
  ∀ i a, xs.val i = some a → ys.val i = some a

def dropSuffix (n : Nat) (xs : llist α) : llist α :=
  ⟨fun i => xs.val (n + i), fun i h => xs.property (n + i) h⟩

/- HOL4: llist$LHD [||] = NONE /\ LHD (h:::t) = SOME h -/
def LHD (xs : llist α) : Option α := xs.val 0

/- HOL4: llist$LTL [||] = NONE /\ LTL (h:::t) = SOME t -/
def LTL (xs : llist α) : Option (llist α) := (LHD xs).map fun _ => dropSuffix 1 xs

/- HOL4: llist$LDROP 0 ll = SOME ll /\ LDROP (SUC n) ll = OPTION_JOIN (OPTION_MAP (LDROP n) (LTL ll)) -/
def LDROP : Nat → llist α → Option (llist α)
  | 0, xs => some xs
  | n + 1, xs => (LTL xs).bind (LDROP n)

/- HOL4: llist$eventually holds at a lazy list if its predicate holds at a suffix. -/
def eventually (p : llist α → Prop) (xs : llist α) : Prop := ∃ i, p (dropSuffix i xs)

end llist

namespace set_sep

open pred_set

/- HOL4: set_sep$one x = λs. s = {x} -/
def one (x : α) (s : Set α) : Prop := s = INSERT x ∅

/- HOL4: set_sep$emp = λs. s = {} -/
def emp (s : Set α) : Prop := s = ∅

/- HOL4: set_sep$cond c = λs. (s = {}) /\ c -/
def cond (c : Prop) (s : Set α) : Prop := s = ∅ ∧ c

/- HOL4: set_sep$SPLIT s (u,v) ⇔ (u ∪ v = s) ∧ DISJOINT u v -/
def SPLIT (s : Set α) (p : Set α × Set α) : Prop :=
  UNION p.1 p.2 = s ∧ DISJOINT p.1 p.2

/- HOL4: set_sep$STAR p q = λs. ∃u v. SPLIT s (u,v) /\ p u /\ q v -/
def STAR (p q : Set α → Prop) (s : Set α) : Prop :=
  ∃ u v, SPLIT s (u, v) ∧ p u ∧ q v

/- HOL4: set_sep$SEP_EXISTS = λf s. ∃y. f y s -/
def SEP_EXISTS (f : β → Set α → Prop) (s : Set α) : Prop := ∃ y, f y s

/- HOL4: set_sep$fun2set (f,d) = {(a,f a) | a IN d}. -/
def fun2set (p : (α → β) × Set α) : Set (α × β) :=
  fun (a, b) => p.1 a = b ∧ a ∈ p.2

end set_sep

namespace byte

/- HOL4: byte$bytes_in_word = n2w (dimindex (:'a) DIV 8) -/
def bytes_in_word (w : Nat) : BitVec w := BitVec.ofNat w (w / 8)

end byte

namespace string

/- HOL4: string$char is the type of 256 character codes. -/
abbrev char := UInt8

/- HOL4: string$char_size c = 0. -/
def char_size (_ : char) : Nat := 0

/- HOL4: string$string = :char list -/
abbrev string := List char

/- HOL4: string$ORD is the numeric code of a character. -/
abbrev ORD : char → Nat := UInt8.toNat

/- HOL4: string$char_lt a b ⇔ ORD a < ORD b. -/
def char_lt (a b : char) : Prop := ORD a < ORD b

/- HOL4: string$string_lt is the lexicographic order induced by char_lt. -/
def string_lt : string → string → Prop
  | _, [] => False
  | [], _ :: _ => True
  | a :: xs, b :: ys => char_lt a b ∨ (a = b ∧ string_lt xs ys)

/- HOL4: string$string_le s1 s2 ⇔ s1 = s2 ∨ string_lt s1 s2. -/
def string_le (s₁ s₂ : string) : Prop := s₁ = s₂ ∨ string_lt s₁ s₂

/- HOL4: string$CHR is unspecified on natural numbers outside the character code range. -/
noncomputable opaque chrOutside : Nat → char := fun _ => bool.ARB

/- HOL4: string$CHR is the abstraction function of the subtype of codes below 256. -/
noncomputable def CHR (n : Nat) : char := if n < 256 then UInt8.ofNat n else chrOutside n

/- HOL4: string$FIELDS splits at every character satisfying P. -/
noncomputable def FIELDS (p : char → Prop) : string → List string := by
  classical
  let rec go : string → string → List string
    | acc, [] => [acc.reverse]
    | acc, x :: xs =>
      if p x then acc.reverse :: go [] xs else go (x :: acc) xs
  exact go []

/- HOL4: string$TOKENS splits at delimiters and discards empty fields. -/
noncomputable def TOKENS (p : char → Prop) (s : string) : List string :=
  (FIELDS p s).filter (fun field => !field.isEmpty)

end string
