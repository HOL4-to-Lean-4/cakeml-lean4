import CakeML.Prelude.Hol

namespace location

/- HOL4: locn = UNKNOWNpt | EOFpt | POSN num num -/
inductive locn where
  | UNKNOWNpt | EOFpt
  | POSN : Nat → Nat → locn
  deriving DecidableEq, Inhabited

/- HOL4: locs = Locs locn locn -/
inductive locs where
  | Locs : locn → locn → locs
  deriving DecidableEq, Inhabited

/- HOL4: locnrow is unspecified at UNKNOWNpt and EOFpt. -/
noncomputable opaque rowOutside : locn → Nat := fun _ => bool.ARB

/- HOL4: locnrow (POSN r c) = r -/
noncomputable def locnrow : locn → Nat
  | .POSN r _ => r
  | l => rowOutside l

/- HOL4: locncol is unspecified at UNKNOWNpt and EOFpt. -/
noncomputable opaque colOutside : locn → Nat := fun _ => bool.ARB

/- HOL4: locncol (POSN r c) = c -/
noncomputable def locncol : locn → Nat
  | .POSN _ c => c
  | l => colOutside l

/- HOL4: locn_rowupdate is unspecified at UNKNOWNpt and EOFpt. -/
noncomputable opaque rowUpdateOutside : (Nat → Nat) → locn → locn := fun _ _ => bool.ARB

/- HOL4: locn_rowupdate f (POSN r c) = POSN (f r) c -/
noncomputable def locn_rowupdate (f : Nat → Nat) : locn → locn
  | .POSN r c => .POSN (f r) c
  | l => rowUpdateOutside f l

/- HOL4: locn_colupdate is unspecified at UNKNOWNpt and EOFpt. -/
noncomputable opaque colUpdateOutside : (Nat → Nat) → locn → locn := fun _ _ => bool.ARB

/- HOL4: locn_colupdate f (POSN r c) = POSN r (f c) -/
noncomputable def locn_colupdate (f : Nat → Nat) : locn → locn
  | .POSN r c => .POSN r (f c)
  | l => colUpdateOutside f l

/- HOL4: default_loc = POSN 0 0 -/
def default_loc : locn := .POSN 0 0

/- HOL4: start_locs = Locs default_loc default_loc -/
def start_locs : locs := .Locs default_loc default_loc

/- HOL4: unknown_loc = Locs UNKNOWNpt UNKNOWNpt -/
def unknown_loc : locs := .Locs .UNKNOWNpt .UNKNOWNpt

/- HOL4: locnle l1 l2 ⇔ l1 = l2 ∨ l1 = UNKNOWNpt ∨ l2 = EOFpt ∨
    l2 ≠ UNKNOWNpt ∧ l1 ≠ EOFpt ∧
      (l1.row < l2.row ∨ l1.row = l2.row ∧ l1.col < l2.col) -/
def locnle : locn → locn → Prop
  | .UNKNOWNpt, _ | _, .EOFpt => True
  | .EOFpt, _ | _, .UNKNOWNpt => False
  | .POSN r c, .POSN r' c' => r < r' ∨ (r = r' ∧ c ≤ c')

/- HOL4: locsle (Locs l1 _) (Locs l2 _) ⇔ locnle l1 l2 -/
def locsle : locs → locs → Prop
  | .Locs l _, .Locs r _ => locnle l r

/- HOL4: merge_locs (Locs l1 l2) (Locs l3 l4) = Locs l1 l4 -/
def merge_locs : locs → locs → locs
  | .Locs l _, .Locs _ r => .Locs l r

/- HOL4: merge_list_locs [] = unknown_loc /\ merge_list_locs [h] = h /\
    merge_list_locs [h1;h2] = merge_locs h1 h2 /\
    merge_list_locs (h1::h2::t) = merge_list_locs (h1::t) -/
def merge_list_locs : List locs → locs
  | [] => unknown_loc
  | h :: t => merge_locs h (t.getLast?.getD h)

/- HOL4: map_loc [] _ = [] /\
   map_loc (h::t) n = (h,Locs (POSN 0 n) (POSN 0 n))::map_loc t (n+1) -/
def map_loc : List α → Nat → List (α × locs)
  | [], _ => []
  | h :: t, n => (h, .Locs (.POSN 0 n) (.POSN 0 n)) :: map_loc t (n+1)

end location
