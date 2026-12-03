import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mllist
import CakeML.Prelude.Grammar
import CakeML.Prelude.Ordering

namespace mlstring

open string

/- HOL4: Datatype:
  mlstring = implode string -/
inductive mlstring where
  | implode : string → mlstring
  deriving DecidableEq, Repr

instance : Inhabited mlstring := ⟨.implode []⟩

/- HOL4: mlstring_ABS and mlstring_REP are the datatype bijections. -/
abbrev mlstring_ABS := mlstring.implode
def mlstring_REP : mlstring → string
  | .implode xs => xs

/- HOL4: mlstring_CONS = implode -/
abbrev mlstring_CONS := mlstring.implode

/- HOL4: mlstring_CASE (implode xs) f = f xs -/
def mlstring_CASE (s : mlstring) (f : string → α) : α := f (mlstring_REP s)

/- HOL4: mlstring_size (implode s) = 1 + list_size char_size s -/
def mlstring_size (s : mlstring) : Nat := 1 + list.list_size (fun _ => 0) (mlstring_REP s)

/- HOL4: Overload strlit[inferior] = “implode” -/
abbrev strlit := mlstring.implode

/- HOL4: string literals denote character lists, wrapped with implode for mlstring literals. -/
def ofString (s : String) : mlstring := .implode (s.toList.map (fun c => UInt8.ofNat c.toNat))

/- HOL4: Definition strlen_def[simp]:
  strlen (strlit s) = LENGTH s -/
def strlen (s : mlstring) : Nat := (mlstring_REP s).length

/- HOL4: Definition strsub_def[simp]:
  strsub (strlit s) n = EL n s -/
noncomputable def strsub (s : mlstring) (n : Nat) : char := list.EL n (mlstring_REP s)

/- HOL4: Definition strsub_unsafe_def: (* same as strsub_def, but translator targets Strsub_unsafe *)
  strsub_unsafe (strlit s) n = EL n s -/
noncomputable def strsub_unsafe (s : mlstring) (n : Nat) : char := strsub s n

/- HOL4: Definition substring_def:
  substring (strlit s) off len = strlit (if off + len ≤ LENGTH s then SEG len off s
                                         else if off <= LENGTH s then DROP off s
                                         else "") -/
def substring (s : mlstring) (off len : Nat) : mlstring :=
  .implode (((mlstring_REP s).drop off).take len)

/- HOL4: Definition concat_def:
  concat l = strlit (FLAT (MAP (λs. case s of strlit x => x) l)) -/
def concat (l : List mlstring) : mlstring := .implode (l.flatMap mlstring_REP)

/- HOL4: Definition explode_aux_def[simp]:
  (explode_aux s n 0 = []) ∧
  (explode_aux s n (SUC len) =
    strsub s n :: (explode_aux s (n + 1) len)) -/
noncomputable def explode_aux (s : mlstring) (n : Nat) : Nat → string
  | 0 => []
  | len + 1 => strsub s n :: explode_aux s (n + 1) len

/- HOL4: Definition explode_def:
  explode s = explode_aux s 0 (strlen s) -/
def explode : mlstring → string := mlstring_REP

/- HOL4: Definition extract_def:
  extract s i opt =
    if strlen s <= i
      then implode []
    else case opt of
        SOME x => substring s i (MIN (strlen s - i) x)
      | NONE => substring s i (strlen s - i) -/
def extract (s : mlstring) (i : Nat) (opt : Option Nat) : mlstring :=
  if strlen s ≤ i then .implode []
  else substring s i (match opt with | some x => min (strlen s - i) x | none => strlen s - i)

/- HOL4: Definition strcat_def:
  strcat s1 s2 = concat [s1; s2] -/
def strcat (s₁ s₂ : mlstring) : mlstring := concat [s₁, s₂]

/- HOL4: Overload "^" = ``λx y. strcat x y`` -/
scoped infixr:65 " ^ " => strcat

/- HOL4: Definition concatWith_def:
  concatWith s l = concat (intersperse s l) -/
def concatWith (sep : mlstring) (xs : List mlstring) : mlstring :=
  concat (mllist.intersperse sep xs)

/- HOL4: Definition chr_to_str_def:
  chr_to_str (c: char) = implode [c] -/
def chr_to_str (c : char) : mlstring := .implode [c]

/- HOL4: Overload toString = “chr_to_str” -/
abbrev toString := chr_to_str

/- HOL4: Definition translate_aux_def:
  (translate_aux f s n 0 = []) /\
  (translate_aux f s n (SUC len) = f (strsub s n)::translate_aux f s (n + 1) len) -/
noncomputable def translate_aux (f : char → char) (s : mlstring) (n : Nat) : Nat → string
  | 0 => []
  | len + 1 => f (strsub s n) :: translate_aux f s (n + 1) len

/- HOL4: Definition translate_def:
  translate f s = implode (translate_aux f s 0 (strlen s)) -/
def translate (f : char → char) (s : mlstring) : mlstring := .implode ((explode s).map f)

/- HOL4: Definition splitl_aux_def:
  splitl_aux P s i =
    if i < strlen s ∧ P (strsub s i) then
        splitl_aux P s (i+1)
    else (extract s 0 (SOME i), extract s i NONE) -/
noncomputable def splitl_aux (p : char → Prop) (s : mlstring) (i : Nat) : mlstring × mlstring := by
  classical
  let j := i + (((explode s).drop i).takeWhile (fun c => decide (p c))).length
  exact (extract s 0 (some j), extract s j none)

/- HOL4: Definition splitl_def:
  splitl P s = splitl_aux P s 0 -/
noncomputable def splitl (p : char → Prop) (s : mlstring) : mlstring × mlstring := splitl_aux p s 0

/- HOL4: Definition tokens_aux_def:
  (tokens_aux f s [] n 0 = []) /\
  (tokens_aux f s (h::t) n 0 = [implode (REVERSE (h::t))]) /\
  (tokens_aux f s [] n (SUC len) =
    if f (strsub s n)
      then tokens_aux f s [] (n + 1) len
    else tokens_aux f s [strsub s n] (n + 1) len) /\
  (tokens_aux f s (h::t) n (SUC len) =
    if f (strsub s n)
      then (implode (REVERSE (h::t)))::(tokens_aux f s [] (n + 1) len)
    else tokens_aux f s (strsub s n::(h::t)) (n + 1) len) -/
noncomputable def tokens_aux (f : char → Prop) (s : mlstring) (acc : string)
    (n len : Nat) : List mlstring := by
  classical
  exact match len with
  | 0 => if acc.isEmpty then [] else [.implode acc.reverse]
  | k + 1 =>
    if f (strsub s n) then
      let rest := tokens_aux f s [] (n + 1) k
      if acc.isEmpty then rest else .implode acc.reverse :: rest
    else tokens_aux f s (strsub s n :: acc) (n + 1) k
termination_by len

/- HOL4: Definition tokens_def:
 tokens f s = tokens_aux f s [] 0 (strlen s) -/
noncomputable def tokens (f : char → Prop) (s : mlstring) : List mlstring :=
  tokens_aux f s [] 0 (strlen s)

/- HOL4: Definition tokens_alt_aux_def:
  (tokens_alt_aux f s i j n =
  if j < n then
    (if f (strsub s j)
    then
      (if i = j then tokens_alt_aux f s (i+1) (j+1) n
      else
        substring s i (j-i)::
        (tokens_alt_aux f s (j+1) (j+1) n))
    else
      tokens_alt_aux f s i (j+1) n)
  else
    if i = j then []
    else [substring s i (j-i)]) -/
noncomputable def tokens_alt_aux (f : char → Prop) (s : mlstring) (i j n : Nat) : List mlstring := by
  classical
  exact if j < n then
    if f (strsub s j) then
      if i = j then tokens_alt_aux f s (i + 1) (j + 1) n
      else substring s i (j - i) :: tokens_alt_aux f s (j + 1) (j + 1) n
    else tokens_alt_aux f s i (j + 1) n
  else if i = j then [] else [substring s i (j - i)]
termination_by n - j
decreasing_by all_goals omega

/- HOL4: Definition fields_aux_def:
  (fields_aux f s ss n 0 = [implode (REVERSE ss)]) /\
  (fields_aux f s ss n (SUC len) =
    if f (strsub s n)
      then implode (REVERSE ss)::(fields_aux f s [] (n + 1) len)
    else fields_aux f s (strsub s n::ss) (n + 1) len) -/
noncomputable def fields_aux (f : char → Prop) (s : mlstring) (acc : string)
    (n len : Nat) : List mlstring := by
  classical
  exact match len with
  | 0 => [.implode acc.reverse]
  | k + 1 =>
    if f (strsub s n) then .implode acc.reverse :: fields_aux f s [] (n + 1) k
    else fields_aux f s (strsub s n :: acc) (n + 1) k
termination_by len

/- HOL4: Definition fields_def:
  fields f s = fields_aux f s [] 0 (strlen s) -/
noncomputable def fields (f : char → Prop) (s : mlstring) : List mlstring :=
  fields_aux f s [] 0 (strlen s)

/- HOL4: Definition fields_alt_aux_def:
  (fields_alt_aux f s i j n =
  if j < n then
    (if f (strsub s j)
    then
        substring s i (j-i)::
        (fields_alt_aux f s (j+1) (j+1) n)
    else
      fields_alt_aux f s i (j+1) n)
  else
    [substring s i (j-i)]) -/
noncomputable def fields_alt_aux (f : char → Prop) (s : mlstring) (i j n : Nat) : List mlstring := by
  classical
  exact if j < n then
    if f (strsub s j) then substring s i (j - i) :: fields_alt_aux f s (j + 1) (j + 1) n
    else fields_alt_aux f s i (j + 1) n
  else [substring s i (j - i)]
termination_by n - j
decreasing_by all_goals omega

/- HOL4: Definition scan_eq_def:
  scan_eq start end c s =
    if end ≤ start then end
    else start +
      LENGTH (FST (SPLITP (\x. x = c) (DROP start (TAKE end (explode s))))) -/
def scan_eq (start stop : Nat) (c : char) (s : mlstring) : Nat :=
  if stop ≤ start then stop
  else start + ((((explode s).take stop).drop start).takeWhile (· != c)).length

/- HOL4: Definition scan_neq_def:
  scan_neq start end c s =
    if end ≤ start then end
    else start +
      LENGTH (FST (SPLITP (\x. x ≠ c) (DROP start (TAKE end (explode s))))) -/
def scan_neq (start stop : Nat) (c : char) (s : mlstring) : Nat :=
  if stop ≤ start then stop
  else start + ((((explode s).take stop).drop start).takeWhile (· == c)).length

/- HOL4: Definition str_findi_def:
  str_findi P i s = if i < strlen s
    then if P (strsub s i) then SOME i else str_findi P (i + 1) s
    else NONE -/
noncomputable def str_findi (p : char → Prop) (i : Nat) (s : mlstring) : Option Nat := by
  classical
  exact ((misc.enumerate i ((explode s).drop i)).find? fun q => decide (p q.2)).map Prod.fst

/- HOL4: Definition contains_def:
  contains s c = IS_SOME (str_findi (λx. x = c) 0 s) -/
def contains (s : mlstring) (c : char) : Prop := (str_findi (· = c) 0 s).isSome

/- HOL4: Definition isStringThere_aux_def:
  (isStringThere_aux s1 s2 s1i s2i 0 = T) /\
  (isStringThere_aux s1 s2 s1i s2i (SUC len) =
    if strsub s1 s1i = strsub s2 s2i
      then isStringThere_aux s1 s2 (s1i + 1) (s2i + 1) len
    else F) -/
def isStringThere_aux (s₁ s₂ : mlstring) (i j : Nat) : Nat → Prop
  | 0 => True
  | len + 1 => strsub s₁ i = strsub s₂ j ∧ isStringThere_aux s₁ s₂ (i + 1) (j + 1) len

/- HOL4: Definition isPrefix_def:
  isPrefix s1 s2 =
    if strlen s1 <= strlen s2
      then isStringThere_aux s1 s2 0 0 (strlen s1)
    else F -/
def isPrefix (s₁ s₂ : mlstring) : Prop :=
  strlen s₁ ≤ strlen s₂ ∧ isStringThere_aux s₁ s₂ 0 0 (strlen s₁)

/- HOL4: Definition isSuffix_def:
  isSuffix s1 s2 =
    if strlen s1 <= strlen s2
      then isStringThere_aux s1 s2 0 (strlen s2 - strlen s1) (strlen s1)
    else F -/
def isSuffix (s₁ s₂ : mlstring) : Prop :=
  strlen s₁ ≤ strlen s₂ ∧ isStringThere_aux s₁ s₂ 0 (strlen s₂ - strlen s₁) (strlen s₁)

/- HOL4: Definition isSubstring_aux_def:
  (isSubstring_aux s1 s2 lens1 n 0 = F) /\
  (isSubstring_aux s1 s2 lens1 n (SUC len) =
    if (isStringThere_aux s1 s2 0 n lens1)
      then T
    else isSubstring_aux s1 s2 lens1 (n + 1) len) -/
def isSubstring_aux (s₁ s₂ : mlstring) (lens₁ n : Nat) : Nat → Prop
  | 0 => False
  | len + 1 => isStringThere_aux s₁ s₂ 0 n lens₁ ∨ isSubstring_aux s₁ s₂ lens₁ (n + 1) len

/- HOL4: Definition isSubstring_def:
  isSubstring s1 s2 =
  if strlen s1 <= strlen s2
    then isSubstring_aux s1 s2 (strlen s1) 0 ((strlen s2) - (strlen s1) + 1)
  else F -/
def isSubstring (s₁ s₂ : mlstring) : Prop :=
  strlen s₁ ≤ strlen s₂ ∧ isSubstring_aux s₁ s₂ (strlen s₁) 0 (strlen s₂ - strlen s₁ + 1)

/- HOL4: Definition compare_aux_def:
  compare_aux (s1: mlstring) s2 ord start len =
    if len = 0n then
      ord
    else if strsub s2 start < strsub s1 start
      then GREATER
    else if strsub s1 start < strsub s2 start
      then LESS
    else compare_aux s1 s2 ord (start + 1) (len - 1) -/
noncomputable def compare_aux (s₁ s₂ : mlstring) (o : Ordering) (start : Nat) : Nat → Ordering
  | 0 => o
  | len + 1 =>
    if strsub s₂ start < strsub s₁ start then .gt
    else if strsub s₁ start < strsub s₂ start then .lt
    else compare_aux s₁ s₂ o (start + 1) len

/- HOL4: Definition compare_def:
  compare s1 s2 = if (strlen s1) < (strlen s2)
    then compare_aux s1 s2 LESS 0 (strlen s1)
  else if (strlen s2) < (strlen s1)
    then compare_aux s1 s2 GREATER 0 (strlen s2)
  else compare_aux s1 s2 EQUAL 0 (strlen s2) -/
noncomputable def compare (s₁ s₂ : mlstring) : Ordering :=
  compare_aux s₁ s₂ (Ord.compare (strlen s₁) (strlen s₂)) 0 (min (strlen s₁) (strlen s₂))

/- HOL4: Definition mlstring_lt_def:
  mlstring_lt s1 s2 ⇔ (compare s1 s2 = LESS) -/
def mlstring_lt (s₁ s₂ : mlstring) : Prop := compare s₁ s₂ = .lt

/- HOL4: Definition mlstring_le_def:
  mlstring_le s1 s2 ⇔ (compare s1 s2 ≠ GREATER) -/
def mlstring_le (s₁ s₂ : mlstring) : Prop := compare s₁ s₂ ≠ .gt

/- HOL4: Definition mlstring_gt_def:
  mlstring_gt s1 s2 ⇔ (compare s1 s2 = GREATER) -/
def mlstring_gt (s₁ s₂ : mlstring) : Prop := compare s₁ s₂ = .gt

/- HOL4: Definition mlstring_ge_def:
  mlstring_ge s1 s2 ⇔ (compare s1 s2 <> LESS) -/
def mlstring_ge (s₁ s₂ : mlstring) : Prop := compare s₁ s₂ ≠ .lt

/- HOL4: Overload "<" = ``λx y. mlstring_lt x y`` -/
instance : LT mlstring := ⟨mlstring_lt⟩

/- HOL4: Overload "<=" = ``λx y. mlstring_le x y`` -/
instance : LE mlstring := ⟨mlstring_le⟩

/- HOL4: Definition fast_lt_def:
  fast_lt s1 s2 =
    if strlen s1 = strlen s2 then mlstring_lt s1 s2 else strlen s1 < strlen s2 -/
def fast_lt (s₁ s₂ : mlstring) : Prop :=
  if strlen s₁ = strlen s₂ then mlstring_lt s₁ s₂ else strlen s₁ < strlen s₂

/- HOL4: Definition fast_le_def:
  fast_le s1 s2 =
    if strlen s1 = strlen s2 then mlstring_le s1 s2 else strlen s1 ≤ strlen s2 -/
def fast_le (s₁ s₂ : mlstring) : Prop :=
  if strlen s₁ = strlen s₂ then mlstring_le s₁ s₂ else strlen s₁ ≤ strlen s₂

/- HOL4: Definition fast_gt_def:
  fast_gt s1 s2 =
    if strlen s1 = strlen s2 then mlstring_gt s1 s2 else strlen s1 > strlen s2 -/
def fast_gt (s₁ s₂ : mlstring) : Prop :=
  if strlen s₁ = strlen s₂ then mlstring_gt s₁ s₂ else strlen s₁ > strlen s₂

/- HOL4: Definition fast_ge_def:
  fast_ge s1 s2 =
    if strlen s1 = strlen s2 then mlstring_ge s1 s2 else strlen s1 ≥ strlen s2 -/
def fast_ge (s₁ s₂ : mlstring) : Prop :=
  if strlen s₁ = strlen s₂ then mlstring_ge s₁ s₂ else strlen s₁ ≥ strlen s₂

/- HOL4: Definition fast_compare_def:
  fast_compare s1 s2 =
    if fast_lt s1 s2 then LESS else
    if fast_le s1 s2 then EQUAL else GREATER -/
noncomputable def fast_compare (s₁ s₂ : mlstring) : Ordering := by
  classical
  exact if fast_lt s₁ s₂ then .lt else if fast_le s₁ s₂ then .eq else .gt

/- HOL4: Overload flip_ord = ``invert_comparison`` -/
abbrev flip_ord := Ordering.swap

/- HOL4: Definition collate_aux_def:
  (collate_aux f (s1: mlstring) s2 ord n 0 = ord) /\
  (collate_aux f s1 s2 ord n (SUC len) =
    if f (strsub s1 n) (strsub s2 n) = EQUAL
      then collate_aux f s1 s2 ord (n + 1) len
    else f (strsub s1 n) (strsub s2 n)) -/
noncomputable def collate_aux (f : char → char → Ordering) (s₁ s₂ : mlstring)
    (o : Ordering) (n : Nat) : Nat → Ordering
  | 0 => o
  | len + 1 =>
    match f (strsub s₁ n) (strsub s₂ n) with
    | .eq => collate_aux f s₁ s₂ o (n + 1) len
    | r => r

/- HOL4: Definition collate_def:
  collate f s1 s2 =
  if (strlen s1) < (strlen s2)
    then collate_aux f s1 s2 LESS 0 (strlen s1)
  else if (strlen s2) < (strlen s1)
    then collate_aux f s1 s2 GREATER 0 (strlen s2)
  else collate_aux f s1 s2 EQUAL 0 (strlen s2) -/
def collate (f : char → char → Ordering) (s₁ s₂ : mlstring) : Ordering :=
  mllist.collate f (explode s₁) (explode s₂)

/- HOL4: Definition char_escape_seq_def:
  char_escape_seq c =
    if c = #"\t"
    then SOME «\\t»
    else if c = #"\n"
    then SOME «\\n»
    else if c = #"\\"
    then SOME «\\\\»
    else if c = #"\""
    then SOME (strlit "\\\"")
    else NONE -/
def char_escape_seq (c : char) : Option mlstring :=
  if c = 9 then some (ofString "\\t")
  else if c = 10 then some (ofString "\\n")
  else if c = 92 then some (ofString "\\\\")
  else if c = 34 then some (ofString "\\\"")
  else none

/- HOL4: Definition char_escaped_def:
  char_escaped c = case char_escape_seq c of
    NONE => [c]
  | SOME s => explode s -/
def char_escaped (c : char) : string :=
  match char_escape_seq c with | none => [c] | some s => explode s

/- HOL4: Definition escape_str_def:
  escape_str s = implode ("\"" ++ FLAT (MAP char_escaped (explode s)) ++ "\"") -/
def escape_str (s : mlstring) : mlstring := .implode ([34] ++ (explode s).flatMap char_escaped ++ [34])

/- HOL4: Definition escape_char_def:
  escape_char c = implode ("#\"" ++ char_escaped c ++ "\"") -/
def escape_char (c : char) : mlstring := .implode ([35, 34] ++ char_escaped c ++ [34])

/- HOL4: Datatype:
  app_list_ann = BigList ('a list)
               | BigAppend app_list_ann app_list_ann
               | Small ('a app_list) -/
inductive app_list_ann (α : Type u) where
  | BigList : List α → app_list_ann α
  | BigAppend : app_list_ann α → app_list_ann α → app_list_ann α
  | Small : misc.app_list α → app_list_ann α

instance : Inhabited (app_list_ann α) := ⟨.Small .Nil⟩

/- HOL4: app_list_ann_CONS packages the three alternatives. -/
def app_list_ann_CONS :
    Sum (List α) (Sum (app_list_ann α × app_list_ann α) (misc.app_list α)) → app_list_ann α
  | .inl xs => .BigList xs
  | .inr (.inl (l, r)) => .BigAppend l r
  | .inr (.inr x) => .Small x

/- HOL4: app_list_ann_CASE eliminates the three alternatives. -/
def app_list_ann_CASE (t : app_list_ann α) (f : List α → β)
    (g : app_list_ann α → app_list_ann α → β) (h : misc.app_list α → β) : β :=
  match t with | .BigList xs => f xs | .BigAppend l r => g l r | .Small x => h x

/- HOL4: app_list_ann_size counts the constructor and recursively sizes its fields. -/
def app_list_ann_size (f : α → Nat) : app_list_ann α → Nat
  | .BigList xs => 1 + list.list_size f xs
  | .BigAppend l r => 1 + (app_list_ann_size f l + app_list_ann_size f r)
  | .Small x => 1 + misc.app_list_size f x

/- HOL4: app_list_annMAP maps f over every payload. -/
def app_list_annMAP (f : α → β) : app_list_ann α → app_list_ann β
  | .BigList xs => .BigList (xs.map f)
  | .BigAppend l r => .BigAppend (app_list_annMAP f l) (app_list_annMAP f r)
  | .Small x => .Small (misc.app_listMAP f x)

/- HOL4: app_list_annSET collects all payload elements. -/
def app_list_annSET : app_list_ann α → pred_set.Set α
  | .BigList xs => list.set xs
  | .BigAppend l r => pred_set.UNION (app_list_annSET l) (app_list_annSET r)
  | .Small x => misc.app_listSET x

/- HOL4: app_list_annREL relates corresponding payloads in matching shapes. -/
def app_list_annREL (r : α → β → Prop) (x : app_list_ann α) (y : app_list_ann β) : Prop :=
  ∃ z : app_list_ann (α × β), (∀ p, p ∈ app_list_annSET z → r p.1 p.2) ∧
    app_list_annMAP Prod.fst z = x ∧ app_list_annMAP Prod.snd z = y

/- HOL4: Definition sum_sizes_def:
  sum_sizes [] k = k ∧
  sum_sizes (l::ls) k = sum_sizes ls (strlen l + k) -/
def sum_sizes (l : List mlstring) (k : Nat) : Nat := l.foldl (fun n s => strlen s + n) k

/- HOL4: Overload size_limit[local] = “2048:num” -/
def size_limit : Nat := 2048

/- HOL4: Definition make_app_list_ann_def:
  make_app_list_ann input =
    case input of
    | Nil => (Small input, 0)
    | Append l1 l2 =>
        (let (x1,n1) = make_app_list_ann l1 in
         let (x2,n2) = make_app_list_ann l2 in
         let n = n1+n2 in
           if n < size_limit then
             (Small input,n)
           else
             (BigAppend x1 x2,n))
    | List ls =>
        (let n = sum_sizes ls 0 in
           if n < size_limit then
             (Small input,n)
           else (BigList ls,n)) -/
def make_app_list_ann : misc.app_list mlstring → app_list_ann mlstring × Nat
  | .Nil => (.Small .Nil, 0)
  | .Append l r =>
    let (l', nl) := make_app_list_ann l
    let (r', nr) := make_app_list_ann r
    let n := nl + nr
    if n < size_limit then (.Small (.Append l r), n) else (.BigAppend l' r', n)
  | .List xs =>
    let n := sum_sizes xs 0
    if n < size_limit then (.Small (.List xs), n) else (.BigList xs, n)

/- HOL4: Definition shrink_def:
  shrink (Small t) = List [concat (append t)] ∧
  shrink (BigList ls) = List ls ∧
  shrink (BigAppend l1 l2) = Append (shrink l1) (shrink l2) -/
def shrink : app_list_ann mlstring → misc.app_list mlstring
  | .Small t => .List [concat (misc.append t)]
  | .BigList xs => .List xs
  | .BigAppend l r => .Append (shrink l) (shrink r)

/- HOL4: Definition str_app_list_opt_def:
  str_app_list_opt l =
    let (t,n) = make_app_list_ann l in
      shrink t -/
def str_app_list_opt (l : misc.app_list mlstring) : misc.app_list mlstring :=
  shrink (make_app_list_ann l).1

/- HOL4: Definition char_to_word8_def[simp]:
  char_to_word8 (c:char) = n2w (ORD c) :word8 -/
def char_to_word8 (c : char) : BitVec 8 := BitVec.ofNat 8 c.toNat

/- HOL4: Definition word8_to_char_def[simp]:
  word8_to_char (w:word8) = CHR (w2n w) : char -/
def word8_to_char (w : BitVec 8) : char := UInt8.ofNat w.toNat

/- HOL4: Definition empty_ffi_def:
  empty_ffi (s:mlstring) = () -/
def empty_ffi (_ : mlstring) : Unit := ()

/- HOL4: INFINITE 𝕌(:mlstring) -/
theorem INFINITE_mlstring :
    pred_set.INFINITE (pred_set.UNIV : pred_set.Set mlstring) := by sorry

/- HOL4: strsub_unsafe s n = strsub s n -/
theorem strsub_unsafe_eq_strsub (s : mlstring) (n : Nat) : strsub_unsafe s n = strsub s n := by sorry

/- HOL4: concat [] = «» -/
theorem concat_nil :
    concat [] = strlit [] := by sorry

/- HOL4: ∀max n ls.
    (n + max = LENGTH ls) ⇒
    (explode_aux (strlit ls) n max = DROP n ls) -/
theorem explode_aux_thm :
    ∀ max n (ls : string), n + max = ls.length → explode_aux (strlit ls) n max = ls.drop n := by sorry

/- HOL4: explode (strlit ls) = ls -/
theorem explode_thm (ls : string) : explode (strlit ls) = ls := by sorry

/- HOL4: ∀x. explode (implode x) = x -/
theorem explode_implode :
    ∀ x, explode (.implode x) = x := by sorry

/- HOL4: ∀x. implode (explode x) = x -/
theorem implode_explode :
    ∀ x, mlstring.implode (explode x) = x := by sorry

/- HOL4: ∀s1 s2. (explode s1 = explode s2) ⇔ (s1 = s2) -/
theorem explode_11 :
    ∀ s1 s2, explode s1 = explode s2 ↔ s1 = s2 := by sorry

/- HOL4: BIJ implode UNIV UNIV -/
theorem implode_BIJ :
    pred_set.BIJ mlstring.implode pred_set.UNIV pred_set.UNIV := by sorry

/- HOL4: BIJ explode UNIV UNIV -/
theorem explode_BIJ :
    pred_set.BIJ explode pred_set.UNIV pred_set.UNIV := by sorry

/- HOL4: LENGTH (explode s) = strlen s -/
theorem LENGTH_explode (s : mlstring) : (explode s).length = strlen s := by sorry

/- HOL4: concat l = implode (FLAT (MAP explode l)) -/
theorem concat_thm (l : List mlstring) : concat l = .implode (l.map explode |>.flatten) := by sorry

/- HOL4: strlen (implode s) = LENGTH s -/
theorem strlen_implode (s : string) : strlen (.implode s) = s.length := by sorry

/- HOL4: strlen (substring s i j) = if i + j <= strlen s then j
                              else if i <= strlen s then strlen s - i
                              else 0 -/
theorem strlen_substring (s : mlstring) (i j : Nat) :
    strlen (substring s i j) = if i + j ≤ strlen s then j
      else if i ≤ strlen s then strlen s - i else 0 := by sorry

/- HOL4: !s x y. strlen (extract s x y) <= strlen s - x -/
theorem strlen_extract_le :
    ∀ s x y, strlen (extract s x y) ≤ strlen s - x := by sorry

/- HOL4: ∀m n l. m < n ⇒ strsub (substring l 0 n) m = strsub l m -/
theorem strsub_substring_0_thm :
    ∀ m n l, m < n → strsub (substring l 0 n) m = strsub l m := by sorry

/- HOL4: substring s 0 (strlen s) = s -/
theorem substring_full (s : mlstring) : substring s 0 (strlen s) = s := by sorry

/- HOL4: strlen s <= i ==> substring s i j = «» -/
theorem substring_too_long (s : mlstring) (i j : Nat) : strlen s ≤ i → substring s i j = strlit [] := by sorry

/- HOL4: concat (h::t) = strcat h (concat t) -/
theorem concat_cons (h : mlstring) (t : List mlstring) : concat (h :: t) = strcat h (concat t) := by sorry

/- HOL4: strcat s1 s2 = implode (explode s1 ++ explode s2) -/
theorem strcat_thm (s1 s2 : mlstring) : strcat s1 s2 = .implode (explode s1 ++ explode s2) := by sorry

/- HOL4: !s1 s2 s3.
    s1 ^ (s2 ^ s3) = s1 ^ s2 ^ s3 -/
theorem strcat_assoc :
    ∀ s1 s2 s3, strcat s1 (strcat s2 s3) = strcat (strcat s1 s2) s3 := by sorry

/- HOL4: strcat x ∘ strcat y = strcat (x ^ y) -/
theorem strcat_o (x y : mlstring) : strcat x ∘ strcat y = strcat (strcat x y) := by sorry

/- HOL4: (strcat «» s = s) ∧
   (strcat s «» = s) -/
theorem strcat_nil (s : mlstring) : (strcat (strlit []) s = s) ∧ (strcat s (strlit []) = s) := by sorry

/- HOL4: ∀s t1 t2. s ^ t1 = s ^ t2 ⇔ t1 = t2 -/
theorem mlstring_common_prefix :
    ∀ s t1 t2, strcat s t1 = strcat s t2 ↔ t1 = t2 := by sorry

/- HOL4: ∀c1 s1 s2 t2 t2. (strlit (c1 :: s1) ^ t1) = (strlit (c2 :: s2) ^ t2) ⇔
    c1 = c2 ∧ strlit s1 ^ t1 = strlit s2 ^ t2 -/
theorem mlstring_common_char_prefix {α : Type u} [Nonempty α] (c2 : char) (t1 : mlstring) :
    ∀ (c1 : char) (s1 s2 : string) (_ : α) (t2 : mlstring),
      strcat (strlit (c1 :: s1)) t1 = strcat (strlit (c2 :: s2)) t2 ↔
        c1 = c2 ∧ strcat (strlit s1) t1 = strcat (strlit s2) t2 := by sorry

/- HOL4: ∀s t1 t2. t1 ^ s = t2 ^ s ⇔ t1 = t2 -/
theorem mlstring_common_suffix :
    ∀ s t1 t2, strcat t1 s = strcat t2 s ↔ t1 = t2 := by sorry

/- HOL4: concat (xs ++ ys) = concat xs ^ concat ys -/
theorem concat_append (xs ys : List mlstring) : concat (xs ++ ys) = strcat (concat xs) (concat ys) := by sorry

/- HOL4: !l1 l2.
    implode(STRCAT l1 l2) = implode l1 ^ implode l2 -/
theorem implode_STRCAT :
    ∀ l1 l2, mlstring.implode (l1 ++ l2) = strcat (.implode l1) (.implode l2) := by sorry

/- HOL4: explode (strcat s1 s2) = explode s1 ++ explode s2 -/
theorem explode_strcat (s1 s2 : mlstring) : explode (strcat s1 s2) = explode s1 ++ explode s2 := by sorry

/- HOL4: strlen (strcat s1 s2) = strlen s1 + strlen s2 -/
theorem strlen_strcat (s1 s2 : mlstring) : strlen (strcat s1 s2) = strlen s1 + strlen s2 := by sorry

/- HOL4: explode (toString c) = [c] -/
theorem explode_toString (c : char) : explode (toString c) = [c] := by sorry

/- HOL4: strlen (toString c) = 1 -/
theorem strlen_toString (c : char) : strlen (toString c) = 1 := by sorry

/- HOL4: !f s n len. (n + len = strlen s) ==> (translate_aux f s n len = MAP f (DROP n (explode s))) -/
theorem translate_aux_thm :
    ∀ f s n len, n + len = strlen s → translate_aux f s n len = ((explode s).drop n).map f := by sorry

/- HOL4: !f s. translate f s = implode (MAP f (explode s)) -/
theorem translate_thm :
    ∀ f s, translate f s = .implode ((explode s).map f) := by sorry

/- HOL4: ∀P s i.
    splitl_aux P s i =
    (implode o ((++)(TAKE i (explode s))) ## implode)
      (SPLITP ((~) o P) (DROP i (explode s))) -/
theorem splitl_aux_SPLITP :
    ∀ P s i, splitl_aux P s i =
      Prod.map (mlstring.implode ∘ List.append ((explode s).take i)) mlstring.implode
        (rich_list.SPLITP (Not ∘ P) ((explode s).drop i)) := by sorry

/- HOL4: splitl P s = (implode ## implode) (SPLITL P (explode s)) -/
theorem splitl_SPLITL (P : char → Prop) (s : mlstring) :
    splitl P s = Prod.map mlstring.implode mlstring.implode (rich_list.SPLITL P (explode s)) := by sorry

/- HOL4: !f s ss n len. (n + len = strlen s) ==> (concat (tokens_aux f s ss n len) =
      implode (REVERSE ss++FILTER ($~ o f) (DROP n (explode s)))) -/
theorem tokens_aux_filter :
    ∀ f s ss n len, n + len = strlen s →
      concat (tokens_aux f s ss n len) = .implode (ss.reverse ++ list.FILTER (Not ∘ f) ((explode s).drop n)) := by sorry

/- HOL4: !f s. concat (tokens f s) = implode (FILTER ($~ o f) (explode s)) -/
theorem tokens_filter :
    ∀ f s, concat (tokens f s) = .implode (list.FILTER (Not ∘ f) (explode s)) := by sorry

/- HOL4: !P ls ss n len. (n + len = LENGTH (explode ls)) ==>
      (MAP explode (tokens_aux P ls ss n len) = case ss of
        | (h::t) => if (len <> 0) /\ ($~ (P (EL n (explode ls)))) then
          (REVERSE (h::t) ++ HD (TOKENS P (DROP n (explode ls))))::TL (TOKENS P (DROP n (explode ls)))
           else if (len <> 0) then
              REVERSE (h::t)::(TOKENS P (DROP n (explode ls)))
           else [REVERSE(h::t)]
        | [] => (TOKENS P (DROP n (explode ls)))) -/
theorem TOKENS_eq_tokens_aux :
    ∀ P ls ss n len, n + len = (explode ls).length →
      (tokens_aux P ls ss n len).map explode =
        match ss with
        | h :: t =>
          @ite _ (len ≠ 0 ∧ ¬ P (list.EL n (explode ls))) (Classical.propDecidable _)
              (((h :: t).reverse ++ list.HD (TOKENS P ((explode ls).drop n))) ::
                (TOKENS P ((explode ls).drop n)).tail)
              (if len ≠ 0 then (h :: t).reverse :: TOKENS P ((explode ls).drop n)
               else [(h :: t).reverse])
        | [] => TOKENS P ((explode ls).drop n) := by sorry

/- HOL4: !P ls.(MAP explode (tokens P ls) = TOKENS P (explode ls)) -/
theorem TOKENS_eq_tokens :
    ∀ P ls, (tokens P ls).map explode = TOKENS P (explode ls) := by sorry

/- HOL4: tokens P ls = MAP implode (TOKENS P (explode ls)) -/
theorem TOKENS_eq_tokens_sym (P : char → Prop) (ls : mlstring) :
    tokens P ls = (TOKENS P (explode ls)).map mlstring.implode := by sorry

/- HOL4: !P s1 x s2.
    P x ==>
      (tokens P (strcat (strcat s1 (toString x)) s2) = tokens P s1 ++ tokens P s2) -/
theorem tokens_append :
    ∀ P s1 x s2, P x →
      tokens P (strcat (strcat s1 (toString x)) s2) = tokens P s1 ++ tokens P s2 := by sorry

/- HOL4: i < strlen s ⇒
  substring s i 1 = toString (strsub s i) -/
theorem substring_1_strsub (i : Nat) (s : mlstring) : i < strlen s → substring s i 1 = toString (strsub s i) := by sorry

/- HOL4: substring s i 0 = «» -/
theorem substring_0 (s : mlstring) (i : Nat) : substring s i 0 = strlit [] := by sorry

/- HOL4: i + x + y ≤ strlen s ⇒
  substring s i (x + y) =
  substring s i x ^ substring s (i + x) y -/
theorem substring_add (i x y : Nat) (s : mlstring) : i + x + y ≤ strlen s →
    substring s i (x + y) = strcat (substring s i x) (substring s (i + x) y) := by sorry

/- HOL4: ∀f s acc j l i.
  i ≤ j ∧ j ≤ strlen s ∧
  strlen s - j = l ∧
  acc = REVERSE (explode (substring s i (j - i))) ⇒
  tokens_aux f s acc j l =
  tokens_alt_aux f s i j (strlen s) -/
theorem tokens_alt_tokens_alt_aux :
    ∀ f s acc j l i, i ≤ j ∧ j ≤ strlen s ∧ strlen s - j = l ∧
      acc = (explode (substring s i (j - i))).reverse →
      tokens_aux f s acc j l = tokens_alt_aux f s i j (strlen s) := by sorry

/- HOL4: tokens f s =
  tokens_alt_aux f s 0 0 (strlen s) -/
theorem tokens_alt (f : char → Prop) (s : mlstring) : tokens f s = tokens_alt_aux f s 0 0 (strlen s) := by sorry

/- HOL4: !f s ss n len. (n + len = strlen s) ==> (concat (fields_aux f s ss n len) =
      implode (REVERSE ss++FILTER ($~ o f) (DROP n (explode s)))) -/
theorem fields_aux_filter :
    ∀ f s ss n len, n + len = strlen s →
      concat (fields_aux f s ss n len) = .implode (ss.reverse ++ list.FILTER (Not ∘ f) ((explode s).drop n)) := by sorry

/- HOL4: !f s. concat (fields f s) = implode (FILTER ($~ o f) (explode s)) -/
theorem fields_filter :
    ∀ f s, concat (fields f s) = .implode (list.FILTER (Not ∘ f) (explode s)) := by sorry

/- HOL4: !f s ss n len. (n + len = strlen s) ==>
    (LENGTH (fields_aux f s ss n len) = LENGTH (FILTER f (DROP n (explode s))) + 1) -/
theorem fields_aux_length :
    ∀ f s ss n len, n + len = strlen s →
      (fields_aux f s ss n len).length = (list.FILTER f ((explode s).drop n)).length + 1 := by sorry

/- HOL4: !f s. LENGTH (fields f s) = (LENGTH (FILTER f (explode s)) + 1) -/
theorem fields_length :
    ∀ f s, (fields f s).length = (list.FILTER f (explode s)).length + 1 := by sorry

/- HOL4: ∀l acc j i.
  i ≤ j ∧ j ≤ strlen s ∧
  strlen s - j = l ∧
  acc = REVERSE (explode (substring s i (j - i))) ⇒
  fields_aux f s acc j l =
  fields_alt_aux f s i j (strlen s) -/
theorem fields_alt_fields_alt_aux (f : char → Prop) (s : mlstring) :
    ∀ l acc j i, i ≤ j ∧ j ≤ strlen s ∧ strlen s - j = l ∧
      acc = (explode (substring s i (j - i))).reverse →
      fields_aux f s acc j l = fields_alt_aux f s i j (strlen s) := by sorry

/- HOL4: fields f s =
  fields_alt_aux f s 0 0 (strlen s) -/
theorem fields_alt (f : char → Prop) (s : mlstring) : fields f s = fields_alt_aux f s 0 0 (strlen s) := by sorry

/- HOL4: !P i s. str_findi P i s = SOME j ==> i <= j /\ j < strlen s -/
theorem str_findi_range (j : Nat) : ∀ P i s, str_findi P i s = some j → i ≤ j ∧ j < strlen s := by sorry

/- HOL4: (OLEAST j. i <= j /\ P j) = (if P i then SOME i
    else (OLEAST j. i + 1 <= j /\ P j)) -/
theorem OLEAST_LE_STEP (i : Nat) (P : Nat → Prop) :
    While.OLEAST (fun j => i ≤ j ∧ P j) =
      @ite _ (P i) (Classical.propDecidable _) (some i)
        (While.OLEAST (fun j => i + 1 ≤ j ∧ P j)) := by sorry

/- HOL4: !P i s. str_findi P i s = (OLEAST j. i <= j /\ j < strlen s /\ P (strsub s j)) -/
theorem str_findi_OLEAST :
    ∀ P i s, str_findi P i s = While.OLEAST (fun j => i ≤ j ∧ j < strlen s ∧ P (strsub s j)) := by sorry

/- HOL4: contains s c ⇔ MEM c (explode s) -/
theorem contains_thm (s : mlstring) (c : char) : contains s c ↔ c ∈ explode s := by sorry

/- HOL4: (∃x:mlstring. P x) ⇔ (∃s. P (strlit s)) -/
theorem exists_mlstring (P : mlstring → Prop) : (∃ x : mlstring, P x) ↔ ∃ s, P (strlit s) := by sorry

/- HOL4: ∀ys xs zs.
    LENGTH ys ≤ LENGTH zs ⇒
    (isStringThere_aux (strlit (xs ++ ys)) (strlit (xs ++ zs))
       (LENGTH xs) (LENGTH xs) (LENGTH ys) ⇔
       ys ≼ zs) -/
theorem isprefix_thm_aux :
    ∀ (ys xs zs : string), ys.length ≤ zs.length →
      (isStringThere_aux (strlit (xs ++ ys)) (strlit (xs ++ zs))
        xs.length xs.length ys.length ↔ List.IsPrefix ys zs) := by sorry

/- HOL4: isPrefix s₁ s₂ ⇔ explode s₁ ≼ explode s₂ -/
theorem isprefix_thm (s₁ s₂ : mlstring) : isPrefix s₁ s₂ ↔ List.IsPrefix (explode s₁) (explode s₂) := by sorry

/- HOL4: ∀s₁ s₂. isPrefix s₁ s₂ = ∃s₃. s₂ = s₁ ^ s₃ -/
theorem isprefix_strcat :
    ∀ s₁ s₂, isPrefix s₁ s₂ ↔ ∃ s₃, s₂ = strcat s₁ s₃ := by sorry

/- HOL4: ∀i1 i2.
     i1 + n ≤ LENGTH s1 ∧ i2 + n ≤ LENGTH s2 ⇒
     (isStringThere_aux (strlit s1) (strlit s2) i1 i2 n <=>
       (SEG n i1 s1 = SEG n i2 s2)) -/
theorem isStringThere_SEG (n : Nat) (s1 s2 : string) :
    ∀ i1 i2, i1 + n ≤ s1.length ∧ i2 + n ≤ s2.length →
      (isStringThere_aux (strlit s1) (strlit s2) i1 i2 n ↔ rich_list.SEG n i1 s1 = rich_list.SEG n i2 s2) := by sorry

/- HOL4: ∀i len.
     i + len ≤ strlen s2 ==>
     (isSubstring_aux s1 s2 lens1 i len ⇔
      ∃n. n < len ∧ isStringThere_aux s1 s2 0 (n+i) lens1) -/
theorem isSubstring_aux_lemma (s1 s2 : mlstring) (lens1 : Nat) :
    ∀ i len, i + len ≤ strlen s2 →
      (isSubstring_aux s1 s2 lens1 i len ↔
        ∃ n, n < len ∧ isStringThere_aux s1 s2 0 (n + i) lens1) := by sorry

/- HOL4: isSubstring (strlit s1) (strlit s2) <=>
   ∃i. i + LENGTH s1 ≤ LENGTH s2 ∧ SEG (LENGTH s1) i s2 = s1 -/
theorem isSubstring_SEG (s1 s2 : string) :
    isSubstring (strlit s1) (strlit s2) ↔
      ∃ i, i + s1.length ≤ s2.length ∧ rich_list.SEG s1.length i s2 = s1 := by sorry

/- HOL4: strlit a ^ strlit b = strlit (a ++ b) -/
theorem strlit_STRCAT (a b : string) : strcat (strlit a) (strlit b) = strlit (a ++ b) := by sorry

/- HOL4: isSubstring s1 s2 ⇔ ∃p s. s2 = p ^ s1 ^ s -/
theorem isSubString_spec (s1 s2 : mlstring) : isSubstring s1 s2 ↔ ∃ p s, s2 = strcat (strcat p s1) s := by sorry

/- HOL4: compare s1 s2 =
    if mlstring_lt s1 s2 then LESS else
    if mlstring_le s1 s2 then EQUAL else GREATER -/
theorem compare_thm (s1 s2 : mlstring) : compare s1 s2 =
    @ite _ (mlstring_lt s1 s2) (Classical.propDecidable _) .lt
      (@ite _ (mlstring_le s1 s2) (Classical.propDecidable _) .eq .gt) := by sorry

/- HOL4: !s1 s2 ord_in start len.
    len + start ≤ strlen s1 ∧ len + start ≤ strlen s2 ⇒
    (compare_aux s1 s2 ord_in start len =
      if TAKE len (DROP start (explode s1)) = TAKE len (DROP start (explode s2)) then
        ord_in
      else if string_lt (TAKE len (DROP start (explode s1))) (TAKE len (DROP start (explode s2))) then
        LESS
      else
        GREATER) -/
theorem compare_aux_spec :
    ∀ s1 s2 ord_in start len, len + start ≤ strlen s1 ∧ len + start ≤ strlen s2 →
      compare_aux s1 s2 ord_in start len =
        if ((explode s1).drop start).take len = ((explode s2).drop start).take len then ord_in
        else @ite _ (string_lt (((explode s1).drop start).take len) (((explode s2).drop start).take len))
          (Classical.propDecidable _) .lt .gt := by sorry

/- HOL4: !s1 s2 start len.
    start + len ≤ strlen s1 ∧ start + len ≤ strlen s2
    ⇒
    ((compare_aux s1 s2 EQUAL start len = EQUAL)
     ⇔
     (TAKE len (DROP start (explode s1)) = TAKE len (DROP start (explode s2)))) -/
theorem compare_aux_refl :
    ∀ s1 s2 start len, start + len ≤ strlen s1 ∧ start + len ≤ strlen s2 →
      (compare_aux s1 s2 .eq start len = .eq ↔
        ((explode s1).drop start).take len = ((explode s2).drop start).take len) := by sorry

/- HOL4: !s1 s2 ord_in start len.
    (compare_aux s1 s2 ord_in start len = EQUAL) ⇒ (ord_in = EQUAL) -/
theorem compare_aux_equal :
    ∀ s1 s2 ord_in start len, compare_aux s1 s2 ord_in start len = .eq → ord_in = .eq := by sorry

/- HOL4: !s1 s2 ord_in start len ord_out.
    (compare_aux s1 s2 ord_in start len = ord_out)
    ⇔
    (compare_aux s2 s1 (flip_ord ord_in) start len = flip_ord ord_out) -/
theorem compare_aux_sym :
    ∀ s1 s2 ord_in start len ord_out, compare_aux s1 s2 ord_in start len = ord_out ↔
      compare_aux s2 s1 (flip_ord ord_in) start len = flip_ord ord_out := by sorry

/- HOL4: !s1 s2 x.
    s1 < s2 ⇒ TAKE x s1 < TAKE x s2 ∨ (TAKE x s1 = TAKE x s2) -/
theorem string_lt_take_mono :
    ∀ s1 s2 x, string_lt s1 s2 → string_lt (s1.take x) (s2.take x) ∨ s1.take x = s2.take x := by sorry

/- HOL4: !s1 s2 x. TAKE x s1 < TAKE x s2 ⇒ s1 < s2 -/
theorem string_lt_remove_take :
    ∀ (s1 s2 : string) x, string_lt (s1.take x) (s2.take x) → string_lt s1 s2 := by sorry

/- HOL4: !s1 s2. s1 ≼ s2 ⇒ s1 ≤ s2 -/
theorem string_prefix_le :
    ∀ s1 s2, List.IsPrefix s1 s2 → string_le s1 s2 := by sorry

/- HOL4: !l s. TAKE l s ≼ s -/
theorem take_prefix {α : Type u} [Nonempty α] : ∀ l (s : List α), List.IsPrefix (s.take l) s := by sorry

/- HOL4: mlstring_lt = inv_image string_lt explode -/
theorem mlstring_lt_inv_image :
    mlstring_lt = relation.inv_image string_lt explode := by sorry

/- HOL4: TotOrd compare -/
theorem TotOrd_compare :
    toto.TotOrd compare := by sorry

/- HOL4: good_cmp compare -/
theorem good_cmp_compare :
    comparison.good_cmp compare := by sorry

/- HOL4: ∀s t. ¬(s < t ∧ t < s) -/
theorem mlstring_lt_antisym :
    ∀ (s t : mlstring), ¬(s < t ∧ t < s) := by sorry

/- HOL4: ∀s t. (s = t) ∨ s < t ∨ t < s -/
theorem mlstring_lt_cases :
    ∀ (s t : mlstring), s = t ∨ s < t ∨ t < s := by sorry

/- HOL4: ∀s. ¬(s < s) -/
theorem mlstring_lt_nonrefl :
    ∀ (s : mlstring), ¬(s < s) := by sorry

/- HOL4: ∀s1 s2 s3. s1 < s2 ∧ s2 < s3 ⇒ s1 < s3 -/
theorem mlstring_lt_trans :
    ∀ (s1 s2 s3 : mlstring), s1 < s2 ∧ s2 < s3 → s1 < s3 := by sorry

/- HOL4: !s1 s2. s1 ≤ s2 ⇔ (s1 = s2) ∨ s1 < s2 -/
theorem mlstring_le_thm :
    ∀ (s1 s2 : mlstring), s1 ≤ s2 ↔ s1 = s2 ∨ s1 < s2 := by sorry

/- HOL4: !s1 s2. s1 > s2 ⇔ s2 < s1 -/
theorem mlstring_gt_thm :
    ∀ s1 s2, mlstring_gt s1 s2 ↔ s2 < s1 := by sorry

/- HOL4: !s1 s2. s1 ≥ s2 ⇔ s2 ≤ s1 -/
theorem mlstring_ge_thm :
    ∀ s1 s2, mlstring_ge s1 s2 ↔ s2 ≤ s1 := by sorry

/- HOL4: transitive mlstring_le -/
theorem transitive_mlstring_le :
    relation.transitive mlstring_le := by sorry

/- HOL4: antisymmetric mlstring_le -/
theorem antisymmetric_mlstring_le :
    relation.antisymmetric mlstring_le := by sorry

/- HOL4: !(c1:char) c2. ¬(c1 < c2) ∧ ¬(c2 < c1) ⇒ c1 = c2 -/
theorem char_lt_total :
    ∀ c1 c2, ¬char_lt c1 c2 ∧ ¬char_lt c2 c1 → c1 = c2 := by sorry

/- HOL4: !(s1:string) s2. ¬(s1 < s2) ∧ ¬(s2 < s1) ⇒ s1 = s2 -/
theorem string_lt_total :
    ∀ s1 s2, ¬string_lt s1 s2 ∧ ¬string_lt s2 s1 → s1 = s2 := by sorry

/- HOL4: total mlstring_le -/
theorem total_mlstring_le :
    relation.total mlstring_le := by sorry

/- HOL4: transitive mlstring_lt -/
theorem transitive_mlstring_lt :
    relation.transitive mlstring_lt := by sorry

/- HOL4: strlit s1 ≤ strlit s2 <=> s1 <= s2 -/
theorem strlit_le_strlit (s1 s2 : string) : strlit s1 ≤ strlit s2 ↔ string_le s1 s2 := by sorry

/- HOL4: irreflexive mlstring_lt -/
theorem irreflexive_mlstring_lt :
    relation.irreflexive mlstring_lt := by sorry

/- HOL4: trichotomous mlstring_lt -/
theorem trichotomous_mlstring_lt :
    relation.trichotomous mlstring_lt := by sorry

/- HOL4: StrongLinearOrder mlstring_lt -/
theorem StrongLinearOrder_mlstring_lt :
    relation.StrongLinearOrder mlstring_lt := by sorry

/- HOL4: ∀s. ¬fast_lt s s -/
theorem fast_lt_nonrefl :
    ∀ s, ¬fast_lt s s := by sorry

/- HOL4: ∀s1 s2 s3. fast_lt s1 s2 ∧ fast_lt s2 s3 ⇒ fast_lt s1 s3 -/
theorem fast_lt_trans :
    ∀ s1 s2 s3, fast_lt s1 s2 ∧ fast_lt s2 s3 → fast_lt s1 s3 := by sorry

/- HOL4: ∀s1 s2. fast_le s1 s2 ⇔ s1 = s2 ∨ fast_lt s1 s2 -/
theorem fast_le_thm :
    ∀ s1 s2, fast_le s1 s2 ↔ s1 = s2 ∨ fast_lt s1 s2 := by sorry

/- HOL4: ∀s1 s2. fast_gt s1 s2 ⇔ fast_lt s2 s1 -/
theorem fast_gt_thm :
    ∀ s1 s2, fast_gt s1 s2 ↔ fast_lt s2 s1 := by sorry

/- HOL4: ∀s1 s2. fast_ge s1 s2 ⇔ fast_le s2 s1 -/
theorem fast_ge_thm :
    ∀ s1 s2, fast_ge s1 s2 ↔ fast_le s2 s1 := by sorry

/- HOL4: transitive fast_le -/
theorem transitive_fast_le :
    relation.transitive fast_le := by sorry

/- HOL4: antisymmetric fast_le -/
theorem antisymmetric_fast_le :
    relation.antisymmetric fast_le := by sorry

/- HOL4: total fast_le -/
theorem total_fast_le :
    relation.total fast_le := by sorry

/- HOL4: transitive fast_lt -/
theorem transitive_fast_lt :
    relation.transitive fast_lt := by sorry

/- HOL4: irreflexive fast_lt -/
theorem irreflexive_fast_lt :
    relation.irreflexive fast_lt := by sorry

/- HOL4: trichotomous fast_lt -/
theorem trichotomous_fast_lt :
    relation.trichotomous fast_lt := by sorry

/- HOL4: StrongLinearOrder fast_lt -/
theorem StrongLinearOrder_fast_lt :
    relation.StrongLinearOrder fast_lt := by sorry

/- HOL4: fast_compare = TO_of_LinearOrder fast_lt -/
theorem fast_compare_thm :
    fast_compare = toto.TO_of_LinearOrder fast_lt := by sorry

/- HOL4: TotOrd fast_compare -/
theorem TotOrd_fast_compare :
    toto.TotOrd fast_compare := by sorry

/- HOL4: !f s1 s2 n len.
    n + len = strlen s1 /\ strlen s1 < strlen s2 ==>
    collate_aux f s1 s2 Less n len =
    mllist$collate f (DROP n (explode s1)) (DROP n (explode s2)) -/
theorem collate_aux_less_thm :
    ∀ f s1 s2 n len, n + len = strlen s1 ∧ strlen s1 < strlen s2 →
      collate_aux f s1 s2 .lt n len = mllist.collate f ((explode s1).drop n) ((explode s2).drop n) := by sorry

/- HOL4: !f s1 s2 n len.
    n + len = strlen s2 /\ strlen s1 = strlen s2 ==>
    collate_aux f s1 s2 Equal n len =
    mllist$collate f (DROP n (explode s1)) (DROP n (explode s2)) -/
theorem collate_aux_equal_thm :
    ∀ f s1 s2 n len, n + len = strlen s2 ∧ strlen s1 = strlen s2 →
      collate_aux f s1 s2 .eq n len = mllist.collate f ((explode s1).drop n) ((explode s2).drop n) := by sorry

/- HOL4: !f s1 s2 n len.
    n + len = strlen s2 /\ strlen s2 < strlen s1 ==>
    collate_aux f s1 s2 Greater n len =
    mllist$collate f (DROP n (explode s1)) (DROP n (explode s2)) -/
theorem collate_aux_greater_thm :
    ∀ f s1 s2 n len, n + len = strlen s2 ∧ strlen s2 < strlen s1 →
      collate_aux f s1 s2 .gt n len = mllist.collate f ((explode s1).drop n) ((explode s2).drop n) := by sorry

/- HOL4: !f s1 s2. collate f s1 s2 = mllist$collate f (explode s1) (explode s2) -/
theorem collate_thm :
    ∀ f s1 s2, collate f s1 s2 = mllist.collate f (explode s1) (explode s2) := by sorry

/- HOL4: ALL_DISTINCT ls ⇒ ALL_DISTINCT (MAP implode ls) -/
theorem ALL_DISTINCT_MAP_implode (ls : List string) : ls.Nodup → (ls.map mlstring.implode).Nodup := by sorry

/- HOL4: ∀ls. ALL_DISTINCT (MAP explode ls) ⇔ ALL_DISTINCT ls -/
theorem ALL_DISTINCT_MAP_explode :
    ∀ (ls : List mlstring), (ls.map explode).Nodup ↔ ls.Nodup := by sorry

/- HOL4: str_app_list_opt (Append (List [«Hello»; « there»])
                           (List [«!»])) =
  List [«Hello there!»] -/
theorem str_app_list_opt_test :
    str_app_list_opt (.Append (.List [ofString "Hello", ofString " there"])
      (.List [ofString "!"])) = .List [ofString "Hello there!"] := by sorry

/- HOL4: concat (append (str_app_list_opt l)) = concat (append l) -/
theorem str_app_list_opt_thm (l : misc.app_list mlstring) : concat (misc.append (str_app_list_opt l)) = concat (misc.append l) := by sorry

/- HOL4: concat [x] = x -/
theorem concat_sing (x : mlstring) : concat [x] = x := by sorry

end mlstring
