import CakeML.Prelude.Maps
import CakeML.Prelude.AsciiNumbers
import CakeML.Prelude.Grammar
import CakeML.Prelude.Ordering
import CakeML.Prelude.Words

namespace misc

open pred_set

/- HOL4: Definition the_def:
  the _ (SOME x) = x ∧
  the x NONE =  x -/
def the (x : α) (o : Option α) : α := o.getD x

/- HOL4: Definition opt_bind_def:
 opt_bind n v e =
   case n of
   | NONE => e
   | SOME n' => (n',v)::e -/
def opt_bind (n : Option α) (v : β) (e : List (α × β)) : List (α × β) :=
  match n with | none => e | some k => (k, v) :: e

/- HOL4: Definition read_bytearray_def:
  (read_bytearray a 0 get_byte = SOME []) /\
  (read_bytearray a (SUC n) get_byte =
     case get_byte a of
     | NONE => NONE
     | SOME b => case read_bytearray (a+1w) n get_byte of
                 | NONE => NONE
                 | SOME bs => SOME (b::bs)) -/
def read_bytearray {w : Nat} (a : BitVec w) : Nat → (BitVec w → Option (BitVec 8)) → Option (List (BitVec 8))
  | 0, _ => some []
  | n + 1, get_byte => do
    let b ← get_byte a
    let bs ← read_bytearray (a + 1) n get_byte
    return b :: bs

/- HOL4: Definition shift_seq_def:
  shift_seq k s = \i. s (i + k:num) -/
def shift_seq (k : Nat) (s : Nat → α) (i : Nat) : α := s (i + k)

/- HOL4: Overload LLOOKUP = “λl n. oEL n l” -/
def LLOOKUP (xs : List α) (n : Nat) : Option α := xs[n]?

/- HOL4: Datatype:
  app_list = List ('a list) | Append app_list app_list | Nil -/
inductive app_list (α : Type u) where
  | List : List α → app_list α
  | Append : app_list α → app_list α → app_list α
  | Nil : app_list α
  deriving Inhabited

/- HOL4: generated app_list_CONS packs the three alternatives of app_list. -/
def app_list_CONS : Sum (List α) (Sum (app_list α × app_list α) Unit) → app_list α
  | .inl xs => .List xs
  | .inr (.inl (l, r)) => .Append l r
  | .inr (.inr ()) => .Nil

/- HOL4: generated app_list_CASE (List xs) f g z = f xs,
   app_list_CASE (Append l r) f g z = g l r, app_list_CASE Nil f g z = z. -/
def app_list_CASE (t : app_list α) (f : List α → β) (g : app_list α → app_list α → β) (z : β) : β :=
  match t with | .List xs => f xs | .Append l r => g l r | .Nil => z

/- HOL4: generated app_list_size f (List xs) = 1 + list_size f xs,
   app_list_size f (Append l r) = 1 + (app_list_size f l + app_list_size f r),
   app_list_size f Nil = 0. -/
def app_list_size (f : α → Nat) : app_list α → Nat
  | .List xs => 1 + list.list_size f xs
  | .Append l r => 1 + (app_list_size f l + app_list_size f r)
  | .Nil => 0

/- HOL4: generated app_listMAP f maps f over every payload. -/
def app_listMAP (f : α → β) : app_list α → app_list β
  | .List xs => .List (xs.map f)
  | .Append l r => .Append (app_listMAP f l) (app_listMAP f r)
  | .Nil => .Nil

/- HOL4: generated app_listSET collects all payload elements. -/
def app_listSET : app_list α → Set α
  | .List xs => list.set xs
  | .Append l r => UNION (app_listSET l) (app_listSET r)
  | .Nil => ∅

/- HOL4: app_listREL = λR x y. ∃z. (∀p. p ∈ app_listSET z ⇒ R (FST p) (SND p)) ∧
    app_listMAP FST z = x ∧ app_listMAP SND z = y -/
def app_listREL (R : α → β → Prop) (x : app_list α) (y : app_list β) : Prop :=
  ∃ z : app_list (α × β),
    (∀ p, p ∈ app_listSET z → R p.1 p.2) ∧
      app_listMAP Prod.fst z = x ∧ app_listMAP Prod.snd z = y

/- HOL4: Definition append_aux_def:
  (append_aux Nil aux = aux) /\
  (append_aux (List xs) aux = xs ++ aux) /\
  (append_aux (Append l1 l2) aux = append_aux l1 (append_aux l2 aux)) -/
def append_aux : app_list α → List α → List α
  | .Nil, aux => aux
  | .List xs, aux => xs ++ aux
  | .Append l r, aux => append_aux l (append_aux r aux)

/- HOL4: Definition append_def:
  append l = append_aux l [] -/
def append (l : app_list α) : List α := append_aux l []

/- HOL4: Definition SmartAppend_def[simp]:
  (SmartAppend Nil l2 = l2) ∧
  (SmartAppend l1 Nil = l1) ∧
  (SmartAppend l1 l2 = Append l1 l2) -/
def SmartAppend : app_list α → app_list α → app_list α
  | .Nil, r => r
  | l, .Nil => l
  | l, r => .Append l r

/- HOL4: Definition lookup_any_def:
  lookup_any x sp d =
    case lookup x sp of
    | NONE => d
    | SOME m => m -/
def lookup_any (x : Nat) (sp : sptree.spt α) (d : α) : α :=
  (sptree.lookup x sp).getD d

/- HOL4: Definition fromList2_def:
  fromList2 l = SND (FOLDL (\(i,t) a. (i + 2,insert i a t)) (0,LN) l) -/
def fromList2 (xs : List α) : sptree.spt α :=
  (xs.foldl (fun (i, t) a => (i + 2, sptree.insert i a t)) (0, .LN)).2

/- HOL4: Definition zlookup_def:
  zlookup m k = case lookup k m of NONE => 0n | SOME k => k -/
def zlookup (m : sptree.spt Nat) (k : Nat) : Nat := lookup_any k m 0

/- HOL4: Definition tlookup_def:
  tlookup m k = case lookup k m of NONE => k | SOME k => k -/
def tlookup (m : sptree.spt Nat) (k : Nat) : Nat := lookup_any k m k

/- HOL4: Definition any_el_def:
  (any_el n [] d = d) /\
  (any_el n (x::xs) d = if n = 0 then x else any_el (n-1:num) xs d) -/
def any_el (n : Nat) (xs : List α) (d : α) : α := (xs[n]?).getD d

/- HOL4: Definition update_resize_def:
  update_resize ls default v n =
    if n < LENGTH ls then
      LUPDATE v n ls
    else
      LUPDATE v n (ls ++ REPLICATE (n * 2 + 1 - LENGTH ls) default) -/
def update_resize (xs : List α) (d v : α) (n : Nat) : List α :=
  if n < xs.length then xs.set n v
  else (xs ++ List.replicate (n * 2 + 1 - xs.length) d).set n v

/- HOL4: Definition list_inter_def:
  list_inter xs ys = FILTER (\y. MEM y xs) ys -/
noncomputable def list_inter (xs ys : List α) : List α := by
  classical
  exact ys.filter fun y => decide (y ∈ xs)

/- HOL4: Definition max3_def[simp]:
  max3 (x:num) y z = if x > y then (if z > x then z else x)
                     else (if z > y then z else y) -/
def max3 (x y z : Nat) : Nat := if x > y then (if z > x then z else x)
                               else (if z > y then z else y)

/- HOL4: Definition anub_def:
  (anub [] acc = []) ∧
  (anub ((k,v)::ls) acc =
   if MEM k acc then anub ls acc else
   (k,v)::(anub ls (k::acc))) -/
noncomputable def anub (xs : List (α × β)) (acc : List α) : List (α × β) := by
  classical
  let rec go : List (α × β) → List α → List (α × β)
    | [], _ => []
    | p :: ps, seen => if p.1 ∈ seen then go ps seen else p :: go ps (p.1 :: seen)
  exact go xs acc

/- HOL4: Type num_set = ``:unit spt`` -/
abbrev num_set := sptree.spt Unit

/- HOL4: Type num_map = ``:'a spt`` -/
abbrev num_map := sptree.spt

/- HOL4: Definition least_from_def:
  least_from P n = if (∃x. P x ∧ n ≤ x) then $LEAST (λx. P x ∧ n ≤ x) else $LEAST P -/
noncomputable def least_from (P : Nat → Prop) (n : Nat) : Nat := by
  classical
  exact if ∃ x, P x ∧ n ≤ x then While.LEAST (fun x => P x ∧ n ≤ x) else While.LEAST P

/- HOL4: Definition UPDATE_LIST_def:
  UPDATE_LIST = FOLDL (combin$C (UNCURRY UPDATE)) -/
noncomputable def UPDATE_LIST (f : α → β) (xs : List (α × β)) : α → β :=
  xs.foldl (fun g (k, v) => combin.UPDATE k v g) f

/- HOL4: Overload "=++" = ``UPDATE_LIST`` -/
scoped infixl:50 " =++ " => UPDATE_LIST

/- HOL4: Definition find_index_def:
  (find_index _ [] _ = NONE) ∧
  (find_index y (x::xs) n = if x = y then SOME n else find_index y xs (n+1)) -/
noncomputable def find_index (y : α) (xs : List α) (n : Nat) : Option Nat := by
  classical
  let rec go : List α → Nat → Option Nat
    | [], _ => none
    | x :: tail, i => if x = y then some i else go tail (i + 1)
  exact go xs n

/- HOL4: Definition between_def:
  between x y z ⇔ x:num ≤ z ∧ z < y -/
def between (x y z : Nat) : Prop := x ≤ z ∧ z < y

/- HOL4: Definition word_list_def:
  (word_list a [] = emp) /\
  (word_list a (x::xs) = set_sep$one (a,x) * word_list (a + bytes_in_word) xs) -/
def word_list {w : Nat} (a : BitVec w) : List (BitVec w) → Set (BitVec w × BitVec w) → Prop
  | [] => set_sep.emp
  | x :: xs => set_sep.STAR (set_sep.one (a, x)) (word_list (a + byte.bytes_in_word w) xs)

/- HOL4: Definition word_list_exists_def:
  word_list_exists a n =
    SEP_EXISTS xs. word_list a xs * cond (LENGTH xs = n) -/
def word_list_exists {w : Nat} (a : BitVec w) (n : Nat) : Set (BitVec w × BitVec w) → Prop :=
  set_sep.SEP_EXISTS fun xs => set_sep.STAR (word_list a xs) (set_sep.cond (xs.length = n))

/- HOL4: Definition lookup_vars_def:
  (lookup_vars [] env = SOME []) /\
  (lookup_vars (v::vs) env =
     if v < LENGTH env then
       case lookup_vars vs env of
       | SOME xs => SOME (EL v env :: xs)
       | NONE => NONE
     else NONE) -/
def lookup_vars (vs : List Nat) (env : List α) : Option (List α) :=
  vs.mapM fun v => env[v]?

/- HOL4: Definition enumerate_def:
  (enumerate n [] = []) ∧
  (enumerate n (x::xs) = (n,x)::enumerate (n+1n) xs) -/
def enumerate (n : Nat) : List α → List (Nat × α)
  | [] => []
  | x :: xs => (n, x) :: enumerate (n + 1) xs

/- HOL4: Definition option_fold_def:
  (option_fold f x NONE = x) ∧
  (option_fold f x (SOME y) = f y x) -/
def option_fold (f : α → β → β) (x : β) : Option α → β
  | none => x
  | some y => f y x

/- HOL4: Definition shift_left_def:
  shift_left (a : 'a word) n =
  if n = 0 then a
  else if (a = 0w) \/ n > dimindex(:'a) then 0w
  else if n > 32 then shift_left (a << 32) (n - 32)
  else if n > 16 then shift_left (a << 16) (n - 16)
  else if n > 8 then shift_left (a << 8) (n - 8)
  else shift_left (a << 1) (n - 1) -/
def shift_left (a : BitVec w) (n : Nat) : BitVec w := a <<< n

/- HOL4: Definition shift_right_def:
  shift_right (a : 'a word) n =
  if n = 0 then a
  else if (a = 0w) \/ n > dimindex(:'a) then 0w
  else if n > 32 then shift_right (a >>> 32) (n - 32)
  else if n > 16 then shift_right (a >>> 16) (n - 16)
  else if n > 8 then shift_right (a >>> 8) (n - 8)
  else shift_right (a >>> 1) (n - 1) -/
def shift_right (a : BitVec w) (n : Nat) : BitVec w := a >>> n

/- HOL4: Definition arith_shift_right_def:
  arith_shift_right (a : 'a word) n =
  if n = 0 then a
  else if (a = 0w) \/ n > dimindex(:'a) /\ ~word_msb a then 0w
  else if (a = -1w) \/ n > dimindex(:'a) /\ word_msb a then -1w
  else if n > 32 then arith_shift_right (a >> 32) (n - 32)
  else if n > 16 then arith_shift_right (a >> 16) (n - 16)
  else if n > 8 then arith_shift_right (a >> 8) (n - 8)
  else arith_shift_right (a >> 1) (n - 1) -/
def arith_shift_right (a : BitVec w) (n : Nat) : BitVec w := a.sshiftRight n

/- HOL4: Definition any_word64_ror_def:
  any_word64_ror (w:word64) (n:num) =
    if 64 <= n then any_word64_ror w (n - 64) else
    if 32 <= n then any_word64_ror (word_ror w 32) (n - 32) else
    if 16 <= n then any_word64_ror (word_ror w 16) (n - 16) else
    if 8 <= n then any_word64_ror (word_ror w 8) (n - 8) else
    if 4 <= n then any_word64_ror (word_ror w 4) (n - 4) else
    if 2 <= n then any_word64_ror (word_ror w 2) (n - 2) else
    if 1 <= n then word_ror w 1 else w -/
def any_word64_ror (a : BitVec 64) (n : Nat) : BitVec 64 := a.rotateRight n

/- HOL4: Definition splitlines_def:
  splitlines ls =
  let lines = FIELDS ((=) #"\n") ls in
  (* discard trailing newline *)
  if NULL (LAST lines) then FRONT lines else lines -/
noncomputable def splitlines (xs : string.string) : List string.string :=
  let lines := string.FIELDS (· = 10) xs
  if (lines.getLast?.getD []).isEmpty then list.FRONT lines else lines

/- HOL4: Definition list_subset_def:
  list_subset l1 l2 = EVERY (\x. MEM x l2) l1 -/
def list_subset (l1 l2 : List α) : Prop := ∀ x, x ∈ l1 → x ∈ l2

/- HOL4: Definition list_set_eq_def:
  list_set_eq l1 l2 ⇔ list_subset l1 l2 ∧ list_subset l2 l1 -/
def list_set_eq (l1 l2 : List α) : Prop := list_subset l1 l2 ∧ list_subset l2 l1

/- HOL4: Definition Lnext_def:
  Lnext P ll = if eventually P ll then
                        if P ll then 0
                        else SUC(Lnext P (THE (LTL ll)))
                     else ARB -/
noncomputable def Lnext (P : llist.llist α → Prop) (ll : llist.llist α) : Nat := by
  classical
  exact if llist.eventually P ll then While.LEAST (fun n => P (llist.dropSuffix n ll)) else bool.ARB

/- HOL4: Definition Lnext_pos_def:
  Lnext_pos (ll :num llist) = Lnext (λll. ∃k. LHD ll = SOME k ∧ k ≠ 0) ll -/
noncomputable def Lnext_pos (ll : llist.llist Nat) : Nat :=
  Lnext (fun s => ∃ k, llist.LHD s = some k ∧ k ≠ 0) ll

/- HOL4: Definition insert_atI_def:
  insert_atI l1 n l2 =
    TAKE n l2 ++ l1 ++ DROP (n + LENGTH l1) l2 -/
def insert_atI (l1 : List α) (n : Nat) (l2 : List α) : List α :=
  l2.take n ++ l1 ++ l2.drop (n + l1.length)

/- HOL4: Definition is_subseq_def:
  (is_subseq ls [] ⇔ T) ∧
  (is_subseq [] (x::xs) ⇔ F) ∧
  (is_subseq (y::ys) (x::xs) ⇔
   (x = y ∧ is_subseq ys xs) ∨
   (is_subseq ys (x::xs))) -/
def is_subseq : List α → List α → Prop
  | _, [] => True
  | [], _ :: _ => False
  | y :: ys, x :: xs => (x = y ∧ is_subseq ys xs) ∨ is_subseq ys (x :: xs)

/- HOL4: Definition make_even_def:
  make_even n = if EVEN n then n else n+1 -/
def make_even (n : Nat) : Nat := if n % 2 = 0 then n else n + 1

/- HOL4: Definition steps_def:
  (steps f x [] = []) ∧
  (steps f x (j::js) =
   let y = f x j in
   let tr = steps f y js in
     ((j,y)::tr)) -/
def steps (f : α → β → α) (x : α) : List β → List (β × α)
  | [] => []
  | j :: js =>
    let y := f x j
    (j, y) :: steps f y js

/- HOL4: Definition steps_rel_def:
  (steps_rel R x [] ⇔ T) ∧
  (steps_rel R x ((j,y)::tr) ⇔
    R x j y ∧
    steps_rel R y tr) -/
def steps_rel (R : α → β → α → Prop) (x : α) : List (β × α) → Prop
  | [] => True
  | (j, y) :: tr => R x j y ∧ steps_rel R y tr

/- HOL4: Definition all_words_def:
  (all_words base 0 = ∅) /\
  (all_words base (SUC n) = base INSERT (all_words (base + 1w) n)) -/
def all_words {w : Nat} (base : BitVec w) : Nat → Set (BitVec w)
  | 0 => ∅
  | n + 1 => INSERT base (all_words (base + 1) n)

/- HOL4: Definition asm_write_bytearray_def:
  (asm_write_bytearray a [] (m:'a word -> word8) = m) /\
  (asm_write_bytearray a (x::xs) m = (a =+ x) (asm_write_bytearray (a+1w) xs m)) -/
noncomputable def asm_write_bytearray {w : Nat} (a : BitVec w) :
    List (BitVec 8) → (BitVec w → BitVec 8) → BitVec w → BitVec 8
  | [], m => m
  | x :: xs, m => combin.UPDATE a x (asm_write_bytearray (a + 1) xs m)

/- HOL4: Definition eq_shape_def:
  eq_shape LN LN = T /\
  eq_shape (LS _) (LS _) = T /\
  eq_shape (BN t1 t2) (BN u1 u2) = (eq_shape t1 u1 /\ eq_shape t2 u2) /\
  eq_shape (BS t1 _ t2) (BS u1 _ u2) = (eq_shape t1 u1 /\ eq_shape t2 u2) /\
  eq_shape _ _ = F -/
def eq_shape : sptree.spt α → sptree.spt β → Prop
  | .LN, .LN => True
  | .LS _, .LS _ => True
  | .BN l r, .BN l' r' | .BS l _ r, .BS l' _ r' => eq_shape l l' ∧ eq_shape r r'
  | _, _ => False

/- HOL4: Definition copy_shape_def:
  copy_shape LN LN = LN /\
  copy_shape LN (LS y) = LN /\
  copy_shape LN (BN t1 t2) = BN (copy_shape LN t1) (copy_shape LN t2) /\
  copy_shape LN (BS t1 y t2) = LN /\
  copy_shape (LS x) LN = LS x /\
  copy_shape (LS x) (LS y) = LS x /\
  copy_shape (LS x) (BN t1 t2) = LS x /\
  copy_shape (LS x) (BS t1 y t2) = BS (copy_shape LN t1) x (copy_shape LN t2) /\
  copy_shape (BN u1 u2) LN = (if domain (BN u1 u2) = {} then LN else BN u1 u2) /\
  copy_shape (BN u1 u2) (LS y) = BN u1 u2 /\
  copy_shape (BN u1 u2) (BN t1 t2) = BN (copy_shape u1 t1) (copy_shape u2 t2) /\
  copy_shape (BN u1 u2) (BS t1 y t2) = BN u1 u2 /\
  copy_shape (BS u1 x u2) LN = BS u1 x u2 /\
  copy_shape (BS u1 x u2) (LS y) =
     (if domain (BN u1 u2) = {} then LS x else BS u1 x u2) /\
  copy_shape (BS u1 x u2) (BN t1 t2) = BS u1 x u2 /\
  copy_shape (BS u1 x u2) (BS t1 y t2) = BS (copy_shape u1 t1) x (copy_shape u2 t2) -/
noncomputable def copy_shape (x : sptree.spt α) (y : sptree.spt β) : sptree.spt α := by
  classical
  exact match x, y with
  | .LN, .BN l r => .BN (copy_shape .LN l) (copy_shape .LN r)
  | .LN, _ => .LN
  | .LS a, .BS l _ r => .BS (copy_shape .LN l) a (copy_shape .LN r)
  | .LS a, _ => .LS a
  | .BN l r, .LN => if sptree.domain (.BN l r) = ∅ then .LN else .BN l r
  | .BN l r, .BN l' r' => .BN (copy_shape l l') (copy_shape r r')
  | .BN l r, _ => .BN l r
  | .BS l a r, .LS _ => if sptree.domain (.BN l r) = ∅ then .LS a else .BS l a r
  | .BS l a r, .BS l' _ r' => .BS (copy_shape l l') a (copy_shape r r')
  | .BS l a r, _ => .BS l a r
termination_by structural y

/- HOL4: Definition range_def:
  range s = {v | ∃n. lookup n s = SOME v} -/
def range (s : sptree.spt α) : Set α := fun v => ∃ n, sptree.lookup n s = some v

/- HOL4: Definition bytes_in_memory_def:
  (bytes_in_memory a [] m dm <=> T) /\
  (bytes_in_memory a ((x:word8)::xs) m dm <=>
     (m a = x) /\ a IN dm /\ bytes_in_memory (a + 1w) xs m dm) -/
def bytes_in_memory {w : Nat} (a : BitVec w) : List (BitVec 8) → (BitVec w → BitVec 8) → Set (BitVec w) → Prop
  | [], _, _ => True
  | x :: xs, m, dm => m a = x ∧ a ∈ dm ∧ bytes_in_memory (a + 1) xs m dm

/- HOL4: Definition bytes_in_mem_def:
  (bytes_in_mem a [] m md k <=> T) /\
  (bytes_in_mem a (b::bs) m md k <=>
     a IN md /\ ~(a IN k) /\ (m a = b) /\
     bytes_in_mem (a+1w) bs m md k) -/
def bytes_in_mem {w : Nat} (a : BitVec w) :
    List (BitVec 8) → (BitVec w → BitVec 8) → Set (BitVec w) → Set (BitVec w) → Prop
  | [], _, _, _ => True
  | b :: bs, m, md, k => a ∈ md ∧ a ∉ k ∧ m a = b ∧ bytes_in_mem (a + 1) bs m md k

/- HOL4: Definition good_dimindex_def:
  good_dimindex (:'a) ⇔ dimindex (:'a) = 32 ∨ dimindex (:'a) = 64 -/
def good_dimindex (width : Nat) : Prop := width = 32 ∨ width = 64

/- HOL4: Definition fmap_update_def[simp]:
  fmap_update f k v = f |+ (k,v) -/
noncomputable def fmap_update (f : finite_map.fmap α β) (k : α) (v : β) : finite_map.fmap α β :=
  finite_map.FUPDATE f (k, v)

/- HOL4: Definition sum_cmp_def:
  sum_cmp c1 c2 x1 x2 =
    case x1 of
    | INL n1 =>
        (case x2 of
         | INL n2 => c1 n1 n2
         | INR _ => LESS)
    | INR n1 =>
        (case x2 of
         | INL _ => GREATER
         | INR n2 => c2 n1 n2) -/
def sum_cmp (c1 : α → α → Ordering) (c2 : β → β → Ordering) : Sum α β → Sum α β → Ordering
  | .inl a, .inl b => c1 a b
  | .inl _, .inr _ => .lt
  | .inr _, .inl _ => .gt
  | .inr a, .inr b => c2 a b

section

open Classical list rich_list arithmetic finite_map alist option

/- HOL4: (P /\ (Q ==> R)) ==> ((P ==> Q) ==> R) -/
theorem IMP_IMP (P Q R : Prop) : P ∧ (Q → R) → (P → Q) → R := by sorry

/- HOL4: s SUBSET t ==> (x IN s ==> x IN t) -/
theorem SUBSET_IMP {α : Type u} [Nonempty α]
    (s t : Set α) (x : α) : SUBSET s t → (x ∈ s → x ∈ t) := by sorry

/- HOL4: ∀n xs. DROP n xs = [] ⇔ LENGTH xs ≤ n -/
theorem DROP_NIL {α : Type u} [Nonempty α] :
  ∀ (n : Nat) (xs : List α), xs.drop n = [] ↔ xs.length ≤ n := by sorry

/- HOL4: ∀l n.
     n ≤ LENGTH l ⇒ (REVERSE (DROP n (REVERSE l)) = TAKE (LENGTH l - n) l) -/
theorem revdroprev {α : Type u} [Nonempty α] :
  ∀ (l : List α) (n : Nat), n ≤ l.length → (l.reverse.drop n).reverse = l.take (l.length - n) := by sorry

/- HOL4: ∀n l. n ≤ LENGTH l ⇒ REVERSE (TAKE n (REVERSE l)) = DROP (LENGTH l - n) l -/
theorem revtakerev {α : Type u} [Nonempty α] :
  ∀ (n : Nat) (l : List α), n ≤ l.length → (l.reverse.take n).reverse = l.drop (l.length - n) := by sorry

/- HOL4: (λn:num. k * n + x) = ($+ x) o ($* k) -/
theorem times_add_o (k x : Nat) : (fun n => k * n + x) = (Nat.add x ∘ Nat.mul k) := by sorry

/- HOL4: SORTED (inv_image $< (arithmetic$+ k)) = SORTED $< -/
theorem SORTED_inv_image_LESS_PLUS (k : Nat) : sorting.SORTED (relation.inv_image Nat.lt (Nat.add k)) = sorting.SORTED Nat.lt := by sorry

/- HOL4: 0 < k ⇒ ∀n. SORTED prim_rec$< (GENLIST ($* k) n) -/
theorem SORTED_GENLIST_TIMES (k : Nat) : 0 < k → ∀ n, sorting.SORTED Nat.lt (GENLIST (Nat.mul k) n) := by sorry

/- HOL4: !n a f x.
      (read_bytearray a n f = SOME x) ==> (LENGTH x = n) -/
theorem read_bytearray_LENGTH {α : Type u} [Nonempty α]
    {w : Nat} (_ : 0 < w) : ∀ (n : Nat) (a : BitVec w) (f : BitVec w → Option α) (x : List α),
  (GENLIST (fun i => a + BitVec.ofNat w i) n).mapM f = some x → x.length = n := by sorry

/- HOL4: !s x y. FINITE s /\ x IN s /\ y < x ==> y < SUM_SET s -/
theorem SUM_SET_IN_LT : ∀ (s : Set Nat) (x y : Nat), FINITE s ∧ x ∈ s ∧ y < x → y < SUM_SET s := by sorry

/- HOL4: ∀s. FINITE s ⇒ (∀x. x ∈ s ⇒ f x ∈ s) ∧ CARD (IMAGE f s) = CARD s ⇒ BIJ f s s -/
theorem CARD_IMAGE_ID_BIJ {α : Type u} [Nonempty α]
    (f : α → α) : ∀ (s : Set α), FINITE s → (∀ x, x ∈ s → f x ∈ s) ∧ CARD (IMAGE f s) = CARD s → BIJ f s s := by sorry

/- HOL4: ∀s. FINITE s ⇒ CARD (IMAGE f s) = CARD s ⇒ BIJ f s (IMAGE f s) -/
theorem CARD_IMAGE_EQ_BIJ {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (f : α → β) : ∀ (s : Set α), FINITE s → CARD (IMAGE f s) = CARD s → BIJ f s (IMAGE f s) := by sorry

/- HOL4: DISJOINT (IMAGE SUC x) (IMAGE SUC y) <=> DISJOINT x y -/
theorem DISJOINT_IMAGE_SUC (x y : Set Nat) : DISJOINT (IMAGE Nat.succ x) (IMAGE Nat.succ y) ↔ DISJOINT x y := by sorry

/- HOL4: IMAGE SUC x SUBSET IMAGE SUC y UNION IMAGE SUC z <=>
    x SUBSET y UNION z -/
theorem IMAGE_SUC_SUBSET_UNION (x y z : Set Nat) : SUBSET (IMAGE Nat.succ x) (UNION (IMAGE Nat.succ y) (IMAGE Nat.succ z)) ↔ SUBSET x (UNION y z) := by sorry

/- HOL4: (oEL n [] = NONE) /\
  (oEL n (x::xs) = if n = 0 then SOME x else oEL (n - 1) xs) -/
theorem LLOOKUP_def {α : Type u} [Nonempty α] :
  (∀ (n : Nat), LLOOKUP ([] : List α) n = none) ∧
  ∀ (n : Nat) (x : α) (xs : List α), LLOOKUP (x :: xs) n = if n = 0 then some x else LLOOKUP xs (n - 1) := by sorry

/- HOL4: !xs n y. (oEL n xs = SOME y) <=> n < LENGTH xs /\ (y = EL n xs) -/
theorem LLOOKUP_EQ_EL {α : Type u} [Nonempty α] :
  ∀ (xs : List α) n y, LLOOKUP xs n = some y ↔ n < xs.length ∧ y = EL n xs := by sorry

/- HOL4: !xs n. oEL n xs = if n < LENGTH xs then SOME (EL n xs) else NONE -/
theorem LLOOKUP_THM {α : Type u} [Nonempty α] :
  ∀ (xs : List α) n, LLOOKUP xs n = if n < xs.length then some (EL n xs) else none := by sorry

/- HOL4: oEL n (DROP m xs) = oEL (m + n) xs -/
theorem LLOOKUP_DROP {α : Type u} [Nonempty α]
    (xs : List α) (m n : Nat) : LLOOKUP (xs.drop m) n = LLOOKUP xs (m + n) := by sorry

/- HOL4: (oEL n (TAKE m xs) = SOME x) ==> (oEL n xs = SOME x) -/
theorem LLOOKUP_TAKE_IMP {α : Type u} [Nonempty α]
    (xs : List α) (m n : Nat) (x : α) : LLOOKUP (xs.take m) n = some x → LLOOKUP xs n = some x := by sorry

/- HOL4: !xs i n x. oEL n (LUPDATE x i xs) =
   if i <> n then oEL n xs else
   if i < LENGTH xs then SOME x else NONE -/
theorem LLOOKUP_LUPDATE {α : Type u} [Nonempty α] :
  ∀ (xs : List α) (i n : Nat) (x : α),
  LLOOKUP (LUPDATE x i xs) n = if i ≠ n then LLOOKUP xs n else if i < xs.length then some x else none := by sorry

/- HOL4: !l xs. append_aux l xs = append_aux l [] ++ xs -/
theorem append_aux_thm {α : Type u} [Nonempty α] :
  ∀ (l : app_list α) (xs : List α), append_aux l xs = append_aux l [] ++ xs := by sorry

/- HOL4: append (Append l1 l2) = append l1 ++ append l2 /\
    append (List xs) = xs /\
    append Nil = [] -/
theorem append_thm {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ]
    (l1 l2 : app_list α) (xs : List β) :
  append (.Append l1 l2) = append l1 ++ append l2 ∧ append (.List xs) = xs ∧ append (app_list.Nil : app_list γ) = [] := by sorry

/- HOL4: ∀l1 l2.
    SmartAppend l1 l2 =
      if l1 = Nil then l2 else
      if l2 = Nil then l1 else Append l1 l2 -/
theorem SmartAppend_thm {α : Type u} [Nonempty α] :
  ∀ (l1 l2 : app_list α),
  SmartAppend l1 l2 = if l1 = .Nil then l2 else if l2 = .Nil then l1 else .Append l1 l2 := by sorry

/- HOL4: SmartAppend l Nil = l ∧
  SmartAppend Nil l = l -/
theorem SmartAppend_Nil {α : Type u} [Nonempty α]
    (l : app_list α) : SmartAppend l .Nil = l ∧ SmartAppend .Nil l = l := by sorry

/- HOL4: append (SmartAppend l1 l2) = append l1 ++ append l2 -/
theorem append_SmartAppend {α : Type u} [Nonempty α]
    (l1 l2 : app_list α) : append (SmartAppend l1 l2) = append l1 ++ append l2 := by sorry

/- HOL4: GENLIST f n = MAP g ls ⇔
   LENGTH ls = n ∧ ∀m. m < n ⇒ f m = g (EL m ls) -/
theorem GENLIST_eq_MAP {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (f : Nat → β) (n : Nat) (g : α → β) (ls : List α) : GENLIST f n = ls.map g ↔ ls.length = n ∧ ∀ m, m < n → f m = g (EL m ls) := by sorry

/- HOL4: ∀x f. x ≠ [] ⇒ MAP f (REVERSE x) = f (LAST x) :: MAP f (REVERSE (FRONT x)) -/
theorem MAP_REVERSE_STEP {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (x : List α) (f : α → β), x ≠ [] → x.reverse.map f = f (LAST x) :: (FRONT x).reverse.map f := by sorry

/- HOL4: !n xs. LENGTH (TAKE n xs) = MIN n (LENGTH xs) -/
theorem LENGTH_TAKE_EQ_MIN {α : Type u} [Nonempty α] :
  ∀ (n : Nat) (xs : List α), (xs.take n).length = min n xs.length := by sorry

/- HOL4: !xs ys P. LIST_REL P xs ys <=>
              LIST_REL (\x y. MEM x xs /\ MEM y ys ==> P x y) xs ys -/
theorem LIST_REL_MEM {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (xs : List α) (ys : List β) (P : α → β → Prop),
  LIST_REL P xs ys ↔ LIST_REL (fun x y => x ∈ xs ∧ y ∈ ys → P x y) xs ys := by sorry

/- HOL4: !xs. LIST_REL P (GENLIST I (LENGTH xs)) xs =
         !n. n < LENGTH xs ==> P n (EL n xs) -/
theorem LIST_REL_GENLIST_I {α : Type u} [Nonempty α]
    (P : Nat → α → Prop) : ∀ (xs : List α), LIST_REL P (GENLIST id xs.length) xs ↔ ∀ n, n < xs.length → P n (EL n xs) := by sorry

/- HOL4: LIST_REL (λv x. ∃z. lookup v (fromList args) = SOME z ∧ x = f z)
    (GENLIST I (LENGTH args)) (MAP f args) -/
theorem LIST_REL_lookup_fromList_MAP {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (args : List α) (f : α → β) :
  LIST_REL (fun v x => ∃ z, sptree.lookup v (sptree.fromList args) = some z ∧ x = f z) (GENLIST id args.length) (args.map f) := by sorry

/- HOL4: l1 <> [] /\ l2 <> [] ==>
    (LIST_REL A l1 l2 <=>
     LIST_REL A (FRONT l1) (FRONT l2) /\ A (LAST l1) (LAST l2)) -/
theorem LIST_REL_FRONT_LAST {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (l1 : List α) (l2 : List β) (A : α → β → Prop) :
  l1 ≠ [] ∧ l2 ≠ [] → (LIST_REL A l1 l2 ↔ LIST_REL A (FRONT l1) (FRONT l2) ∧ A (LAST l1) (LAST l2)) := by sorry

/- HOL4: !l n t.
      EVEN n /\ (!x. x IN domain t ==> EVEN x) ==>
      !x. x IN domain (SND (FOLDL (\(i,t) a. (i + 2,insert i a t)) (n,t) l)) ==> EVEN x -/
theorem EVEN_fromList2_lemma {α : Type u} [Nonempty α] :
  ∀ (l : List α) (n : Nat) (t : sptree.spt α),
  EVEN n ∧ (∀ x, x ∈ sptree.domain t → EVEN x) →
  ∀ x, x ∈ sptree.domain (l.foldl (fun (i, t) a => (i + 2, sptree.insert i a t)) (n, t)).2 → EVEN x := by sorry

/- HOL4: !l n. n IN domain (fromList2 l) ==> EVEN n -/
theorem EVEN_fromList2 {α : Type u} [Nonempty α] :
  ∀ (l : List α) n, n ∈ sptree.domain (fromList2 l) → EVEN n := by sorry

/- HOL4: ∀ls f g.
   DRESTRICT f (COMPL (set (MAP FST ls))) ⊑
   DRESTRICT g (COMPL (set (MAP FST ls)))
   ⇒ f |++ ls ⊑ g |++ ls -/
theorem SUBMAP_mono_FUPDATE_LIST {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (ls : List (α × β)) (f g : fmap α β),
  SUBMAP (DRESTRICT f (COMPL (list.set (ls.map Prod.fst)))) (DRESTRICT g (COMPL (list.set (ls.map Prod.fst)))) → SUBMAP (FUPDATE_LIST f ls) (FUPDATE_LIST g ls) := by sorry

/- HOL4: INJ ($' f) (FDOM f) (FRANGE f) ∧
   s = k INSERT FDOM f ∧ v ∉ FRANGE f ∧
   t = v INSERT FRANGE f
  ⇒
   INJ ($' (f |+ (k,v))) s t -/
theorem INJ_FAPPLY_FUPDATE {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (f : fmap α β) (s : Set α) (t : Set β) (k : α) (v : β) :
  INJ (FAPPLY f) (FDOM f) (FRANGE f) ∧ s = INSERT k (FDOM f) ∧ v ∉ FRANGE f ∧ t = INSERT v (FRANGE f) → INJ (FAPPLY (FUPDATE f (k, v))) s t := by sorry

/- HOL4: BIJ bij UNIV UNIV ==>
    FLOOKUP (MAP_KEYS (LINV bij UNIV) f) n = FLOOKUP f (bij n) -/
theorem BIJ_FLOOKUP_MAP_KEYS {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ]
    (bij : α → β) (f : fmap β γ) (n : α) :
  BIJ bij UNIV UNIV → FLOOKUP (MAP_KEYS (LINV bij UNIV) f) n = FLOOKUP f (bij n) := by sorry

/- HOL4: !xs.
      ?ys zs. (xs = ys ++ zs) /\
              (LENGTH xs DIV 2 = LENGTH ys) -/
theorem SPLIT_LIST {α : Type u} [Nonempty α] :
  ∀ (xs : List α), ∃ ys zs, xs = ys ++ zs ∧ xs.length / 2 = ys.length := by sorry

/- HOL4: !l f. EVERY (\(x,y). f x) l = EVERY f (MAP FST l) -/
theorem EVERY_ZIP {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (l : List (α × β)) (f : α → Prop), EVERY (fun (x, _) => f x) l ↔ EVERY f (l.map Prod.fst) := by sorry

/- HOL4: !l1 l2 P Q.
    LENGTH l1 = LENGTH l2 ⇒
    (EVERY (\(x,y). P x ∧ Q y) (ZIP (l1, l2)) ⇔ EVERY P l1 ∧ EVERY Q l2) -/
theorem every_zip_split {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (l1 : List α) (l2 : List β) (P : α → Prop) (Q : β → Prop),
  l1.length = l2.length → (EVERY (fun (x, y) => P x ∧ Q y) (ZIP (l1, l2)) ↔ EVERY P l1 ∧ EVERY Q l2) := by sorry

/- HOL4: !l P. EVERY (\(x,y). P y) l = EVERY P (MAP SND l) -/
theorem every_shim {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (l : List (α × β)) (P : β → Prop), EVERY (fun (_, y) => P y) l ↔ EVERY P (l.map Prod.snd) := by sorry

/- HOL4: !l P Q. EVERY (\(x,y). P x ∧ Q y) l = (EVERY (\x. P (FST x)) l ∧ EVERY (\x. Q (SND x)) l) -/
theorem every_shim2 {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (l : List (α × β)) (P : α → Prop) (Q : β → Prop),
  EVERY (fun (x, y) => P x ∧ Q y) l ↔ EVERY (fun x => P x.1) l ∧ EVERY (fun x => Q x.2) l := by sorry

/- HOL4: ∀l1 l2 x.
  MEM x (ZIP (l1,l2)) ⇒
  ∃n. n < LENGTH l1 ∧ n < LENGTH l2 ∧ x = (EL n l1,EL n l2) -/
theorem MEM_ZIP2 {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (l1 : List α) (l2 : List β) (x : α × β),
  x ∈ ZIP (l1, l2) → ∃ n, n < l1.length ∧ n < l2.length ∧ x = (EL n l1, EL n l2) := by sorry

/- HOL4: ∀ls. ZIP (MAP FST ls,MAP SND ls) = ls -/
theorem ZIP_MAP_FST_SND_EQ {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (ls : List (α × β)), ZIP (ls.map Prod.fst, ls.map Prod.snd) = ls := by sorry

/- HOL4: !xs. MAP FST (MAP (I ## f) xs) = MAP FST xs -/
theorem MAP_FST_I_PAIR_MAP {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ]
    (f : β → γ) : ∀ (xs : List (α × β)), (xs.map (Prod.map id f)).map Prod.fst = xs.map Prod.fst := by sorry

/- HOL4: EVERY (λ(a,b). P a ∧ Q b) ls ⇔ EVERY P (MAP FST ls) ∧ EVERY Q (MAP SND ls) -/
theorem EVERY_FST_SND {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (P : α → Prop) (Q : β → Prop) (ls : List (α × β)) :
  EVERY (fun (a,b) => P a ∧ Q b) ls ↔ EVERY P (ls.map Prod.fst) ∧ EVERY Q (ls.map Prod.snd) := by sorry

/- HOL4: set (toList names) = domain names ⇒
   BIJ (tlookup names) UNIV UNIV -/
theorem tlookup_bij_suff (names : sptree.spt Nat) : list.set (sptree.toList names) = sptree.domain names → BIJ (tlookup names) UNIV UNIV := by sorry

/- HOL4: BIJ (tlookup names) UNIV UNIV ⇔
   set (toList names) = domain names -/
theorem tlookup_bij_iff (names : sptree.spt Nat) : BIJ (tlookup names) UNIV UNIV ↔ list.set (sptree.toList names) = sptree.domain names := by sorry

/- HOL4: MAX_LIST (xs++ys) = MAX (MAX_LIST xs) (MAX_LIST ys) -/
theorem MAX_LIST_APPEND (xs ys : List Nat) : MAX_LIST (xs ++ ys) = max (MAX_LIST xs) (MAX_LIST ys) := by sorry

/- HOL4: MAX_LIST (SNOC x xs) = MAX (MAX_LIST xs) x -/
theorem MAX_LIST_SNOC (xs : List Nat) (x : Nat) : MAX_LIST (SNOC x xs) = max (MAX_LIST xs) x := by sorry

/- HOL4: ∀ls.
  P 0 ∧ EVERY P ls ⇒ P (MAX_LIST ls) -/
theorem MAX_LIST_intro (P : Nat → Prop) : ∀ (ls : List Nat), P 0 ∧ EVERY P ls → P (MAX_LIST ls) := by sorry

/- HOL4: ∀ls. EVERY (λx. x ≤ MAX_LIST ls) ls -/
theorem MAX_LIST_max : ∀ (ls : List Nat), EVERY (fun x => x ≤ MAX_LIST ls) ls := by sorry

/- HOL4: ∀ls. FOLDR MAX 0 ls = MAX_LIST ls -/
theorem FOLDR_MAX_0_MAX_LIST : ∀ (ls : List Nat), ls.foldr Nat.max 0 = MAX_LIST ls := by sorry

/- HOL4: !xs ys. set(list_inter xs ys) = ((set xs) ∩ (set ys)) -/
theorem list_inter_set {α : Type u} [Nonempty α] :
  ∀ (xs ys : List α), list.set (list_inter xs ys) = INTER (list.set xs) (list.set ys) := by sorry

/- HOL4: ∀ls p k. ALOOKUP (SNOC p ls) k =
      case ALOOKUP ls k of SOME v => SOME v |
        NONE => if k = FST p then SOME (SND p) else NONE -/
theorem ALOOKUP_SNOC {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (ls : List (α × β)) (p : α × β) (k : α),
  ALOOKUP (SNOC p ls) k = match ALOOKUP ls k with | some v => some v | none => if k = p.1 then some p.2 else none := by sorry

/- HOL4: ∀f n k. ALOOKUP (GENLIST (λi. (i,f i)) n) k = if k < n then SOME (f k) else NONE -/
theorem ALOOKUP_GENLIST {α : Type u} [Nonempty α] :
  ∀ (f : Nat → α) (n k : Nat), ALOOKUP (GENLIST (fun i => (i, f i)) n) k = if k < n then some (f k) else none := by sorry

/- HOL4: ∀A B x.
  LENGTH A = LENGTH B ⇒
  (ALOOKUP (ZIP (A,B)) x = NONE ⇔ ¬MEM x A) -/
theorem ALOOKUP_ZIP_FAIL {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (A : List α) (B : List β) (x : α), A.length = B.length → (ALOOKUP (ZIP (A, B)) x = none ↔ x ∉ A) := by sorry

/- HOL4: !xs x v.
      ALL_DISTINCT (MAP FST xs) ==>
      (MEM (x,v) xs <=> ALOOKUP xs x = SOME v) -/
theorem MEM_ALOOKUP {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (xs : List (α × β)) (x : α) (v : β), (xs.map Prod.fst).Nodup → ((x, v) ∈ xs ↔ ALOOKUP xs x = some v) := by sorry

/- HOL4: ∀ls acc.
    (∀x. ¬MEM x acc ⇒ case ALOOKUP ls x of SOME v => P (x,v) | NONE => T)
    ⇒ EVERY P (anub ls acc) -/
theorem EVERY_anub_suff {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (P : α × β → Prop) : ∀ (ls : List (α × β)) (acc : List α),
  (∀ x, x ∉ acc → (match ALOOKUP ls x with | some v => P (x, v) | none => True)) → EVERY P (anub ls acc) := by sorry

/- HOL4: ∀ls acc.
    ALL_DISTINCT acc ⇒
    ALL_DISTINCT ((MAP FST (anub ls acc)) ++ acc) -/
theorem anub_all_distinct_keys {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (ls : List (α × β)) (acc : List α), acc.Nodup → ((anub ls acc).map Prod.fst ++ acc).Nodup := by sorry

/- HOL4: ∀x. MEM x (MAP FST (toAList t)) ⇔ x ∈ domain t -/
theorem toAList_domain {α : Type u} [Nonempty α]
    (t : sptree.spt α) : ∀ x, x ∈ (sptree.toAList t).map Prod.fst ↔ x ∈ sptree.domain t := by sorry

/- HOL4: ∀ls ns. domain (FOLDL (λs n. insert n () s) ns ls) = domain ns ∪ set ls -/
theorem domain_nat_set_from_list : ∀ (ls : List Nat) (ns : sptree.spt Unit), sptree.domain (ls.foldl (fun s n => sptree.insert n () s) ns) = UNION (sptree.domain ns) (list.set ls) := by sorry

/- HOL4: 0 < n ⇒ (LOG2 (2 * n) = SUC (LOG2 n)) -/
theorem LOG2_TIMES2 (n : Nat) : 0 < n → bit.LOG2 (2 * n) = Nat.succ (bit.LOG2 n) := by sorry

/- HOL4: ∀n. 0 < n ⇒ (LOG2 (2 * n + 1) = LOG2 (2 * n)) -/
theorem LOG2_TIMES2_1 : ∀ (n : Nat), 0 < n → bit.LOG2 (2 * n + 1) = bit.LOG2 (2 * n) := by sorry

/- HOL4: ∀n m. (∀z. (z ≤ LOG2 (MAX n m)) ⇒ (BIT z n ⇔ BIT z m)) ⇔ (n = m) -/
theorem C_BIT_11 : ∀ (n m : Nat), (∀ z, z ≤ bit.LOG2 (max n m) → (bit.BIT z n ↔ bit.BIT z m)) ↔ n = m := by sorry

/- HOL4: $LEAST P = least_from P 0 -/
theorem LEAST_thm (P : Nat → Prop) : While.LEAST P = least_from P 0 := by sorry

/- HOL4: least_from P n = if P n then n else least_from P (n+1) -/
theorem least_from_thm (P : Nat → Prop) (n : Nat) : least_from P n = if P n then n else least_from P (n + 1) := by sorry

/- HOL4: ∀n a. FUNPOW SUC n = (+) n -/
theorem FUNPOW_SUC_PLUS {α : Type u} [Nonempty α] :
  ∀ (n : Nat) (_ : α), combin.FUNPOW Nat.succ n = Nat.add n := by sorry

/- HOL4: ∀f. (f =++ [] = f) ∧ ∀h t. (f =++ (h::t) = (FST h =+ SND h) f =++ t) -/
theorem UPDATE_LIST_THM {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (f : α → β), UPDATE_LIST f [] = f ∧
  ∀ (h : α × β) (t : List (α × β)), UPDATE_LIST f (h :: t) = UPDATE_LIST (combin.UPDATE h.1 h.2 f) t := by sorry

/- HOL4: ∀ls f x. (f =++ ls) x = case ALOOKUP (REVERSE ls) x of NONE => f x | SOME y => y -/
theorem APPLY_UPDATE_LIST_ALOOKUP {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (ls : List (α × β)) (f : α → β) (x : α),
  UPDATE_LIST f ls x = match ALOOKUP ls.reverse x with | none => f x | some y => y := by sorry

/- HOL4: (INDEX_FIND n f (x::xs) = SOME y) <=>
    (f x /\ (y = (n,x))) \/
    (~f x /\ (INDEX_FIND (n+1) f xs = SOME y)) -/
theorem INDEX_FIND_CONS_EQ_SOME {α : Type u} [Nonempty α]
    (n : Nat) (f : α → Prop) (x : α) (xs : List α) (y : Nat × α) :
  INDEX_FIND n f (x :: xs) = some y ↔ (f x ∧ y = (n, x)) ∨ (¬ f x ∧ INDEX_FIND (n + 1) f xs = some y) := by sorry

/- HOL4: ∀y xs n. find_index y xs n = OPTION_MAP FST (INDEX_FIND n ($= y) xs) -/
theorem find_index_INDEX_FIND {α : Type u} [Nonempty α] :
  ∀ (y : α) (xs : List α) (n : Nat), find_index y xs n = OPTION_MAP Prod.fst (INDEX_FIND n (fun x => y = x) xs) := by sorry

/- HOL4: find_index y xs 0 = INDEX_OF y xs -/
theorem find_index_INDEX_OF {α : Type u} [Nonempty α]
    (y : α) (xs : List α) : find_index y xs 0 = INDEX_OF y xs := by sorry

/- HOL4: ∀ls x n. ¬MEM x ls = (find_index x ls n = NONE) -/
theorem find_index_NOT_MEM {α : Type u} [Nonempty α] :
  ∀ (ls : List α) (x : α) (n : Nat), x ∉ ls ↔ find_index x ls n = none := by sorry

/- HOL4: !ls x n. MEM x ls ==> ?i. (find_index x ls n = SOME (n+i)) /\ i < LENGTH ls /\ (EL i ls = x) -/
theorem find_index_MEM {α : Type u} [Nonempty α] :
  ∀ (ls : List α) (x : α) (n : Nat), x ∈ ls → ∃ i, find_index x ls n = some (n + i) ∧ i < ls.length ∧ EL i ls = x := by sorry

/- HOL4: ∀ls x n. find_index x ls n = if MEM x ls then SOME (n + (LEAST n. x = EL n ls)) else NONE -/
theorem find_index_LEAST_EL {α : Type u} [Nonempty α] :
  ∀ (ls : List α) (x : α) (n : Nat),
  find_index x ls n = if x ∈ ls then some (n + While.LEAST (fun i => x = EL i ls)) else none := by sorry

/- HOL4: ∀ls n m i. (find_index n ls m = SOME i) ⇒ (m <= i) ∧ (i < m + LENGTH ls) -/
theorem find_index_LESS_LENGTH {α : Type u} [Nonempty α] :
  ∀ (ls : List α) (n : α) (m i : Nat), find_index n ls m = some i → m ≤ i ∧ i < m + ls.length := by sorry

/- HOL4: (ALOOKUP env k = SOME v) ⇒
    ∃i. (find_index k (MAP FST env) 0 = SOME i) ∧
        i < LENGTH env ∧ (v = SND (EL i env)) -/
theorem ALOOKUP_find_index_SOME {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (env : List (α × β)) (k : α) (v : β) :
  ALOOKUP env k = some v → ∃ i, find_index k (env.map Prod.fst) 0 = some i ∧ i < env.length ∧ v = (EL i env).2 := by sorry

/- HOL4: ∀ls n m. ALL_DISTINCT ls ∧ n < LENGTH ls ⇒ (find_index (EL n ls) ls m = SOME (m + n)) -/
theorem find_index_ALL_DISTINCT_EL {α : Type u} [Nonempty α] :
  ∀ (ls : List α) (n m : Nat), ls.Nodup ∧ n < ls.length → find_index (EL n ls) ls m = some (m + n) := by sorry

/- HOL4: ∀ls. ALL_DISTINCT ls ⇒ ∀x m i. (find_index x ls m = SOME i) =
      ∃j. (i = m + j) ∧ j < LENGTH ls ∧ (x = EL j ls) -/
theorem find_index_ALL_DISTINCT_EL_eq {α : Type u} [Nonempty α] :
  ∀ (ls : List α), ls.Nodup → ∀ (x : α) (m i : Nat),
  find_index x ls m = some i ↔ ∃ j, i = m + j ∧ j < ls.length ∧ x = EL j ls := by sorry

/- HOL4: ∀ls x m j. ALL_DISTINCT ls ∧ (find_index x ls m = SOME j) ⇒ (find_index x (REVERSE ls) m = SOME (m + LENGTH ls + m - j - 1)) -/
theorem find_index_ALL_DISTINCT_REVERSE {α : Type u} [Nonempty α] :
  ∀ (ls : List α) (x : α) (m j : Nat),
  ls.Nodup ∧ find_index x ls m = some j → find_index x ls.reverse m = some (m + ls.length + m - j - 1) := by sorry

/- HOL4: ∀l1 n l2 m i. (find_index n (l1 ++ l2) m = SOME i) ∧ (i < m+LENGTH l1) ⇒ (find_index n l1 m = SOME i) -/
theorem find_index_APPEND1 {α : Type u} [Nonempty α] :
  ∀ (l1 : List α) (n : α) (l2 : List α) (m i : Nat),
  find_index n (l1 ++ l2) m = some i ∧ i < m + l1.length → find_index n l1 m = some i := by sorry

/- HOL4: ∀x ls n j. (find_index x ls n = SOME j) ⇒ MEM x ls -/
theorem find_index_is_MEM {α : Type u} [Nonempty α] :
  ∀ (x : α) (ls : List α) (n j : Nat), find_index x ls n = some j → x ∈ ls := by sorry

/- HOL4: ∀ls x k. find_index x ls k = OPTION_MAP (λx. x + k) (find_index x ls 0) -/
theorem find_index_shift_0 {α : Type u} [Nonempty α] :
  ∀ (ls : List α) (x : α) (k : Nat), find_index x ls k = OPTION_MAP (fun i => i + k) (find_index x ls 0) := by sorry

/- HOL4: ∀ls x k j. (find_index x ls k = SOME j) ⇒ j ≥ k ∧ ∀n. find_index x ls n = SOME (j-k+n) -/
theorem find_index_shift {α : Type u} [Nonempty α] :
  ∀ (ls : List α) (x : α) (k j : Nat), find_index x ls k = some j → j ≥ k ∧ ∀ n, find_index x ls n = some (j - k + n) := by sorry

/- HOL4: ∀l1 l2 x n. find_index x (l1 ++ l2) n =
    case find_index x l1 n of
    | NONE => find_index x l2 (n + LENGTH l1)
    | SOME x => SOME x -/
theorem find_index_APPEND {α : Type u} [Nonempty α] :
  ∀ (l1 l2 : List α) (x : α) (n : Nat),
  find_index x (l1 ++ l2) n = match find_index x l1 n with | none => find_index x l2 (n + l1.length) | some i => some i := by sorry

/- HOL4: ∀l1 l2. PERM l1 l2 ⇒ ∀a b c d. (l1 = ZIP(a,b)) ∧ (l2 = ZIP(c,d)) ∧ (LENGTH a = LENGTH b) ∧ (LENGTH c = LENGTH d) ⇒
    PERM a c ∧ PERM b d -/
theorem PERM_ZIP {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (l1 l2 : List (α × β)), l1.Perm l2 → ∀ (a : List α) (b : List β) (c : List α) (d : List β),
  l1 = ZIP (a, b) ∧ l2 = ZIP (c, d) ∧ a.length = b.length ∧ c.length = d.length → a.Perm c ∧ b.Perm d := by sorry

/- HOL4: ∀P L l1 l2 p q. ((p,q) = PART P L l1 l2) ⇒ PERM (L ++ (l1 ++ l2)) (p++q) -/
theorem PERM_PART {α : Type u} [Nonempty α] :
  ∀ (P : α → Prop) (L l1 l2 p q : List α), (p, q) = sorting.PART P L l1 l2 → (L ++ (l1 ++ l2)).Perm (p ++ q) := by sorry

/- HOL4: ∀P L A B. ((A,B) = PARTITION P L) ==> PERM L (A ++ B) -/
theorem PERM_PARTITION {α : Type u} [Nonempty α] :
  ∀ (P : α → Prop) (L A B : List α), (A, B) = sorting.PARTITION P L → L.Perm (A ++ B) := by sorry

/- HOL4: (case X of NONE => F | SOME x => P x) = (∃x. (X = SOME x) ∧ P x) -/
theorem option_case_NONE_F {α : Type u} [Nonempty α]
    (X : Option α) (P : α → Prop) : (match X with | none => False | some x => P x) ↔ ∃ x, X = some x ∧ P x := by sorry

/- HOL4: !l2 l1. IS_PREFIX l1 l2 <=> (LENGTH l2 <= LENGTH l1) /\ !n. n < LENGTH l2 ==> (EL n l2 = EL n l1) -/
theorem IS_PREFIX_THM {α : Type u} [Nonempty α] :
  ∀ (l2 l1 : List α), l2.IsPrefix l1 ↔ l2.length ≤ l1.length ∧ ∀ n, n < l2.length → EL n l2 = EL n l1 := by sorry

/- HOL4: EVERY2 (RC R) l l -/
theorem EVERY2_RC_same {α : Type u} [Nonempty α]
    (R : α → α → Prop) (l : List α) : LIST_REL (relation.RC R) l l := by sorry

/- HOL4: !P f ls a. (P a) /\ (!x y . MEM y ls /\ P x ==> P (f x y)) ==> P (FOLDL f a ls) -/
theorem FOLDL_invariant {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (P : α → Prop) (f : α → β → α) (ls : List β) (a : α),
  P a ∧ (∀ x y, y ∈ ls ∧ P x → P (f x y)) → P (ls.foldl f a) := by sorry

/- HOL4: (λ(n,ns,b). n) = FST -/
theorem FST_triple {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ] :
  (fun (n, _, _) => n : α × β × γ → α) = Prod.fst := by sorry

/- HOL4: (λ(n,v). n) = FST -/
theorem FST_pair {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  (fun (n, _) => n : α × β → α) = Prod.fst := by sorry

/- HOL4: (λ(n,v). v) = SND -/
theorem SND_pair {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  (fun (_, v) => v : α × β → β) = Prod.snd := by sorry

/- HOL4: I PERMUTES s -/
theorem I_PERMUTES {α : Type u} [Nonempty α]
    (s : Set α) : PERMUTES id s := by sorry

/- HOL4: !f ls. (MAP f ls = ls) = (!x. MEM x ls ==> (f x = x)) -/
theorem MAP_EQ_ID {α : Type u} [Nonempty α] :
  ∀ (f : α → α) (ls : List α), ls.map f = ls ↔ ∀ x, x ∈ ls → f x = x := by sorry

/- HOL4: FINITE s ==> (FUN_FMAP ($FAPPLY FEMPTY) s ' x = FEMPTY ' x) -/
theorem FUN_FMAP_FAPPLY_FEMPTY_FAPPLY {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (s : Set α) (x : α) :
  FINITE s → FAPPLY (FUN_FMAP (FAPPLY (FEMPTY : fmap α β)) s) x = FAPPLY FEMPTY x := by sorry

/- HOL4: ∀ys xs zs. ¬MEM n ys ⇒ FLOOKUP (xs |++ ZIP (ys, zs)) n = FLOOKUP xs n -/
theorem NOT_MEM_FLOOKUP_ZIP {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (n : α) : ∀ (ys : List α) (xs : fmap α β) (zs : List β),
  n ∉ ys → FLOOKUP (FUPDATE_LIST xs (ZIP (ys, zs))) n = FLOOKUP xs n := by sorry

/- HOL4: x < 1 ⇔ (x = 0:num) -/
theorem LESS_1 (x : Nat) : x < 1 ↔ x = 0 := by sorry

/- HOL4: !l f. MAP FST (MAP (\(x,y). (x, f y)) l) = MAP FST l -/
theorem map_fst {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ] :
  ∀ (l : List (α × β)) (f : β → γ), (l.map (fun (x, y) => (x, f y))).map Prod.fst = l.map Prod.fst := by sorry

/- HOL4: (LASTN (LENGTH xs + 1 + 1) (x::y::xs) = x::y::xs) /\
    (LASTN (LENGTH xs + 1) (x::xs) = x::xs) -/
theorem LASTN_LEMMA {α : Type u} [Nonempty α]
    (xs : List α) (x y : α) : LASTN (xs.length + 1 + 1) (x :: y :: xs) = x :: y :: xs ∧ LASTN (xs.length + 1) (x :: xs) = x :: xs := by sorry

/- HOL4: n < LENGTH xs ⇒ LASTN (n + 1) (x::xs) = LASTN (n + 1) xs -/
theorem LASTN_TL {α : Type u} [Nonempty α]
    (xs : List α) (n : Nat) (x : α) : n < xs.length → LASTN (n + 1) (x :: xs) = LASTN (n + 1) xs := by sorry

/- HOL4: !xs n. LENGTH xs <= n ==> LASTN n xs = xs -/
theorem LASTN_LENGTH_LESS_EQ {α : Type u} [Nonempty α] :
  ∀ (xs : List α) (n : Nat), xs.length ≤ n → LASTN n xs = xs := by sorry

/- HOL4: (LASTN n [] = []) /\
    (LASTN n (x::xs) = if LENGTH (x::xs) <= n then x::xs else LASTN n xs) -/
theorem LASTN_ALT {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (n : Nat) (x : α) (xs : List α) : LASTN n ([] : List β) = [] ∧
  LASTN n (x :: xs) = if (x :: xs).length ≤ n then x :: xs else LASTN n xs := by sorry

/- HOL4: !xs n. LENGTH (LASTN n xs) <= LENGTH xs -/
theorem LENGTH_LASTN_LESS {α : Type u} [Nonempty α] :
  ∀ (xs : List α) (n : Nat), (LASTN n xs).length ≤ xs.length := by sorry

/- HOL4: !xs ys f.
      (!x y. MEM x xs /\ MEM y ys /\ (f x = f y) ==> (x = y)) ==>
      (MAP f xs = MAP f ys) ==> (xs = ys) -/
theorem MAP_EQ_MAP_IMP {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (xs ys : List α) (f : α → β),
  (∀ x y, x ∈ xs ∧ y ∈ ys ∧ f x = f y → x = y) → xs.map f = ys.map f → xs = ys := by sorry

/- HOL4: ∀f l1 l2.
   (∀x y. x ∈ set l1 ∧ y ∈ set l2 ∧ f x = f y ⇒ x = y) ∧
   MAP f l1 = MAP f l2 ⇒
   l1 = l2 -/
theorem INJ_MAP_EQ_2 {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (f : α → β) (l1 l2 : List α),
  (∀ x y, x ∈ list.set l1 ∧ y ∈ list.set l2 ∧ f x = f y → x = y) ∧ l1.map f = l2.map f → l1 = l2 := by sorry

/- HOL4: !xs. EVERY (\x. (P x \/ Q x) /\ ~(P x /\ Q x)) xs ==>
         (LENGTH xs = LENGTH (FILTER P xs) + LENGTH (FILTER Q xs)) -/
theorem LENGTH_EQ_FILTER_FILTER {α : Type u} [Nonempty α]
    (P Q : α → Prop) : ∀ (xs : List α),
  EVERY (fun x => (P x ∨ Q x) ∧ ¬(P x ∧ Q x)) xs → xs.length = (FILTER P xs).length + (FILTER Q xs).length := by sorry

/- HOL4: ∀vs env env'. EVERY P env ∧ lookup_vars vs env = SOME env' ⇒ EVERY P env' -/
theorem EVERY_lookup_vars {α : Type u} [Nonempty α]
    (P : α → Prop) : ∀ (vs : List Nat) (env env' : List α), EVERY P env ∧ lookup_vars vs env = some env' → EVERY P env' := by sorry

/- HOL4: !P l. l ≠ [] /\ EVERY P l ==> P (LAST l) -/
theorem EVERY_LAST {α : Type u} [Nonempty α] :
  ∀ (P : α → Prop) (l : List α), l ≠ [] ∧ EVERY P l → P (LAST l) := by sorry

/- HOL4: ∀x. x < 16 ⇒ (LENGTH (num_to_hex_string x) = 1) -/
theorem num_to_hex_string_length_1 : ∀ (x : Nat), x < 16 → (ASCIInumbers.num_to_hex_string x).length = 1 := by sorry

/- HOL4: ∀x. 16 ≤ x ∧ x < 256 ⇒ (LENGTH (num_to_hex_string x) = 2) -/
theorem num_to_hex_string_length_2 : ∀ (x : Nat), 16 ≤ x ∧ x < 256 → (ASCIInumbers.num_to_hex_string x).length = 2 := by sorry

/- HOL4: num_from_hex_string [d1;d2] < 256 -/
theorem num_from_hex_string_length_2 (d1 d2 : string.char) : ASCIInumbers.num_from_hex_string [d1, d2] < 256 := by sorry

/- HOL4: ∀ls. ls ≠ [] ⇒ (num_from_hex_string (#"0" :: ls) = num_from_hex_string ls) -/
theorem num_from_hex_string_leading_0 : ∀ (ls : string.string), ls ≠ [] → ASCIInumbers.num_from_hex_string (48 :: ls) = ASCIInumbers.num_from_hex_string ls := by sorry

/- HOL4: num_from_hex_string (num_to_hex_string n) = n -/
theorem num_from_hex_string_num_to_hex_string (n : Nat) : ASCIInumbers.num_from_hex_string (ASCIInumbers.num_to_hex_string n) = n := by sorry

/- HOL4: MAPi (\x y. y) = I -/
theorem MAPi_ID {α : Type u} [Nonempty α] :
  indexedLists.MAPi (fun _ (y : α) => y) = id := by sorry

/- HOL4: ∀l f g. MAPi f (MAP g l) = MAPi (λi a. f i (g a)) l -/
theorem MAPi_MAP {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ] :
  ∀ (l : List α) (f : Nat → β → γ) (g : α → β),
  indexedLists.MAPi f (l.map g) = indexedLists.MAPi (fun i a => f i (g a)) l := by sorry

/- HOL4: ∀xs k. LENGTH (enumerate k xs) = LENGTH xs -/
theorem LENGTH_enumerate {α : Type u} [Nonempty α] :
  ∀ (xs : List α) k, (enumerate k xs).length = xs.length := by sorry

/- HOL4: ∀xs n k.
  n < LENGTH xs ⇒
  EL n (enumerate k xs) = (n+k,EL n xs) -/
theorem EL_enumerate {α : Type u} [Nonempty α] :
  ∀ (xs : List α) (n k : Nat), n < xs.length → EL n (enumerate k xs) = (n + k, EL n xs) := by sorry

/- HOL4: ∀f xs.
  MAP f (enumerate 0 xs) = MAPi (λn e. f (n,e)) xs -/
theorem MAP_enumerate_MAPi {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (f : Nat × α → β) (xs : List α), (enumerate 0 xs).map f = indexedLists.MAPi (fun n e => f (n, e)) xs := by sorry

/- HOL4: ∀f xs.
  MAPi f xs = MAP (λi,e. f i e) (enumerate 0 xs) -/
theorem MAPi_enumerate_MAP {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (f : Nat → α → β) (xs : List α), indexedLists.MAPi f xs = (enumerate 0 xs).map (fun (i, e) => f i e) := by sorry

/- HOL4: ∀xs i e.
  i < LENGTH xs ⇒
  (MEM (i,e) (enumerate 0 xs) ⇔ EL i xs = e) -/
theorem MEM_enumerate {α : Type u} [Nonempty α] :
  ∀ (xs : List α) (i : Nat) (e : α), i < xs.length → ((i, e) ∈ enumerate 0 xs ↔ EL i xs = e) := by sorry

/- HOL4: ∀ls k.
  MEM (i,e) (enumerate k ls) ⇒ MEM e ls -/
theorem MEM_enumerate_IMP {α : Type u} [Nonempty α]
    (i : Nat) (e : α) : ∀ (ls : List α) (k : Nat), (i, e) ∈ enumerate k ls → e ∈ ls := by sorry

/- HOL4: MAP FST (enumerate k ls) = GENLIST ($+ k) (LENGTH ls) -/
theorem MAP_FST_enumerate {α : Type u} [Nonempty α]
    (k : Nat) (ls : List α) : (enumerate k ls).map Prod.fst = GENLIST (Nat.add k) ls.length := by sorry

/- HOL4: ALL_DISTINCT (MAP FST (enumerate k ls)) -/
theorem ALL_DISTINCT_MAP_FST_enumerate {α : Type u} [Nonempty α]
    (k : Nat) (ls : List α) : ((enumerate k ls).map Prod.fst).Nodup := by sorry

/- HOL4: ∀ls k x.
  ALOOKUP (enumerate k ls) x =
  if k ≤ x ∧ x < LENGTH ls + k then SOME (EL (x-k) ls) else NONE -/
theorem ALOOKUP_enumerate {α : Type u} [Nonempty α] :
  ∀ (ls : List α) (k x : Nat),
  ALOOKUP (enumerate k ls) x = if k ≤ x ∧ x < ls.length + k then some (EL (x - k) ls) else none := by sorry

/- HOL4: ∀n ls. SUM (MAP LENGTH (REPLICATE n ls)) = n * LENGTH ls -/
theorem SUM_MAP_LENGTH_REPLICATE {α : Type u} [Nonempty α] :
  ∀ (n : Nat) (ls : List α), ((List.replicate n ls).map List.length).sum = n * ls.length := by sorry

/- HOL4: !n k. SUM (MAP ($+ k) (COUNT_LIST n)) = (n * (2 * k + n - 1)) DIV 2 -/
theorem SUM_MAP_COUNT_LIST : ∀ (n k : Nat), ((COUNT_LIST n).map (Nat.add k)).sum = (n * (2 * k + n - 1)) / 2 := by sorry

/- HOL4: (∀x. f x ≤ c) ⇒ (SUM (MAP f ls) ≤ LENGTH ls * c) -/
theorem SUM_MAP_BOUND {α : Type u} [Nonempty α]
    (f : α → Nat) (c : Nat) (ls : List α) : (∀ x, f x ≤ c) → (ls.map f).sum ≤ ls.length * c := by sorry

/- HOL4: k > 0 ⇒
  (SUM ls MOD k = (SUM (MAP (λn. n MOD k) ls)) MOD k) -/
theorem SUM_MOD (k : Nat) (ls : List Nat) : k > 0 → ls.sum % k = (ls.map (fun n => n % k)).sum % k := by sorry

/- HOL4: n MOD k = 0 /\ m MOD k = 0 /\ 0 < k ==> (n - m) MOD k = 0 -/
theorem MOD_SUB_LEMMA (n m k : Nat) : n % k = 0 ∧ m % k = 0 ∧ 0 < k → (n - m) % k = 0 := by sorry

/- HOL4: !n. FLAT (REPLICATE n []) = [] -/
theorem FLAT_REPLICATE_NIL {α : Type u} [Nonempty α] :
  ∀ n, (List.replicate n ([] : List α)).flatten = [] := by sorry

/- HOL4: !n x y. MEM x (REPLICATE n y) <=> x = y /\ n <> 0 -/
theorem MEM_REPLICATE_EQ {α : Type u} [Nonempty α] :
  ∀ (n : Nat) (x y : α), x ∈ List.replicate n y ↔ x = y ∧ n ≠ 0 := by sorry

/- HOL4: x ∈ FDOM f ⇔ ∃v. FLOOKUP f x = SOME v -/
theorem FDOM_FLOOKUP {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (f : fmap α β) (x : α) : x ∈ FDOM f ↔ ∃ v, FLOOKUP f x = some v := by sorry

/- HOL4: ∀ls. FLAT (MAP (λx. [f x]) ls) = MAP f ls -/
theorem FLAT_MAP_SING {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (f : α → β) : ∀ (ls : List α), (ls.map (fun x => [f x])).flatten = ls.map f := by sorry

/- HOL4: FLAT (MAP (λx. []) ls) = [] -/
theorem FLAT_MAP_NIL {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (ls : List α) : (ls.map (fun _ => ([] : List β))).flatten = [] := by sorry

/- HOL4: !x m l.
  (FLOOKUP (m |++ l) x = NONE)
  =
  ((FLOOKUP m x = NONE) ∧ (ALOOKUP l x = NONE)) -/
theorem flookup_update_list_none {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (x : α) (m : fmap α β) (l : List (α × β)),
  FLOOKUP (FUPDATE_LIST m l) x = none ↔ FLOOKUP m x = none ∧ ALOOKUP l x = none := by sorry

/- HOL4: !x m l y.
  (FLOOKUP (m |++ l) x = SOME y)
  =
  ((ALOOKUP (REVERSE l) x = SOME y) ∨
   ((ALOOKUP l x = NONE) ∧ (FLOOKUP m x = SOME y))) -/
theorem flookup_update_list_some {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (x : α) (m : fmap α β) (l : List (α × β)) (y : β),
  FLOOKUP (FUPDATE_LIST m l) x = some y ↔ ALOOKUP l.reverse x = some y ∨ (ALOOKUP l x = none ∧ FLOOKUP m x = some y) := by sorry

/- HOL4: ∀f l1 l2.
    BIJ f UNIV UNIV ⇒
    (PERM l1 l2 ⇔ PERM (MAP f l1) (MAP f l2)) -/
theorem PERM_MAP_BIJ {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (f : α → β) (l1 l2 : List α), BIJ f UNIV UNIV → (l1.Perm l2 ↔ (l1.map f).Perm (l2.map f)) := by sorry

/- HOL4: !l n. lookup n (fromList2 l) =
          if EVEN n then lookup (n DIV 2) (fromList l) else NONE -/
theorem lookup_fromList2 {α : Type u} [Nonempty α] :
  ∀ (l : List α) (n : Nat), sptree.lookup n (fromList2 l) = if EVEN n then sptree.lookup (n / 2) (sptree.fromList l) else none := by sorry

/- HOL4: ∀q. domain(fromList2 q) = set(GENLIST (λx. 2n*x) (LENGTH q)) -/
theorem domain_fromList2 {α : Type u} [Nonempty α] :
  ∀ (q : List α), sptree.domain (fromList2 q) = list.set (GENLIST (fun x => 2 * x) q.length) := by sorry

/- HOL4: UNCURRY f v = z ⇔ ∃a b. v = (a,b) ∧ f a b = z -/
theorem UNCURRY_eq_pair {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ]
    (f : α → β → γ) (v : α × β) (z : γ) : Function.uncurry f v = z ↔ ∃ a b, v = (a, b) ∧ f a b = z := by sorry

/- HOL4: $OLEAST P = SOME i ⇒ P i ∧ (∀n. n < i ⇒ ¬P n) -/
theorem OLEAST_SOME_IMP (P : Nat → Prop) (i : Nat) : While.OLEAST P = some i → P i ∧ (∀ n, n < i → ¬P n) := by sorry

/- HOL4: ∀n. EVEN (2 ** n) ⇔ n ≠ 0 -/
theorem EXP2_EVEN : ∀ (n : Nat), EVEN (2 ^ n) ↔ n ≠ 0 := by sorry

/- HOL4: ∀l. ALL_DISTINCT (FLAT l) ⇔
        (∀l0. MEM l0 l ⇒ ALL_DISTINCT l0) ∧
        (∀i j. i < j ∧ j < LENGTH l ⇒
               ∀e. MEM e (EL i l) ⇒ ¬MEM e (EL j l)) -/
theorem ALL_DISTINCT_FLAT {α : Type u} [Nonempty α] :
  ∀ (l : List (List α)), l.flatten.Nodup ↔
  (∀ l0, l0 ∈ l → l0.Nodup) ∧ (∀ i j, i < j ∧ j < l.length → ∀ e, e ∈ EL i l → e ∉ EL j l) := by sorry

/- HOL4: ∀ls. ALL_DISTINCT (FLAT ls) ⇒ EVERY ALL_DISTINCT ls -/
theorem ALL_DISTINCT_FLAT_EVERY {α : Type u} [Nonempty α] :
  ∀ (ls : List (List α)), ls.flatten.Nodup → EVERY List.Nodup ls := by sorry

/- HOL4: ALL_DISTINCT (xs ++ ys ++ zs) ==>
    ALL_DISTINCT (xs ++ ys) /\ ALL_DISTINCT (xs ++ zs) /\ ALL_DISTINCT (ys ++ zs) -/
theorem ALL_DISTINCT_APPEND_APPEND_IMP {α : Type u} [Nonempty α]
    (xs ys zs : List α) : (xs ++ ys ++ zs).Nodup → (xs ++ ys).Nodup ∧ (xs ++ zs).Nodup ∧ (ys ++ zs).Nodup := by sorry

/- HOL4: FST o (f ## g) = f o FST ∧
   SND o (f ## g) = g o SND -/
theorem o_PAIR_MAP {α : Type u} {β : Type v} {γ : Type w} {δ : Type z} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ]
    (f : α → β) (g : γ → δ) : (Prod.fst ∘ Prod.map f g) = (f ∘ Prod.fst) ∧ (Prod.snd ∘ Prod.map f g) = (g ∘ Prod.snd) := by sorry

/- HOL4: ∀l n d. any_el n l d = if n < LENGTH l then EL n l else d -/
theorem any_el_ALT {α : Type u} [Nonempty α] :
  ∀ (l : List α) (n : Nat) (d : α), any_el n l d = if n < l.length then EL n l else d := by sorry

/- HOL4: 0 < p /\ 0 < k ==> (p * k - n MOD (p * k)) MOD k = (k - n MOD k) MOD k -/
theorem MOD_MINUS (p k n : Nat) : 0 < p ∧ 0 < k → (p * k - n % (p * k)) % k = (k - n % k) % k := by sorry

/- HOL4: EL n (x :: xs) = (if n = 0 then x else EL (PRE n) xs) -/
theorem EL_CONS_IF {α : Type u} [Nonempty α]
    (n : Nat) (x : α) (xs : List α) : EL n (x :: xs) = if n = 0 then x else EL (Nat.pred n) xs := by sorry

/- HOL4: !ls n. (DROP n ls = []) ==> (n >= LENGTH ls) -/
theorem DROP_EMPTY {α : Type u} [Nonempty α] :
  ∀ (ls : List α) (n : Nat), ls.drop n = [] → n ≥ ls.length := by sorry

/- HOL4: !ls. OPT_MMAP f (MAP g ls) = OPT_MMAP (f o g) ls -/
theorem OPT_MMAP_MAP_o {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ]
    (f : β → Option γ) (g : α → β) : ∀ (ls : List α), OPT_MMAP f (ls.map g) = OPT_MMAP (f ∘ g) ls := by sorry

/- HOL4: OPT_MMAP SOME ls = SOME ls -/
theorem OPT_MMAP_SOME {α : Type u} [Nonempty α]
    (ls : List α) : OPT_MMAP some ls = some ls := by sorry

/- HOL4: !l1 l2 f f'.
     (l1 = l2) /\
     (!x. MEM x l2 ==> (f x = f' x))
     ==> (OPT_MMAP f l1 = OPT_MMAP f' l2) -/
theorem OPT_MMAP_CONG {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (l1 l2 : List α) (f f' : α → Option β),
  l1 = l2 ∧ (∀ x, x ∈ l2 → f x = f' x) → OPT_MMAP f l1 = OPT_MMAP f' l2 := by sorry

/- HOL4: !l1 l2. (MAP f1 l1 = MAP f2 l2) ==> (OPT_MMAP f1 l1 = OPT_MMAP f2 l2) -/
theorem IMP_OPT_MMAP_EQ {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ]
    (f1 : α → Option γ) (f2 : β → Option γ) : ∀ (l1 : List α) (l2 : List β), l1.map f1 = l2.map f2 → OPT_MMAP f1 l1 = OPT_MMAP f2 l2 := by sorry

/- HOL4: DISJOINT (set []) s /\
    (DISJOINT (set (x::xs)) s <=> ~(x IN s) /\ DISJOINT (set xs) s) -/
theorem DISJOINT_set_simp {α : Type u} [Nonempty α]
    (s : Set α) (x : α) (xs : List α) : DISJOINT (list.set ([] : List α)) s ∧ (DISJOINT (list.set (x :: xs)) s ↔ x ∉ s ∧ DISJOINT (list.set xs) s) := by sorry

/- HOL4: DISJOINT b c ⇒ DISJOINT (a ∩ b) (a ∩ c) -/
theorem DISJOINT_INTER {α : Type u} [Nonempty α]
    (a b c : Set α) : DISJOINT b c → DISJOINT (INTER a b) (INTER a c) := by sorry

/- HOL4: (∃v. ALOOKUP alist k = SOME v) ⇔ (∃v. MEM (k,v) alist) -/
theorem ALOOKUP_EXISTS_IFF {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (alist : List (α × β)) (k : α) : (∃ v, ALOOKUP alist k = some v) ↔ ∃ v, (k, v) ∈ alist := by sorry

/- HOL4: ∀m n e1 e2 l.
    m ≠ n ⇒
    LUPDATE e1 m (LUPDATE e2 n l) = LUPDATE e2 n (LUPDATE e1 m l) -/
theorem LUPDATE_commutes {α : Type u} [Nonempty α] :
  ∀ (m n : Nat) (e1 e2 : α) (l : List α), m ≠ n → LUPDATE e1 m (LUPDATE e2 n l) = LUPDATE e2 n (LUPDATE e1 m l) := by sorry

/- HOL4: !xs n ys x.
      LUPDATE x n (xs ++ ys) =
      if n < LENGTH xs then LUPDATE x n xs ++ ys
                       else xs ++ LUPDATE x (n - LENGTH xs) ys -/
theorem LUPDATE_APPEND {α : Type u} [Nonempty α] :
  ∀ (xs : List α) (n : Nat) (ys : List α) (x : α),
  LUPDATE x n (xs ++ ys) = if n < xs.length then LUPDATE x n xs ++ ys else xs ++ LUPDATE x (n - xs.length) ys := by sorry

/- HOL4: ∀l1 l2. LENGTH l1 = LENGTH l2 ∧
   (∀n. n < LENGTH l1 ∧ (P (EL n l1) ∨ P (EL n l2)) ⇒ (EL n l1 = EL n l2))
   ⇒
   FILTER P l1 = FILTER P l2 -/
theorem FILTER_EL_EQ {α : Type u} [Nonempty α]
    (P : α → Prop) : ∀ (l1 l2 : List α),
  l1.length = l2.length ∧ (∀ n, n < l1.length ∧ (P (EL n l1) ∨ P (EL n l2)) → EL n l1 = EL n l2) → FILTER P l1 = FILTER P l2 := by sorry

/- HOL4: ∀n. n < LENGTH ls ⇒ FST (EL n (AFUPDKEY k f ls)) = FST (EL n ls) -/
theorem FST_EL_AFUPDKEY {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (ls : List (α × β)) (k : α) (f : β → β) :
  ∀ n, n < ls.length → (EL n (AFUPDKEY k f ls)).1 = (EL n ls).1 := by sorry

/- HOL4: ∀n. n < LENGTH ls ∧ FST (EL n ls) ≠ k ⇒ EL n (AFUPDKEY k f ls) = EL n ls -/
theorem EL_AFUPDKEY_unchanged {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (ls : List (α × β)) (k : α) (f : β → β) :
  ∀ n, n < ls.length ∧ (EL n ls).1 ≠ k → EL n (AFUPDKEY k f ls) = EL n ls := by sorry

/- HOL4: ∀l1 l2 x.
      findi x (l1 ++ l2) =
        let n0 = findi x l1
        in
          if n0 = LENGTH l1 then n0 + findi x l2
          else n0 -/
theorem findi_APPEND {α : Type u} [Nonempty α] :
  ∀ (l1 l2 : List α) (x : α),
  (find_index x (l1 ++ l2) 0).getD (l1 ++ l2).length =
  let n0 := (find_index x l1 0).getD l1.length
  if n0 = l1.length then n0 + (find_index x l2 0).getD l2.length else n0 := by sorry

/- HOL4: ¬MEM e l ⇔ findi e l = LENGTH l -/
theorem NOT_MEM_findi_IFF {α : Type u} [Nonempty α]
    (e : α) (l : List α) : e ∉ l ↔ (find_index e l 0).getD l.length = l.length := by sorry

/- HOL4: ¬MEM e l ⇒ findi e l = LENGTH l -/
theorem NOT_MEM_findi {α : Type u} [Nonempty α]
    (e : α) (l : List α) : e ∉ l → (find_index e l 0).getD l.length = l.length := by sorry

/- HOL4: (ORD c = 0 ⇔ c = CHR 0) ∧ (0 = ORD c ⇔ c = CHR 0) -/
theorem ORD_eq_0 (c : string.char) : (string.ORD c = 0 ↔ c = string.CHR 0) ∧ (0 = string.ORD c ↔ c = string.CHR 0) := by sorry

/- HOL4: 0 < LENGTH l ⇒ HD (LUPDATE x p l) = if p = 0 then x else HD l -/
theorem HD_LUPDATE {α : Type u} [Nonempty α]
    (l : List α) (x : α) (p : Nat) : 0 < l.length → HD (LUPDATE x p l) = if p = 0 then x else HD l := by sorry

/- HOL4: !n x m l. n ≤ m ⇒ DROP n (LUPDATE x m l) = LUPDATE x (m - n) (DROP n l) -/
theorem DROP_LUPDATE {α : Type u} [Nonempty α] :
  ∀ (n : Nat) (x : α) (m : Nat) (l : List α), n ≤ m → (LUPDATE x m l).drop n = LUPDATE x (m - n) (l.drop n) := by sorry

/- HOL4: ∀w. w2n w < 256 -/
theorem w2n_lt_256 : ∀ (w : BitVec 8), w.toNat < 256 := by sorry

/- HOL4: (CHR o w2n o (n2w:num->word8) o ORD) = I -/
theorem CHR_w2n_n2w_ORD : (string.CHR ∘ BitVec.toNat ∘ BitVec.ofNat 8 ∘ string.ORD) = id := by sorry

/- HOL4: ((n2w:num->word8) o ORD o CHR o w2n) = I -/
theorem n2w_ORD_CHR_w2n : (BitVec.ofNat 8 ∘ string.ORD ∘ string.CHR ∘ (BitVec.toNat : BitVec 8 → Nat)) = id := by sorry

/- HOL4: !c. CHR(w2n((n2w:num->word8)(ORD c))) = c -/
theorem CHR_w2n_n2w_ORD_simp : ∀ (c : string.char), string.CHR (BitVec.ofNat 8 (string.ORD c)).toNat = c := by sorry

/- HOL4: !w. n2w(ORD(CHR(w2n w))) = (w:word8) -/
theorem n2w_ORD_CHR_w2n_simp : ∀ (w : BitVec 8), BitVec.ofNat 8 (string.ORD (string.CHR w.toNat)) = w := by sorry

/- HOL4: !ws1 ws2:word8 list.
      MAP (CHR ∘ w2n) ws1 = MAP (CHR ∘ w2n) ws2 <=> ws1 = ws2 -/
theorem MAP_CHR_w2n_11 : ∀ (ws1 ws2 : List (BitVec 8)), ws1.map (string.CHR ∘ BitVec.toNat) = ws2.map (string.CHR ∘ BitVec.toNat) ↔ ws1 = ws2 := by sorry

/- HOL4: MAP (K x) ls = REPLICATE (LENGTH ls) x -/
theorem MAP_K_REPLICATE {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (x : α) (ls : List β) : ls.map (Function.const β x) = List.replicate ls.length x := by sorry

/- HOL4: !a n. a << n = shift_left a n -/
theorem shift_left_rwt {w : Nat} (_ : 0 < w) : ∀ (a : BitVec w) (n : Nat), (a <<< n) = shift_left a n := by sorry

/- HOL4: !a n. a >>> n = shift_right a n -/
theorem shift_right_rwt {w : Nat} (_ : 0 < w) : ∀ (a : BitVec w) (n : Nat), (a >>> n) = shift_right a n := by sorry

/- HOL4: !a n. a >> n = arith_shift_right a n -/
theorem arith_shift_right_rwt {w : Nat} (_ : 0 < w) : ∀ (a : BitVec w) (n : Nat), a.sshiftRight n = arith_shift_right a n := by sorry

/- HOL4: !a n. word_ror a n = any_word64_ror a n -/
theorem word_ror_eq_any_word64_ror : ∀ (a : BitVec 64) (n : Nat), a.rotateRight n = any_word64_ror a n := by sorry

/- HOL4: ∀x ls. x < LENGTH ls ⇒ TL (DROP x ls) = DROP (SUC x) ls -/
theorem TL_DROP_SUC {α : Type u} [Nonempty α] :
  ∀ (x : Nat) (ls : List α), x < ls.length → (ls.drop x).tail = ls.drop (Nat.succ x) := by sorry

/- HOL4: !xs n y ys. DROP n xs = y::ys ==> n < LENGTH xs -/
theorem DROP_IMP_LESS_LENGTH {α : Type u} [Nonempty α] :
  ∀ (xs : List α) (n : Nat) (y : α) (ys : List α), xs.drop n = y :: ys → n < xs.length := by sorry

/- HOL4: !xs n y ys. DROP n xs = y::ys ==> DROP (SUC n) xs = ys -/
theorem DROP_EQ_CONS_IMP_DROP_SUC {α : Type u} [Nonempty α] :
  ∀ (xs : List α) (n : Nat) (y : α) (ys : List α), xs.drop n = y :: ys → xs.drop (Nat.succ n) = ys := by sorry

/- HOL4: !xs n h t. DROP n xs = h::t ==> (EL n xs = h) -/
theorem DROP_IMP_EL {α : Type u} [Nonempty α] :
  ∀ (xs : List α) (n : Nat) (h : α) (t : List α), xs.drop n = h :: t → EL n xs = h := by sorry

/- HOL4: ∀ls. LENGTH (FIELDS P ls) = LENGTH (FILTER P ls) + 1 -/
theorem LENGTH_FIELDS (P : string.char → Prop) : ∀ (ls : string.string), (string.FIELDS P ls).length = (FILTER P ls).length + 1 := by sorry

/- HOL4: FIELDS P ls ≠ [] -/
theorem FIELDS_NEQ_NIL (P : string.char → Prop) (ls : string.string) : string.FIELDS P ls ≠ [] := by sorry

/- HOL4: ∀ls l1 l2.
   FIELDS P ls = l1::l2 ⇒
   LENGTH l1 < LENGTH ls ⇒
   FIELDS P (DROP (SUC (LENGTH l1)) ls) = l2 ∧
   (∃c. l1 ++ [c] ≼ ls ∧ P c) -/
theorem FIELDS_next (P : string.char → Prop) : ∀ (ls l1 : string.string) (l2 : List string.string),
  string.FIELDS P ls = l1 :: l2 → l1.length < ls.length →
  string.FIELDS P (ls.drop (Nat.succ l1.length)) = l2 ∧ (∃ c, (l1 ++ [c]).IsPrefix ls ∧ P c) := by sorry

/- HOL4: ∀P ls l1 l2.
   FIELDS P ls = l1::l2 ∧ LENGTH ls ≤ LENGTH l1 ⇒
   l1 = ls ∧ l2 = [] -/
theorem FIELDS_full : ∀ (P : string.char → Prop) (ls l1 : string.string) (l2 : List string.string),
  string.FIELDS P ls = l1 :: l2 ∧ ls.length ≤ l1.length → l1 = ls ∧ l2 = [] := by sorry

/- HOL4: ∀P' ls P.
    (∀x. P' x ⇒ P x) ⇒
     FLAT (MAP (TOKENS P) (FIELDS P' ls)) =
     TOKENS P ls -/
theorem FLAT_MAP_TOKENS_FIELDS : ∀ (P' : string.char → Prop) (ls : string.string) (P : string.char → Prop),
  (∀ x, P' x → P x) → ((string.FIELDS P' ls).map (string.TOKENS P)).flatten = string.TOKENS P ls := by sorry

/- HOL4: splitlines ls = ln::lns ⇒
   splitlines (DROP (SUC (LENGTH ln)) ls) = lns ∧
   ln ≼ ls ∧ (LENGTH ln < LENGTH ls ⇒ ln ++ "\n" ≼ ls) -/
theorem splitlines_next (ls ln : string.string) (lns : List string.string) : splitlines ls = ln :: lns →
  splitlines (ls.drop (Nat.succ ln.length)) = lns ∧ ln.IsPrefix ls ∧ (ln.length < ls.length → (ln ++ [10]).IsPrefix ls) := by sorry

/- HOL4: splitlines "" = [] -/
theorem splitlines_nil : splitlines [] = [] := by sorry

/- HOL4: splitlines ls = [] ⇔ (ls = []) -/
theorem splitlines_eq_nil (ls : string.string) : splitlines ls = [] ↔ ls = [] := by sorry

/- HOL4: splitlines ls = ln::lns ⇒ FST (SPLITP ($= #"\n") ls) = ln -/
theorem splitlines_CONS_FST_SPLITP (ls ln : string.string) (lns : List string.string) : splitlines ls = ln :: lns → (SPLITP (fun c => (10 : UInt8) = c) ls).1 = ln := by sorry

/- HOL4: !R f. irreflexive R ==> irreflexive (inv_image R f) -/
theorem irreflexive_inv_image {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (R : α → α → Prop) (f : β → α), relation.irreflexive R → relation.irreflexive (relation.inv_image R f) := by sorry

/- HOL4: !R f. trichotomous R /\ (INJ f UNIV UNIV) ==> trichotomous (inv_image R f) -/
theorem trichotomous_inv_image {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (R : α → α → Prop) (f : β → α),
  relation.trichotomous R ∧ INJ f UNIV UNIV → relation.trichotomous (relation.inv_image R f) := by sorry

/- HOL4: MEM x (REPLICATE n y) ==> x = y -/
theorem MEM_REPLICATE_IMP {α : Type u} [Nonempty α]
    (x y : α) (n : Nat) : x ∈ List.replicate n y → x = y := by sorry

/- HOL4: $+ 0n = I -/
theorem plus_0_I : Nat.add 0 = id := by sorry

/- HOL4: SUM (COUNT_LIST n) = n * (n − 1) DIV 2 -/
theorem SUM_COUNT_LIST (n : Nat) : (COUNT_LIST n).sum = n * (n - 1) / 2 := by sorry

/- HOL4: OPTION_MAP I x = x -/
theorem OPTION_MAP_I {α : Type u} [Nonempty α]
    (x : Option α) : OPTION_MAP id x = x := by sorry

/- HOL4: (∀x y. f x = f y ⇒ x = y)
   ⇒ ∀o1 o2.
     OPTION_MAP f o1 = OPTION_MAP f o2 ⇒ o1 = o2 -/
theorem OPTION_MAP_INJ {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (f : α → β) : (∀ x y, f x = f y → x = y) → ∀ o1 o2, OPTION_MAP f o1 = OPTION_MAP f o2 → o1 = o2 := by sorry

/- HOL4: !f d opt.
    f d = d ==>
    the d (OPTION_MAP f opt) = f (the d opt) -/
theorem the_OPTION_MAP {α : Type u} [Nonempty α] :
  ∀ (f : α → α) (d : α) (opt : Option α), f d = d → the d (OPTION_MAP f opt) = f (the d opt) := by sorry

/- HOL4: ∀j k ls len.
    len = LENGTH ls ∧ k ≤ j ⇒
    TAKE (k * len) (FLAT (REPLICATE j ls)) = FLAT (REPLICATE k ls) -/
theorem TAKE_FLAT_REPLICATE_LEQ {α : Type u} [Nonempty α] :
  ∀ (j k : Nat) (ls : List α) (len : Nat),
  len = ls.length ∧ k ≤ j → (List.replicate j ls).flatten.take (k * len) = (List.replicate k ls).flatten := by sorry

/- HOL4: ∀x y. 0 < x ∧ MOD_2EXP x y = 0 ⇒ EVEN y -/
theorem MOD_2EXP_0_EVEN : ∀ (x y : Nat), 0 < x ∧ bit.MOD_2EXP x y = 0 → EVEN y := by sorry

/- HOL4: k MOD d = 0 /\ n < d ==> (k + n) MOD d = n -/
theorem ADD_MOD_EQ_LEMMA (k d n : Nat) : k % d = 0 ∧ n < d → (k + n) % d = n := by sorry

/- HOL4: !f s t x y. BIJ f s t /\ ~(x IN s) /\ ~(y IN t) ==>
    BIJ ((x =+ y) f) (x INSERT s) (y INSERT t) -/
theorem BIJ_UPDATE {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (f : α → β) (s : Set α) (t : Set β) (x : α) (y : β),
  BIJ f s t ∧ x ∉ s ∧ y ∉ t → BIJ (combin.UPDATE x y f) (INSERT x s) (INSERT y t) := by sorry

/- HOL4: INJ f s t /\ ~(x IN s) /\ ~(y IN t) ==>
    INJ ((x =+ y) f) (x INSERT s) (y INSERT t) -/
theorem INJ_UPDATE {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (f : α → β) (s : Set α) (t : Set β) (x : α) (y : β) :
  INJ f s t ∧ x ∉ s ∧ y ∉ t → INJ (combin.UPDATE x y f) (INSERT x s) (INSERT y t) := by sorry

/- HOL4: subspt t1 t2 ==> domain t1 SUBSET domain t2 -/
theorem subspt_domain_SUBSET {α : Type u} [Nonempty α]
    (t1 t2 : sptree.spt α) : sptree.subspt t1 t2 → SUBSET (sptree.domain t1) (sptree.domain t2) := by sorry

/- HOL4: !P i l. EVERY ($~ ∘ P) (TAKE i l) ==>
  P (EL i l) ==>
  SPLITP P l = (TAKE i l, DROP i l) -/
theorem SPLITP_TAKE_DROP {α : Type u} [Nonempty α] :
  ∀ (P : α → Prop) (i : Nat) (l : List α),
  EVERY (fun x => ¬ P x) (l.take i) → P (EL i l) → SPLITP P l = (l.take i, l.drop i) := by sorry

/- HOL4: ll ≼ (DROP n ls) ∧ n < LENGTH ls ∧ (nlll = n + LENGTH ll) ⇒
   (TAKE n ls ++ ll ++ DROP nlll ls = ls) -/
theorem TAKE_DROP_SUBLIST {α : Type u} [Nonempty α]
    (ls ll : List α) (n nlll : Nat) :
  ll.IsPrefix (ls.drop n) ∧ n < ls.length ∧ nlll = n + ll.length → ls.take n ++ ll ++ ls.drop nlll = ls := by sorry

/- HOL4: !(x:'a option) y z. (OPTION_CHOICE x y = SOME z) <=>
                       ((x = SOME z) \/ ((x = NONE) /\ (y = SOME z))) -/
theorem OPTION_CHOICE_EQUALS_OPTION {α : Type u} [Nonempty α] :
  ∀ (x y : Option α) (z : α), OPTION_CHOICE x y = some z ↔ x = some z ∨ (x = none ∧ y = some z) := by sorry

/- HOL4: ((OPTION_IGNORE_BIND m1 m2 = NONE ⇔ m1 = NONE ∨ m2 = NONE) ∧
   (OPTION_IGNORE_BIND m1 m2 = SOME y ⇔ ∃x. m1 = SOME x ∧ m2 = SOME y)) ∧
  ((OPTION_BIND p f = NONE ⇔ p = NONE ∨ ∃x. p = SOME x ∧ f x = NONE) ∧
   (OPTION_BIND p f = SOME y ⇔ ∃x. p = SOME x ∧ f x = SOME y)) ∧
  ∀x y z. OPTION_CHOICE x y = SOME z ⇔ x = SOME z ∨ x = NONE ∧ y = SOME z -/
theorem option_eq_some {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (m1 p : Option α) (m2 : Option β) (f : α → Option β) (y : β) :
  ((OPTION_IGNORE_BIND m1 m2 = none ↔ m1 = none ∨ m2 = none) ∧
  (OPTION_IGNORE_BIND m1 m2 = some y ↔ ∃ x, m1 = some x ∧ m2 = some y)) ∧
  ((p.bind f = none ↔ p = none ∨ ∃ x, p = some x ∧ f x = none) ∧
  (p.bind f = some y ↔ ∃ x, p = some x ∧ f x = some y)) ∧
  ∀ (x y : Option α) (z : α), OPTION_CHOICE x y = some z ↔ x = some z ∨ x = none ∧ y = some z := by sorry

/- HOL4: ALL_DISTINCT (MAP FST ls) ⇒ alist_to_fmap (REVERSE ls) = alist_to_fmap ls -/
theorem ALL_DISTINCT_alist_to_fmap_REVERSE {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (ls : List (α × β)) : (ls.map Prod.fst).Nodup → alist_to_fmap ls.reverse = alist_to_fmap ls := by sorry

/- HOL4: ∀ls fm. fm |++ ls = alist_to_fmap (REVERSE ls) ⊌ fm -/
theorem FUPDATE_LIST_alist_to_fmap {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (ls : List (α × β)) (fm : fmap α β), FUPDATE_LIST fm ls = FUNION (alist_to_fmap ls.reverse) fm := by sorry

/- HOL4: ALL_DISTINCT (MAP FST ls) /\
   DISJOINT (FDOM f) (set(MAP FST ls)) ==>
   f |++ ls = FUNION f (alist_to_fmap ls) -/
theorem DISTINCT_FUPDATE_LIST_UNION {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (ls : List (α × β)) (f : fmap α β) :
  (ls.map Prod.fst).Nodup ∧ DISJOINT (FDOM f) (list.set (ls.map Prod.fst)) → FUPDATE_LIST f ls = FUNION f (alist_to_fmap ls) := by sorry

/- HOL4: !P m s.
  FEVERY P m ⇒ FEVERY P (DRESTRICT m s) -/
theorem fevery_to_drestrict {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (P : α × β → Prop) (m : fmap α β) (s : Set α), FEVERY P m → FEVERY P (DRESTRICT m s) := by sorry

/- HOL4: ∀f ls c. (∀x. f x = c) ⇒ SUM (MAP f ls) = LENGTH ls * c -/
theorem SUM_MAP_K {α : Type u} [Nonempty α] :
  ∀ (f : α → Nat) (ls : List α) (c : Nat), (∀ x, f x = c) → (ls.map f).sum = ls.length * c := by sorry

/- HOL4: EVERY ($~ o P) ls ==> TOKENS P ls = if NULL ls then [] else [ls] -/
theorem TOKENS_unchanged (P : string.char → Prop) (ls : string.string) : EVERY (fun x => ¬P x) ls → string.TOKENS P ls = if ls.isEmpty then [] else [ls] := by sorry

/- HOL4: ∀n l.insert_atI [] n l = l -/
theorem insert_atI_NIL {α : Type u} [Nonempty α] :
  ∀ (n : Nat) (l : List α), insert_atI [] n l = l := by sorry

/- HOL4: ∀n l h t.
     n + LENGTH t < LENGTH l ==>
     insert_atI (h::t) n l = LUPDATE h n (insert_atI t (n + 1) l) -/
theorem insert_atI_CONS {α : Type u} [Nonempty α] :
  ∀ (n : Nat) (l : List α) (h : α) (t : List α),
  n + t.length < l.length → insert_atI (h :: t) n l = LUPDATE h n (insert_atI t (n + 1) l) := by sorry

/- HOL4: p + LENGTH l1 <= LENGTH l2 ⇒ LENGTH (insert_atI l1 p l2) = LENGTH l2 -/
theorem LENGTH_insert_atI {α : Type u} [Nonempty α]
    (p : Nat) (l1 l2 : List α) : p + l1.length ≤ l2.length → (insert_atI l1 p l2).length = l2.length := by sorry

/- HOL4: insert_atI l1 (LENGTH l2) l2 = l2 ++ l1 -/
theorem insert_atI_end {α : Type u} [Nonempty α]
    (l1 l2 : List α) : insert_atI l1 l2.length l2 = l2 ++ l1 := by sorry

/- HOL4: pos2 = pos1 + LENGTH c1 ==>
    insert_atI c2 pos2 (insert_atI c1 pos1 l) = insert_atI (c1 ++ c2) pos1 l -/
theorem insert_atI_insert_atI {α : Type u} [Nonempty α]
    (pos1 pos2 : Nat) (c1 c2 l : List α) :
  pos2 = pos1 + c1.length → insert_atI c2 pos2 (insert_atI c1 pos1 l) = insert_atI (c1 ++ c2) pos1 l := by sorry

/- HOL4: !xs k. k <= LENGTH xs ==> ?ys1 ys2. (xs = ys1 ++ ys2) /\ (LENGTH ys1 = k) -/
theorem LESS_EQ_LENGTH {α : Type u} [Nonempty α] :
  ∀ (xs : List α) (k : Nat), k ≤ xs.length → ∃ ys1 ys2, xs = ys1 ++ ys2 ∧ ys1.length = k := by sorry

/- HOL4: !xs k. k < LENGTH xs ==>
           ?ys1 y ys2. (xs = ys1 ++ y::ys2) /\ (LENGTH ys1 = k) -/
theorem LESS_LENGTH {α : Type u} [Nonempty α] :
  ∀ (xs : List α) (k : Nat), k < xs.length → ∃ ys1 y ys2, xs = ys1 ++ y :: ys2 ∧ ys1.length = k := by sorry

/- HOL4: x ∈ EVEN ⇔ EVEN x -/
theorem IN_EVEN (x : Nat) : x ∈ (EVEN : Set Nat) ↔ EVEN x := by sorry

/- HOL4: FOLDL OPTION_CHOICE x ls = SOME y ⇒ MEM (SOME y) (x::ls) -/
theorem FOLDL_OPTION_CHOICE_EQ_SOME_IMP_MEM {α : Type u} [Nonempty α]
    (x : Option α) (ls : List (Option α)) (y : α) : ls.foldl OPTION_CHOICE x = some y → some y ∈ x :: ls := by sorry

/- HOL4: ∀ls b0.
   BAG_ALL_DISTINCT (FOLDR BAG_UNION b0 ls) ⇔
   BAG_ALL_DISTINCT b0 ∧
   (∀n. n < LENGTH ls ⇒
        BAG_DISJOINT (EL n ls) b0 ∧ BAG_ALL_DISTINCT (EL n ls) ∧
        (∀m. m < n ⇒ BAG_DISJOINT (EL n ls) (EL m ls))) -/
theorem BAG_ALL_DISTINCT_FOLDR_BAG_UNION {α : Type u} [Nonempty α] :
  ∀ (ls : List (bag.bag α)) (b0 : bag.bag α),
  bag.BAG_ALL_DISTINCT (ls.foldr bag.BAG_UNION b0) ↔ bag.BAG_ALL_DISTINCT b0 ∧
  (∀ n, n < ls.length → bag.BAG_DISJOINT (EL n ls) b0 ∧ bag.BAG_ALL_DISTINCT (EL n ls) ∧
  (∀ m, m < n → bag.BAG_DISJOINT (EL n ls) (EL m ls))) := by sorry

/- HOL4: ∀ls. is_subseq ls ls -/
theorem is_subseq_refl {α : Type u} [Nonempty α] :
  ∀ (ls : List α), is_subseq ls ls := by sorry

/- HOL4: is_subseq [] ls ⇔ ls = [] -/
theorem is_subseq_nil {α : Type u} [Nonempty α]
    (ls : List α) : is_subseq [] ls ↔ ls = [] := by sorry

/- HOL4: ∀l1 l2 x. is_subseq l1 l2 ⇒ is_subseq (x::l1) l2 -/
theorem is_subseq_cons {α : Type u} [Nonempty α] :
  ∀ (l1 l2 : List α) (x : α), is_subseq l1 l2 → is_subseq (x :: l1) l2 := by sorry

/- HOL4: !P xs ys.
      LIST_REL P xs ys /\ (xs <> [] \/ ys <> []) ==> P (LAST xs) (LAST ys) -/
theorem LIST_REL_IMP_LAST {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (P : α → β → Prop) (xs : List α) (ys : List β),
  LIST_REL P xs ys ∧ (xs ≠ [] ∨ ys ≠ []) → P (LAST xs) (LAST ys) := by sorry

/- HOL4: EVEN (make_even x) -/
theorem EVEN_make_even (x : Nat) : EVEN (make_even x) := by sorry

/- HOL4: (v2w [F] : word32) = 0w -/
theorem v2w_32_F : (bitstring.v2w [false] : BitVec 32) = 0 := by sorry

/- HOL4: (v2w [T] : word32) = 1w -/
theorem v2w_32_T : (bitstring.v2w [true] : BitVec 32) = 1 := by sorry

/- HOL4: v2w [b] = if b then 1w else 0w -/
theorem v2w_sing {w : Nat} (_ : 0 < w) (b : Bool) : (bitstring.v2w [b] : BitVec w) = if b then 1 else 0 := by sorry

/- HOL4: FOLDR (λx. f) x ls = FUNPOW f (LENGTH ls) x -/
theorem FOLDR_FUNPOW {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (f : α → α) (x : α) (ls : List β) : ls.foldr (fun _ => f) x = combin.FUNPOW f ls.length x := by sorry

/- HOL4: transitive P ∧ reflexive P ⇒
   ∀n x.  (∀j. j < n ⇒ P (FUNPOW f j x) (f (FUNPOW f j x))) ⇒
     P x (FUNPOW f n x) -/
theorem FUNPOW_refl_trans_chain {α : Type u} [Nonempty α]
    (P : α → α → Prop) (f : α → α) : relation.transitive P ∧ relation.reflexive P →
  ∀ (n : Nat) (x : α), (∀ j, j < n → P (combin.FUNPOW f j x) (f (combin.FUNPOW f j x))) → P x (combin.FUNPOW f n x) := by sorry

/- HOL4: byte_align a ∈ dm ∧
   (dm = { w | low <=+ w ∧ w <+ hi }) ∧
   byte_aligned low ∧ byte_aligned hi ⇒
   a ∈ dm -/
theorem byte_align_IN_IMP_IN_range {w : Nat} (_ : 0 < w) (a low hi : BitVec w) (dm : Set (BitVec w)) :
  alignment.byte_align a ∈ dm ∧ dm = (fun x => words.word_ls low x ∧ words.word_lo x hi) ∧
  alignment.byte_aligned low ∧ alignment.byte_aligned hi → a ∈ dm := by sorry

/- HOL4: ∀m l k. 0 < m ∧ 0 < l ⇒ (m * k) DIV (m * l) = k DIV l -/
theorem MULT_DIV_MULT : ∀ (m l k : Nat), 0 < m ∧ 0 < l → (m * k) / (m * l) = k / l := by sorry

/- HOL4: m <> 0 /\ d < k ==> m * (d DIV m) < k -/
theorem IMP_MULT_DIV_LESS (m d k : Nat) : m ≠ 0 ∧ d < k → m * (d / m) < k := by sorry

/- HOL4: n MOD k = 0 /\ m MOD k = 0 /\ n < m /\ 0 < k ==> n DIV k < m DIV k -/
theorem DIV_LESS_DIV (n m k : Nat) : n % k = 0 ∧ m % k = 0 ∧ n < m ∧ 0 < k → n / k < m / k := by sorry

/- HOL4: ∀R x tr.
     steps_rel R x tr ⇒
     LRC (λx y. ∃i. R x i y)
       (FRONT(x::(MAP SND tr))) x (LAST (x::(MAP SND tr))) -/
theorem steps_rel_LRC {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (R : α → β → α → Prop) (x : α) (tr : List (β × α)),
  steps_rel R x tr → LRC (fun x y => ∃ i, R x i y) (FRONT (x :: tr.map Prod.snd)) x (LAST (x :: tr.map Prod.snd)) := by sorry

/- HOL4: ∀f x ls. LAST (x::(MAP SND (steps f x ls))) = FOLDL f x ls -/
theorem LAST_MAP_SND_steps_FOLDL {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (f : α → β → α) (x : α) (ls : List β),
  LAST (x :: (steps f x ls).map Prod.snd) = ls.foldl f x := by sorry

/- HOL4: x ∈ all_words base n ⇔ (∃i. i < n ∧ x = base + n2w i) -/
theorem IN_all_words {w : Nat} (_ : 0 < w) (x base : BitVec w) (n : Nat) : x ∈ all_words base n ↔ ∃ i, i < n ∧ x = base + BitVec.ofNat w i := by sorry

/- HOL4: ∀p n m ba.
   (read_bytearray p n m = SOME ba) ⇒
   ∀k. k ∈ all_words p n ⇒ IS_SOME (m k) -/
theorem read_bytearray_IMP_mem_SOME {α : Type u} [Nonempty α]
    {w : Nat} (_ : 0 < w) : ∀ (p : BitVec w) (n : Nat) (m : BitVec w → Option α) (ba : List α),
  (GENLIST (fun i => p + BitVec.ofNat w i) n).mapM m = some ba → ∀ k, k ∈ all_words p n → (m k).isSome = true := by sorry

/- HOL4: ∀ptr len.
   IS_SOME (read_bytearray ptr len (m:'a word -> 'b option)) ∧
   (∀x. IS_SOME (m x) ⇒ w2n x < dimword(:'a) - 1) ∧
   w2n ptr < dimword (:'a)
   ⇒
   w2n ptr + len < dimword(:'a) -/
theorem read_bytearray_no_wrap {α : Type u} [Nonempty α]
    {w : Nat} (_ : 0 < w) (m : BitVec w → Option α) : ∀ (ptr : BitVec w) (len : Nat),
  ((GENLIST (fun i => ptr + BitVec.ofNat w i) len).mapM m).isSome = true ∧
  (∀ x, (m x).isSome = true → x.toNat < words.dimword w - 1) ∧ ptr.toNat < words.dimword w → ptr.toNat + len < words.dimword w := by sorry

/- HOL4: ∀a bs.
    (m1 k = m2 k) ⇒
    (asm_write_bytearray a bs m1 k = asm_write_bytearray a bs m2 k) -/
theorem mem_eq_imp_asm_write_bytearray_eq {w : Nat} (_ : 0 < w) (m1 m2 : BitVec w → BitVec 8) (k : BitVec w) :
  ∀ (a : BitVec w) (bs : List (BitVec 8)), m1 k = m2 k → asm_write_bytearray a bs m1 k = asm_write_bytearray a bs m2 k := by sorry

/- HOL4: ∀a bs m z. (x <+ a ∨ a + n2w (LENGTH bs) <=+ x) ∧
    (w2n a + LENGTH bs < dimword(:'a)) ∧ (z = m x)
  ⇒ (asm_write_bytearray (a:'a word) bs m x = z) -/
theorem asm_write_bytearray_unchanged {w : Nat} (_ : 0 < w) (x : BitVec w) : ∀ (a : BitVec w) (bs : List (BitVec 8)) (m : BitVec w → BitVec 8) (z : BitVec 8),
  (words.word_lo x a ∨ words.word_ls (a + BitVec.ofNat w bs.length) x) ∧ a.toNat + bs.length < words.dimword w ∧ z = m x → asm_write_bytearray a bs m x = z := by sorry

/- HOL4: ∀a bs m.
    (∀j. j < LENGTH bs ⇒ (m (a + n2w j) = EL j bs))
  ⇒ (asm_write_bytearray (a:'a word) bs m x = m x) -/
theorem asm_write_bytearray_id {w : Nat} (_ : 0 < w) (x : BitVec w) : ∀ (a : BitVec w) (bs : List (BitVec 8)) (m : BitVec w → BitVec 8),
  (∀ j, j < bs.length → m (a + BitVec.ofNat w j) = EL j bs) → asm_write_bytearray a bs m x = m x := by sorry

/- HOL4: ∀a bs m z.
      (z = m x) /\ ~(x IN { a + n2w k | k < LENGTH bs }) ==>
      (asm_write_bytearray a bs m x = z) -/
theorem asm_write_bytearray_unchanged_alt {w : Nat} (_ : 0 < w) (x : BitVec w) : ∀ (a : BitVec w) (bs : List (BitVec 8)) (m : BitVec w → BitVec 8) (z : BitVec 8),
  z = m x ∧ x ∉ (fun p => ∃ k, k < bs.length ∧ p = a + BitVec.ofNat w k : Set (BitVec w)) → asm_write_bytearray a bs m x = z := by sorry

/- HOL4: ∀a bs m z x.
    ~(x ∈ all_words a (LENGTH bs)) ∧ (z = m x) ⇒
    (asm_write_bytearray (a:'a word) bs m x = z) -/
theorem asm_write_bytearray_unchanged_all_words {w : Nat} (_ : 0 < w) : ∀ (a : BitVec w) (bs : List (BitVec 8)) (m : BitVec w → BitVec 8) (z : BitVec 8) (x : BitVec w),
  x ∉ all_words a bs.length ∧ z = m x → asm_write_bytearray a bs m x = z := by sorry

/- HOL4: ∀a l1 l2 m.
   w2n a + LENGTH l1 + LENGTH l2 < dimword (:'a) ⇒
   (asm_write_bytearray (a:'a word) (l1 ++ l2) m =
    asm_write_bytearray (a + n2w (LENGTH l1)) l2 (asm_write_bytearray a l1 m)) -/
theorem asm_write_bytearray_append {w : Nat} (_ : 0 < w) : ∀ (a : BitVec w) (l1 l2 : List (BitVec 8)) (m : BitVec w → BitVec 8),
  a.toNat + l1.length + l2.length < words.dimword w → asm_write_bytearray a (l1 ++ l2) m = asm_write_bytearray (a + BitVec.ofNat w l1.length) l2 (asm_write_bytearray a l1 m) := by sorry

/- HOL4: ∀a bs m x. x < LENGTH bs ∧ LENGTH bs < dimword(:'a) ⇒
   (asm_write_bytearray (a:'a word) bs m (a + n2w x) = EL x bs) -/
theorem asm_write_bytearray_EL {w : Nat} (_ : 0 < w) : ∀ (a : BitVec w) (bs : List (BitVec 8)) (m : BitVec w → BitVec 8) (x : Nat),
  x < bs.length ∧ bs.length < words.dimword w → asm_write_bytearray a bs m (a + BitVec.ofNat w x) = EL x bs := by sorry

/- HOL4: !t1 t2.
      t1 = t2 <=>
      (eq_shape t1 t2 /\ (!k v. lookup k t1 = SOME v ==> lookup k t2 = SOME v)) -/
theorem spt_eq {α : Type u} [Nonempty α] :
  ∀ (t1 t2 : sptree.spt α), t1 = t2 ↔ eq_shape t1 t2 ∧ (∀ k v, sptree.lookup k t1 = some v → sptree.lookup k t2 = some v) := by sorry

/- HOL4: !t1 t2 f. eq_shape (map f t1) t2 <=> eq_shape t1 t2 -/
theorem eq_shape_map {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ] :
  ∀ (t1 : sptree.spt α) (t2 : sptree.spt γ) (f : α → β),
  eq_shape (sptree.map f t1) t2 ↔ eq_shape t1 t2 := by sorry

/- HOL4: !t1 t2. eq_shape t1 t2 ==> domain t1 = domain t2 -/
theorem eq_shape_IMP_domain {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (t1 : sptree.spt α) (t2 : sptree.spt β), eq_shape t1 t2 → sptree.domain t1 = sptree.domain t2 := by sorry

/- HOL4: !s. domain s = {} ==> eq_shape (copy_shape LN s) s -/
theorem eq_shape_copy_shape {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (s : sptree.spt β), sptree.domain s = ∅ → eq_shape (copy_shape (sptree.spt.LN : sptree.spt α) s) s := by sorry

/- HOL4: (!n. 0 <> 2 * n + 2 /\ 0 <> 2 * n + 1:num) /\
    (!n m. 2 * n + 2 = 2 * m + 2 <=> (m = n)) /\
    (!n m. 2 * n + 1 = 2 * m + 1 <=> (m = n)) /\
    (!n m. 2 * n + 2 <> 2 * m + 1n) -/
theorem num_lemma : (∀ n : Nat, 0 ≠ 2 * n + 2 ∧ 0 ≠ 2 * n + 1) ∧
  (∀ n m : Nat, 2 * n + 2 = 2 * m + 2 ↔ m = n) ∧
  (∀ n m : Nat, 2 * n + 1 = 2 * m + 1 ↔ m = n) ∧
  (∀ n m : Nat, 2 * n + 2 ≠ 2 * m + 1) := by sorry

/- HOL4: !t1 t2. domain t1 = domain t2 ==> eq_shape (copy_shape t1 t2) t2 -/
theorem shape_eq_copy_shape {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (t1 : sptree.spt α) (t2 : sptree.spt β), sptree.domain t1 = sptree.domain t2 → eq_shape (copy_shape t1 t2) t2 := by sorry

/- HOL4: !s n. lookup n (copy_shape LN s) = NONE -/
theorem lookup_copy_shape_LN {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (s : sptree.spt β) (n : Nat), sptree.lookup n (copy_shape (sptree.spt.LN : sptree.spt α) s) = none := by sorry

/- HOL4: domain t = EMPTY ==> !x. lookup x t = NONE -/
theorem domain_EMPTY_lookup {α : Type u} [Nonempty α]
    (t : sptree.spt α) : sptree.domain t = ∅ → ∀ x, sptree.lookup x t = none := by sorry

/- HOL4: !t1 t2 n. lookup n (copy_shape t1 t2) = lookup n t1 -/
theorem lookup_copy_shape {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (t1 : sptree.spt α) (t2 : sptree.spt β) (n : Nat), sptree.lookup n (copy_shape t1 t2) = sptree.lookup n t1 := by sorry

/- HOL4: ∀ n t x. (lookup n t = SOME x) ==> (size t <> 0) -/
theorem lookup_zero {α : Type u} [Nonempty α] :
  ∀ (n : Nat) (t : sptree.spt α) (x : α), sptree.lookup n t = some x → sptree.size t ≠ 0 := by sorry

/- HOL4: ∀ a b c . isEmpty (inter (union a b) c)
  ⇔ isEmpty (inter a c) ∧ isEmpty (inter b c) -/
theorem inter_union_empty {α : Type u} {β : Type v} [Nonempty α] [Nonempty β] :
  ∀ (a b : sptree.spt α) (c : sptree.spt β),
  sptree.isEmpty (sptree.inter (sptree.union a b) c) ↔ sptree.isEmpty (sptree.inter a c) ∧ sptree.isEmpty (sptree.inter b c) := by sorry

/- HOL4: ∀ n t1 t2 . isEmpty (inter (insert n () t1) t2)
  ⇒ n ∉ domain t2 ∧ isEmpty(inter t1 t2) -/
theorem inter_insert_empty {α : Type u} [Nonempty α] :
  ∀ (n : Nat) (t1 : sptree.spt Unit) (t2 : sptree.spt α),
  sptree.isEmpty (sptree.inter (sptree.insert n () t1) t2) → n ∉ sptree.domain t2 ∧ sptree.isEmpty (sptree.inter t1 t2) := by sorry

/- HOL4: ∀ e l t n . MEM e l ⇔  ∃ n . lookup n (fromList2 l) = SOME e -/
theorem fromList2_value {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ] :
  ∀ (e : α) (l : List α) (_ : β) (_ : γ),
  e ∈ l ↔ ∃ n, sptree.lookup n (fromList2 l) = some e := by sorry

/- HOL4: range (delete h v) ⊆ range v -/
theorem range_delete {α : Type u} [Nonempty α]
    (h : Nat) (v : sptree.spt α) : SUBSET (range (sptree.delete h v)) (range v) := by sorry

/- HOL4: n ∉ domain fml ⇒
  range (insert n l fml) = l INSERT range fml -/
theorem range_insert {α : Type u} [Nonempty α]
    (n : Nat) (l : α) (fml : sptree.spt α) : n ∉ sptree.domain fml → range (sptree.insert n l fml) = INSERT l (range fml) := by sorry

/- HOL4: C ∈ range (insert n l fml) ⇒ C ∈ range fml ∨ C = l -/
theorem range_insert_2 {α : Type u} [Nonempty α]
    (n : Nat) (l C : α) (fml : sptree.spt α) : C ∈ range (sptree.insert n l fml) → C ∈ range fml ∨ C = l := by sorry

/- HOL4: 2 * x DIV 2 = x -/
theorem TWOxDIV2 (x : Nat) : 2 * x / 2 = x := by sorry

/- HOL4: ∀xs ys s.
   ALL_DISTINCT xs ∧ LENGTH xs = LENGTH ys ⇒
   alist_insert (REVERSE xs) (REVERSE ys) s = alist_insert xs ys s -/
theorem alist_insert_REVERSE {α : Type u} [Nonempty α] :
  ∀ (xs : List Nat) (ys : List α) (s : sptree.spt α),
  xs.Nodup ∧ xs.length = ys.length → sptree.alist_insert xs.reverse ys.reverse s = sptree.alist_insert xs ys s := by sorry

/- HOL4: !l1 l2 pc mem mem_domain.
      bytes_in_memory pc (l1 ++ l2) mem mem_domain <=>
      bytes_in_memory pc l1 mem mem_domain /\
      bytes_in_memory (pc + n2w (LENGTH l1)) l2 mem mem_domain -/
theorem bytes_in_memory_APPEND {w : Nat} (_ : 0 < w) : ∀ (l1 l2 : List (BitVec 8)) (pc : BitVec w) (mem : BitVec w → BitVec 8) (mem_domain : Set (BitVec w)),
  bytes_in_memory pc (l1 ++ l2) mem mem_domain ↔ bytes_in_memory pc l1 mem mem_domain ∧ bytes_in_memory (pc + BitVec.ofNat w l1.length) l2 mem mem_domain := by sorry

/- HOL4: ∀a bs m1 m2 md.
    bytes_in_memory a bs m1 md ∧
   (∀n. n < LENGTH bs ⇒ (m1 (a + n2w n) = m2 (a + n2w n)))
  ⇒ bytes_in_memory a bs m2 md -/
theorem bytes_in_memory_change_mem {w : Nat} (_ : 0 < w) : ∀ (a : BitVec w) (bs : List (BitVec 8)) (m1 m2 : BitVec w → BitVec 8) (md : Set (BitVec w)),
  bytes_in_memory a bs m1 md ∧ (∀ n, n < bs.length → m1 (a + BitVec.ofNat w n) = m2 (a + BitVec.ofNat w n)) → bytes_in_memory a bs m2 md := by sorry

/- HOL4: ∀a bs m md k. bytes_in_memory a bs m md ∧ k < LENGTH bs ⇒ (m (a + n2w k) = EL k bs) -/
theorem bytes_in_memory_EL {w : Nat} (_ : 0 < w) : ∀ (a : BitVec w) (bs : List (BitVec 8)) (m : BitVec w → BitVec 8) (md : Set (BitVec w)) (k : Nat),
  bytes_in_memory a bs m md ∧ k < bs.length → m (a + BitVec.ofNat w k) = EL k bs := by sorry

/- HOL4: ∀a bs m md k. bytes_in_memory a bs m md ∧ k < LENGTH bs ⇒ ((a + n2w k) ∈ md) -/
theorem bytes_in_memory_in_domain {w : Nat} (_ : 0 < w) : ∀ (a : BitVec w) (bs : List (BitVec 8)) (m : BitVec w → BitVec 8) (md : Set (BitVec w)) (k : Nat),
  bytes_in_memory a bs m md ∧ k < bs.length → a + BitVec.ofNat w k ∈ md := by sorry

/- HOL4: !xs p. bytes_in_mem p xs m dm dm1 ==> bytes_in_memory p xs m dm -/
theorem bytes_in_mem_IMP {w : Nat} (_ : 0 < w) (m : BitVec w → BitVec 8) (dm dm1 : Set (BitVec w)) :
  ∀ (xs : List (BitVec 8)) (p : BitVec w), bytes_in_mem p xs m dm dm1 → bytes_in_memory p xs m dm := by sorry

/- HOL4: DISJOINT d1 d2 ∧
  p (fun2set (m,d1)) ∧
   q (fun2set (m,d2))
   ⇒ (p * q) (fun2set (m,d1 ∪ d2)) -/
theorem fun2set_disjoint_union {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (m : α → β) (d1 d2 : Set α) (p q : Set (α × β) → Prop) :
  DISJOINT d1 d2 ∧ p (set_sep.fun2set (m, d1)) ∧ q (set_sep.fun2set (m, d2)) → set_sep.STAR p q (set_sep.fun2set (m, UNION d1 d2)) := by sorry

/- HOL4: a <=+ b ==>
    ?k. Abbrev (b = a + n2w k) /\
        w2n (b - a) = k /\
        (!w. a <=+ w /\ w <+ b <=> ?i. w = a + n2w i /\ i < k) -/
theorem WORD_LS_IMP {w : Nat} (_ : 0 < w) (a b : BitVec w) :
  words.word_ls a b → ∃ k, id (b = a + BitVec.ofNat w k) ∧ (b - a).toNat = k ∧
  (∀ x, words.word_ls a x ∧ words.word_lo x b ↔ ∃ i, x = a + BitVec.ofNat w i ∧ i < k) := by sorry

/- HOL4: !xs. ALL_DISTINCT (MAP FST xs) ==> size (fromAList xs) = LENGTH xs -/
theorem size_fromAList {α : Type u} [Nonempty α] :
  ∀ (xs : List (Nat × α)), (xs.map Prod.fst).Nodup → sptree.size (sptree.fromAList xs) = xs.length := by sorry

/- HOL4: ALL_DISTINCT (MAP FST (toSortedAList t)) -/
theorem ALL_DISTINCT_MAP_FST_toSortedAList {α : Type u} [Nonempty α]
    (t : sptree.spt α) : ((sptree.toSortedAList t).map Prod.fst).Nodup := by sorry

/- HOL4: good_dimindex (:'a) ==>
    (get_byte a (set_byte (a:'a word) b w be) be = b) -/
theorem good_dimindex_get_byte_set_byte {width : Nat} (_ : 0 < width) (a w : BitVec width) (b : BitVec 8) (be : Bool) :
  good_dimindex width → byte.get_byte a (byte.set_byte a b w be) be = b := by sorry

/- HOL4: (dimindex (:'a) = 32 \/ dimindex (:'a) = 64) /\
    byte_index (a:'a word) be < byte_index (a':'a word) be /\ i < 8 ==>
    byte_index a be + i < byte_index a' be /\
    byte_index a be <= i + byte_index a' be /\
    byte_index a be + 8 <= i + byte_index a' be /\
    i + byte_index a' be < byte_index a be + dimindex (:α) -/
theorem byte_index_LESS_IMP {w : Nat} (_ : 0 < w) (a a' : BitVec w) (be : Bool) (i : Nat) :
  (w = 32 ∨ w = 64) ∧ byte.byte_index a be < byte.byte_index a' be ∧ i < 8 →
  byte.byte_index a be + i < byte.byte_index a' be ∧ byte.byte_index a be ≤ i + byte.byte_index a' be ∧
  byte.byte_index a be + 8 ≤ i + byte.byte_index a' be ∧ i + byte.byte_index a' be < byte.byte_index a be + w := by sorry

/- HOL4: 8 <= i /\ i < dimindex (:'b) ==> ~((w2w:word8->'b word) w ' i) -/
theorem NOT_w2w_bit {width : Nat} (_ : 0 < width) (w : BitVec 8) (i : Nat) :
  8 ≤ i ∧ i < width → ¬ ((BitVec.ofNat width w.toNat).getLsbD i = true) := by sorry

/- HOL4: 0 < d /\ n <> n' /\ (n DIV d * d = n' DIV d * d) ==> n MOD d <> n' MOD d -/
theorem DIV_EQ_DIV_IMP (d n n' : Nat) : 0 < d ∧ n ≠ n' ∧ n / d * d = n' / d * d → n % d ≠ n' % d := by sorry

/- HOL4: good_dimindex (:'a) /\ a <> a' /\ (byte_align a = byte_align a') ==>
    (get_byte a (set_byte (a':'a word) b w be) be = get_byte a w be) -/
theorem get_byte_set_byte_diff {width : Nat} (_ : 0 < width) (a a' w : BitVec width) (b : BitVec 8) (be : Bool) :
  good_dimindex width ∧ a ≠ a' ∧ alignment.byte_align a = alignment.byte_align a' → byte.get_byte a (byte.set_byte a' b w be) be = byte.get_byte a w be := by sorry

/- HOL4: list_size (pair_size f g) ls =
  list_size f (MAP FST ls) +
  list_size g (MAP SND ls) -/
theorem list_size_pair_size_MAP_FST_SND {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (f : α → Nat) (g : β → Nat) (ls : List (α × β)) :
  list_size (pair.pair_size f g) ls = list_size f (ls.map Prod.fst) + list_size g (ls.map Prod.snd) := by sorry

/- HOL4: MEM x ls ⇒
  f x ≤ list_size f ls -/
theorem MEM_list_size {α : Type u} [Nonempty α]
    (f : α → Nat) (x : α) (ls : List α) : x ∈ ls → f x ≤ list_size f ls := by sorry

/- HOL4: MEM x ls ⇒
  f x < list_size f ls -/
theorem MEM_list_size_lt {α : Type u} [Nonempty α]
    (f : α → Nat) (x : α) (ls : List α) : x ∈ ls → f x < list_size f ls := by sorry

/- HOL4: list_size f l = LENGTH l + SUM (MAP f l) -/
theorem list_size_SUM_MAP {α : Type u} [Nonempty α]
    (f : α → Nat) (l : List α) : list_size f l = l.length + (l.map f).sum := by sorry

/- HOL4: TotOrd c1 ∧ TotOrd c2 ⇒
  TotOrd (sum_cmp c1 c2) -/
theorem TotOrd_sum {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (c1 : α → α → Ordering) (c2 : β → β → Ordering) : toto.TotOrd c1 ∧ toto.TotOrd c2 → toto.TotOrd (sum_cmp c1 c2) := by sorry

/- HOL4: TotOrd num_cmp -/
theorem TotOrd_num_cmp : toto.TotOrd comparison.num_cmp := by sorry

/- HOL4: num_cmp n1 n2 =
    if n1 < n2 then LESS else
    if n2 < n1 then GREATER else EQUAL -/
theorem num_cmp_thm (n1 n2 : Nat) : comparison.num_cmp n1 n2 = if n1 < n2 then .lt else if n2 < n1 then .gt else .eq := by sorry

/- HOL4: TotOrd c1 ∧ TotOrd c2 ⇒
  TotOrd (pair_cmp c1 c2) -/
theorem TotOrd_pair_cmp {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (c1 : α → α → Ordering) (c2 : β → β → Ordering) : toto.TotOrd c1 ∧ toto.TotOrd c2 → toto.TotOrd (comparison.pair_cmp c1 c2) := by sorry

/- HOL4: ALOOKUP (MAP (λ(x,y,z). (x, f x y, z)) al) x =
  OPTION_MAP (f x ## I) (ALOOKUP al x) -/
theorem ALOOKUP_MAP_3 {α : Type u} {β : Type v} {γ : Type w} {δ : Type z} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ]
    (al : List (α × β × γ)) (f : α → β → δ) (x : α) :
  ALOOKUP (al.map (fun (x, y, z) => (x, f x y, z))) x = OPTION_MAP (Prod.map (f x) id) (ALOOKUP al x) := by sorry

/- HOL4: (P ⇒ Q ⇒ R) ⇒ Q ⇒ P ⇒ R -/
theorem SWAP_IMP (P Q R : Prop) : (P → Q → R) → Q → P → R := by sorry

/- HOL4: LIST_REL R xs ys ⇒ OPTREL R (oEL n xs) (oEL n ys) -/
theorem LIST_REL_oEL {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (R : α → β → Prop) (xs : List α) (ys : List β) (n : Nat) : LIST_REL R xs ys → OPTREL R (oEL n xs) (oEL n ys) := by sorry

/- HOL4: EVERY P bindings ∧ ALOOKUP bindings name = SOME value ⇒ P (name,value) -/
theorem EVERY_ALOOKUP {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (P : α × β → Prop) (bindings : List (α × β)) (name : α) (value : β) :
  EVERY P bindings ∧ ALOOKUP bindings name = some value → P (name, value) := by sorry

/- HOL4: ALOOKUP (MAP (λname. (name,values name)) names) lookup_name =
    if MEM lookup_name names then SOME (values lookup_name) else NONE -/
theorem ALOOKUP_MAP_names {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (values : α → β) (names : List α) (lookup_name : α) :
  ALOOKUP (names.map (fun name => (name, values name))) lookup_name = if lookup_name ∈ names then some (values lookup_name) else none := by sorry

/- HOL4: ALOOKUP (MAP (λname. (name,value)) names) lookup_name =
    if MEM lookup_name names then SOME value else NONE -/
theorem ALOOKUP_MAP_const {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]
    (value : β) (names : List α) (lookup_name : α) :
  ALOOKUP (names.map (fun name => (name, value))) lookup_name = if lookup_name ∈ names then some value else none := by sorry

/- HOL4: LIST_REL (λ(x,v) (y,w). x = y ∧ R v w) bindings bindings' ⇒
  MAP FST bindings = MAP FST bindings' -/
theorem LIST_REL_MAP_FST {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ]
    (R : β → γ → Prop) (bindings : List (α × β)) (bindings' : List (α × γ)) :
  LIST_REL (fun (x, v) (y, w) => x = y ∧ R v w) bindings bindings' → bindings.map Prod.fst = bindings'.map Prod.fst := by sorry

end

end misc
