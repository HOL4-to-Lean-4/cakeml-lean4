import CakeML.Semantics.Namespace
import CakeML.Basis.Pure.Mlstring

namespace ast

open «namespace» (id)

/- HOL4: Datatype:
  lit =
    IntLit int
  | Char char
  | StrLit mlstring
  | Word8 word8
  | Word64 word64
  | Float64 word64 -/
inductive lit where
  | IntLit : Int → lit
  | Char : string.char → lit
  | StrLit : mlstring.mlstring → lit
  | Word8 : BitVec 8 → lit
  | Word64 : BitVec 64 → lit
  | Float64 : BitVec 64 → lit
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  shift = Lsl | Lsr | Asr | Ror -/
inductive shift where
  | Lsl | Lsr | Asr | Ror
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  div_round = TowardsZero | RoundDown -/
inductive div_round where
  | TowardsZero | RoundDown
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  arith = Add | Sub | Mul | Div div_round | Mod div_round | Neg | And | Xor | Or | Not
        | Absolute  (* Abs is reserved for Candle *)
        | Sqrt | FMA | Shift shift -/
inductive arith where
  | Add | Sub | Mul
  | Div : div_round → arith
  | Mod : div_round → arith
  | Neg | And | Xor | Or | Not | Absolute | Sqrt | FMA
  | Shift : shift → arith
  deriving DecidableEq, Inhabited

/- HOL4: Type modN = “:mlstring” -/
abbrev modN := mlstring.mlstring

/- HOL4: Type varN = “:mlstring” -/
abbrev varN := mlstring.mlstring

/- HOL4: Type conN = ``: mlstring`` -/
abbrev conN := mlstring.mlstring

/- HOL4: Type typeN = ``: mlstring`` -/
abbrev typeN := mlstring.mlstring

/- HOL4: Type tvarN = ``: mlstring`` -/
abbrev tvarN := mlstring.mlstring

/- HOL4: Datatype:
  word_size = W8 | W64 -/
inductive word_size where
  | W8 | W64
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  thunk_mode = Evaluated | NotEvaluated -/
inductive thunk_mode where
  | Evaluated | NotEvaluated
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  thunk_op =
    AllocThunk thunk_mode
  | UpdateThunk thunk_mode
  | ForceThunk -/
inductive thunk_op where
  | AllocThunk : thunk_mode → thunk_op
  | UpdateThunk : thunk_mode → thunk_op
  | ForceThunk
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  opb = Lt | Gt | Leq | Geq -/
inductive opb where
  | Lt | Gt | Leq | Geq
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  test = Equal | Compare opb | AltCompare opb -/
inductive test where
  | Equal
  | Compare : opb → test
  | AltCompare : opb → test
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  prim_type = BoolT
            | IntT
            | CharT
            | StrT
            | WordT word_size
            | Float64T -/
inductive prim_type where
  | BoolT | IntT | CharT | StrT
  | WordT : word_size → prim_type
  | Float64T
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  op =
  (* primitive operations for the primitive types: +, -, and, sqrt, etc. *)
    Arith arith prim_type
  (* Bounded integer operations; the witness is an optional third argument. *)
  | UnsafeIndexArith arith
  | UnsafeIndexTest test
  (* conversions between primitive types: char<->int, word<->double, word<->int *)
  | FromTo prim_type prim_type
  (* Equality and comparisons *)
  | Equality
  | PolyCompare
  (* Pointer equality: true implies structural equality, but may
     spuriously return false for structurally equal values *)
  | PtrEq
  | Test test prim_type
  (* Function application *)
  | Opapp
  (* Reference operations *)
  | Opassign
  | Opref
  | Opderef
  (* Word8Array operations *)
  | Aw8alloc
  | Aw8sub
  | Aw8length
  | Aw8ScanEq
  | Aw8ScanNeq
  | Aw8update
  | Aw8subBit
  | Aw8updateBit
  (* string/bytearray conversions *)
  | CopyStrStr
  | CopyStrAw8
  | CopyAw8Str
  | CopyAw8Aw8
  (* vector/array conversions *)
  | CopyVecVec
  | CopyVecArr
  | CopyArrVec
  | CopyArrArr
  | XorAw8Str_unsafe
  (* String operations *)
  | Implode
  | Explode
  | Strsub
  | Strlen
  | StrScanEq
  | StrScanNeq
  | Strcat
  (* Vector operations *)
  | VfromList
  | Vsub
  | Vlength
  (* Array operations *)
  | Aalloc
  | AallocEmpty
  | AallocFixed
  | Asub
  | Alength
  | Aupdate
  (* Unsafe string/vector/array accesses *)
  | Strsub_unsafe
  | Vsub_unsafe
  | Asub_unsafe
  | Aupdate_unsafe
  | Aw8sub_unsafe
  | Aw8update_unsafe
  | Aw8subBit_unsafe
  | Aw8updateBit_unsafe
  (* thunk operations *)
  | ThunkOp thunk_op
  (* List operations *)
  | ListAppend
  (* Configure the GC *)
  | ConfigGC
  (* Call a given foreign function *)
  | FFI mlstring
  (* Evaluate new code in a given env *)
  | Eval
  (* Get the identifier of an env object *)
  | Env_id -/
inductive op where
  | Arith : arith → prim_type → op
  | UnsafeIndexArith : arith → op
  | UnsafeIndexTest : test → op
  | FromTo : prim_type → prim_type → op
  | Equality
  | PolyCompare
  | PtrEq
  | Test : test → prim_type → op
  | Opapp
  | Opassign
  | Opref
  | Opderef
  | Aw8alloc
  | Aw8sub
  | Aw8length
  | Aw8ScanEq
  | Aw8ScanNeq
  | Aw8update
  | Aw8subBit
  | Aw8updateBit
  | CopyStrStr
  | CopyStrAw8
  | CopyAw8Str
  | CopyAw8Aw8
  | CopyVecVec
  | CopyVecArr
  | CopyArrVec
  | CopyArrArr
  | XorAw8Str_unsafe
  | Implode
  | Explode
  | Strsub
  | Strlen
  | StrScanEq
  | StrScanNeq
  | Strcat
  | VfromList
  | Vsub
  | Vlength
  | Aalloc
  | AallocEmpty
  | AallocFixed
  | Asub
  | Alength
  | Aupdate
  | Strsub_unsafe
  | Vsub_unsafe
  | Asub_unsafe
  | Aupdate_unsafe
  | Aw8sub_unsafe
  | Aw8update_unsafe
  | Aw8subBit_unsafe
  | Aw8updateBit_unsafe
  | ThunkOp : thunk_op → op
  | ListAppend
  | ConfigGC
  | FFI : mlstring.mlstring → op
  | Eval
  | Env_id
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
 ast_t =
  (* Type variables that the user writes down ('a, 'b, etc.) *)
    Atvar tvarN
  (* Function type *)
  | Atfun ast_t ast_t
  (* Tuple type *)
  | Attup (ast_t list)
  (* Type constructor applications.
    0-ary type applications represent unparameterised types (e.g., num or string) *)
  | Atapp (ast_t list) ((modN, typeN) id) -/
inductive ast_t where
  | Atvar : tvarN → ast_t
  | Atfun : ast_t → ast_t → ast_t
  | Attup : List ast_t → ast_t
  | Atapp : List ast_t → id modN typeN → ast_t
  deriving Inhabited

/- HOL4: Datatype:
 pat =
    Pany
  | Pvar varN
  | Plit lit
  (* Constructor applications.
     A Nothing constructor indicates a tuple pattern. *)
  | Pcon (((modN, conN) id) option) (pat list)
  | Pref pat
  (* Pattern alias. *)
  | Pas pat varN
  | Ptannot pat ast_t -/
inductive pat where
  | Pany
  | Pvar : varN → pat
  | Plit : lit → pat
  | Pcon : Option (id modN conN) → List pat → pat
  | Pref : pat → pat
  | Pas : pat → varN → pat
  | Ptannot : pat → ast_t → pat
  deriving Inhabited

/- HOL4: Datatype:
  lop = Andalso | Orelse -/
inductive lop where
  | Andalso | Orelse
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  locs = NoLocs | Locs (int # int) (int # int) -/
inductive locs where
  | NoLocs
  | Locs : Int × Int → Int × Int → locs
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  shape_assert =
    AnyA
  | PrimA prim_type
  (* Equivalent to a match against the constructor (applied to as many
     wildcards as its arity) followed by a catch-all wildcard. *)
  | ConsA ((modN, conN) id)
  | TupleA (shape_assert list)
  (* Checks that the value is a list and each element has the given shape. *)
  | ListA shape_assert -/
inductive shape_assert where
  | AnyA
  | PrimA : prim_type → shape_assert
  | ConsA : id modN conN → shape_assert
  | TupleA : List shape_assert → shape_assert
  | ListA : shape_assert → shape_assert
  deriving Inhabited

/- HOL4: Datatype:
 exp =
    Raise exp
  | Handle exp ((pat # exp) list)
  | Lit lit
  (* Constructor application.
     A Nothing constructor indicates a tuple pattern. *)
  | Con (((modN, conN)id)option) (exp list)
  | Ident ((modN, varN) id)
  | Fun varN exp
  (* Application a primitive operator to arguments.
     Includes function application. *)
  | App op (exp list)
  (* Logical operations (and, or) *)
  | Log lop exp exp
  | If exp exp exp
  (* Pattern matching *)
  | Mat exp ((pat # exp) list)
  (* A let expression
     A Nothing value for the binding indicates that this is a
     sequencing expression, that is: (e1; e2). *)
  | Let (varN option) exp exp
  (* Local definition (potentially) mutually recursive
     functions.
     The first varN is the function's name, and the second varN
     is its parameter. *)
  | Letrec ((varN # varN # exp) list) exp
  | Tannot exp ast_t
  (* Location annotated expressions, not expected in source programs *)
  | Lannot exp locs
  (* Open one non-empty module path for the lexical scope of the body. *)
  | Open (modN list) exp
  (* Evaluates the expression and checks the shape of the resulting value.
     Can only fail with a type error, so compilers can treat it as just exp. *)
  | Assert exp shape_assert -/
inductive exp where
  | Raise : exp → exp
  | Handle : exp → List (pat × exp) → exp
  | Lit : lit → exp
  | Con : Option (id modN conN) → List exp → exp
  | Ident : id modN varN → exp
  | Fun : varN → exp → exp
  | App : op → List exp → exp
  | Log : lop → exp → exp → exp
  | If : exp → exp → exp → exp
  | Mat : exp → List (pat × exp) → exp
  | Let : Option varN → exp → exp → exp
  | Letrec : List (varN × varN × exp) → exp → exp
  | Tannot : exp → ast_t → exp
  | Lannot : exp → locs → exp
  | Open : List modN → exp → exp
  | Assert : exp → shape_assert → exp

instance : Inhabited exp := ⟨.Con none []⟩

/- HOL4: Overload Var = “Ident” -/
abbrev Var := exp.Ident

/- HOL4: Type type_def = ``: ( tvarN list # typeN # (conN # ast_t list) list) list`` -/
abbrev type_def := List (List tvarN × typeN × List (conN × List ast_t))

/- HOL4: Datatype:
 dec =
  (* Top-level bindings
   * The pattern allows several names to be bound at once *)
    Dlet locs pat exp
  (* Mutually recursive function definition *)
  | Dletrec locs ((varN # varN # exp) list)
  (* Type definition
     Defines several data types, each which has several
     named variants, which can in turn have several arguments.
   *)
  | Dtype locs type_def
  (* Type abbreviations *)
  | Dtabbrev locs (tvarN list) typeN ast_t
  (* New exceptions *)
  | Dexn locs conN (ast_t list)
  (* Module *)
  | Dmod modN (dec list)
  (* Local: local part, visible part *)
  | Dlocal (dec list) (dec list)
  (* Store current lexical env in an env value *)
  | Denv tvarN
  (* Expose the contents of a non-empty module path as a declaration delta *)
  | Dopen locs (modN list) -/
inductive dec where
  | Dlet : locs → pat → exp → dec
  | Dletrec : locs → List (varN × varN × exp) → dec
  | Dtype : locs → type_def → dec
  | Dtabbrev : locs → List tvarN → typeN → ast_t → dec
  | Dexn : locs → conN → List ast_t → dec
  | Dmod : modN → List dec → dec
  | Dlocal : List dec → List dec → dec
  | Denv : tvarN → dec
  | Dopen : locs → List modN → dec
  deriving Inhabited

/- HOL4: Definition dopen_free_dec_def:
  (dopen_free_dec (Dlet locs p e) = T) /\
  (dopen_free_dec (Dletrec locs funs) = T) /\
  (dopen_free_dec (Dtype locs tdefs) = T) /\
  (dopen_free_dec (Dtabbrev locs tvs tn t) = T) /\
  (dopen_free_dec (Dexn locs cn ts) = T) /\
  (dopen_free_dec (Denv n) = T) /\
  (dopen_free_dec (Dopen locs path) = F) /\
  (dopen_free_dec (Dmod mn ds) = EVERY dopen_free_dec ds) /\
  (dopen_free_dec (Dlocal lds ds) =
     (EVERY dopen_free_dec lds /\ EVERY dopen_free_dec ds)) -/
def dopen_free_dec (d : dec) : Prop :=
  match d with
  | .Dopen _ _ => False
  | .Dmod _ ds => ∀ e : {e // e ∈ ds}, dopen_free_dec e.val
  | .Dlocal l r => (∀ e : {e // e ∈ l}, dopen_free_dec e.val) ∧
                   (∀ e : {e // e ∈ r}, dopen_free_dec e.val)
  | _ => True
termination_by sizeOf d
decreasing_by
  all_goals
    have h := List.sizeOf_lt_of_mem e.property
    simp_wf
    omega

/- HOL4: Definition pat_bindings_def:
  pat_bindings Pany = [] ∧
  pat_bindings (Pvar n) = [n] ∧
  pat_bindings (Plit l) = [] ∧
  pat_bindings (Pcon v0 ps) = pats_bindings ps ∧
  pat_bindings (Pref p) = pat_bindings p ∧
  pat_bindings (Pas p i) = pat_bindings p ++ [i] ∧
  pat_bindings (Ptannot p v1) = pat_bindings p ∧
  pats_bindings [] = [] ∧
  pats_bindings (p::ps) = pats_bindings ps ++ pat_bindings p -/
mutual
  def pat_bindings : pat → List varN
    | .Pany => []
    | .Pvar n => [n]
    | .Plit _ => []
    | .Pcon _ ps => pats_bindings ps
    | .Pref p => pat_bindings p
    | .Pas p n => pat_bindings p ++ [n]
    | .Ptannot p _ => pat_bindings p
  termination_by p => sizeOf p
  def pats_bindings : List pat → List varN
    | [] => []
    | p :: ps => pats_bindings ps ++ pat_bindings p
  termination_by ps => sizeOf ps
end

/- HOL4: Definition every_exp_def[simp]:
  (every_exp p (Raise e) ⇔
             p (Raise e) ∧ every_exp p e) ∧
  (every_exp p (Handle e pes) ⇔
             p (Handle e pes) ∧ every_exp p e ∧ EVERY (λ(pat,e). every_exp p e) pes) ∧
  (every_exp p (ast$Lit l) ⇔
             p (ast$Lit l)) ∧
  (every_exp p (Con cn es) ⇔
             p (Con cn es) ∧ EVERY (every_exp p) es) ∧
  (every_exp p (Ident v) ⇔
             p (Ident v)) ∧
  (every_exp p (Fun x e) ⇔
             p (Fun x e) ∧ every_exp p e) ∧
  (every_exp p (App op es) ⇔
             p (App op es) ∧ EVERY (every_exp p) es) ∧
  (every_exp p (Log lop e1 e2) ⇔
             p (Log lop e1 e2) ∧ every_exp p e1 ∧ every_exp p e2) ∧
  (every_exp p (If e1 e2 e3) ⇔
             p (If e1 e2 e3) ∧ every_exp p e1 ∧ every_exp p e2 ∧ every_exp p e3) ∧
  (every_exp p (Mat e pes) ⇔
             p (Mat e pes) ∧ every_exp p e ∧ EVERY (λ(pat,e). every_exp p e) pes) ∧
  (every_exp p (Let x e1 e2) ⇔
             p (Let x e1 e2) ∧ every_exp p e1 ∧ every_exp p e2) ∧
  (every_exp p (Tannot e a) ⇔
             p (Tannot e a) ∧ every_exp p e) ∧
  (every_exp p (Lannot e a) ⇔
             p (Lannot e a) ∧ every_exp p e) ∧
  (every_exp p (Letrec funs e) ⇔
             p (Letrec funs e) ∧ every_exp p e ∧ EVERY (λ(n,v,e). every_exp p e) funs) ∧
  (every_exp p (Open path e) ⇔
             p (Open path e) ∧ every_exp p e) ∧
  (every_exp p (Assert e sa) ⇔
             p (Assert e sa) ∧ every_exp p e) -/
def every_exp (p : exp → Prop) (e : exp) : Prop :=
  p e ∧ match e with
  | .Raise x | .Fun _ x | .Tannot x _ | .Lannot x _ | .Open _ x | .Assert x _ =>
    every_exp p x
  | .Handle x cases | .Mat x cases =>
    every_exp p x ∧ ∀ c : {c // c ∈ cases}, every_exp p c.val.2
  | .Lit _ | .Ident _ => True
  | .Con _ es | .App _ es => ∀ x : {x // x ∈ es}, every_exp p x.val
  | .Log _ x y | .Let _ x y => every_exp p x ∧ every_exp p y
  | .If x y z => every_exp p x ∧ every_exp p y ∧ every_exp p z
  | .Letrec fs x => every_exp p x ∧ ∀ f : {f // f ∈ fs}, every_exp p f.val.2.2
termination_by sizeOf e
decreasing_by
  all_goals
    first
    | (have h := List.sizeOf_lt_of_mem c.property
       obtain ⟨⟨a, b⟩, hc⟩ := c
       simp only [Prod.mk.sizeOf_spec] at h
       simp_wf
       omega)
    | (have h := List.sizeOf_lt_of_mem f.property
       obtain ⟨⟨a, b, c⟩, hf⟩ := f
       simp only [Prod.mk.sizeOf_spec] at h
       simp_wf
       omega)
    | (have h := List.sizeOf_lt_of_mem x.property
       simp_wf
       omega)
    | decreasing_tactic

/- HOL4: Definition Seqs_def:
  Seqs [] = Con NONE [] ∧
  Seqs (x::xs) = Let NONE x (Seqs xs) -/
def Seqs : List exp → exp
  | [] => .Con none []
  | x :: xs => .Let none x (Seqs xs)

/- HOL4: Definition Apps_def:
  Apps f [] = f ∧
  Apps f (x::xs) = Apps (App Opapp [f; x]) xs -/
def Apps (f : exp) : List exp → exp
  | [] => f
  | x :: xs => Apps (.App .Opapp [f, x]) xs

/- HOL4: Definition Funs_def:
  Funs [] e = e ∧
  Funs (x::xs) e = Fun x (Funs xs e) -/
def Funs : List varN → exp → exp
  | [], e => e
  | x :: xs, e => .Fun x (Funs xs e)

/- HOL4: word_size_case_def
⊢ (∀v0 v1. (case W8 of W8 => v0 | W64 => v1) = v0) ∧ ∀v0 v1. (case W64 of W8 => v0 | W64 => v1) = v1 -/
abbrev word_size_CASE {γ : Type w} := (@word_size.casesOn (fun _ => γ))

/- HOL4: word_size2num_thm
⊢ word_size2num W8 = 0 ∧ word_size2num W64 = 1 -/
def word_size2num : word_size → Nat
  | .W8 => 0
  | .W64 => 1

/- HOL4: word_size_BIJ leaves num2word_size unspecified on indices outside the enumeration. -/
noncomputable opaque num2word_sizeOutside : Nat → word_size := fun _ => bool.ARB

/- HOL4: word_size_BIJ defines the inverse on the word_size enumeration. -/
noncomputable def num2word_size : Nat → word_size
  | 0 => .W8
  | 1 => .W64
  | n => num2word_sizeOutside n

/- HOL4: thunk_op_case_def
⊢ (∀a0 f f0 v. thunk_op_CASE (AllocThunk a0) f f0 v = f a0) ∧
  (∀a0 f f0 v. thunk_op_CASE (UpdateThunk a0) f f0 v = f0 a0) ∧ ∀f f0 v. thunk_op_CASE ForceThunk f f0 v = v -/
abbrev thunk_op_CASE {γ : Type w} := (@thunk_op.casesOn (fun _ => γ))

/- HOL4: thunk_mode_case_def
⊢ (∀v0 v1. (case Evaluated of Evaluated => v0 | NotEvaluated => v1) = v0) ∧
  ∀v0 v1. (case NotEvaluated of Evaluated => v0 | NotEvaluated => v1) = v1 -/
abbrev thunk_mode_CASE {γ : Type w} := (@thunk_mode.casesOn (fun _ => γ))

/- HOL4: thunk_mode2num_thm
⊢ thunk_mode2num Evaluated = 0 ∧ thunk_mode2num NotEvaluated = 1 -/
def thunk_mode2num : thunk_mode → Nat
  | .Evaluated => 0
  | .NotEvaluated => 1

/- HOL4: thunk_mode_BIJ leaves num2thunk_mode unspecified on indices outside the enumeration. -/
noncomputable opaque num2thunk_modeOutside : Nat → thunk_mode := fun _ => bool.ARB

/- HOL4: thunk_mode_BIJ defines the inverse on the thunk_mode enumeration. -/
noncomputable def num2thunk_mode : Nat → thunk_mode
  | 0 => .Evaluated
  | 1 => .NotEvaluated
  | n => num2thunk_modeOutside n

/- HOL4: test_case_def
⊢ (∀v f f0. test_CASE Equal v f f0 = v) ∧ (∀a0 v f f0. test_CASE (Compare a0) v f f0 = f a0) ∧
  ∀a0 v f f0. test_CASE (AltCompare a0) v f f0 = f0 a0 -/
abbrev test_CASE {γ : Type w} := (@test.casesOn (fun _ => γ))

/- HOL4: shift_case_def
⊢ (∀v0 v1 v2 v3. (case Lsl of Lsl => v0 | Lsr => v1 | Asr => v2 | Ror => v3) = v0) ∧
  (∀v0 v1 v2 v3. (case Lsr of Lsl => v0 | Lsr => v1 | Asr => v2 | Ror => v3) = v1) ∧
  (∀v0 v1 v2 v3. (case Asr of Lsl => v0 | Lsr => v1 | Asr => v2 | Ror => v3) = v2) ∧
  ∀v0 v1 v2 v3. (case Ror of Lsl => v0 | Lsr => v1 | Asr => v2 | Ror => v3) = v3 -/
abbrev shift_CASE {γ : Type w} := (@shift.casesOn (fun _ => γ))

/- HOL4: shift2num_thm
⊢ shift2num Lsl = 0 ∧ shift2num Lsr = 1 ∧ shift2num Asr = 2 ∧ shift2num Ror = 3 -/
def shift2num : shift → Nat
  | .Lsl => 0
  | .Lsr => 1
  | .Asr => 2
  | .Ror => 3

/- HOL4: shift_BIJ leaves num2shift unspecified on indices outside the enumeration. -/
noncomputable opaque num2shiftOutside : Nat → shift := fun _ => bool.ARB

/- HOL4: shift_BIJ defines the inverse on the shift enumeration. -/
noncomputable def num2shift : Nat → shift
  | 0 => .Lsl
  | 1 => .Lsr
  | 2 => .Asr
  | 3 => .Ror
  | n => num2shiftOutside n

/- HOL4: shape_assert_case_def
⊢ (∀v f f0 f1 f2. shape_assert_CASE AnyA v f f0 f1 f2 = v) ∧
  (∀a0 v f f0 f1 f2. shape_assert_CASE (PrimA a0) v f f0 f1 f2 = f a0) ∧
  (∀a0 v f f0 f1 f2. shape_assert_CASE (ConsA a0) v f f0 f1 f2 = f0 a0) ∧
  (∀a0 v f f0 f1 f2. shape_assert_CASE (TupleA a0) v f f0 f1 f2 = f1 a0) ∧
  ∀a0 v f f0 f1 f2. shape_assert_CASE (ListA a0) v f f0 f1 f2 = f2 a0 -/
abbrev shape_assert_CASE {γ : Type w} := (@shape_assert.casesOn (fun _ => γ))

/- HOL4: prim_type_case_def
⊢ (∀v v0 v1 v2 f v3. prim_type_CASE BoolT v v0 v1 v2 f v3 = v) ∧
  (∀v v0 v1 v2 f v3. prim_type_CASE IntT v v0 v1 v2 f v3 = v0) ∧
  (∀v v0 v1 v2 f v3. prim_type_CASE CharT v v0 v1 v2 f v3 = v1) ∧
  (∀v v0 v1 v2 f v3. prim_type_CASE StrT v v0 v1 v2 f v3 = v2) ∧
  (∀a0 v v0 v1 v2 f v3. prim_type_CASE (WordT a0) v v0 v1 v2 f v3 = f a0) ∧
  ∀v v0 v1 v2 f v3. prim_type_CASE Float64T v v0 v1 v2 f v3 = v3 -/
abbrev prim_type_CASE {γ : Type w} := (@prim_type.casesOn (fun _ => γ))

/- HOL4: pat_case_def
⊢ (∀v f f0 f1 f2 f3 f4. pat_CASE Pany v f f0 f1 f2 f3 f4 = v) ∧
  (∀a0 v f f0 f1 f2 f3 f4. pat_CASE (Pvar a0) v f f0 f1 f2 f3 f4 = f a0) ∧
  (∀a0 v f f0 f1 f2 f3 f4. pat_CASE (Plit a0) v f f0 f1 f2 f3 f4 = f0 a0) ∧
  (∀a0 a1 v f f0 f1 f2 f3 f4. pat_CASE (Pcon a0 a1) v f f0 f1 f2 f3 f4 = f1 a0 a1) ∧
  (∀a0 v f f0 f1 f2 f3 f4. pat_CASE (Pref a0) v f f0 f1 f2 f3 f4 = f2 a0) ∧
  (∀a0 a1 v f f0 f1 f2 f3 f4. pat_CASE (Pas a0 a1) v f f0 f1 f2 f3 f4 = f3 a0 a1) ∧
  ∀a0 a1 v f f0 f1 f2 f3 f4. pat_CASE (Ptannot a0 a1) v f f0 f1 f2 f3 f4 = f4 a0 a1 -/
abbrev pat_CASE {γ : Type w} := (@pat.casesOn (fun _ => γ))

/- HOL4: opb_case_def
⊢ (∀v0 v1 v2 v3. (case Lt of Lt => v0 | Gt => v1 | Leq => v2 | Geq => v3) = v0) ∧
  (∀v0 v1 v2 v3. (case Gt of Lt => v0 | Gt => v1 | Leq => v2 | Geq => v3) = v1) ∧
  (∀v0 v1 v2 v3. (case Leq of Lt => v0 | Gt => v1 | Leq => v2 | Geq => v3) = v2) ∧
  ∀v0 v1 v2 v3. (case Geq of Lt => v0 | Gt => v1 | Leq => v2 | Geq => v3) = v3 -/
abbrev opb_CASE {γ : Type w} := (@opb.casesOn (fun _ => γ))

/- HOL4: opb2num_thm
⊢ opb2num Lt = 0 ∧ opb2num Gt = 1 ∧ opb2num Leq = 2 ∧ opb2num Geq = 3 -/
def opb2num : opb → Nat
  | .Lt => 0
  | .Gt => 1
  | .Leq => 2
  | .Geq => 3

/- HOL4: opb_BIJ leaves num2opb unspecified on indices outside the enumeration. -/
noncomputable opaque num2opbOutside : Nat → opb := fun _ => bool.ARB

/- HOL4: opb_BIJ defines the inverse on the opb enumeration. -/
noncomputable def num2opb : Nat → opb
  | 0 => .Lt
  | 1 => .Gt
  | 2 => .Leq
  | 3 => .Geq
  | n => num2opbOutside n

/- HOL4: op_case_def
⊢ (∀a0 a1 f f0 f1 f2 v v0 v1 f3 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25
       v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 f4 v47 v48 f5 v49 v50.
     op_CASE (Arith a0 a1) f f0 f1 f2 v v0 v1 f3 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21
       v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 f4 v47 v48 f5
       v49 v50 = f a0 a1) ∧
  (∀a0 f f0 f1 f2 v v0 v1 f3 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26
       v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 f4 v47 v48 f5 v49 v50.
     op_CASE (UnsafeIndexArith a0) f f0 f1 f2 v v0 v1 f3 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19
       v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 f4
       v47 v48 f5 v49 v50 = f0 a0) ∧
  (∀a0 f f0 f1 f2 v v0 v1 f3 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26
       v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 f4 v47 v48 f5 v49 v50.
     op_CASE (UnsafeIndexTest a0) f f0 f1 f2 v v0 v1 f3 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19
       v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 f4
       v47 v48 f5 v49 v50 = f1 a0) ∧
  (∀a0 a1 f f0 f1 f2 v v0 v1 f3 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25
       v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 f4 v47 v48 f5 v49 v50.
     op_CASE (FromTo a0 a1) f f0 f1 f2 v v0 v1 f3 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20
       v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 f4 v47
       v48 f5 v49 v50 = f2 a0 a1) ∧
  (∀f f0 f1 f2 v v0 v1 f3 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26
       v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 f4 v47 v48 f5 v49 v50.
     op_CASE Equality f f0 f1 f2 v v0 v1 f3 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
       v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 f4 v47 v48 f5 v49 -/
abbrev op_CASE {γ : Type w} := (@op.casesOn (fun _ => γ))

/- HOL4: lop_case_def
⊢ (∀v0 v1. (case Andalso of Andalso => v0 | Orelse => v1) = v0) ∧
  ∀v0 v1. (case Orelse of Andalso => v0 | Orelse => v1) = v1 -/
abbrev lop_CASE {γ : Type w} := (@lop.casesOn (fun _ => γ))

/- HOL4: lop2num_thm
⊢ lop2num Andalso = 0 ∧ lop2num Orelse = 1 -/
def lop2num : lop → Nat
  | .Andalso => 0
  | .Orelse => 1

/- HOL4: lop_BIJ leaves num2lop unspecified on indices outside the enumeration. -/
noncomputable opaque num2lopOutside : Nat → lop := fun _ => bool.ARB

/- HOL4: lop_BIJ defines the inverse on the lop enumeration. -/
noncomputable def num2lop : Nat → lop
  | 0 => .Andalso
  | 1 => .Orelse
  | n => num2lopOutside n

/- HOL4: locs_case_def
⊢ (∀v f. locs_CASE NoLocs v f = v) ∧ ∀a0 a1 v f. locs_CASE (Locs a0 a1) v f = f a0 a1 -/
abbrev locs_CASE {γ : Type w} := (@locs.casesOn (fun _ => γ))

/- HOL4: lit_case_def
⊢ (∀a0 f f0 f1 f2 f3 f4. lit_CASE (IntLit a0) f f0 f1 f2 f3 f4 = f a0) ∧
  (∀a0 f f0 f1 f2 f3 f4. lit_CASE (Char a0) f f0 f1 f2 f3 f4 = f0 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4. lit_CASE (StrLit a0) f f0 f1 f2 f3 f4 = f1 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4. lit_CASE (Word8 a0) f f0 f1 f2 f3 f4 = f2 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4. lit_CASE (Word64 a0) f f0 f1 f2 f3 f4 = f3 a0) ∧
  ∀a0 f f0 f1 f2 f3 f4. lit_CASE (Float64 a0) f f0 f1 f2 f3 f4 = f4 a0 -/
abbrev lit_CASE {γ : Type w} := (@lit.casesOn (fun _ => γ))

/- HOL4: exp_case_def
⊢ (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14.
     exp_CASE (Raise a0) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 = f a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14.
     exp_CASE (Handle a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 = f0 a0 a1) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14.
     exp_CASE (Lit a0) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 = f1 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14.
     exp_CASE (Con a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 = f2 a0 a1) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14.
     exp_CASE (Var a0) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 = f3 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14.
     exp_CASE (Fun a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 = f4 a0 a1) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14.
     exp_CASE (App a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 = f5 a0 a1) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14.
     exp_CASE (Log a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 = f6 a0 a1 a2) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14.
     exp_CASE (If a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 = f7 a0 a1 a2) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14.
     exp_CASE (Mat a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 = f8 a0 a1) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14.
     exp_CASE (Let a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 = f9 a0 a1 a2) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14.
     exp_CASE (Letrec a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 = f10 a0 a1) ∧ -/
abbrev exp_CASE {γ : Type w} := (@exp.casesOn (fun _ => γ))

/- HOL4: div_round_case_def
⊢ (∀v0 v1. (case TowardsZero of TowardsZero => v0 | RoundDown => v1) = v0) ∧
  ∀v0 v1. (case RoundDown of TowardsZero => v0 | RoundDown => v1) = v1 -/
abbrev div_round_CASE {γ : Type w} := (@div_round.casesOn (fun _ => γ))

/- HOL4: div_round2num_thm
⊢ div_round2num TowardsZero = 0 ∧ div_round2num RoundDown = 1 -/
def div_round2num : div_round → Nat
  | .TowardsZero => 0
  | .RoundDown => 1

/- HOL4: div_round_BIJ leaves num2div_round unspecified on indices outside the enumeration. -/
noncomputable opaque num2div_roundOutside : Nat → div_round := fun _ => bool.ARB

/- HOL4: div_round_BIJ defines the inverse on the div_round enumeration. -/
noncomputable def num2div_round : Nat → div_round
  | 0 => .TowardsZero
  | 1 => .RoundDown
  | n => num2div_roundOutside n

/- HOL4: dec_case_def
⊢ (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6 f7. dec_CASE (Dlet a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 f7 = f a0 a1 a2) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7. dec_CASE (Dletrec a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 = f0 a0 a1) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7. dec_CASE (Dtype a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 = f1 a0 a1) ∧
  (∀a0 a1 a2 a3 f f0 f1 f2 f3 f4 f5 f6 f7. dec_CASE (Dtabbrev a0 a1 a2 a3) f f0 f1 f2 f3 f4 f5 f6 f7 = f2 a0 a1 a2 a3) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6 f7. dec_CASE (Dexn a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 f7 = f3 a0 a1 a2) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7. dec_CASE (Dmod a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 = f4 a0 a1) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7. dec_CASE (Dlocal a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 = f5 a0 a1) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7. dec_CASE (Denv a0) f f0 f1 f2 f3 f4 f5 f6 f7 = f6 a0) ∧
  ∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7. dec_CASE (Dopen a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 = f7 a0 a1 -/
abbrev dec_CASE {γ : Type w} := (@dec.casesOn (fun _ => γ))

/- HOL4: ast_t_case_def
⊢ (∀a0 f f0 f1 f2. ast_t_CASE (Atvar a0) f f0 f1 f2 = f a0) ∧
  (∀a0 a1 f f0 f1 f2. ast_t_CASE (Atfun a0 a1) f f0 f1 f2 = f0 a0 a1) ∧
  (∀a0 f f0 f1 f2. ast_t_CASE (Attup a0) f f0 f1 f2 = f1 a0) ∧
  ∀a0 a1 f f0 f1 f2. ast_t_CASE (Atapp a0 a1) f f0 f1 f2 = f2 a0 a1 -/
abbrev ast_t_CASE {γ : Type w} := (@ast_t.casesOn (fun _ => γ))

/- HOL4: arith_case_def
⊢ (∀v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1. arith_CASE Add v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1 = v) ∧
  (∀v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1. arith_CASE Sub v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1 = v0) ∧
  (∀v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1. arith_CASE Mul v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1 = v1) ∧
  (∀a0 v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1. arith_CASE (Div a0) v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1 = f a0) ∧
  (∀a0 v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1. arith_CASE (Mod a0) v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1 = f0 a0) ∧
  (∀v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1. arith_CASE Neg v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1 = v2) ∧
  (∀v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1. arith_CASE And v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1 = v3) ∧
  (∀v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1. arith_CASE Xor v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1 = v4) ∧
  (∀v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1. arith_CASE Or v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1 = v5) ∧
  (∀v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1. arith_CASE Not v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1 = v6) ∧
  (∀v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1. arith_CASE Absolute v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1 = v7) ∧
  (∀v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1. arith_CASE Sqrt v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1 = v8) ∧
  (∀v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1. arith_CASE FMA v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1 = v9) ∧
  ∀a0 v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1. arith_CASE (Shift a0) v v0 v1 f f0 v2 v3 v4 v5 v6 v7 v8 v9 f1 = f1 a0 -/
abbrev arith_CASE {γ : Type w} := (@arith.casesOn (fun _ => γ))

/- HOL4: word_size_size_def
⊢ ∀x. word_size_size x = 0 -/
def word_size_size : word_size → Nat
  | _ => 0

/- HOL4: thunk_mode_size_def
⊢ ∀x. thunk_mode_size x = 0 -/
def thunk_mode_size : thunk_mode → Nat
  | _ => 0

/- HOL4: shift_size_def
⊢ ∀x. shift_size x = 0 -/
def shift_size : shift → Nat
  | _ => 0

/- HOL4: div_round_size_def
⊢ ∀x. div_round_size x = 0 -/
def div_round_size : div_round → Nat
  | _ => 0

/- HOL4: opb_size_def
⊢ ∀x. opb_size x = 0 -/
def opb_size : opb → Nat
  | _ => 0

/- HOL4: lop_size_def
⊢ ∀x. lop_size x = 0 -/
def lop_size : lop → Nat
  | _ => 0

/- HOL4: thunk_op_size_def
⊢ (∀a0. thunk_op_size (AllocThunk a0) = 1 + thunk_mode_size a0) ∧
  (∀a0. thunk_op_size (UpdateThunk a0) = 1 + thunk_mode_size a0) ∧ thunk_op_size ForceThunk = 0 -/
def thunk_op_size : thunk_op → Nat
  | .AllocThunk a0 => 1 + thunk_mode_size a0
  | .UpdateThunk a0 => 1 + thunk_mode_size a0
  | .ForceThunk => 0

/- HOL4: test_size_def
⊢ test_size Equal = 0 ∧ (∀a0. test_size (Compare a0) = 1 + opb_size a0) ∧
  ∀a0. test_size (AltCompare a0) = 1 + opb_size a0 -/
def test_size : test → Nat
  | .Equal => 0
  | .Compare a0 => 1 + opb_size a0
  | .AltCompare a0 => 1 + opb_size a0

/- HOL4: prim_type_size_def
⊢ prim_type_size BoolT = 0 ∧ prim_type_size IntT = 0 ∧ prim_type_size CharT = 0 ∧ prim_type_size StrT = 0 ∧
  (∀a0. prim_type_size (WordT a0) = 1 + word_size_size a0) ∧ prim_type_size Float64T = 0 -/
def prim_type_size : prim_type → Nat
  | .BoolT => 0
  | .IntT => 0
  | .CharT => 0
  | .StrT => 0
  | .WordT a0 => 1 + word_size_size a0
  | .Float64T => 0

/- HOL4: arith_size_def
⊢ arith_size Add = 0 ∧ arith_size Sub = 0 ∧ arith_size Mul = 0 ∧ (∀a0. arith_size (Div a0) = 1 + div_round_size a0) ∧
  (∀a0. arith_size (Mod a0) = 1 + div_round_size a0) ∧ arith_size Neg = 0 ∧ arith_size And = 0 ∧ arith_size Xor = 0 ∧
  arith_size Or = 0 ∧ arith_size Not = 0 ∧ arith_size Absolute = 0 ∧ arith_size Sqrt = 0 ∧ arith_size FMA = 0 ∧
  ∀a0. arith_size (Shift a0) = 1 + shift_size a0 -/
def arith_size : arith → Nat
  | .Add => 0
  | .Sub => 0
  | .Mul => 0
  | .Div a0 => 1 + div_round_size a0
  | .Mod a0 => 1 + div_round_size a0
  | .Neg => 0
  | .And => 0
  | .Xor => 0
  | .Or => 0
  | .Not => 0
  | .Absolute => 0
  | .Sqrt => 0
  | .FMA => 0
  | .Shift a0 => 1 + shift_size a0

/- HOL4: shape_assert_size_def
⊢ shape_assert_size AnyA = 0 ∧ (∀a0. shape_assert_size (PrimA a0) = 1 + prim_type_size a0) ∧
  (∀a0. shape_assert_size (ConsA a0) = 1 + id_size mlstring_size mlstring_size a0) ∧
  (∀a0. shape_assert_size (TupleA a0) = 1 + list_size shape_assert_size a0) ∧
  ∀a0. shape_assert_size (ListA a0) = 1 + shape_assert_size a0 -/
def shape_assert_size : shape_assert → Nat
  | .AnyA => 0
  | .PrimA a0 => 1 + prim_type_size a0
  | .ConsA a0 => 1 + «namespace».id_size mlstring.mlstring_size mlstring.mlstring_size a0
  | .TupleA a0 => 1 + list.list_size (fun x => shape_assert_size x.val) a0.attach
  | .ListA a0 => 1 + shape_assert_size a0
termination_by x => sizeOf x
decreasing_by
  all_goals
    first
    | have h := List.sizeOf_lt_of_mem x.property
      simp_wf <;> omega
    | simp_wf <;> omega

/- HOL4: op_size_def
⊢ (∀a0 a1. op_size (Arith a0 a1) = 1 + (arith_size a0 + prim_type_size a1)) ∧
  (∀a0. op_size (UnsafeIndexArith a0) = 1 + arith_size a0) ∧ (∀a0. op_size (UnsafeIndexTest a0) = 1 + test_size a0) ∧
  (∀a0 a1. op_size (FromTo a0 a1) = 1 + (prim_type_size a0 + prim_type_size a1)) ∧ op_size Equality = 0 ∧
  op_size PolyCompare = 0 ∧ op_size PtrEq = 0 ∧
  (∀a0 a1. op_size (Test a0 a1) = 1 + (test_size a0 + prim_type_size a1)) ∧ op_size Opapp = 0 ∧ op_size Opassign = 0 ∧
  op_size Opref = 0 ∧ op_size Opderef = 0 ∧ op_size Aw8alloc = 0 ∧ op_size Aw8sub = 0 ∧ op_size Aw8length = 0 ∧
  op_size Aw8ScanEq = 0 ∧ op_size Aw8ScanNeq = 0 ∧ op_size Aw8update = 0 ∧ op_size Aw8subBit = 0 ∧
  op_size Aw8updateBit = 0 ∧ op_size CopyStrStr = 0 ∧ op_size CopyStrAw8 = 0 ∧ op_size CopyAw8Str = 0 ∧
  op_size CopyAw8Aw8 = 0 ∧ op_size CopyVecVec = 0 ∧ op_size CopyVecArr = 0 ∧ op_size CopyArrVec = 0 ∧
  op_size CopyArrArr = 0 ∧ op_size XorAw8Str_unsafe = 0 ∧ op_size Implode = 0 ∧ op_size Explode = 0 ∧
  op_size Strsub = 0 ∧ op_size Strlen = 0 ∧ op_size StrScanEq = 0 ∧ op_size StrScanNeq = 0 ∧ op_size Strcat = 0 ∧
  op_size VfromList = 0 ∧ op_size Vsub = 0 ∧ op_size Vlength = 0 ∧ op_size Aalloc = 0 ∧ op_size AallocEmpty = 0 ∧
  op_size AallocFixed = 0 ∧ op_size Asub = 0 ∧ op_size Alength = 0 ∧ op_size Aupdate = 0 ∧ op_size Strsub_unsafe = 0 ∧
  op_size Vsub_unsafe = 0 ∧ op_size Asub_unsafe = 0 ∧ op_size Aupdate_unsafe = 0 ∧ op_size Aw8sub_unsafe = 0 ∧
  op_size Aw8update_unsafe = 0 ∧ op_size Aw8subBit_unsafe = 0 ∧ op_size Aw8updateBit_unsafe = 0 ∧
  (∀a0. op_size (ThunkOp a0) = 1 + thunk_op_size a0) ∧ op_size ListAppend = 0 ∧ op_size ConfigGC = 0 ∧
  (∀a0. op_size (FFI a0) = 1 + mlstring_size a0) ∧ op_size Eval = 0 ∧ op_size Env_id = 0 -/
def op_size : op → Nat
  | .Arith a0 a1 => 1 + (arith_size a0 + prim_type_size a1)
  | .UnsafeIndexArith a0 => 1 + arith_size a0
  | .UnsafeIndexTest a0 => 1 + test_size a0
  | .FromTo a0 a1 => 1 + (prim_type_size a0 + prim_type_size a1)
  | .Test a0 a1 => 1 + (test_size a0 + prim_type_size a1)
  | .ThunkOp a0 => 1 + thunk_op_size a0
  | .FFI a0 => 1 + mlstring.mlstring_size a0
  | _ => 0

/- HOL4: locs_size_def
⊢ locs_size NoLocs = 0 ∧
  ∀a0 a1. locs_size (Locs a0 a1) = 1 + (pair_size (λv. 0) (λv. 0) a0 + pair_size (λv. 0) (λv. 0) a1) -/
def locs_size : locs → Nat
  | .NoLocs => 0
  | .Locs a0 a1 =>
    1 + (pair.pair_size (fun _ => 0) (fun _ => 0) a0 + pair.pair_size (fun _ => 0) (fun _ => 0) a1)

/- HOL4: lit_size_def
⊢ (∀a0. lit_size (IntLit a0) = 1) ∧ (∀a0. lit_size (Char a0) = 1 + char_size a0) ∧
  (∀a0. lit_size (StrLit a0) = 1 + mlstring_size a0) ∧ (∀a0. lit_size (Word8 a0) = 1 + w2n a0) ∧
  (∀a0. lit_size (Word64 a0) = 1 + w2n a0) ∧ ∀a0. lit_size (Float64 a0) = 1 + w2n a0 -/
def lit_size : lit → Nat
  | .IntLit _ => 1
  | .Char a0 => 1 + string.char_size a0
  | .StrLit a0 => 1 + mlstring.mlstring_size a0
  | .Word8 a0 => 1 + BitVec.toNat a0
  | .Word64 a0 => 1 + BitVec.toNat a0
  | .Float64 a0 => 1 + BitVec.toNat a0

/- HOL4: ast_t_size_def
⊢ (∀a0. ast_t_size (Atvar a0) = 1 + mlstring_size a0) ∧
  (∀a0 a1. ast_t_size (Atfun a0 a1) = 1 + (ast_t_size a0 + ast_t_size a1)) ∧
  (∀a0. ast_t_size (Attup a0) = 1 + list_size ast_t_size a0) ∧
  ∀a0 a1. ast_t_size (Atapp a0 a1) = 1 + (list_size ast_t_size a0 + id_size mlstring_size mlstring_size a1) -/
def ast_t_size : ast_t → Nat
  | .Atvar a0 => 1 + mlstring.mlstring_size a0
  | .Atfun a0 a1 => 1 + (ast_t_size a0 + ast_t_size a1)
  | .Attup a0 => 1 + list.list_size (fun x => ast_t_size x.val) a0.attach
  | .Atapp a0 a1 => 1 + (list.list_size (fun x => ast_t_size x.val) a0.attach + «namespace».id_size mlstring.mlstring_size mlstring.mlstring_size a1)
termination_by x => sizeOf x
decreasing_by
  all_goals
    first
    | have h := List.sizeOf_lt_of_mem x.property
      simp_wf <;> omega
    | simp_wf <;> omega

/- HOL4: pat_size_def
⊢ pat_size Pany = 0 ∧ (∀a0. pat_size (Pvar a0) = 1 + mlstring_size a0) ∧ (∀a0. pat_size (Plit a0) = 1 + lit_size a0) ∧
  (∀a0 a1. pat_size (Pcon a0 a1) = 1 + (option_size (id_size mlstring_size mlstring_size) a0 + list_size pat_size a1)) ∧
  (∀a0. pat_size (Pref a0) = 1 + pat_size a0) ∧ (∀a0 a1. pat_size (Pas a0 a1) = 1 + (pat_size a0 + mlstring_size a1)) ∧
  ∀a0 a1. pat_size (Ptannot a0 a1) = 1 + (pat_size a0 + ast_t_size a1) -/
def pat_size : pat → Nat
  | .Pany => 0
  | .Pvar a0 => 1 + mlstring.mlstring_size a0
  | .Plit a0 => 1 + lit_size a0
  | .Pcon a0 a1 => 1 + (option.option_size («namespace».id_size mlstring.mlstring_size mlstring.mlstring_size) a0 + list.list_size (fun x => pat_size x.val) a1.attach)
  | .Pref a0 => 1 + pat_size a0
  | .Pas a0 a1 => 1 + (pat_size a0 + mlstring.mlstring_size a1)
  | .Ptannot a0 a1 => 1 + (pat_size a0 + ast_t_size a1)
termination_by x => sizeOf x
decreasing_by
  all_goals
    first
    | have h := List.sizeOf_lt_of_mem x.property
      simp_wf <;> omega
    | simp_wf <;> omega

namespace Aux

theorem sizeOf_snd_lt [SizeOf α] [SizeOf β] (p : α × β) : sizeOf p.2 < sizeOf p := by
  cases p
  simp_wf
  omega

end Aux

/- HOL4: exp_size_def
⊢ (∀a0. exp_size (Raise a0) = 1 + exp_size a0) ∧
  (∀a0 a1. exp_size (Handle a0 a1) = 1 + (exp_size a0 + list_size (pair_size pat_size exp_size) a1)) ∧
  (∀a0. exp_size (Lit a0) = 1 + lit_size a0) ∧
  (∀a0 a1. exp_size (Con a0 a1) = 1 + (option_size (id_size mlstring_size mlstring_size) a0 + list_size exp_size a1)) ∧
  (∀a0. exp_size (Var a0) = 1 + id_size mlstring_size mlstring_size a0) ∧
  (∀a0 a1. exp_size (Fun a0 a1) = 1 + (mlstring_size a0 + exp_size a1)) ∧
  (∀a0 a1. exp_size (App a0 a1) = 1 + (op_size a0 + list_size exp_size a1)) ∧
  (∀a0 a1 a2. exp_size (Log a0 a1 a2) = 1 + (lop_size a0 + (exp_size a1 + exp_size a2))) ∧
  (∀a0 a1 a2. exp_size (If a0 a1 a2) = 1 + (exp_size a0 + (exp_size a1 + exp_size a2))) ∧
  (∀a0 a1. exp_size (Mat a0 a1) = 1 + (exp_size a0 + list_size (pair_size pat_size exp_size) a1)) ∧
  (∀a0 a1 a2. exp_size (Let a0 a1 a2) = 1 + (option_size mlstring_size a0 + (exp_size a1 + exp_size a2))) ∧
  (∀a0 a1.
     exp_size (Letrec a0 a1) =
     1 + (list_size (pair_size mlstring_size (pair_size mlstring_size exp_size)) a0 + exp_size a1)) ∧
  (∀a0 a1. exp_size (Tannot a0 a1) = 1 + (exp_size a0 + ast_t_size a1)) ∧
  (∀a0 a1. exp_size (Lannot a0 a1) = 1 + (exp_size a0 + locs_size a1)) ∧
  (∀a0 a1. exp_size (Open a0 a1) = 1 + (list_size mlstring_size a0 + exp_size a1)) ∧
  ∀a0 a1. exp_size (Assert a0 a1) = 1 + (exp_size a0 + shape_assert_size a1) -/
def exp_size : exp → Nat
  | .Raise a0 => 1 + exp_size a0
  | .Handle a0 a1 => 1 + (exp_size a0 + list.list_size (fun x => 1 + (pat_size x.val.1 + exp_size x.val.2)) a1.attach)
  | .Lit a0 => 1 + lit_size a0
  | .Con a0 a1 => 1 + (option.option_size («namespace».id_size mlstring.mlstring_size mlstring.mlstring_size) a0 + list.list_size (fun x => exp_size x.val) a1.attach)
  | .Ident a0 => 1 + «namespace».id_size mlstring.mlstring_size mlstring.mlstring_size a0
  | .Fun a0 a1 => 1 + (mlstring.mlstring_size a0 + exp_size a1)
  | .App a0 a1 => 1 + (op_size a0 + list.list_size (fun x => exp_size x.val) a1.attach)
  | .Log a0 a1 a2 => 1 + (lop_size a0 + (exp_size a1 + exp_size a2))
  | .If a0 a1 a2 => 1 + (exp_size a0 + (exp_size a1 + exp_size a2))
  | .Mat a0 a1 => 1 + (exp_size a0 + list.list_size (fun x => 1 + (pat_size x.val.1 + exp_size x.val.2)) a1.attach)
  | .Let a0 a1 a2 => 1 + (option.option_size mlstring.mlstring_size a0 + (exp_size a1 + exp_size a2))
  | .Letrec a0 a1 => 1 + (list.list_size (fun x => 1 + (mlstring.mlstring_size x.val.1 + (1 + (mlstring.mlstring_size x.val.2.1 + exp_size x.val.2.2)))) a0.attach + exp_size a1)
  | .Tannot a0 a1 => 1 + (exp_size a0 + ast_t_size a1)
  | .Lannot a0 a1 => 1 + (exp_size a0 + locs_size a1)
  | .Open a0 a1 => 1 + (list.list_size mlstring.mlstring_size a0 + exp_size a1)
  | .Assert a0 a1 => 1 + (exp_size a0 + shape_assert_size a1)
termination_by x => sizeOf x
decreasing_by
  all_goals
    first
    | have h := List.sizeOf_lt_of_mem x.property
      try have h₁ := Aux.sizeOf_snd_lt x.val
      try have h₂ := Aux.sizeOf_snd_lt x.val.2
      simp_wf <;> omega
    | simp_wf <;> omega

/- HOL4: dec_size_def
⊢ (∀a0 a1 a2. dec_size (Dlet a0 a1 a2) = 1 + (locs_size a0 + (pat_size a1 + exp_size a2))) ∧
  (∀a0 a1.
     dec_size (Dletrec a0 a1) =
     1 + (locs_size a0 + list_size (pair_size mlstring_size (pair_size mlstring_size exp_size)) a1)) ∧
  (∀a0 a1.
     dec_size (Dtype a0 a1) =
     1 +
     (locs_size a0 +
      list_size
        (pair_size (list_size mlstring_size)
           (pair_size mlstring_size (list_size (pair_size mlstring_size (list_size ast_t_size))))) a1)) ∧
  (∀a0 a1 a2 a3.
     dec_size (Dtabbrev a0 a1 a2 a3) =
     1 + (locs_size a0 + (list_size mlstring_size a1 + (mlstring_size a2 + ast_t_size a3)))) ∧
  (∀a0 a1 a2. dec_size (Dexn a0 a1 a2) = 1 + (locs_size a0 + (mlstring_size a1 + list_size ast_t_size a2))) ∧
  (∀a0 a1. dec_size (Dmod a0 a1) = 1 + (mlstring_size a0 + list_size dec_size a1)) ∧
  (∀a0 a1. dec_size (Dlocal a0 a1) = 1 + (list_size dec_size a0 + list_size dec_size a1)) ∧
  (∀a0. dec_size (Denv a0) = 1 + mlstring_size a0) ∧
  ∀a0 a1. dec_size (Dopen a0 a1) = 1 + (locs_size a0 + list_size mlstring_size a1) -/
def dec_size : dec → Nat
  | .Dlet a0 a1 a2 => 1 + (locs_size a0 + (pat_size a1 + exp_size a2))
  | .Dletrec a0 a1 => 1 + (locs_size a0 + list.list_size (pair.pair_size mlstring.mlstring_size (pair.pair_size mlstring.mlstring_size exp_size)) a1)
  | .Dtype a0 a1 => 1 + (locs_size a0 + list.list_size (pair.pair_size (list.list_size mlstring.mlstring_size) (pair.pair_size mlstring.mlstring_size (list.list_size (pair.pair_size mlstring.mlstring_size (list.list_size ast_t_size))))) a1)
  | .Dtabbrev a0 a1 a2 a3 => 1 + (locs_size a0 + (list.list_size mlstring.mlstring_size a1 + (mlstring.mlstring_size a2 + ast_t_size a3)))
  | .Dexn a0 a1 a2 => 1 + (locs_size a0 + (mlstring.mlstring_size a1 + list.list_size ast_t_size a2))
  | .Dmod a0 a1 => 1 + (mlstring.mlstring_size a0 + list.list_size (fun x => dec_size x.val) a1.attach)
  | .Dlocal a0 a1 => 1 + (list.list_size (fun x => dec_size x.val) a0.attach + list.list_size (fun x => dec_size x.val) a1.attach)
  | .Denv a0 => 1 + mlstring.mlstring_size a0
  | .Dopen a0 a1 => 1 + (locs_size a0 + list.list_size mlstring.mlstring_size a1)
termination_by x => sizeOf x
decreasing_by
  all_goals
    first
    | have h := List.sizeOf_lt_of_mem x.property
      simp_wf <;> omega
    | simp_wf <;> omega

section

set_option maxRecDepth 2048

/- HOL4: ast$thunk_op_CONS takes the right-associated sum of constructor argument products. -/
abbrev thunk_opRep :=
  Sum ast.thunk_mode (Sum ast.thunk_mode Unit)

/- HOL4: ast$thunk_op_CONS = thunk_op_ABS. -/
def thunk_op_CONS : thunk_opRep → ast.thunk_op
  | .inl (x0) => .AllocThunk x0
  | .inr (.inl (x0)) => .UpdateThunk x0
  | .inr (.inr (())) => .ForceThunk

/- HOL4: ast$thunk_op_ABS is the abstraction in thunk_op_ABSREP. -/
abbrev thunk_op_ABS : thunk_opRep → ast.thunk_op := thunk_op_CONS

/- HOL4: ast$thunk_op_REP is the representation in thunk_op_ABSREP. -/
def thunk_op_REP : ast.thunk_op → thunk_opRep
  | .AllocThunk x0 => .inl (x0)
  | .UpdateThunk x0 => .inr (.inl (x0))
  | .ForceThunk => .inr (.inr (()))

/- HOL4: ast$test_CONS takes the right-associated sum of constructor argument products. -/
abbrev testRep :=
  Sum Unit (Sum ast.opb ast.opb)

/- HOL4: ast$test_CONS = test_ABS. -/
def test_CONS : testRep → ast.test
  | .inl () => .Equal
  | .inr (.inl (x0)) => .Compare x0
  | .inr (.inr (x0)) => .AltCompare x0

/- HOL4: ast$test_ABS is the abstraction in test_ABSREP. -/
abbrev test_ABS : testRep → ast.test := test_CONS

/- HOL4: ast$test_REP is the representation in test_ABSREP. -/
def test_REP : ast.test → testRep
  | .Equal => .inl ()
  | .Compare x0 => .inr (.inl (x0))
  | .AltCompare x0 => .inr (.inr (x0))

/- HOL4: ast$shape_assert_CONS takes the right-associated sum of constructor argument products. -/
abbrev shape_assertRep :=
  Sum Unit (Sum ast.prim_type (Sum («namespace».id ast.modN ast.conN) (Sum (List ast.shape_assert) ast.shape_assert)))

/- HOL4: ast$shape_assert_CONS. -/
def shape_assert_CONS : shape_assertRep → ast.shape_assert
  | .inl () => .AnyA
  | .inr (.inl (x0)) => .PrimA x0
  | .inr (.inr (.inl (x0))) => .ConsA x0
  | .inr (.inr (.inr (.inl (x0)))) => .TupleA x0
  | .inr (.inr (.inr (.inr (x0)))) => .ListA x0

/- HOL4: ast$prim_type_CONS takes the right-associated sum of constructor argument products. -/
abbrev prim_typeRep :=
  Sum Unit (Sum Unit (Sum Unit (Sum Unit (Sum ast.word_size Unit))))

/- HOL4: ast$prim_type_CONS = prim_type_ABS. -/
def prim_type_CONS : prim_typeRep → ast.prim_type
  | .inl () => .BoolT
  | .inr (.inl ()) => .IntT
  | .inr (.inr (.inl ())) => .CharT
  | .inr (.inr (.inr (.inl ()))) => .StrT
  | .inr (.inr (.inr (.inr (.inl (x0))))) => .WordT x0
  | .inr (.inr (.inr (.inr (.inr (()))))) => .Float64T

/- HOL4: ast$prim_type_ABS is the abstraction in prim_type_ABSREP. -/
abbrev prim_type_ABS : prim_typeRep → ast.prim_type := prim_type_CONS

/- HOL4: ast$prim_type_REP is the representation in prim_type_ABSREP. -/
def prim_type_REP : ast.prim_type → prim_typeRep
  | .BoolT => .inl ()
  | .IntT => .inr (.inl ())
  | .CharT => .inr (.inr (.inl ()))
  | .StrT => .inr (.inr (.inr (.inl ())))
  | .WordT x0 => .inr (.inr (.inr (.inr (.inl (x0)))))
  | .Float64T => .inr (.inr (.inr (.inr (.inr (())))))

/- HOL4: ast$pat_CONS takes the right-associated sum of constructor argument products. -/
abbrev patRep :=
  Sum Unit
    (Sum ast.varN
    (Sum ast.lit
    (Sum (Option («namespace».id ast.modN ast.conN) × List ast.pat)
    (Sum ast.pat
    (Sum (ast.pat × ast.varN) (ast.pat × ast.ast_t))))))

/- HOL4: ast$pat_CONS. -/
def pat_CONS : patRep → ast.pat
  | .inl () => .Pany
  | .inr (.inl (x0)) => .Pvar x0
  | .inr (.inr (.inl (x0))) => .Plit x0
  | .inr (.inr (.inr (.inl (x0, x1)))) => .Pcon x0 x1
  | .inr (.inr (.inr (.inr (.inl (x0))))) => .Pref x0
  | .inr (.inr (.inr (.inr (.inr (.inl (x0, x1)))))) => .Pas x0 x1
  | .inr (.inr (.inr (.inr (.inr (.inr ((x0, x1))))))) => .Ptannot x0 x1

/- HOL4: ast$op_CONS takes the right-associated sum of constructor argument products. -/
abbrev opRep :=
  Sum (ast.arith × ast.prim_type)
    (Sum ast.arith
    (Sum ast.test
    (Sum (ast.prim_type × ast.prim_type)
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum (ast.test × ast.prim_type)
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum ast.thunk_op
    (Sum Unit
    (Sum Unit
    (Sum mlstring.mlstring
    (Sum Unit Unit)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/- HOL4: ast$op_CONS = op_ABS. -/
def op_CONS : opRep → ast.op
  | .inl (x0, x1) => .Arith x0 x1
  | .inr (.inl (x0)) => .UnsafeIndexArith x0
  | .inr (.inr (.inl (x0))) => .UnsafeIndexTest x0
  | .inr (.inr (.inr (.inl (x0, x1)))) => .FromTo x0 x1
  | .inr (.inr (.inr (.inr (.inl ())))) => .Equality
  | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => .PolyCompare
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => .PtrEq
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1)))))))) => .Test x0 x1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))) => .Opapp
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))) => .Opassign
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))) => .Opref
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))) => .Opderef
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))) => .Aw8alloc
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))) => .Aw8sub
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))) => .Aw8length
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))) => .Aw8ScanEq
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))) => .Aw8ScanNeq
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))) => .Aw8update
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))) => .Aw8subBit
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))) => .Aw8updateBit
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))) => .CopyStrStr
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))) => .CopyStrAw8
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))) => .CopyAw8Str
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))) => .CopyAw8Aw8
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))) => .CopyVecVec
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))) => .CopyVecArr
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))) => .CopyArrVec
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))) => .CopyArrArr
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))) => .XorAw8Str_unsafe
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))) => .Implode
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))) => .Explode
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))) => .Strsub
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))) => .Strlen
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))) => .StrScanEq
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))) => .StrScanNeq
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))) => .Strcat
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))) => .VfromList
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))) => .Vsub
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))) => .Vlength
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))) => .Aalloc
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))))) => .AallocEmpty
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))))) => .AallocFixed
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))))))) => .Asub
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))))))) => .Alength
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))))))))) => .Aupdate
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))))))))) => .Strsub_unsafe
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))))))))))) => .Vsub_unsafe
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))))))))))) => .Asub_unsafe
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))))))))))))) => .Aupdate_unsafe
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))))))))))))) => .Aw8sub_unsafe
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))))))))))))))) => .Aw8update_unsafe
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))))))))))))))) => .Aw8subBit_unsafe
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))))))))))))))))) => .Aw8updateBit_unsafe
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0)))))))))))))))))))))))))))))))))))))))))))))))))))))) => .ThunkOp x0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))))))))))))))))))) => .ListAppend
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))))))))))))))))))) => .ConfigGC
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0))))))))))))))))))))))))))))))))))))))))))))))))))))))))) => .FFI x0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))))))))))))))))))))) => .Eval
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (())))))))))))))))))))))))))))))))))))))))))))))))))))))))))) => .Env_id

/- HOL4: ast$op_ABS is the abstraction in op_ABSREP. -/
abbrev op_ABS : opRep → ast.op := op_CONS

/- HOL4: ast$op_REP is the representation in op_ABSREP. -/
def op_REP : ast.op → opRep
  | .Arith x0 x1 => .inl (x0, x1)
  | .UnsafeIndexArith x0 => .inr (.inl (x0))
  | .UnsafeIndexTest x0 => .inr (.inr (.inl (x0)))
  | .FromTo x0 x1 => .inr (.inr (.inr (.inl (x0, x1))))
  | .Equality => .inr (.inr (.inr (.inr (.inl ()))))
  | .PolyCompare => .inr (.inr (.inr (.inr (.inr (.inl ())))))
  | .PtrEq => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
  | .Test x0 x1 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1))))))))
  | .Opapp => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))
  | .Opassign => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))
  | .Opref => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))
  | .Opderef => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))
  | .Aw8alloc => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))
  | .Aw8sub => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))
  | .Aw8length => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))
  | .Aw8ScanEq => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))
  | .Aw8ScanNeq => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))
  | .Aw8update => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))
  | .Aw8subBit => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))
  | .Aw8updateBit => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))
  | .CopyStrStr => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))
  | .CopyStrAw8 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))
  | .CopyAw8Str => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))
  | .CopyAw8Aw8 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))
  | .CopyVecVec => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))
  | .CopyVecArr => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))
  | .CopyArrVec => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))
  | .CopyArrArr => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))
  | .XorAw8Str_unsafe => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))
  | .Implode => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))
  | .Explode => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))
  | .Strsub => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))
  | .Strlen => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))
  | .StrScanEq => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))
  | .StrScanNeq => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))
  | .Strcat => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))
  | .VfromList => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))
  | .Vsub => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))
  | .Vlength => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))
  | .Aalloc => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))))
  | .AallocEmpty => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))))
  | .AallocFixed => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))))))
  | .Asub => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))))))
  | .Alength => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))))))))
  | .Aupdate => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))))))))
  | .Strsub_unsafe => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))))))))))
  | .Vsub_unsafe => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))))))))))
  | .Asub_unsafe => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))))))))))))
  | .Aupdate_unsafe => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))))))))))))
  | .Aw8sub_unsafe => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))))))))))))))
  | .Aw8update_unsafe => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))))))))))))))
  | .Aw8subBit_unsafe => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))))))))))))))))
  | .Aw8updateBit_unsafe => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))))))))))))))))
  | .ThunkOp x0 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0))))))))))))))))))))))))))))))))))))))))))))))))))))))
  | .ListAppend => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))))))))))))))))))))))))))))))))))))))))
  | .ConfigGC => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))))))))))))))))))))
  | .FFI x0 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  | .Eval => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  | .Env_id => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (()))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/- HOL4: ast$locs_CONS takes the right-associated sum of constructor argument products. -/
abbrev locsRep :=
  Sum Unit ((Int × Int) × (Int × Int))

/- HOL4: ast$locs_CONS = locs_ABS. -/
def locs_CONS : locsRep → ast.locs
  | .inl () => .NoLocs
  | .inr ((x0, x1)) => .Locs x0 x1

/- HOL4: ast$locs_ABS is the abstraction in locs_ABSREP. -/
abbrev locs_ABS : locsRep → ast.locs := locs_CONS

/- HOL4: ast$locs_REP is the representation in locs_ABSREP. -/
def locs_REP : ast.locs → locsRep
  | .NoLocs => .inl ()
  | .Locs x0 x1 => .inr ((x0, x1))

/- HOL4: ast$lit_CONS takes the right-associated sum of constructor argument products. -/
abbrev litRep :=
  Sum Int (Sum string.char (Sum mlstring.mlstring (Sum (BitVec 8) (Sum (BitVec 64) (BitVec 64)))))

/- HOL4: ast$lit_CONS = lit_ABS. -/
def lit_CONS : litRep → ast.lit
  | .inl (x0) => .IntLit x0
  | .inr (.inl (x0)) => .Char x0
  | .inr (.inr (.inl (x0))) => .StrLit x0
  | .inr (.inr (.inr (.inl (x0)))) => .Word8 x0
  | .inr (.inr (.inr (.inr (.inl (x0))))) => .Word64 x0
  | .inr (.inr (.inr (.inr (.inr (x0))))) => .Float64 x0

/- HOL4: ast$lit_ABS is the abstraction in lit_ABSREP. -/
abbrev lit_ABS : litRep → ast.lit := lit_CONS

/- HOL4: ast$lit_REP is the representation in lit_ABSREP. -/
def lit_REP : ast.lit → litRep
  | .IntLit x0 => .inl (x0)
  | .Char x0 => .inr (.inl (x0))
  | .StrLit x0 => .inr (.inr (.inl (x0)))
  | .Word8 x0 => .inr (.inr (.inr (.inl (x0))))
  | .Word64 x0 => .inr (.inr (.inr (.inr (.inl (x0)))))
  | .Float64 x0 => .inr (.inr (.inr (.inr (.inr (x0)))))

/- HOL4: ast$exp_CONS takes the right-associated sum of constructor argument products. -/
abbrev expRep :=
  Sum ast.exp
    (Sum (ast.exp × (List (ast.pat × ast.exp)))
    (Sum ast.lit
    (Sum (Option («namespace».id ast.modN ast.conN) × List ast.exp)
    (Sum («namespace».id ast.modN ast.varN)
    (Sum (ast.varN × ast.exp)
    (Sum (ast.op × List ast.exp)
    (Sum (ast.lop × ast.exp × ast.exp)
    (Sum (ast.exp × ast.exp × ast.exp)
    (Sum (ast.exp × (List (ast.pat × ast.exp)))
    (Sum (Option ast.varN × ast.exp × ast.exp)
    (Sum ((List (ast.varN × ast.varN × ast.exp)) × ast.exp)
    (Sum (ast.exp × ast.ast_t)
    (Sum (ast.exp × ast.locs)
    (Sum (List ast.modN × ast.exp) (ast.exp × ast.shape_assert)))))))))))))))

/- HOL4: ast$exp_CONS. -/
def exp_CONS : expRep → ast.exp
  | .inl (x0) => .Raise x0
  | .inr (.inl (x0, x1)) => .Handle x0 x1
  | .inr (.inr (.inl (x0))) => .Lit x0
  | .inr (.inr (.inr (.inl (x0, x1)))) => .Con x0 x1
  | .inr (.inr (.inr (.inr (.inl (x0))))) => .Ident x0
  | .inr (.inr (.inr (.inr (.inr (.inl (x0, x1)))))) => .Fun x0 x1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1))))))) => .App x0 x1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1, x2)))))))) => .Log x0 x1 x2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1, x2))))))))) => .If x0 x1 x2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1)))))))))) => .Mat x0 x1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1, x2))))))))))) => .Let x0 x1 x2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1)))))))))))) => .Letrec x0 x1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1))))))))))))) => .Tannot x0 x1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1)))))))))))))) => .Lannot x0 x1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1))))))))))))))) => .Open x0 x1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ((x0, x1)))))))))))))))) => .Assert x0 x1

/- HOL4: ast$dec_CONS takes the right-associated sum of constructor argument products. -/
abbrev decRep :=
  Sum (ast.locs × ast.pat × ast.exp)
    (Sum (ast.locs × (List (ast.varN × ast.varN × ast.exp)))
    (Sum (ast.locs × ast.type_def)
    (Sum (ast.locs × List ast.tvarN × ast.typeN × ast.ast_t)
    (Sum (ast.locs × ast.conN × List ast.ast_t)
    (Sum (ast.modN × List ast.dec)
    (Sum (List ast.dec × List ast.dec)
    (Sum ast.tvarN (ast.locs × List ast.modN))))))))

/- HOL4: ast$dec_CONS. -/
def dec_CONS : decRep → ast.dec
  | .inl (x0, x1, x2) => .Dlet x0 x1 x2
  | .inr (.inl (x0, x1)) => .Dletrec x0 x1
  | .inr (.inr (.inl (x0, x1))) => .Dtype x0 x1
  | .inr (.inr (.inr (.inl (x0, x1, x2, x3)))) => .Dtabbrev x0 x1 x2 x3
  | .inr (.inr (.inr (.inr (.inl (x0, x1, x2))))) => .Dexn x0 x1 x2
  | .inr (.inr (.inr (.inr (.inr (.inl (x0, x1)))))) => .Dmod x0 x1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1))))))) => .Dlocal x0 x1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0)))))))) => .Denv x0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ((x0, x1))))))))) => .Dopen x0 x1

/- HOL4: ast$ast_t_CONS takes the right-associated sum of constructor argument products. -/
abbrev ast_tRep :=
  Sum ast.tvarN (Sum (ast.ast_t × ast.ast_t) (Sum (List ast.ast_t) (List ast.ast_t × «namespace».id ast.modN ast.typeN)))

/- HOL4: ast$ast_t_CONS. -/
def ast_t_CONS : ast_tRep → ast.ast_t
  | .inl (x0) => .Atvar x0
  | .inr (.inl (x0, x1)) => .Atfun x0 x1
  | .inr (.inr (.inl (x0))) => .Attup x0
  | .inr (.inr (.inr ((x0, x1)))) => .Atapp x0 x1

/- HOL4: ast$arith_CONS takes the right-associated sum of constructor argument products. -/
abbrev arithRep :=
  Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum ast.div_round
    (Sum ast.div_round
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit
    (Sum Unit ast.shift))))))))))))

/- HOL4: ast$arith_CONS = arith_ABS. -/
def arith_CONS : arithRep → ast.arith
  | .inl () => .Add
  | .inr (.inl ()) => .Sub
  | .inr (.inr (.inl ())) => .Mul
  | .inr (.inr (.inr (.inl (x0)))) => .Div x0
  | .inr (.inr (.inr (.inr (.inl (x0))))) => .Mod x0
  | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => .Neg
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => .And
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => .Xor
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))) => .Or
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))) => .Not
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))) => .Absolute
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))) => .Sqrt
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))) => .FMA
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (x0))))))))))))) => .Shift x0

/- HOL4: ast$arith_ABS is the abstraction in arith_ABSREP. -/
abbrev arith_ABS : arithRep → ast.arith := arith_CONS

/- HOL4: ast$arith_REP is the representation in arith_ABSREP. -/
def arith_REP : ast.arith → arithRep
  | .Add => .inl ()
  | .Sub => .inr (.inl ())
  | .Mul => .inr (.inr (.inl ()))
  | .Div x0 => .inr (.inr (.inr (.inl (x0))))
  | .Mod x0 => .inr (.inr (.inr (.inr (.inl (x0)))))
  | .Neg => .inr (.inr (.inr (.inr (.inr (.inl ())))))
  | .And => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
  | .Xor => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
  | .Or => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))
  | .Not => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))
  | .Absolute => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))
  | .Sqrt => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))
  | .FMA => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))
  | .Shift x0 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (x0)))))))))))))

end

end ast
