import CakeML.Misc.Misc
import CakeML.Semantics.Ast
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.FpSem
import CakeML.Basis.Pure.Mlstring
import CakeML.Prelude.Integer

namespace semanticPrimitives

open ast
open «namespace» (nsLookup nsBind nsOpen nsAppend nsEmpty)
open mlstring (ofString)

/- HOL4: Datatype:
 stamp =
  (* Arguments: constructor name, unique type number, and zero-based constructor
     position in the datatype definition (needed for polymorphic compare).
     Constructor names must be unique within the type. *)
    TypeStamp conN num num
  | ExnStamp num -/
inductive stamp where
  | TypeStamp : conN → Nat → Nat → stamp
  | ExnStamp : Nat → stamp
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  sem_env =
  <| v : (modN, varN, 'v) namespace
   (* Lexical mapping of constructor idents to arity, stamp pairs *)
   ; c : (modN, conN, (num # stamp)) namespace
   |> -/
structure sem_env (α : Type) where
  v : «namespace».«namespace» modN varN α
  c : «namespace».«namespace» modN conN (Nat × stamp)

instance : Inhabited (sem_env α) := ⟨⟨nsEmpty, nsEmpty⟩⟩

/- HOL4: Datatype:
 v =
    Litv lit
  (* Constructor application. Can be a tuple or a given constructor of a given type *)
  | Conv (stamp option) (v list)
  (* Function closures
     The environment is used for the free variables in the function *)
  | Closure (v sem_env) varN exp
  (* Function closure for recursive functions
   * See Closure and Letrec above
   * The last variable name indicates which function from the mutually
   * recursive bundle this closure value represents *)
  | Recclosure (v sem_env) ((varN # varN # exp) list) varN
  | Loc bool (* = is allowed *) num (* address *)
  | Vectorv (v list)
  (* Environment value for Eval, and its numeric identifier *)
  | Env (v sem_env) (num # num) -/
inductive v where
  | Litv : lit → v
  | Conv : Option stamp → List v → v
  | Closure : sem_env v → varN → exp → v
  | Recclosure : sem_env v → List (varN × varN × exp) → varN → v
  | Loc : Bool → Nat → v
  | Vectorv : List v → v
  | Env : sem_env v → Nat × Nat → v
  deriving Inhabited

/- HOL4: Type env_ctor = ``: (modN, conN, (num # stamp)) namespace`` -/
abbrev env_ctor := «namespace».«namespace» modN conN (Nat × stamp)

/- HOL4: Type env_val = ``: (modN, varN, v) namespace`` -/
abbrev env_val := «namespace».«namespace» modN varN v

/- HOL4: Definition bind_stamp_def:
  bind_stamp = ExnStamp 0 -/
def bind_stamp : stamp := .ExnStamp 0

/- HOL4: Definition chr_stamp_def:
  chr_stamp = ExnStamp 1 -/
def chr_stamp : stamp := .ExnStamp 1

/- HOL4: Definition div_stamp_def:
  div_stamp = ExnStamp 2 -/
def div_stamp : stamp := .ExnStamp 2

/- HOL4: Definition subscript_stamp_def:
  subscript_stamp = ExnStamp 3 -/
def subscript_stamp : stamp := .ExnStamp 3

/- HOL4: Definition bind_exn_v_def:
  bind_exn_v = Conv (SOME bind_stamp) [] -/
def bind_exn_v : v := .Conv (some bind_stamp) []

/- HOL4: Definition chr_exn_v_def:
  chr_exn_v = Conv (SOME chr_stamp) [] -/
def chr_exn_v : v := .Conv (some chr_stamp) []

/- HOL4: Definition div_exn_v_def:
  div_exn_v = Conv (SOME div_stamp) [] -/
def div_exn_v : v := .Conv (some div_stamp) []

/- HOL4: Definition sub_exn_v_def:
  sub_exn_v = Conv (SOME subscript_stamp) [] -/
def sub_exn_v : v := .Conv (some subscript_stamp) []

/- HOL4: Definition bool_type_num_def:
  bool_type_num   = 0 -/
def bool_type_num : Nat := 0

/- HOL4: Definition list_type_num_def:
  list_type_num   = 1 -/
def list_type_num : Nat := 1

/- HOL4: Definition option_type_num_def:
  option_type_num = 2 -/
def option_type_num : Nat := 2

/- HOL4: Definition lit_type_num_def:
  lit_type_num    = 3 -/
def lit_type_num : Nat := 3

/- HOL4: Definition id_type_num_def:
  id_type_num     = 4 -/
def id_type_num : Nat := 4

/- HOL4: Definition ast_t_type_num_def:
  ast_t_type_num  = 5 -/
def ast_t_type_num : Nat := 5

/- HOL4: Definition pat_type_num_def:
  pat_type_num    = 6 -/
def pat_type_num : Nat := 6

/- HOL4: Definition lop_type_num_def:
  lop_type_num    = 7 -/
def lop_type_num : Nat := 7

/- HOL4: Definition opn_type_num_def:
  opn_type_num    = 8 -/
def opn_type_num : Nat := 8

/- HOL4: Definition opb_type_num_def:
  opb_type_num    = 9 -/
def opb_type_num : Nat := 9

/- HOL4: Definition opw_type_num_def:
  opw_type_num    = 10 -/
def opw_type_num : Nat := 10

/- HOL4: Definition shift_type_num_def:
  shift_type_num  = 11 -/
def shift_type_num : Nat := 11

/- HOL4: Definition word_size_type_num_def:
  word_size_type_num = 12 -/
def word_size_type_num : Nat := 12

/- HOL4: Definition fp_uop_type_num_def:
  fp_uop_type_num = 13 -/
def fp_uop_type_num : Nat := 13

/- HOL4: Definition fp_bop_type_num_def:
  fp_bop_type_num = 14 -/
def fp_bop_type_num : Nat := 14

/- HOL4: Definition fp_top_type_num_def:
  fp_top_type_num = 15 -/
def fp_top_type_num : Nat := 15

/- HOL4: Definition fp_cmp_type_num_def:
  fp_cmp_type_num = 16 -/
def fp_cmp_type_num : Nat := 16

/- HOL4: Definition op_type_num_def:
  op_type_num     = 20 -/
def op_type_num : Nat := 20

/- HOL4: Definition locn_type_num_def:
  locn_type_num   = 21 -/
def locn_type_num : Nat := 21

/- HOL4: Definition locs_type_num_def:
  locs_type_num   = 22 -/
def locs_type_num : Nat := 22

/- HOL4: Definition exp_type_num_def:
  exp_type_num    = 24 -/
def exp_type_num : Nat := 24

/- HOL4: Definition dec_type_num_def:
  dec_type_num    = 25 -/
def dec_type_num : Nat := 25

/- HOL4: Datatype:
  abort =
     Rtype_error
   | Rtimeout_error
   | Rffi_error final_event -/
inductive abort where
  | Rtype_error | Rtimeout_error
  | Rffi_error : ffi.final_event → abort
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  error_result =
     Rraise 'a (* Should only be a value of type exn *)
   | Rabort abort -/
inductive error_result (α : Type u) where
  | Rraise : α → error_result α
  | Rabort : abort → error_result α

instance : Inhabited (error_result α) := ⟨.Rabort .Rtype_error⟩

/- HOL4: Datatype:
  result =
     Rval 'a
   | Rerr ('b error_result) -/
inductive result (α : Type u) (β : Type v) where
  | Rval : α → result α β
  | Rerr : error_result β → result α β

instance : Inhabited (result α β) := ⟨.Rerr default⟩

/- HOL4: Datatype:
 store_v =
  (* A ref cell *)
    Refv 'a
  (* A byte array *)
  | W8array (word8 list)
  (* An array of values *)
  | Varray ('a list)
  (* Thunk *)
  | Thunk thunk_mode 'a -/
inductive store_v (α : Type u) where
  | Refv : α → store_v α
  | W8array : List (BitVec 8) → store_v α
  | Varray : List α → store_v α
  | Thunk : thunk_mode → α → store_v α

instance : Inhabited (store_v α) := ⟨.W8array []⟩

/- HOL4: Definition store_v_same_type_def:
  store_v_same_type v1 v2 =
    case (v1:'a store_v, v2:'a store_v) of
    | (Refv _,    Refv _   ) => T
    | (W8array _, W8array _) => T
    | (Varray _,  Varray _ ) => T
    | (Thunk NotEvaluated _, Thunk _ _) => T
    | _ => F -/
def store_v_same_type : store_v α → store_v α → Bool
  | .Refv _, .Refv _ | .W8array _, .W8array _ | .Varray _, .Varray _ => true
  | .Thunk .NotEvaluated _, .Thunk _ _ => true
  | _, _ => false

/- HOL4: Type store = “:('a store_v) list” -/
abbrev store (α : Type u) := List (store_v α)

/- HOL4: Definition empty_store_def:
  empty_store = []:α store_v list -/
def empty_store : store α := []

/- HOL4: Definition store_lookup_def:
  store_lookup l (st:('a store_v) list) =
    if l < LENGTH st then SOME (EL l st) else NONE -/
def store_lookup (l : Nat) (st : store α) : Option (store_v α) := st[l]?

/- HOL4: Definition store_alloc_def:
  store_alloc (v:'a store_v) st = (st ++ [v],LENGTH st) -/
def store_alloc (v : store_v α) (st : store α) : store α × Nat := (st ++ [v], st.length)

/- HOL4: Definition store_assign_def:
  store_assign n (v:'a store_v) st =
    if n < LENGTH st ∧ store_v_same_type (EL n st) v then
      SOME (LUPDATE v n st)
    else NONE -/
def store_assign (n : Nat) (x : store_v α) (st : store α) : Option (store α) := do
  let old ← store_lookup n st
  if store_v_same_type old x then some (st.set n x) else none

/- HOL4: source_eval_state = <| decode_decs : v -> (dec list) option;
    env_id_counter : (num # num # num); init_ok : v -> v -> bool;
    initialised : bool; closure : v; history : ((num # num) # v) list |> -/
structure source_eval_state where
  decode_decs : v → Option (List dec)
  env_id_counter : Nat × Nat × Nat
  init_ok : v → v → Bool
  initialised : Bool
  closure : v
  history : List ((Nat × Nat) × v)

/- HOL4: Datatype:
  state =
  <| clock : num
   ; refs  : v store
   ; ffi : 'ffi ffi_state
   ; next_type_stamp : num
   ; next_exn_stamp : num
   ; eval_state : source_eval_state option
   (* oracle deciding whether each successive PtrEq returns the result of
      structural equality (T) or is attenuated to false (F); indexed first by
      install epoch, which advances at every successful Eval, and then by
      position within that epoch. *)
   ; ptr_eq_oracle : num -> num -> bool
   (* oracle deciding whether a two-argument call to Eval succeeds (T) or
      fails (F), given whether Eval has been initialised, the history of
      successful calls and the env id and declarations of this call. Like
      a compiler, it gives the same answer to the same call. It also gives
      the number of pointer equality oracle entries that a failing call
      consumes, as a function of the compiler closure, the store and the
      pointer equality oracle. *)
   ; eval_oracle : bool # ((num # num) # v) list # ((num # num) # v) ->
                   bool # (v -> v store -> (num -> num -> bool) -> num)
   |> -/
structure state (σ : Type u) where
  clock : Nat
  refs : store v
  ffi : ffi.ffi_state σ
  next_type_stamp : Nat
  next_exn_stamp : Nat
  eval_state : Option source_eval_state
  ptr_eq_oracle : Nat → Nat → Bool
  eval_oracle : (Bool × List ((Nat × Nat) × v) × ((Nat × Nat) × v)) →
    Bool × (v → store v → (Nat → Nat → Bool) → Nat)

/- HOL4: Definition do_con_check_def:
  do_con_check (cenv:((mlstring),(mlstring),(num#stamp))namespace) n_opt l ⇔
    case n_opt of
      NONE => T
    | SOME n => case nsLookup cenv n of NONE => F | SOME (l',v2) => l = l' -/
def do_con_check (cenv : env_ctor) (n : Option («namespace».id modN conN)) (l : Nat) : Prop :=
  match n with
  | none => True
  | some id => match nsLookup cenv id with
    | none => False
    | some (arity, _) => l = arity

/- HOL4: Definition one_con_check_def[simp]:
  one_con_check envc (Con cn es) = do_con_check envc cn (LENGTH es) ∧
  one_con_check envc _ = T -/
def one_con_check (envc : env_ctor) : exp → Prop
  | .Con n es => do_con_check envc n es.length
  | _ => True

/- HOL4: Definition check_exp_constructors_def:
  check_exp_constructors envc (Raise e) = check_exp_constructors envc e ∧
  check_exp_constructors envc (Handle e pes) =
    (check_exp_constructors envc e ∧
     EVERY (λ(p,e). check_exp_constructors envc e) pes) ∧
  check_exp_constructors envc (Lit l) = T ∧
  check_exp_constructors envc (Con cn es) =
    (do_con_check envc cn (LENGTH es) ∧
     EVERY (check_exp_constructors envc) es) ∧
  check_exp_constructors envc (Var n) = T ∧
  check_exp_constructors envc (Fun n e) = check_exp_constructors envc e ∧
  check_exp_constructors envc (App op es) =
    EVERY (check_exp_constructors envc) es ∧
  check_exp_constructors envc (Log op e1 e2) =
    (check_exp_constructors envc e1 ∧ check_exp_constructors envc e2) ∧
  check_exp_constructors envc (If e1 e2 e3) =
    (check_exp_constructors envc e1 ∧ check_exp_constructors envc e2 ∧
     check_exp_constructors envc e3) ∧
  check_exp_constructors envc (Mat e pes) =
    (check_exp_constructors envc e ∧
     EVERY (λ(p,e). check_exp_constructors envc e) pes) ∧
  check_exp_constructors envc (Let n e1 e2) =
    (check_exp_constructors envc e1 ∧ check_exp_constructors envc e2) ∧
  check_exp_constructors envc (Letrec funs e) =
    (EVERY (λ(f,n,e). check_exp_constructors envc e) funs ∧
     check_exp_constructors envc e) ∧
  check_exp_constructors envc (Tannot e t) = check_exp_constructors envc e ∧
  check_exp_constructors envc (Lannot e l) = check_exp_constructors envc e ∧
  check_exp_constructors envc (Open path e) =
    (case nsOpen path envc of
       NONE => F
     | SOME opened => check_exp_constructors (nsAppend opened envc) e) ∧
  check_exp_constructors envc (Assert e sa) = check_exp_constructors envc e -/
def check_exp_constructors (envc : env_ctor) (e : exp) : Prop :=
  match e with
  | .Raise x | .Fun _ x | .Tannot x _ | .Lannot x _ | .Assert x _ => check_exp_constructors envc x
  | .Open path x =>
    match nsOpen path envc with
    | none => False
    | some opened => check_exp_constructors (nsAppend opened envc) x
  | .Handle x branches | .Mat x branches =>
    check_exp_constructors envc x ∧ ∀ b : {b // b ∈ branches}, check_exp_constructors envc b.val.2
  | .Lit _ | .Ident _ => True
  | .Con n es => do_con_check envc n es.length ∧ ∀ x : {x // x ∈ es}, check_exp_constructors envc x.val
  | .App _ es => ∀ x : {x // x ∈ es}, check_exp_constructors envc x.val
  | .Log _ x y | .Let _ x y => check_exp_constructors envc x ∧ check_exp_constructors envc y
  | .If x y z => check_exp_constructors envc x ∧ check_exp_constructors envc y ∧ check_exp_constructors envc z
  | .Letrec fs x => (∀ f : {f // f ∈ fs}, check_exp_constructors envc f.val.2.2) ∧ check_exp_constructors envc x
termination_by sizeOf e
decreasing_by
  all_goals
    first
    | (have h := List.sizeOf_lt_of_mem b.property
       obtain ⟨⟨a, e⟩, hb⟩ := b
       simp only [Prod.mk.sizeOf_spec] at h
       simp_wf
       omega)
    | (have h := List.sizeOf_lt_of_mem f.property
       obtain ⟨⟨a, b, e⟩, hf⟩ := f
       simp only [Prod.mk.sizeOf_spec] at h
       simp_wf
       omega)
    | (have h := List.sizeOf_lt_of_mem x.property; simp_wf; omega)
    | decreasing_tactic

/- HOL4: Definition build_conv_def:
  build_conv (envC:((mlstring),(mlstring),(num#stamp))namespace) cn vs =
  case cn of
    NONE => SOME (Conv NONE vs)
  | SOME id =>
      case nsLookup envC id of
        NONE => NONE
      | SOME (len,stamp) => SOME (Conv (SOME stamp) vs) -/
noncomputable def build_conv (envC : env_ctor) (cn : Option («namespace».id modN conN)) (vs : List v) : Option v :=
  match cn with
  | none => some (.Conv none vs)
  | some id => (nsLookup envC id).map fun (_, s) => .Conv (some s) vs

/- HOL4: Definition lit_same_type_def:
  lit_same_type l1 l2 ⇔
     case (l1,l2) of
     | (IntLit _, IntLit _) => T
     | (Char   _, Char   _) => T
     | (StrLit _, StrLit _) => T
     | (Word8  _, Word8  _) => T
     | (Word64 _, Word64 _) => T
     | (Float64 _, Float64 _) => T
     | _ => F -/
def lit_same_type : lit → lit → Bool
  | .IntLit _, .IntLit _ | .Char _, .Char _ | .StrLit _, .StrLit _ => true
  | .Word8 _, .Word8 _ | .Word64 _, .Word64 _ | .Float64 _, .Float64 _ => true
  | _, _ => false

/- HOL4: Datatype:
  match_result =
     No_match
   | Match_type_error
   | Match 'a -/
inductive match_result (α : Type u) where
  | No_match | Match_type_error
  | Match : α → match_result α

instance : Inhabited (match_result α) := ⟨.No_match⟩

/- HOL4: Definition same_type_def:
  (same_type (TypeStamp v0 n1 pos1) (TypeStamp v1 n2 pos2) ⇔ n1 = n2) ∧
  (same_type (ExnStamp v2) (ExnStamp v3) ⇔ T) ∧
  (same_type _ _ ⇔ F) -/
def same_type : stamp → stamp → Bool
  | .TypeStamp _ n _, .TypeStamp _ m _ => n == m
  | .ExnStamp _, .ExnStamp _ => true
  | _, _ => false

/- HOL4: Definition same_ctor_def:
  same_ctor stamp1 stamp2 ⇔ stamp1 = (stamp2:stamp) -/
def same_ctor (x y : stamp) : Prop := x = y

/- HOL4: Definition ctor_same_type_def:
  ctor_same_type c1 c2 ⇔
   case (c1,c2) of
     (NONE,NONE) => T
   | (SOME stamp1,SOME stamp2) => same_type stamp1 stamp2
   | _ => F -/
def ctor_same_type : Option stamp → Option stamp → Bool
  | none, none => true
  | some x, some y => same_type x y
  | _, _ => false

/- HOL4: Definition Boolv_def:
  Boolv b =
    if b then Conv (SOME (TypeStamp «True» bool_type_num 1)) []
         else Conv (SOME (TypeStamp «False» bool_type_num 0)) [] -/
def Boolv (b : Bool) : v :=
  if b then .Conv (some (.TypeStamp (ofString "True") bool_type_num 1)) []
  else .Conv (some (.TypeStamp (ofString "False") bool_type_num 0)) []

/- HOL4: Definition pmatch_def:
  pmatch envC s Pany v' env = Match env ∧
  pmatch envC s (Pvar x) v' env = Match ((x,v')::env) ∧
  pmatch envC s (Plit l) (Litv l') env =
  (if l = l' then Match env
   else if lit_same_type l l' then No_match
   else Match_type_error) ∧
  pmatch envC s (Pcon (SOME n) ps) (Conv (SOME stamp') vs) env =
  (case nsLookup envC n of
     NONE => Match_type_error
   | SOME (l,stamp) =>
       if same_type stamp stamp' ∧ LENGTH ps = l then
         if same_ctor stamp stamp' then
           if LENGTH vs = l then pmatch_list envC s ps vs env
           else Match_type_error
         else No_match
       else Match_type_error) ∧
  pmatch envC s (Pcon NONE ps) (Conv NONE vs) env =
  (if LENGTH ps = LENGTH vs then pmatch_list envC s ps vs env
   else Match_type_error) ∧
  pmatch envC s (Pref p) (Loc _ lnum) env =
  (case store_lookup lnum s of
     NONE => Match_type_error
   | SOME (Refv v) => pmatch envC s p v env
   | SOME _ => Match_type_error) ∧
  pmatch envC s (Pas p i) v env = pmatch envC s p v ((i,v)::env) ∧
  pmatch envC s (Ptannot p t) v env = pmatch envC s p v env ∧
  pmatch envC s _ _ env = Match_type_error ∧
  pmatch_list envC s [] [] env = Match env ∧
  pmatch_list envC s (p::ps) (v::vs) env =
  (case pmatch envC s p v env of
     No_match =>
       (case pmatch_list envC s ps vs env of
          No_match => No_match
        | Match_type_error => Match_type_error
        | Match v1 => No_match)
   | Match_type_error => Match_type_error
   | Match env' => pmatch_list envC s ps vs env') ∧
  pmatch_list envC s _ _ env = Match_type_error -/
mutual
  noncomputable def pmatch (envC : env_ctor) (s : store v) :
      pat → v → List (varN × v) → match_result (List (varN × v))
    | .Pany, _, env => .Match env
    | .Pvar x, u, env => .Match ((x, u) :: env)
    | .Plit l, .Litv l', env =>
      if l = l' then .Match env else if lit_same_type l l' then .No_match else .Match_type_error
    | .Pcon (some n) ps, .Conv (some t) vs, env =>
      match nsLookup envC n with
      | none => .Match_type_error
      | some (l, st) =>
        if same_type st t ∧ ps.length = l then
          if st = t then
            if vs.length = l then pmatch_list envC s ps vs env else .Match_type_error
          else .No_match
        else .Match_type_error
    | .Pcon none ps, .Conv none vs, env =>
      if ps.length = vs.length then pmatch_list envC s ps vs env else .Match_type_error
    | .Pref p, .Loc _ l, env =>
      match store_lookup l s with
      | some (.Refv u) => pmatch envC s p u env
      | _ => .Match_type_error
    | .Pas p i, u, env => pmatch envC s p u ((i, u) :: env)
    | .Ptannot p _, u, env => pmatch envC s p u env
    | _, _, _ => .Match_type_error
  termination_by p _ _ => sizeOf p
  noncomputable def pmatch_list (envC : env_ctor) (s : store v) :
      List pat → List v → List (varN × v) → match_result (List (varN × v))
    | [], [], env => .Match env
    | p :: ps, u :: us, env =>
      match pmatch envC s p u env with
      | .No_match =>
        match pmatch_list envC s ps us env with
        | .Match_type_error => .Match_type_error
        | _ => .No_match
      | .Match_type_error => .Match_type_error
      | .Match env' => pmatch_list envC s ps us env'
    | _, _, _ => .Match_type_error
  termination_by ps _ _ => sizeOf ps
end

/- HOL4: Definition can_pmatch_all_def:
  (can_pmatch_all envC refs [] v ⇔ T) ∧
  (can_pmatch_all envC refs (p::ps) v ⇔
     if pmatch envC refs p v [] = Match_type_error then F
     else can_pmatch_all envC refs ps v) -/
def can_pmatch_all (envC : env_ctor) (refs : store v) (ps : List pat) (u : v) : Prop :=
  ∀ p ∈ ps, pmatch envC refs p u [] ≠ .Match_type_error

/- HOL4: Definition build_rec_env_def:
  (build_rec_env:(varN#varN#exp)list ->(v)sem_env ->((mlstring),(mlstring),(v))namespace
                 ->((mlstring),(mlstring),(v))namespace) funs cl_env add_to_env =
  FOLDR (λ(f,x,e) env'. nsBind f (Recclosure cl_env funs f) env')
        add_to_env funs -/
def build_rec_env (funs : List (varN × varN × exp)) (cl_env : sem_env v) (base : env_val) : env_val :=
  funs.foldr (fun (f, _, _) env => nsBind f (.Recclosure cl_env funs f) env) base

/- HOL4: Definition find_recfun_def:
  (find_recfun:mlstring ->(mlstring#'a#'b)list ->('a#'b)option) n funs =
  case funs of
    [] => NONE
  | (f,x,e)::funs' => if f = n then SOME (x,e) else find_recfun n funs' -/
def find_recfun (n : mlstring.mlstring) (funs : List (mlstring.mlstring × α × β)) : Option (α × β) :=
  (funs.find? fun p => decide (p.1 = n)).map Prod.snd

/- HOL4: Datatype:
  eq_result =
     Eq_val bool
   | Eq_type_error -/
inductive eq_result where
  | Eq_val : Bool → eq_result
  | Eq_type_error
  deriving DecidableEq, Inhabited

/- HOL4: Definition do_eq_def:
  do_eq (Litv l1) (Litv l2) =
    (if lit_same_type l1 l2 then Eq_val (l1 = l2) else Eq_type_error) ∧
  do_eq (Loc b1 l1) (Loc b2 l2) =
    (if b1 ∧ b2 then Eq_val (l1 = l2) else Eq_type_error) ∧
  do_eq (Conv cn1 vs1) (Conv cn2 vs2) =
    (if cn1 = cn2 ∧ LENGTH vs1 = LENGTH vs2 then do_eq_list vs1 vs2
     else if ctor_same_type cn1 cn2 then Eq_val F
     else Eq_type_error) ∧
  do_eq (Vectorv vs1) (Vectorv vs2) =
    (if LENGTH vs1 = LENGTH vs2 then do_eq_list vs1 vs2 else Eq_val F) ∧
  do_eq (Closure v0 v3 v4) (Closure v5 v6 v7) = Eq_val T ∧
  do_eq (Closure v8 v9 v10) (Recclosure v11 v12 v13) = Eq_val T ∧
  do_eq (Recclosure v14 v15 v16) (Closure v17 v18 v19) = Eq_val T ∧
  do_eq (Recclosure v20 v21 v22) (Recclosure v23 v24 v25) = Eq_val T ∧
  do_eq (Env v26 (gen1,id1)) (Env v27 (gen2,id2)) =
    Eq_val (gen1 = gen2 ∧ id1 = id2) ∧
  do_eq _ _ = Eq_type_error ∧
  do_eq_list [] [] = Eq_val T ∧
  do_eq_list (v1::vs1) (v2::vs2) =
    (case do_eq v1 v2 of
       Eq_val r => if ¬r then Eq_val F else do_eq_list vs1 vs2
     | Eq_type_error => Eq_type_error) ∧
  do_eq_list _ _ = Eq_val F -/
mutual
  def do_eq : v → v → eq_result
    | .Litv a, .Litv b => if lit_same_type a b then .Eq_val (decide (a = b)) else .Eq_type_error
    | .Loc a l, .Loc b r => if a && b then .Eq_val (l == r) else .Eq_type_error
    | .Conv a xs, .Conv b ys =>
      if a = b ∧ xs.length = ys.length then do_eq_list xs ys
      else if ctor_same_type a b then .Eq_val false else .Eq_type_error
    | .Vectorv xs, .Vectorv ys =>
      if xs.length = ys.length then do_eq_list xs ys else .Eq_val false
    | .Closure .., .Closure .. | .Closure .., .Recclosure .. |
      .Recclosure .., .Closure .. | .Recclosure .., .Recclosure .. => .Eq_val true
    | .Env _ a, .Env _ b => .Eq_val (decide (a = b))
    | _, _ => .Eq_type_error
  termination_by a _ => sizeOf a
  def do_eq_list : List v → List v → eq_result
    | [], [] => .Eq_val true
    | x :: xs, y :: ys =>
      match do_eq x y with
      | .Eq_val true => do_eq_list xs ys
      | res => res
    | _, _ => .Eq_val false
  termination_by a _ => sizeOf a
end

/- HOL4: Datatype:
  cmp_result =
     Cmp_val int
   | Cmp_type_error -/
inductive cmp_result where
  | Cmp_val : Int → cmp_result
  | Cmp_type_error
  deriving DecidableEq, Inhabited

/- HOL4: Definition compare_int_def:
  compare_int (i:int) j = if i < j then -1 else if j < i then 1 else 0 -/
def compare_int (i j : Int) : Int := if i < j then -1 else if j < i then 1 else 0

/- HOL4: Definition compare_lit_def:
  compare_lit (IntLit i) (IntLit j) = Cmp_val (compare_int i j) ∧
  compare_lit (Char c) (Char d) = Cmp_val (compare_int (&ORD c) (&ORD d)) ∧
  compare_lit (StrLit s) (StrLit t) =
    Cmp_val (if mlstring_lt s t then -1 else if mlstring_lt t s then 1 else 0) ∧
  compare_lit (Word8 w) (Word8 v) = Cmp_val (compare_int (&w2n w) (&w2n v)) ∧
  compare_lit (Word64 w) (Word64 v) = Cmp_val (compare_int (&w2n w) (&w2n v)) ∧
  compare_lit (Float64 w) (Float64 v) = Cmp_val (compare_int (&w2n w) (&w2n v)) ∧
  compare_lit _ _ = Cmp_type_error -/
noncomputable def compare_lit : lit → lit → cmp_result
  | .IntLit i, .IntLit j => .Cmp_val (compare_int i j)
  | .Char c, .Char d => .Cmp_val (compare_int c.toNat d.toNat)
  | .StrLit s, .StrLit t => .Cmp_val (match mlstring.compare s t with | .lt => -1 | .gt => 1 | .eq => 0)
  | .Word8 w, .Word8 z => .Cmp_val (compare_int w.toNat z.toNat)
  | .Word64 w, .Word64 z | .Float64 w, .Float64 z => .Cmp_val (compare_int w.toNat z.toNat)
  | _, _ => .Cmp_type_error

/- HOL4: Definition compare_stamp_def:
  compare_stamp (SOME (TypeStamp cn1 ty1 pos1)) (SOME (TypeStamp cn2 ty2 pos2)) =
    (if ty1 ≠ ty2 then Cmp_type_error
     else Cmp_val (if pos1 = pos2 ∧ cn1 ≠ cn2 then 1
                   else compare_int (&pos1) (&pos2))) ∧
  compare_stamp (SOME (ExnStamp n1)) (SOME (ExnStamp n2)) =
    Cmp_val (if n1 = n2 then 0 else 1) ∧
  compare_stamp NONE NONE = Cmp_val 0 ∧
  compare_stamp _ _ = Cmp_type_error -/
def compare_stamp : Option stamp → Option stamp → cmp_result
  | some (.TypeStamp c t p), some (.TypeStamp c' t' p') =>
    if t ≠ t' then .Cmp_type_error
    else .Cmp_val (if p = p' ∧ c ≠ c' then 1 else compare_int p p')
  | some (.ExnStamp n), some (.ExnStamp n') => .Cmp_val (if n = n' then 0 else 1)
  | none, none => .Cmp_val 0
  | _, _ => .Cmp_type_error

/- HOL4: Definition do_compare_def:
  do_compare (Litv l1) (Litv l2) = compare_lit l1 l2 ∧
  do_compare (Loc b1 l1) (Loc b2 l2) =
    (if b1 ∧ b2 then Cmp_val (if l1 = l2 then 0 else 1) else Cmp_type_error) ∧
  do_compare (Conv cn1 vs1) (Conv cn2 vs2) =
    (if ¬ctor_same_type cn1 cn2 then Cmp_type_error
     else if cn1 = cn2 then
       if LENGTH vs1 = LENGTH vs2 then do_compare_list vs1 vs2
       else Cmp_val (compare_int (&LENGTH vs1) (&LENGTH vs2))
     else if ctor_same_type cn1 (SOME (ExnStamp 0)) then Cmp_val 1
     else if NULL vs1 ∧ ¬NULL vs2 then Cmp_val (-1)
     else if ¬NULL vs1 ∧ NULL vs2 then Cmp_val 1
     else compare_stamp cn1 cn2) ∧
  do_compare (Vectorv vs1) (Vectorv vs2) =
    (if LENGTH vs1 = LENGTH vs2 then do_compare_list vs1 vs2
     else Cmp_val (compare_int (&LENGTH vs1) (&LENGTH vs2))) ∧
  do_compare (Closure env1 n1 e1) (Closure env2 n2 e2) = Cmp_val 0 ∧
  do_compare (Closure env1 n1 e1) (Recclosure env2 funs2 n2) = Cmp_val 0 ∧
  do_compare (Recclosure env1 funs1 n1) (Closure env2 n2 e2) = Cmp_val 0 ∧
  do_compare (Recclosure env1 funs1 n1) (Recclosure env2 funs2 n2) = Cmp_val 0 ∧
  do_compare (Env env1 (gen1,id1)) (Env env2 (gen2,id2)) =
    Cmp_val (if gen1 = gen2 then compare_int (&id1) (&id2)
             else compare_int (&gen1) (&gen2)) ∧
  do_compare _ _ = Cmp_type_error ∧
  do_compare_list [] [] = Cmp_val 0 ∧
  do_compare_list [] (_::ys) = Cmp_val (-1) ∧
  do_compare_list (_::xs) [] = Cmp_val 1 ∧
  do_compare_list (x::xs) (y::ys) =
    (case do_compare x y of
       Cmp_val n => if n = 0 then do_compare_list xs ys else Cmp_val n
     | Cmp_type_error => Cmp_type_error) -/
mutual
  noncomputable def do_compare : v → v → cmp_result
    | .Litv a, .Litv b => compare_lit a b
    | .Loc a l, .Loc b r => if a && b then .Cmp_val (if l = r then 0 else 1) else .Cmp_type_error
    | .Conv a xs, .Conv b ys =>
      if !ctor_same_type a b then .Cmp_type_error
      else if a = b then
        if xs.length = ys.length then do_compare_list xs ys
        else .Cmp_val (compare_int xs.length ys.length)
      else if ctor_same_type a (some (.ExnStamp 0)) then .Cmp_val 1
      else if xs.isEmpty && !ys.isEmpty then .Cmp_val (-1)
      else if !xs.isEmpty && ys.isEmpty then .Cmp_val 1
      else compare_stamp a b
    | .Vectorv xs, .Vectorv ys =>
      if xs.length = ys.length then do_compare_list xs ys
      else .Cmp_val (compare_int xs.length ys.length)
    | .Closure .., .Closure .. | .Closure .., .Recclosure .. |
      .Recclosure .., .Closure .. | .Recclosure .., .Recclosure .. => .Cmp_val 0
    | .Env _ (g, i), .Env _ (g', i') => .Cmp_val (if g = g' then compare_int i i' else compare_int g g')
    | _, _ => .Cmp_type_error
  termination_by a _ => sizeOf a
  noncomputable def do_compare_list : List v → List v → cmp_result
    | [], [] => .Cmp_val 0
    | [], _ :: _ => .Cmp_val (-1)
    | _ :: _, [] => .Cmp_val 1
    | x :: xs, y :: ys =>
      match do_compare x y with
      | .Cmp_val n => if n = 0 then do_compare_list xs ys else .Cmp_val n
      | .Cmp_type_error => .Cmp_type_error
  termination_by a _ => sizeOf a
end

/- HOL4: Definition do_opapp_def:
  do_opapp vs =
     case vs of
     | [Closure env n e; v] => SOME (env with v := nsBind n v env.v,e)
     | [Recclosure env' funs n'; v] =>
       if ALL_DISTINCT (MAP (λ(f,x,e). f) funs) then
         case find_recfun n' funs of
           NONE => NONE
         | SOME (n,e) =>
           SOME
             (env' with v := nsBind n v (build_rec_env funs env' env'.v),e)
       else NONE
     | _ => NONE -/
noncomputable def do_opapp (vs : List v) : Option (sem_env v × exp) := by
  classical
  exact match vs with
  | [.Closure e n body, x] => some ({ e with v := nsBind n x e.v }, body)
  | [.Recclosure e fs n, x] =>
    if (fs.map Prod.fst).Nodup then
      (find_recfun n fs).map fun (p, body) =>
        ({ e with v := nsBind p x (build_rec_env fs e e.v) }, body)
    else none
  | _ => none

/- HOL4: Definition v_to_list_def:
  v_to_list (Conv (SOME stamp) []) =
    (if stamp = TypeStamp «[]» list_type_num 0 then SOME [] else NONE) ∧
  v_to_list (Conv (SOME stamp) [v1; v2]) =
    (if stamp = TypeStamp «::» list_type_num 1 then
       case v_to_list v2 of NONE => NONE | SOME vs => SOME (v1::vs)
     else NONE) ∧
  v_to_list _ = NONE -/
def v_to_list : v → Option (List v)
  | .Conv (some st) [] =>
    if st = .TypeStamp (ofString "[]") list_type_num 0 then some [] else none
  | .Conv (some st) [x, xs] =>
    if st = .TypeStamp (ofString "::") list_type_num 1 then (v_to_list xs).map (x :: ·) else none
  | _ => none
termination_by x => sizeOf x

/- HOL4: Definition list_to_v_def:
  list_to_v [] = Conv (SOME (TypeStamp «[]» list_type_num 0)) [] ∧
  list_to_v (x::xs) = Conv (SOME (TypeStamp «::» list_type_num 1)) [x; list_to_v xs] -/
def list_to_v : List v → v
  | [] => .Conv (some (.TypeStamp (ofString "[]") list_type_num 0)) []
  | x :: xs => .Conv (some (.TypeStamp (ofString "::") list_type_num 1)) [x, list_to_v xs]

/- HOL4: Definition v_to_char_list_def:
  v_to_char_list (Conv (SOME stamp) []) =
    (if stamp = TypeStamp «[]» list_type_num 0 then SOME "" else NONE) ∧
  v_to_char_list (Conv (SOME stamp) [Litv (Char c); v]) =
    (if stamp = TypeStamp «::» list_type_num 1 then
       case v_to_char_list v of NONE => NONE | SOME cs => SOME (STRING c cs)
     else NONE) ∧
  v_to_char_list _ = NONE -/
def v_to_char_list : v → Option string.string
  | .Conv (some st) [] =>
    if st = .TypeStamp (ofString "[]") list_type_num 0 then some [] else none
  | .Conv (some st) [.Litv (.Char c), xs] =>
    if st = .TypeStamp (ofString "::") list_type_num 1 then (v_to_char_list xs).map (c :: ·) else none
  | _ => none
termination_by x => sizeOf x

/- HOL4: Definition vs_to_string_def:
  vs_to_string [] = SOME «»  ∧
  vs_to_string (Litv (StrLit s1)::vs) =
    (case vs_to_string vs of NONE => NONE | SOME s2 => SOME (strcat s1 s2)) ∧
  vs_to_string (_::v1) = NONE -/
def vs_to_string : List v → Option mlstring.mlstring
  | [] => some (.implode [])
  | .Litv (.StrLit s) :: vs => (vs_to_string vs).map (mlstring.strcat s)
  | _ => none

/- HOL4: Definition maybe_to_v_def:
  maybe_to_v NONE = Conv (SOME (TypeStamp «None» option_type_num 0)) [] ∧
  maybe_to_v (SOME v) = Conv (SOME (TypeStamp «Some» option_type_num 1)) [v] -/
def maybe_to_v : Option v → v
  | none => .Conv (some (.TypeStamp (ofString "None") option_type_num 0)) []
  | some x => .Conv (some (.TypeStamp (ofString "Some") option_type_num 1)) [x]

/- HOL4: Definition v_to_id_def:
  v_to_id (Conv (SOME stamp) [Litv (StrLit s)]) =
     (if stamp = TypeStamp «Short» id_type_num 0 then
        SOME (Short s)
      else NONE) ∧
  v_to_id (Conv (SOME stamp) [Litv (StrLit s); v]) =
     (if stamp = TypeStamp «Long» id_type_num 1 then
        case v_to_id v of NONE => NONE | SOME id => SOME (Long s id)
      else NONE) ∧
  v_to_id _ = NONE -/
def v_to_id : v → Option («namespace».id modN varN)
  | .Conv (some st) [.Litv (.StrLit s)] =>
    if st = .TypeStamp (ofString "Short") id_type_num 0 then some (.Short s) else none
  | .Conv (some st) [.Litv (.StrLit s), x] =>
    if st = .TypeStamp (ofString "Long") id_type_num 1 then (v_to_id x).map (.Long s) else none
  | _ => none
termination_by x => sizeOf x

/- HOL4: Definition nat_to_v_def:
  nat_to_v n = Litv (IntLit (&n)) -/
def nat_to_v (n : Nat) : v := .Litv (.IntLit (Int.ofNat n))

/- HOL4: Definition maybe_all_list_def:
  maybe_all_list v =
    case v of
      [] => SOME []
    | NONE::vs => NONE
    | SOME x::vs =>
        case maybe_all_list vs of NONE => NONE | SOME xs => SOME (x::xs) -/
def maybe_all_list (xs : List (Option α)) : Option (List α) := xs.mapM (fun a => a)

/- HOL4: Definition v_to_word64_def:
  v_to_word64 v =
    case v of
    | Litv (Word64 w) => SOME w
    | _ => NONE -/
def v_to_word64 : v → Option (BitVec 64)
  | .Litv (.Word64 w) => some w
  | _ => none

/- HOL4: Definition v_to_word64_list_def:
  v_to_word64_list v =
    case v_to_list v of
    | NONE => NONE
    | SOME xs => maybe_all_list (MAP v_to_word64 xs) -/
def v_to_word64_list (x : v) : Option (List (BitVec 64)) :=
  (v_to_list x).bind fun xs => xs.mapM v_to_word64

/- HOL4: Definition v_to_mlstring_def:
  v_to_mlstring v =
    case v of
    | Litv (StrLit s) => SOME s
    | _ => NONE -/
def v_to_mlstring : v → Option mlstring.mlstring
  | .Litv (.StrLit s) => some s
  | _ => none

/- HOL4: Definition declare_env_def:
  declare_env (es:source_eval_state option) env =
    case es of
    | NONE => NONE
    | SOME s =>
      (case s.env_id_counter of
         (cur_gen,next_id,next_gen) =>
           SOME
             (Env env (cur_gen,next_id),
              SOME
                (s with
                 env_id_counter := (cur_gen,next_id + 1,next_gen)))) -/
def declare_env (es : Option source_eval_state) (env : sem_env v) :
    Option (v × Option source_eval_state) :=
  es.map fun s =>
    let (cur, nxt, gen) := s.env_id_counter
    (.Env env (cur, nxt), some {s with env_id_counter := (cur, nxt + 1, gen)})

/- HOL4: Definition data_v_def:
  (data_v v ⇔
     case v of
     | Litv _ => T
     | Conv v_ vs => data_v_list vs
     | Vectorv vs => data_v_list vs
     | _ => F) ∧
  (data_v_list [] ⇔ T) ∧
  (data_v_list (v::vs) ⇔ data_v v ∧ data_v_list vs) -/
mutual
  def data_v : v → Prop
    | .Litv _ => True
    | .Conv _ xs | .Vectorv xs => data_v_list xs
    | _ => False
  termination_by x => sizeOf x
  def data_v_list : List v → Prop
    | [] => True
    | x :: xs => data_v x ∧ data_v_list xs
  termination_by xs => sizeOf xs
end

/- HOL4: Definition do_eval_def:
  do_eval vs (es:source_eval_state option) =
    case es of
    | NONE => NONE
    | SOME s =>
      case vs of
      | [Env env id; decs_v] =>
        (case s.decode_decs decs_v of
           NONE => NONE
         | SOME decs =>
           if data_v decs_v then
             (case s.env_id_counter of
                (cur_gen,next_id,next_gen) =>
                  SOME (env,decs,
                        SOME (s with <| env_id_counter :=
                                          (next_gen,0,next_gen + 1);
                                        history :=
                                          s.history ++ [(id,decs_v)] |>)))
           else NONE)
      | _ => NONE -/
noncomputable def do_eval (vs : List v) (es : Option source_eval_state) :
    Option (sem_env v × List dec × Option source_eval_state) := by
  classical
  exact do
    let s ← es
    match vs with
    | [.Env e id, decs_v] =>
      let decs ← s.decode_decs decs_v
      if data_v decs_v then
        let nextGen := s.env_id_counter.2.2
        some (e, decs, some { s with
          env_id_counter := (nextGen, 0, nextGen + 1)
          history := s.history ++ [(id, decs_v)] })
      else none
    | _ => none

/- HOL4: Definition do_eval_init_def:
  do_eval_init vs (es:source_eval_state option) =
    case es of
    | NONE => NONE
    | SOME s =>
      case vs of
      | [Conv NONE [st_v; cl]] =>
          if ¬s.initialised ∧ s.init_ok st_v cl
          then SOME (s with <| initialised := T; closure := cl |>) else NONE
      | _ => NONE -/
def do_eval_init (vs : List v) (es : Option source_eval_state) : Option source_eval_state := do
  let s ← es
  match vs with
  | [.Conv none [st, cl]] =>
    if !s.initialised && s.init_ok st cl then some {s with initialised := true, closure := cl}
    else none
  | _ => none

/- HOL4: Definition reset_env_generation_def:
  reset_env_generation (prior_es:source_eval_state option) es =
    case (prior_es,es) of
    | (SOME prior_s',SOME s') =>
      (case (prior_s'.env_id_counter,s'.env_id_counter) of
         ((cur_gen,next_id,v5),v6,v8,next_gen) =>
           SOME (s' with env_id_counter := (cur_gen,next_id,next_gen)))
    | _ => es -/
def reset_env_generation (prior es : Option source_eval_state) : Option source_eval_state :=
  match prior, es with
  | some p, some s =>
    let (curGen, nextId, _) := p.env_id_counter
    some {s with env_id_counter := (curGen, nextId, s.env_id_counter.2.2)}
  | _, _ => es

/- HOL4: Definition copy_array_def:
  copy_array (src,srcoff) len d =
    if
      srcoff < 0 ∨ len < 0 ∨ LENGTH src < Num (ABS (I (srcoff + len)))
    then
      NONE
    else
      (let
         copied =
           TAKE (Num (ABS (I len))) (DROP (Num (ABS (I srcoff))) src)
       in
         case d of
           NONE => SOME copied
         | SOME (dst,dstoff) =>
           if dstoff < 0 ∨ LENGTH dst < Num (ABS (I (dstoff + len))) then
             NONE
           else
             SOME
               (TAKE (Num (ABS (I dstoff))) dst ⧺ copied ⧺
                DROP (Num (ABS (I (dstoff + len)))) dst)) -/
def copy_array (src : List α × Int) (len : Int) (dst : Option (List α × Int)) : Option (List α) :=
  let (xs, off) := src
  if off < 0 ∨ len < 0 ∨ xs.length < (off + len).natAbs then none
  else
    let copied := (xs.drop off.natAbs).take len.natAbs
    match dst with
    | none => some copied
    | some (ys, d) =>
      if d < 0 ∨ ys.length < (d + len).natAbs then none
      else some (ys.take d.natAbs ++ copied ++ ys.drop (d + len).natAbs)

/- HOL4: Definition ws_to_chars_def:
  ws_to_chars (ws:word8 list) = MAP (λw. CHR (w2n w)) ws -/
def ws_to_chars (xs : List (BitVec 8)) : string.string := xs.map mlstring.word8_to_char

/- HOL4: Definition chars_to_ws_def:
  chars_to_ws cs = MAP (λc. i2w (&ORD c)) cs :word8 list -/
def chars_to_ws (xs : string.string) : List (BitVec 8) := xs.map mlstring.char_to_word8

/- HOL4: Definition shift8_lookup_def:
  shift8_lookup sh =
    case sh of
    |  Lsl => word_lsl
    | Lsr => word_lsr
    | Asr => word_asr
    | Ror => word_ror : word8 -> num -> word8 -/
def shift8_lookup : shift → BitVec 8 → Nat → BitVec 8
  | .Lsl => BitVec.shiftLeft
  | .Lsr => fun w n => w >>> n
  | .Asr => BitVec.sshiftRight
  | .Ror => BitVec.rotateRight

/- HOL4: Definition shift64_lookup_def:
  shift64_lookup sh =
    case sh of
    | Lsl => word_lsl
    | Lsr => word_lsr
    | Asr => word_asr
    | Ror => word_ror : word64 -> num -> word64 -/
def shift64_lookup : shift → BitVec 64 → Nat → BitVec 64
  | .Lsl => BitVec.shiftLeft
  | .Lsr => fun w n => w >>> n
  | .Asr => BitVec.sshiftRight
  | .Ror => BitVec.rotateRight

/- HOL4: Datatype:
  exp_or_val = Exp exp | Val v -/
inductive exp_or_val where
  | Exp : exp → exp_or_val
  | Val : v → exp_or_val
  deriving Inhabited

/- HOL4: Type store_ffi = “: 'v store # 'ffi ffi_state” -/
abbrev store_ffi (α : Type u) (σ : Type v) := store α × ffi.ffi_state σ

/- HOL4: Overload w64lit[local] = “λw. Litv (Word64 w)” -/
abbrev w64lit (w : BitVec 64) : v := .Litv (.Word64 w)

/- HOL4: Overload f64lit[local] = “λw. Litv (Float64 w)” -/
abbrev f64lit (w : BitVec 64) : v := .Litv (.Float64 w)

/- HOL4: Definition xor_bytes_def:
  xor_bytes [] bs2 = SOME (bs2:word8 list) ∧
  xor_bytes bs1 [] = NONE ∧
  xor_bytes (b1::bs1) (b2::bs2) =
    case xor_bytes bs1 bs2 of
    | NONE => NONE
    | SOME rest => SOME (word_xor b1 b2 :: rest) -/
def xor_bytes : List (BitVec 8) → List (BitVec 8) → Option (List (BitVec 8))
  | [], ys => some ys
  | _ :: _, [] => none
  | x :: xs, y :: ys => (xor_bytes xs ys).map ((x ^^^ y) :: ·)

/- HOL4: Datatype:
  dest_thunk_ret
    = BadRef
    | NotThunk
    | IsThunk thunk_mode v -/
inductive dest_thunk_ret where
  | BadRef | NotThunk
  | IsThunk : thunk_mode → v → dest_thunk_ret
  deriving Inhabited

/- HOL4: Definition dest_thunk_def:
  dest_thunk [Loc b n] st =
    (case store_lookup n st of
     | NONE => BadRef
     | SOME (Thunk Evaluated v) =>
         if b then BadRef else IsThunk Evaluated v
     | SOME (Thunk NotEvaluated v) =>
         if b then BadRef else IsThunk NotEvaluated v
     | SOME _ => NotThunk) ∧
  dest_thunk vs st = NotThunk -/
def dest_thunk (vs : List v) (st : store v) : dest_thunk_ret :=
  match vs with
  | [.Loc b n] =>
    match store_lookup n st with
    | none => .BadRef
    | some (.Thunk m x) => if b then .BadRef else .IsThunk m x
    | some _ => .NotThunk
  | _ => .NotThunk

/- HOL4: Definition update_thunk_def:
  update_thunk [Loc F n] st [v] =
    (case dest_thunk [v] st of
     | NotThunk => store_assign n (Thunk Evaluated v) st
     | _ => NONE) ∧
  update_thunk _ st _ = NONE -/
def update_thunk (vs : List v) (st : store v) (new : List v) : Option (store v) :=
  match vs, new with
  | [.Loc false n], [x] =>
    match dest_thunk [x] st with
    | .NotThunk => store_assign n (.Thunk .Evaluated x) st
    | _ => none
  | _, _ => none

/- HOL4: Definition bad_thunk_update_def:
  bad_thunk_update m v st ⇔
    m = Evaluated ∧ dest_thunk [v] st ≠ NotThunk -/
def bad_thunk_update (m : thunk_mode) (x : v) (st : store v) : Prop :=
  m = .Evaluated ∧ dest_thunk [x] st ≠ .NotThunk

/- HOL4: Definition thunk_op_def:
  thunk_op (s: v store_v list, t: 'ffi ffi_state) th_op vs =
    case (th_op,vs) of
    | (AllocThunk m, [v]) =>
        (if bad_thunk_update m v s then NONE else
         let (s',n) = store_alloc (Thunk m v) s in
           SOME ((s',t), Rval (Loc F n)))
    | (UpdateThunk m, [Loc F lnum; v]) =>
        (if bad_thunk_update m v s then NONE else
         case store_assign lnum (Thunk m v) s of
         | SOME s' => SOME ((s',t), Rval (Conv NONE []))
         | NONE => NONE)
    | _ => NONE -/
noncomputable def thunk_op (st : store_ffi v σ) (t : ast.thunk_op) (vs : List v) :
    Option (store_ffi v σ × result v v) := by
  classical
  let (s, f) := st
  exact match t, vs with
  | .AllocThunk m, [x] =>
    if bad_thunk_update m x s then none
    else let (s', n) := store_alloc (.Thunk m x) s; some ((s', f), .Rval (.Loc false n))
  | .UpdateThunk m, [.Loc false l, x] =>
    if bad_thunk_update m x s then none
    else (store_assign l (.Thunk m x) s).map fun s' => ((s', f), .Rval (.Conv none []))
  | _, _ => none

/- HOL4: Definition check_type_def:
  check_type BoolT v = (v = Boolv T ∨ v = Boolv F) ∧
  check_type IntT v = (∃i. v = Litv (IntLit i)) ∧
  check_type CharT v = (∃c. v = Litv (Char c)) ∧
  check_type StrT v = (∃s. v = Litv (StrLit s)) ∧
  check_type (WordT W8) v = (∃w. v = Litv (Word8 w)) ∧
  check_type (WordT W64) v = (∃w. v = Litv (Word64 w)) ∧
  check_type Float64T v = (∃w. v = Litv (Float64 w)) -/
def check_type : prim_type → v → Prop
  | .BoolT, x => x = Boolv true ∨ x = Boolv false
  | .IntT, .Litv (.IntLit _) | .CharT, .Litv (.Char _) | .StrT, .Litv (.StrLit _) => True
  | .WordT .W8, .Litv (.Word8 _) | .WordT .W64, .Litv (.Word64 _) | .Float64T, .Litv (.Float64 _) => True
  | _, _ => False

/- HOL4: Definition con_arity_def:
  con_arity envC cn =
    case nsLookup envC cn of
    | NONE => 0
    | SOME (n:num,stamp:stamp) => n -/
noncomputable def con_arity (e : env_ctor) (n : «namespace».id modN conN) : Nat :=
  ((nsLookup e n).map Prod.fst).getD 0

/- HOL4: Definition check_shape_def:
  check_shape envC AnyA v = T ∧
  check_shape envC (PrimA ty) v = check_type ty v ∧
  check_shape envC (ConsA cn) v =
    (pmatch envC [] (Pcon (SOME cn) (REPLICATE (con_arity envC cn) Pany)) v [] ≠
     Match_type_error) ∧
  check_shape envC (TupleA sas) v =
    (case v of
     | Conv NONE vs => check_shapes envC sas vs
     | _ => F) ∧
  check_shape envC (ListA sa) v =
    (case v_to_list v of
     | NONE => F
     | SOME vs => EVERY (check_shape envC sa) vs) ∧
  check_shapes envC [] [] = T ∧
  check_shapes envC (sa::sas) (v::vs) =
    (check_shape envC sa v ∧ check_shapes envC sas vs) ∧
  check_shapes envC _ _ = F -/
mutual
  def check_shape (c : env_ctor) : shape_assert → v → Prop
    | .AnyA, _ => True
    | .PrimA ty, x => check_type ty x
    | .ConsA cn, x => pmatch c [] (.Pcon (some cn) (List.replicate (con_arity c cn) .Pany)) x [] ≠ .Match_type_error
    | .TupleA sas, .Conv none vs => check_shapes c sas vs
    | .TupleA _, _ => False
    | .ListA sa, x =>
      match v_to_list x with
      | none => False
      | some vs => ∀ v ∈ vs, check_shape c sa v
  termination_by sa _ => sizeOf sa
  def check_shapes (c : env_ctor) : List shape_assert → List v → Prop
    | [], [] => True
    | sa :: sas, x :: xs => check_shape c sa x ∧ check_shapes c sas xs
    | _, _ => False
  termination_by sas _ => sizeOf sas
end

/- HOL4: Definition dest_Litv_def[simp]:
  dest_Litv (Litv v) = SOME v ∧
  dest_Litv _ = NONE -/
def dest_Litv : v → Option lit
  | .Litv l => some l
  | _ => none


/- HOL4: the_Litv_IntLit is unspecified on values outside its defining pattern. -/
noncomputable opaque the_Litv_IntLit_outside : v → Int := fun _ => bool.ARB

/- HOL4: Definition the_Litv_IntLit_def[simp]:
  the_Litv_IntLit (Litv (IntLit i)) = i -/
noncomputable def the_Litv_IntLit : v → Int
  | .Litv (.IntLit w) => w
  | x => the_Litv_IntLit_outside x


/- HOL4: the_Litv_Word8 is unspecified on values outside its defining pattern. -/
noncomputable opaque the_Litv_Word8_outside : v → BitVec 8 := fun _ => bool.ARB

/- HOL4: Definition the_Litv_Word8_def[simp]:
  the_Litv_Word8 (Litv (Word8 w)) = w -/
noncomputable def the_Litv_Word8 : v → BitVec 8
  | .Litv (.Word8 w) => w
  | x => the_Litv_Word8_outside x


/- HOL4: the_Litv_Word64 is unspecified on values outside its defining pattern. -/
noncomputable opaque the_Litv_Word64_outside : v → BitVec 64 := fun _ => bool.ARB

/- HOL4: Definition the_Litv_Word64_def[simp]:
  the_Litv_Word64 (Litv (Word64 w)) = w -/
noncomputable def the_Litv_Word64 : v → BitVec 64
  | .Litv (.Word64 w) => w
  | x => the_Litv_Word64_outside x


/- HOL4: the_Litv_Float64 is unspecified on values outside its defining pattern. -/
noncomputable opaque the_Litv_Float64_outside : v → BitVec 64 := fun _ => bool.ARB

/- HOL4: Definition the_Litv_Float64_def[simp]:
  the_Litv_Float64 (Litv (Float64 w)) = w -/
noncomputable def the_Litv_Float64 : v → BitVec 64
  | .Litv (.Float64 w) => w
  | x => the_Litv_Float64_outside x


/- HOL4: the_Litv_Char is unspecified on values outside its defining pattern. -/
noncomputable opaque the_Litv_Char_outside : v → string.char := fun _ => bool.ARB

/- HOL4: Definition the_Litv_Char_def[simp]:
  the_Litv_Char (Litv (Char c)) = c -/
noncomputable def the_Litv_Char : v → string.char
  | .Litv (.Char w) => w
  | x => the_Litv_Char_outside x


/- HOL4: Definition the_Boolv_def[simp]:
  the_Boolv v = (v = Boolv T) -/
def the_Boolv (x : v) : Prop := x = Boolv true

/- HOL4: Definition num_cmp_def[simp]:
  num_cmp Lt  i j = (i <  j:num) ∧
  num_cmp Leq i j = (i <= j) ∧
  num_cmp Gt  i j = (i >  j) ∧
  num_cmp Geq i j = (i >= j) -/
def num_cmp : opb → Nat → Nat → Prop
  | .Lt => (· < ·)
  | .Leq => (· ≤ ·)
  | .Gt => (· > ·)
  | .Geq => (· ≥ ·)

/- HOL4: Definition int_cmp_def[simp]:
  int_cmp Lt  i j = (i <  j:int) ∧
  int_cmp Leq i j = (i <= j) ∧
  int_cmp Gt  i j = (i >  j) ∧
  int_cmp Geq i j = (i >= j) -/
def int_cmp : opb → Int → Int → Prop
  | .Lt => (· < ·)
  | .Leq => (· ≤ ·)
  | .Gt => (· > ·)
  | .Geq => (· ≥ ·)

/- HOL4: Definition str_cmp_def[simp]:
  str_cmp F Lt  i j = mlstring$mlstring_lt i j ∧
  str_cmp F Leq i j = mlstring$mlstring_le i j ∧
  str_cmp F Gt  i j = mlstring$mlstring_gt i j ∧
  str_cmp F Geq i j = mlstring$mlstring_ge i j ∧
  str_cmp T Lt  i j = mlstring$fast_lt i j ∧
  str_cmp T Leq i j = mlstring$fast_le i j ∧
  str_cmp T Gt  i j = mlstring$fast_gt i j ∧
  str_cmp T Geq i j = mlstring$fast_ge i j -/
def str_cmp : Bool → opb → mlstring.mlstring → mlstring.mlstring → Prop
  | false, .Lt => mlstring.mlstring_lt
  | false, .Leq => mlstring.mlstring_le
  | false, .Gt => mlstring.mlstring_gt
  | false, .Geq => mlstring.mlstring_ge
  | true, .Lt => mlstring.fast_lt
  | true, .Leq => mlstring.fast_le
  | true, .Gt => mlstring.fast_gt
  | true, .Geq => mlstring.fast_ge

/- HOL4: Definition do_test_def: (* TODO: extend with more cases *)
  do_test Equal ty v1 v2 =
    (if check_type ty v1 ∧ check_type ty v2 then
       (if ty = Float64T
        then Eq_val (fp64_equal (the_Litv_Float64 v1) (the_Litv_Float64 v2))
        else do_eq v1 v2)
     else Eq_type_error) ∧
  do_test (Compare cmp) ty v1 v2 =
    (case (ty, dest_Litv v1, dest_Litv v2) of
     | (IntT,     SOME (IntLit i),  SOME (IntLit j))  => Eq_val (int_cmp cmp i j)
     | (CharT,    SOME (Char c),    SOME (Char d))    => Eq_val (num_cmp cmp (ORD c) (ORD d))
     | (WordT W8, SOME (Word8 w),   SOME (Word8 v))   => Eq_val (num_cmp cmp (w2n w) (w2n v))
     | (Float64T, SOME (Float64 w), SOME (Float64 v)) => Eq_val (fp_cmp cmp w v)
     | (StrT,     SOME (StrLit s),  SOME (StrLit t))  => Eq_val (str_cmp F cmp s t)
     | _ => Eq_type_error) ∧
  do_test (AltCompare cmp) ty v1 v2 =
    (case (ty, dest_Litv v1, dest_Litv v2) of
     | (StrT,     SOME (StrLit s),  SOME (StrLit t))  => Eq_val (str_cmp T cmp s t)
     | _ => Eq_type_error) -/
noncomputable def do_test (t : test) (ty : prim_type) (x y : v) : eq_result := by
  classical
  exact match t with
  | .Equal =>
    if check_type ty x ∧ check_type ty y then
      if ty = .Float64T then .Eq_val (decide (machine_ieee.fp64_equal (the_Litv_Float64 x) (the_Litv_Float64 y)))
      else do_eq x y
    else .Eq_type_error
  | .Compare c =>
    match ty, dest_Litv x, dest_Litv y with
    | .IntT, some (.IntLit i), some (.IntLit j) => .Eq_val (decide (int_cmp c i j))
    | .CharT, some (.Char a), some (.Char b) => .Eq_val (decide (num_cmp c a.toNat b.toNat))
    | .WordT .W8, some (.Word8 a), some (.Word8 b) => .Eq_val (decide (num_cmp c a.toNat b.toNat))
    | .Float64T, some (.Float64 a), some (.Float64 b) => .Eq_val (decide (fpSem.fp_cmp_op c a b))
    | .StrT, some (.StrLit a), some (.StrLit b) => .Eq_val (decide (str_cmp false c a b))
    | _, _, _ => .Eq_type_error
  | .AltCompare c =>
    match ty, dest_Litv x, dest_Litv y with
    | .StrT, some (.StrLit a), some (.StrLit b) => .Eq_val (decide (str_cmp true c a b))
    | _, _, _ => .Eq_type_error

/- HOL4: Definition do_arith_def:
  (do_arith a Float64T vals =
     case (a, MAP the_Litv_Float64 vals) of
     | (Absolute, [v1])   => SOME (INR $ Litv $ Float64 $ fp64_abs v1)
     | (Neg,  [v1])       => SOME (INR $ Litv $ Float64 $ fp64_negate v1)
     | (Sqrt, [v1])       => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_sqrt roundTiesToEven v1)
     | (Add,  [v1;v2])    => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_add roundTiesToEven v1 v2)
     | (Sub,  [v1;v2])    => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_sub roundTiesToEven v1 v2)
     | (Mul,  [v1;v2])    => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_mul roundTiesToEven v1 v2)
     | (Div _, [v1;v2])   => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_div roundTiesToEven v1 v2)
     | (FMA,  [v1;v2;v3]) => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_mul_add roundTiesToEven v2 v3 v1)
     | _ => NONE) ∧
  (do_arith a IntT vals =
     case (a, MAP the_Litv_IntLit vals) of
     | (Add,  [v1;v2]) => SOME (INR $ Litv $ IntLit $ v1 + v2)
     | (Sub,  [v1;v2]) => SOME (INR $ Litv $ IntLit $ v1 - v2)
     | (Mul,  [v1;v2]) => SOME (INR $ Litv $ IntLit $ v1 * v2)
     | (Div RoundDown,   [v1;v2]) => SOME (if v2 = 0 then INL div_exn_v else
                                           INR (Litv $ IntLit $ v1 / v2))
     | (Mod RoundDown,   [v1;v2]) => SOME (if v2 = 0 then INL div_exn_v else
                                           INR (Litv $ IntLit $ v1 % v2))
     | (Div TowardsZero, [v1;v2]) => SOME (if v2 = 0 then INL div_exn_v else
                                           INR (Litv $ IntLit $ v1 quot v2))
     | (Mod TowardsZero, [v1;v2]) => SOME (if v2 = 0 then INL div_exn_v else
                                           INR (Litv $ IntLit $ v1 rem v2))
     | _ => NONE) ∧
  (do_arith a (WordT W8) vals =
     case (a, MAP the_Litv_Word8 vals) of
     | (Add, [v1;v2]) => SOME (INR $ Litv $ Word8 $ word_add v1 v2)
     | (Sub, [v1;v2]) => SOME (INR $ Litv $ Word8 $ word_sub v1 v2)
     | (And, [v1;v2]) => SOME (INR $ Litv $ Word8 $ word_and v1 v2)
     | (Or,  [v1;v2]) => SOME (INR $ Litv $ Word8 $ word_or v1 v2)
     | (Xor, [v1;v2]) => SOME (INR $ Litv $ Word8 $ word_xor v1 v2)
     | (Shift sh, [v1;v2]) =>
         SOME (INR $ Litv $ Word8 $ shift8_lookup sh v1 (w2n v2))
     | _ => NONE) ∧
  (do_arith a (WordT W64) vals =
     case (a, MAP the_Litv_Word64 vals) of
     | (Add, [v1;v2]) => SOME (INR $ Litv $ Word64 $ word_add v1 v2)
     | (Sub, [v1;v2]) => SOME (INR $ Litv $ Word64 $ word_sub v1 v2)
     | (And, [v1;v2]) => SOME (INR $ Litv $ Word64 $ word_and v1 v2)
     | (Or,  [v1;v2]) => SOME (INR $ Litv $ Word64 $ word_or v1 v2)
     | (Xor, [v1;v2]) => SOME (INR $ Litv $ Word64 $ word_xor v1 v2)
     | (Shift sh, [v1;v2]) =>
         SOME (INR $ Litv $ Word64 $ shift64_lookup sh v1 (w2n v2))
     | _ => NONE) ∧
  (do_arith a BoolT vals =
     case (a, vals) of
     | (Not, [v1]) => SOME (INR $ Boolv (¬ (the_Boolv v1)))
     | _ => NONE) ∧
  (do_arith a _ vals = NONE) -/
noncomputable def do_arith (a : arith) (ty : prim_type) (vals : List v) : Option (Sum v v) := by
  classical
  let value : lit → Option (Sum v v) := fun l => some (.inr (.Litv l))
  let opDiv := fun (f : Int → Int → Int) (x y : Int) =>
    if y = 0 then some (Sum.inl div_exn_v) else value (.IntLit (f x y))
  exact match ty with
  | .Float64T =>
    match a, vals.map the_Litv_Float64 with
    | .Absolute, [x] => value (.Float64 (machine_ieee.fp64_abs x))
    | .Neg, [x] => value (.Float64 (machine_ieee.fp64_negate x))
    | .Sqrt, [x] => value (.Float64 (fpSem.fp_uop_comp .FP_Sqrt x))
    | .Add, [x, y] => value (.Float64 (fpSem.fp_bop_comp .FP_Add x y))
    | .Sub, [x, y] => value (.Float64 (fpSem.fp_bop_comp .FP_Sub x y))
    | .Mul, [x, y] => value (.Float64 (fpSem.fp_bop_comp .FP_Mul x y))
    | .Div _, [x, y] => value (.Float64 (fpSem.fp_bop_comp .FP_Div x y))
    | .FMA, [x, y, z] => value (.Float64 (fpSem.fpfma x y z))
    | _, _ => none
  | .IntT =>
    match a, vals.map the_Litv_IntLit with
    | .Add, [x, y] => value (.IntLit (x + y))
    | .Sub, [x, y] => value (.IntLit (x - y))
    | .Mul, [x, y] => value (.IntLit (x * y))
    | .Div .RoundDown, [x, y] => opDiv integer.int_div x y
    | .Mod .RoundDown, [x, y] => opDiv integer.int_mod x y
    | .Div .TowardsZero, [x, y] => opDiv integer.int_quot x y
    | .Mod .TowardsZero, [x, y] => opDiv integer.int_rem x y
    | _, _ => none
  | .WordT .W8 =>
    match a, vals.map the_Litv_Word8 with
    | .Add, [x, y] => value (.Word8 (x + y))
    | .Sub, [x, y] => value (.Word8 (x - y))
    | .And, [x, y] => value (.Word8 (x &&& y))
    | .Or, [x, y] => value (.Word8 (x ||| y))
    | .Xor, [x, y] => value (.Word8 (x ^^^ y))
    | .Shift sh, [x, y] => value (.Word8 (shift8_lookup sh x y.toNat))
    | _, _ => none
  | .WordT .W64 =>
    match a, vals.map the_Litv_Word64 with
    | .Add, [x, y] => value (.Word64 (x + y))
    | .Sub, [x, y] => value (.Word64 (x - y))
    | .And, [x, y] => value (.Word64 (x &&& y))
    | .Or, [x, y] => value (.Word64 (x ||| y))
    | .Xor, [x, y] => value (.Word64 (x ^^^ y))
    | .Shift sh, [x, y] => value (.Word64 (shift64_lookup sh x y.toNat))
    | _, _ => none
  | .BoolT =>
    match a, vals with
    | .Not, [x] => some (.inr (Boolv (decide (¬the_Boolv x))))
    | _, _ => none
  | _ => none

/- HOL4: Definition index_in_bounds_def:
  index_in_bounds NONE (i:int) =
    (-(2 ** 30) <= i /\ i < 2 ** 30) /\
  index_in_bounds (SOME limit) i =
    (-&limit <= i /\ i <= &limit) -/
def index_in_bounds : Option Nat → Int → Prop
  | none, i => -(2 ^ 30) ≤ i ∧ i < 2 ^ 30
  | some n, i => -(Int.ofNat n) ≤ i ∧ i ≤ Int.ofNat n

/- HOL4: Definition index_witness_length_def:
  index_witness_length s (Vectorv vs) = SOME (256 * LENGTH vs) /\
  index_witness_length s (Litv (StrLit str)) = SOME (32 * strlen str) /\
  index_witness_length s (Loc _ n) =
    (case store_lookup n s of
       SOME (Varray vs) => SOME (256 * LENGTH vs)
     | SOME (W8array ws) => SOME (32 * LENGTH ws)
     | _ => NONE) /\
  index_witness_length s v = NONE -/
def index_witness_length (s : store v) : v → Option Nat
  | .Vectorv vs => some (256 * vs.length)
  | .Litv (.StrLit str) => some (32 * mlstring.strlen str)
  | .Loc _ n =>
    match store_lookup n s with
    | some (.Varray vs) => some (256 * vs.length)
    | some (.W8array ws) => some (32 * ws.length)
    | _ => none
  | _ => none

/- HOL4: Definition unsafe_index_bound_def:
  unsafe_index_bound s [] = SOME NONE /\
  unsafe_index_bound s [witness] =
    OPTION_MAP SOME (index_witness_length s witness) /\
  unsafe_index_bound s _ = NONE -/
def unsafe_index_bound (s : store v) : List v → Option (Option Nat)
  | [] => some none
  | [w] => (index_witness_length s w).map some
  | _ => none

/- HOL4: Definition do_unsafe_index_arith_def:
  do_unsafe_index_arith s a vs =
    case vs of
      Litv (IntLit i1) :: Litv (IntLit i2) :: witnesses =>
        (case unsafe_index_bound s witnesses of
           NONE => NONE
         | SOME bound =>
             if index_in_bounds bound i1 /\ index_in_bounds bound i2 then
               case do_arith a IntT [Litv (IntLit i1); Litv (IntLit i2)] of
                 SOME (INR (Litv (IntLit result))) =>
                   if index_in_bounds bound result then
                     SOME (INR (Litv (IntLit result))) else NONE
               | SOME (INL exn) => SOME (INL exn)
               | _ => NONE
             else NONE)
    | _ => NONE -/
noncomputable def do_unsafe_index_arith (s : store v) (a : arith) (vs : List v) : Option (Sum v v) := by
  classical
  exact match vs with
  | .Litv (.IntLit x) :: .Litv (.IntLit y) :: ws => do
    let b ← unsafe_index_bound s ws
    if index_in_bounds b x ∧ index_in_bounds b y then
      match do_arith a .IntT [.Litv (.IntLit x), .Litv (.IntLit y)] with
      | some (.inr (.Litv (.IntLit r))) =>
        if index_in_bounds b r then some (.inr (.Litv (.IntLit r))) else none
      | some (.inl e) => some (.inl e)
      | _ => none
    else none
  | _ => none

/- HOL4: Definition do_unsafe_index_test_def:
  do_unsafe_index_test s test vs =
    case vs of
      Litv (IntLit i1) :: Litv (IntLit i2) :: witnesses =>
        (case unsafe_index_bound s witnesses of
           NONE => NONE
         | SOME bound =>
             if index_in_bounds bound i1 /\ index_in_bounds bound i2 then
               case do_test test IntT (Litv (IntLit i1)) (Litv (IntLit i2)) of
                 Eq_val result => SOME result
               | Eq_type_error => NONE
             else NONE)
    | _ => NONE -/
noncomputable def do_unsafe_index_test (s : store v) (t : test) (vs : List v) : Option Bool := by
  classical
  exact match vs with
  | .Litv (.IntLit x) :: .Litv (.IntLit y) :: ws => do
    let b ← unsafe_index_bound s ws
    if index_in_bounds b x ∧ index_in_bounds b y then
      match do_test t .IntT (.Litv (.IntLit x)) (.Litv (.IntLit y)) with
      | .Eq_val r => some r
      | .Eq_type_error => none
    else none
  | _ => none

/- HOL4: Definition do_conversion_def:
  (* Word to Int conversions *)
  (do_conversion v (WordT W8) IntT =
     SOME (INR $ Litv $ IntLit $ & (w2n (the_Litv_Word8 v)))) ∧
  (do_conversion v (WordT W64) IntT =
     SOME (INR $ Litv $ IntLit $ & (w2n (the_Litv_Word64 v)))) ∧
  (* Int to Word conversions *)
  (do_conversion v IntT (WordT W8) =
     SOME (INR $ Litv $ Word8 $ i2w (the_Litv_IntLit v))) ∧
  (do_conversion v IntT (WordT W64) =
     SOME (INR $ Litv $ Word64 $ i2w (the_Litv_IntLit v))) ∧
  (* Char/Int conversions *)
  (do_conversion v CharT IntT =
     SOME (INR $ Litv $ IntLit $ & (ORD (the_Litv_Char v)))) ∧
  (do_conversion v IntT CharT =
     let i = the_Litv_IntLit v in
       if i < 0 ∨ i > 255 then SOME (INL chr_exn_v)
       else SOME (INR $ Litv $ Char $ CHR (Num (ABS i)))) ∧
  (* Char/Word8 conversions *)
  (do_conversion v CharT (WordT W8) =
     SOME (INR $ Litv $ Word8 $ char_to_word8 (the_Litv_Char v))) ∧
  (do_conversion v (WordT W8) CharT =
     SOME (INR $ Litv $ Char $ word8_to_char (the_Litv_Word8 v))) ∧
  (* Float64/Word64 conversions (bit reinterpretation) *)
  (do_conversion v Float64T (WordT W64) =
     SOME (INR $ Litv $ Word64 $ the_Litv_Float64 v)) ∧
  (do_conversion v (WordT W64) Float64T =
     SOME (INR $ Litv $ Float64 $ the_Litv_Word64 v)) ∧
  (do_conversion _ _ _ = NONE) -/
noncomputable def do_conversion (x : v) (src dst : prim_type) : Option (Sum v v) :=
  let ret := fun l => some (Sum.inr (v.Litv l))
  match src, dst with
  | .WordT .W8, .IntT => ret (.IntLit (the_Litv_Word8 x).toNat)
  | .WordT .W64, .IntT => ret (.IntLit (the_Litv_Word64 x).toNat)
  | .IntT, .WordT .W8 => ret (.Word8 (BitVec.ofInt 8 (the_Litv_IntLit x)))
  | .IntT, .WordT .W64 => ret (.Word64 (BitVec.ofInt 64 (the_Litv_IntLit x)))
  | .CharT, .IntT => ret (.IntLit (the_Litv_Char x).toNat)
  | .IntT, .CharT =>
    let n := the_Litv_IntLit x
    if n < 0 ∨ 255 < n then some (.inl chr_exn_v)
    else ret (.Char (UInt8.ofNat n.natAbs))
  | .CharT, .WordT .W8 => ret (.Word8 (mlstring.char_to_word8 (the_Litv_Char x)))
  | .WordT .W8, .CharT => ret (.Char (mlstring.word8_to_char (the_Litv_Word8 x)))
  | .Float64T, .WordT .W64 => ret (.Word64 (the_Litv_Float64 x))
  | .WordT .W64, .Float64T => ret (.Float64 (the_Litv_Word64 x))
  | _, _ => none

/- HOL4: Definition do_app_def:
  do_app (s: v store_v list, t: 'ffi ffi_state) op vs =
    case (op, vs) of
      (ListAppend, [x1; x2]) =>
      (case (v_to_list x1, v_to_list x2) of
          (SOME xs, SOME ys) => SOME ((s,t), Rval (list_to_v (xs ++ ys)))
        | _ => NONE
      )
    | (Equality, [v1; v2]) =>
        (case do_eq v1 v2 of
            Eq_type_error => NONE
          | Eq_val b => SOME ((s,t), Rval (Boolv b))
        )
    | (PolyCompare, [v1; v2]) =>
        (case do_compare v1 v2 of
            Cmp_type_error => NONE
          | Cmp_val n => SOME ((s,t), Rval (Litv (IntLit n)))
        )
    | (Opassign, [Loc b lnum; v]) =>
        (case store_assign lnum (Refv v) s of
            SOME s' => SOME ((s',t), Rval (Conv NONE []))
          | NONE => NONE
        )
    | (Opref, [v]) =>
        let (s',n) = (store_alloc (Refv v) s) in
          SOME ((s',t), Rval (Loc T n))
    | (Opderef, [Loc b n]) =>
        (case store_lookup n s of
            SOME (Refv v) => SOME ((s,t),Rval v)
          | _ => NONE
        )
    | (Aw8alloc, [Litv (IntLit n); Litv (Word8 w)]) =>
        if n <( 0 : int) then
          SOME ((s,t), Rerr (Rraise sub_exn_v))
        else
          let (s',lnum) =
            (store_alloc (W8array (REPLICATE (Num (ABS (I n))) w)) s)
          in
            SOME ((s',t), Rval (Loc T lnum))
    | (Aw8sub, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
            SOME (W8array ws) =>
              if i <( 0 : int) then
                SOME ((s,t), Rerr (Rraise sub_exn_v))
              else
                let n = (Num (ABS (I i))) in
                  if n >= LENGTH ws then
                    SOME ((s,t), Rerr (Rraise sub_exn_v))
                  else
                    SOME ((s,t), Rval (Litv (Word8 (EL n ws))))
          | _ => NONE
        )
    | (Aw8sub_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
            SOME (W8array ws) =>
              if i <( 0 : int) then
                NONE
              else
                let n = (Num (ABS (I i))) in
                  if n >= LENGTH ws then
                    NONE
                  else
                    SOME ((s,t), Rval (Litv (Word8 (EL n ws))))
          | _ => NONE
        )
    | (Aw8ScanEq, [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w); Loc _ lnum]) =>
        (case store_lookup lnum s of
            SOME (W8array ws) =>
              if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws then
                SOME ((s,t), Rval (Litv (IntLit
                  (&(if Num end ≤ Num start then Num end else Num start +
                    LENGTH (FST (SPLITP (\x. x = w)
                      (DROP (Num start) (TAKE (Num end) ws)))))))))
              else SOME ((s,t), Rerr (Rraise sub_exn_v))
          | _ => NONE
        )
    | (Aw8ScanNeq, [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w); Loc _ lnum]) =>
        (case store_lookup lnum s of
            SOME (W8array ws) =>
              if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws then
                SOME ((s,t), Rval (Litv (IntLit
                  (&(if Num end ≤ Num start then Num end else Num start +
                    LENGTH (FST (SPLITP (\x. x ≠ w)
                      (DROP (Num start) (TAKE (Num end) ws)))))))))
              else SOME ((s,t), Rerr (Rraise sub_exn_v))
          | _ => NONE
        )
    | (Aw8length, [Loc _ n]) =>
        (case store_lookup n s of
            SOME (W8array ws) =>
              SOME ((s,t),Rval (Litv(IntLit(int_of_num(LENGTH ws)))))
          | _ => NONE
         )
    | (Aw8update, [Loc _ lnum; Litv(IntLit i); Litv(Word8 w)]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if i <( 0 : int) then
              SOME ((s,t), Rerr (Rraise sub_exn_v))
            else
              let n = (Num (ABS (I i))) in
                if n >= LENGTH ws then
                  SOME ((s,t), Rerr (Rraise sub_exn_v))
                else
                  (case store_assign lnum (W8array (LUPDATE w n ws)) s of
                      NONE => NONE
                    | SOME s' => SOME ((s',t), Rval (Conv NONE []))
                  )
        | _ => NONE
      )
    | (Aw8update_unsafe, [Loc _ lnum; Litv(IntLit i); Litv(Word8 w)]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if i <( 0 : int) then
              NONE
            else
              let n = (Num (ABS (I i))) in
                if n >= LENGTH ws then
                  NONE
                else
                  (case store_assign lnum (W8array (LUPDATE w n ws)) s of
                      NONE => NONE
                    | SOME s' => SOME ((s',t), Rval (Conv NONE []))
                  )
        | _ => NONE
      )
    | (Aw8subBit, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if 0 ≤ i ∧ i < 8 * &LENGTH ws then
              SOME ((s,t), Rval (Boolv ((EL (Num i DIV 8) ws) ' (Num i MOD 8))))
            else SOME ((s,t), Rerr (Rraise sub_exn_v))
        | _ => NONE
      )
    | (Aw8updateBit, [Loc _ lnum; Litv (IntLit i); v]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if ¬(v = Boolv T ∨ v = Boolv F) then NONE else
            if 0 ≤ i ∧ i < 8 * &LENGTH ws then
              (case store_assign lnum
                      (W8array (LUPDATE (((Num i MOD 8) :+ (v = Boolv T))
                                         (EL (Num i DIV 8) ws))
                                        (Num i DIV 8) ws)) s of
                  NONE => NONE
                | SOME s' => SOME ((s',t), Rval (Conv NONE []))
              )
            else SOME ((s,t), Rerr (Rraise sub_exn_v))
        | _ => NONE
      )
    | (Aw8subBit_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if 0 ≤ i ∧ i < 8 * &LENGTH ws then
              SOME ((s,t), Rval (Boolv ((EL (Num i DIV 8) ws) ' (Num i MOD 8))))
            else NONE
        | _ => NONE
      )
    | (Aw8updateBit_unsafe, [Loc _ lnum; Litv (IntLit i); v]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if 0 ≤ i ∧ i < 8 * &LENGTH ws ∧ (v = Boolv T ∨ v = Boolv F) then
              (case store_assign lnum
                      (W8array (LUPDATE (((Num i MOD 8) :+ (v = Boolv T))
                                         (EL (Num i DIV 8) ws))
                                        (Num i DIV 8) ws)) s of
                  NONE => NONE
                | SOME s' => SOME ((s',t), Rval (Conv NONE []))
              )
            else NONE
        | _ => NONE
      )
    | (CopyStrStr, [Litv(StrLit str);Litv(IntLit off);Litv(IntLit len)]) =>
        SOME ((s,t),
        (case copy_array (explode str,off) len NONE of
          NONE => Rerr (Rraise sub_exn_v)
        | SOME cs => Rval (Litv(StrLit(implode(cs))))
        ))
    | (CopyStrAw8, [Litv(StrLit str);Litv(IntLit off);Litv(IntLit len);
                    Loc _ dst;Litv(IntLit dstoff)]) =>
        (case store_lookup dst s of
          SOME (W8array ws) =>
            (case copy_array (explode str,off) len (SOME(ws_to_chars ws,dstoff)) of
              NONE => SOME ((s,t), Rerr (Rraise sub_exn_v))
            | SOME cs =>
              (case store_assign dst (W8array (chars_to_ws cs)) s of
                SOME s' =>  SOME ((s',t), Rval (Conv NONE []))
              | _ => NONE
              )
            )
        | _ => NONE
        )
    | (CopyAw8Str, [Loc _ src;Litv(IntLit off);Litv(IntLit len)]) =>
      (case store_lookup src s of
        SOME (W8array ws) =>
        SOME ((s,t),
              (case copy_array (ws,off) len NONE of
                 NONE => Rerr (Rraise sub_exn_v)
               | SOME ws => Rval (Litv(StrLit(implode(ws_to_chars ws))))
              ))
       | _ => NONE
      )
    | (CopyAw8Aw8, [Loc _ src;Litv(IntLit off);Litv(IntLit len);
                    Loc _ dst;Litv(IntLit dstoff)]) =>
      (case (store_lookup src s, store_lookup dst s) of
        (SOME (W8array ws), SOME (W8array ds)) =>
          (case copy_array (ws,off) len (SOME(ds,dstoff)) of
            NONE => SOME ((s,t), Rerr (Rraise sub_exn_v))
          | SOME ws =>
              (case store_assign dst (W8array ws) s of
                SOME s' => SOME ((s',t), Rval (Conv NONE []))
              | _ => NONE
              )
          )
      | _ => NONE
      )
    | (CopyVecVec, [Vectorv vs;Litv(IntLit off);Litv(IntLit len)]) =>
        SOME ((s,t),
        (case copy_array (vs,off) len NONE of
          NONE => Rerr (Rraise sub_exn_v)
        | SOME cs => Rval (Vectorv cs)
        ))
    | (CopyVecArr, [Vectorv vs;Litv(IntLit off);Litv(IntLit len);
                    Loc _ dst;Litv(IntLit dstoff)]) =>
        (case store_lookup dst s of
          SOME (Varray ws) =>
            (case copy_array (vs,off) len (SOME(ws,dstoff)) of
              NONE => SOME ((s,t), Rerr (Rraise sub_exn_v))
            | SOME cs =>
              (case store_assign dst (Varray cs) s of
                SOME s' =>  SOME ((s',t), Rval (Conv NONE []))
              | _ => NONE
              )
            )
        | _ => NONE
        )
    | (CopyArrVec, [Loc _ src;Litv(IntLit off);Litv(IntLit len)]) =>
      (case store_lookup src s of
        SOME (Varray ws) =>
        SOME ((s,t),
              (case copy_array (ws,off) len NONE of
                 NONE => Rerr (Rraise sub_exn_v)
               | SOME ws => Rval (Vectorv ws)
              ))
       | _ => NONE
      )
    | (CopyArrArr, [Loc _ src;Litv(IntLit off);Litv(IntLit len);
                    Loc _ dst;Litv(IntLit dstoff)]) =>
      (case (store_lookup src s, store_lookup dst s) of
        (SOME (Varray ws), SOME (Varray ds)) =>
          (case copy_array (ws,off) len (SOME(ds,dstoff)) of
            NONE => SOME ((s,t), Rerr (Rraise sub_exn_v))
          | SOME ws =>
              (case store_assign dst (Varray ws) s of
                SOME s' => SOME ((s',t), Rval (Conv NONE []))
              | _ => NONE
              )
          )
      | _ => NONE
      )
    | (XorAw8Str_unsafe, [Loc _ dst; Litv (StrLit str_arg)]) =>
        (case store_lookup dst s of
          SOME (W8array bs) =>
            (case xor_bytes (MAP (n2w o ORD) (explode str_arg)) bs of
             | NONE => NONE
             | SOME new_bs =>
                case store_assign dst (W8array new_bs) s of
                | NONE => NONE
                | SOME s' => SOME ((s',t), Rval (Conv NONE [])))
        | _ => NONE
        )
    | (Implode, [v]) =>
          (case v_to_char_list v of
            SOME ls =>
              SOME ((s,t), Rval (Litv (StrLit (implode ls))))
          | NONE => NONE
          )
    | (Explode, [v]) =>
          (case v of
            Litv (StrLit str) =>
              SOME ((s,t), Rval (list_to_v (MAP (\ c .  Litv (Char c)) (explode str))))
          | _ => NONE
          )
    | (Strsub, [Litv (StrLit str); Litv (IntLit i)]) =>
        if i <( 0 : int) then
          SOME ((s,t), Rerr (Rraise sub_exn_v))
        else
          let n = (Num (ABS (I i))) in
            if n >= strlen str then
              SOME ((s,t), Rerr (Rraise sub_exn_v))
            else
              SOME ((s,t), Rval (Litv (Char (EL n (explode str)))))
    | (Strsub_unsafe, [Litv (StrLit str); Litv (IntLit i)]) =>
        if (0:int) ≤ i ∧ Num i < strlen str then
          SOME ((s,t), Rval (Litv (Char (EL (Num i) (explode str)))))
        else
          NONE
    | (StrScanEq, [Litv (IntLit start); Litv (IntLit end); Litv (Char c); Litv (StrLit str)]) =>
        if 0 ≤ start ∧ start ≤ &strlen str ∧ 0 ≤ end ∧ end ≤ &strlen str then
          SOME ((s,t), Rval (Litv (IntLit (&scan_eq (Num start) (Num end) c str))))
        else SOME ((s,t), Rerr (Rraise sub_exn_v))
    | (StrScanNeq, [Litv (IntLit start); Litv (IntLit end); Litv (Char c); Litv (StrLit str)]) =>
        if 0 ≤ start ∧ start ≤ &strlen str ∧ 0 ≤ end ∧ end ≤ &strlen str then
          SOME ((s,t), Rval (Litv (IntLit (&scan_neq (Num start) (Num end) c str))))
        else SOME ((s,t), Rerr (Rraise sub_exn_v))
    | (Strlen, [Litv (StrLit str)]) =>
        SOME ((s,t), Rval (Litv(IntLit(int_of_num(strlen str)))))
    | (Strcat, [v]) =>
        (case v_to_list v of
          SOME vs =>
            (case vs_to_string vs of
              SOME str =>
                SOME ((s,t), Rval (Litv(StrLit str)))
            | _ => NONE
            )
        | _ => NONE
        )
    | (VfromList, [v]) =>
          (case v_to_list v of
              SOME vs =>
                SOME ((s,t), Rval (Vectorv vs))
            | NONE => NONE
          )
    | (Vsub_unsafe, [Vectorv vs; Litv (IntLit i)]) =>
        if (0:int) ≤ i ∧ Num i < LENGTH vs then
          SOME ((s,t), Rval (EL (Num i) vs))
        else
          NONE
    | (Vsub, [Vectorv vs; Litv (IntLit i)]) =>
        if i <( 0 : int) then
          SOME ((s,t), Rerr (Rraise sub_exn_v))
        else
          let n = (Num (ABS (I i))) in
            if n >= LENGTH vs then
              SOME ((s,t), Rerr (Rraise sub_exn_v))
            else
              SOME ((s,t), Rval (EL n vs))
    | (Vlength, [Vectorv vs]) =>
        SOME ((s,t), Rval (Litv (IntLit (int_of_num (LENGTH vs)))))
    | (Aalloc, [Litv (IntLit n); v]) =>
        if n <( 0 : int) then
          SOME ((s,t), Rerr (Rraise sub_exn_v))
        else
          let (s',lnum) =
            (store_alloc (Varray (REPLICATE (Num (ABS (I n))) v)) s)
          in
            SOME ((s',t), Rval (Loc T lnum))
    | (AallocEmpty, [Conv NONE []]) =>
        let (s',lnum) = (store_alloc (Varray []) s) in
          SOME ((s',t), Rval (Loc T lnum))
    | (AallocFixed, vs) =>
        let (s',lnum) =
          (store_alloc (Varray vs) s)
        in
          SOME ((s',t), Rval (Loc T lnum))
    | (Asub, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
            SOME (Varray vs) =>
              if i <( 0 : int) then
                SOME ((s,t), Rerr (Rraise sub_exn_v))
              else
                let n = (Num (ABS (I i))) in
                  if n >= LENGTH vs then
                    SOME ((s,t), Rerr (Rraise sub_exn_v))
                  else
                    SOME ((s,t), Rval (EL n vs))
          | _ => NONE
        )
    | (Asub_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
            SOME (Varray vs) =>
              if i <( 0 : int) then
                NONE
              else
                let n = (Num (ABS (I i))) in
                  if n >= LENGTH vs then
                    NONE
                  else
                    SOME ((s,t), Rval (EL n vs))
          | _ => NONE
        )
    | (Alength, [Loc _ n]) =>
        (case store_lookup n s of
            SOME (Varray ws) =>
              SOME ((s,t),Rval (Litv(IntLit(int_of_num(LENGTH ws)))))
          | _ => NONE
         )
    | (Aupdate, [Loc _ lnum; Litv (IntLit i); v]) =>
        (case store_lookup lnum s of
          SOME (Varray vs) =>
            if i <( 0 : int) then
              SOME ((s,t), Rerr (Rraise sub_exn_v))
            else
              let n = (Num (ABS (I i))) in
                if n >= LENGTH vs then
                  SOME ((s,t), Rerr (Rraise sub_exn_v))
                else
                  (case store_assign lnum (Varray (LUPDATE v n vs)) s of
                      NONE => NONE
                    | SOME s' => SOME ((s',t), Rval (Conv NONE []))
                  )
        | _ => NONE
      )
    | (Aupdate_unsafe, [Loc _ lnum; Litv (IntLit i); v]) =>
        (case store_lookup lnum s of
          SOME (Varray vs) =>
            if i <( 0 : int) then
              NONE
            else
              let n = (Num (ABS (I i))) in
                if n >= LENGTH vs then
                  NONE
                else
                  (case store_assign lnum (Varray (LUPDATE v n vs)) s of
                      NONE => NONE
                    | SOME s' => SOME ((s',t), Rval (Conv NONE []))
                  )
        | _ => NONE
      )
    | (ConfigGC, [Litv (IntLit i); Litv (IntLit j)]) =>
        SOME ((s,t), Rval (Conv NONE []))
    | (FFI n, [Litv(StrLit conf); Loc _ lnum]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            (case call_FFI t (ExtCall n) (MAP (n2w o ORD) (explode conf)) ws of
              FFI_return t' ws' =>
               (case store_assign lnum (W8array ws') s of
                 SOME s' => SOME ((s', t'), Rval (Conv NONE []))
               | NONE => NONE
               )
            | FFI_final outcome =>
               SOME ((s, t), Rerr (Rabort (Rffi_error outcome)))
            )
        | _ => NONE
        )
    | (Env_id, [Env env (gen, id)]) => SOME ((s, t),
            Rval (Conv NONE [nat_to_v gen; nat_to_v id]))
    | (Env_id, [Conv NONE [gen; id]]) => SOME ((s, t),
            Rval (Conv NONE [gen; id]))
    | (ThunkOp th_op, vs) => thunk_op (s,t) th_op vs
    | (Arith a ty, vs) =>
        (if EVERY (check_type ty) vs then
           (case do_arith a ty vs of
            | SOME (INR res) => SOME ((s, t), Rval res)
            | SOME (INL exn) => SOME ((s, t), Rerr (Rraise exn))
            | NONE           => NONE)
         else NONE)
    | (UnsafeIndexArith a, vs) =>
        (case do_unsafe_index_arith s a vs of
           SOME (INR res) => SOME ((s,t), Rval res)
         | SOME (INL exn) => SOME ((s,t), Rerr (Rraise exn))
         | NONE => NONE)
    | (UnsafeIndexTest test, vs) =>
        (case do_unsafe_index_test s test vs of
           SOME result => SOME ((s,t), Rval (Boolv result))
         | NONE => NONE)
    | (FromTo ty1 ty2, [v]) =>
        (if check_type ty1 v then
           (case do_conversion v ty1 ty2 of
            | SOME (INR res) => SOME ((s, t), Rval res)
            | SOME (INL exn) => SOME ((s, t), Rerr (Rraise exn))
            | NONE           => NONE)
         else NONE)
    | (Test test test_ty, [v1; v2]) =>
        (case do_test test test_ty v1 v2 of
            Eq_type_error => NONE
          | Eq_val b => SOME ((s,t), Rval (Boolv b))
        )
    | _ => NONE -/
noncomputable def do_app (st : store_ffi v σ) (o : op) (vs : List v) :
    Option (store_ffi v σ × result v v) := by
  classical
  let (s, f) := st
  let unitVal : v := .Conv none []
  let ret : v → Option (store_ffi v σ × result v v) := fun x => some (st, .Rval x)
  let litRet := fun (x : lit) => ret (.Litv x)
  let raiseEx : v → Option (store_ffi v σ × result v v) := fun x => some (st, .Rerr (.Rraise x))
  let subErr := raiseEx sub_exn_v
  let badIndex := fun (unchecked : Prop) => if unchecked then none else subErr
  let update : Nat → store_v v → Option (store_ffi v σ × result v v) :=
    fun n x => (store_assign n x s).map fun s' => ((s', f), .Rval unitVal)
  let alloc : store_v v → Option (store_ffi v σ × result v v) :=
    fun x => let (s', n) := store_alloc x s; some ((s', f), .Rval (.Loc true n))
  let index := fun (i : Int) (n : Nat) => 0 ≤ i ∧ i.toNat < n
  let range := fun (lo hi : Int) (n : Nat) => 0 ≤ lo ∧ lo ≤ Int.ofNat n ∧ 0 ≤ hi ∧ hi ≤ Int.ofNat n
  let fromSum := fun (z : Sum v v) => match z with | .inl x => raiseEx x | .inr x => ret x
  let fromEq := fun (z : eq_result) => match z with | .Eq_val b => ret (Boolv b) | .Eq_type_error => none
  exact match o, vs with
  | .ListAppend, [x, y] => do
    let xs ← v_to_list x
    let ys ← v_to_list y
    ret (list_to_v (xs ++ ys))
  | .Equality, [x, y] => fromEq (do_eq x y)
  | .PolyCompare, [x, y] =>
    match do_compare x y with | .Cmp_val n => litRet (.IntLit n) | .Cmp_type_error => none
  | .Opassign, [.Loc _ n, x] => update n (.Refv x)
  | .Opref, [x] => alloc (.Refv x)
  | .Opderef, [.Loc _ n] =>
    match store_lookup n s with | some (.Refv x) => ret x | _ => none
  | .Aw8alloc, [.Litv (.IntLit n), .Litv (.Word8 w)] =>
    if n < 0 then subErr else alloc (.W8array (List.replicate n.toNat w))
  | .Aw8sub, [.Loc _ n, .Litv (.IntLit i)] | .Aw8sub_unsafe, [.Loc _ n, .Litv (.IntLit i)] =>
    match store_lookup n s with
    | some (.W8array xs) =>
      if i < 0 then badIndex (o = .Aw8sub_unsafe)
      else match xs[i.toNat]? with
        | none => badIndex (o = .Aw8sub_unsafe)
        | some w => litRet (.Word8 w)
    | _ => none
  | .Aw8ScanEq, [.Litv (.IntLit start), .Litv (.IntLit stop), .Litv (.Word8 w), .Loc _ n] |
    .Aw8ScanNeq, [.Litv (.IntLit start), .Litv (.IntLit stop), .Litv (.Word8 w), .Loc _ n] =>
    match store_lookup n s with
    | some (.W8array xs) =>
      if range start stop xs.length then
        let a := start.toNat
        let b := stop.toNat
        let pre := ((xs.take b).drop a).takeWhile (fun x => (x == w) != decide (o = .Aw8ScanEq))
        litRet (.IntLit (if b ≤ a then Int.ofNat b else Int.ofNat (a + pre.length)))
      else subErr
    | _ => none
  | .Aw8length, [.Loc _ n] =>
    match store_lookup n s with | some (.W8array xs) => ret (nat_to_v xs.length) | _ => none
  | .Aw8update, [.Loc _ n, .Litv (.IntLit i), .Litv (.Word8 w)] |
    .Aw8update_unsafe, [.Loc _ n, .Litv (.IntLit i), .Litv (.Word8 w)] =>
    match store_lookup n s with
    | some (.W8array xs) =>
      if index i xs.length then update n (.W8array (xs.set i.toNat w))
      else badIndex (o = .Aw8update_unsafe)
    | _ => none
  | .Aw8subBit, [.Loc _ n, .Litv (.IntLit i)] | .Aw8subBit_unsafe, [.Loc _ n, .Litv (.IntLit i)] =>
    match store_lookup n s with
    | some (.W8array xs) =>
      if 0 ≤ i ∧ i < 8 * Int.ofNat xs.length then
        xs[i.toNat / 8]?.bind fun w => ret (Boolv (w.getLsbD (i.toNat % 8)))
      else badIndex (o = .Aw8subBit_unsafe)
    | _ => none
  | .Aw8updateBit, [.Loc _ n, .Litv (.IntLit i), x] |
    .Aw8updateBit_unsafe, [.Loc _ n, .Litv (.IntLit i), x] =>
    match store_lookup n s with
    | some (.W8array xs) =>
      if check_type .BoolT x then
        if 0 ≤ i ∧ i < 8 * Int.ofNat xs.length then do
          let j := i.toNat / 8
          let w ← xs[j]?
          let bit := (1 : BitVec 8) <<< (i.toNat % 8)
          let w' := if x = Boolv true then w ||| bit else w &&& (~~~bit)
          update n (.W8array (xs.set j w'))
        else badIndex (o = .Aw8updateBit_unsafe)
      else none
    | _ => none
  | .CopyStrStr, [.Litv (.StrLit str), .Litv (.IntLit off), .Litv (.IntLit len)] =>
    match copy_array (mlstring.explode str, off) len none with
    | none => subErr
    | some cs => litRet (.StrLit (.implode cs))
  | .CopyStrAw8, [.Litv (.StrLit str), .Litv (.IntLit off), .Litv (.IntLit len), .Loc _ dst, .Litv (.IntLit dstoff)] =>
    match store_lookup dst s with
    | some (.W8array ws) =>
      match copy_array (mlstring.explode str, off) len (some (ws_to_chars ws, dstoff)) with
      | none => subErr
      | some cs => update dst (.W8array (chars_to_ws cs))
    | _ => none
  | .CopyAw8Str, [.Loc _ src, .Litv (.IntLit off), .Litv (.IntLit len)] =>
    match store_lookup src s with
    | some (.W8array ws) =>
      match copy_array (ws, off) len none with
      | none => subErr
      | some cs => litRet (.StrLit (.implode (ws_to_chars cs)))
    | _ => none
  | .CopyAw8Aw8, [.Loc _ src, .Litv (.IntLit off), .Litv (.IntLit len), .Loc _ dst, .Litv (.IntLit dstoff)] =>
    match store_lookup src s, store_lookup dst s with
    | some (.W8array ws), some (.W8array ds) =>
      match copy_array (ws, off) len (some (ds, dstoff)) with
      | none => subErr
      | some cs => update dst (.W8array cs)
    | _, _ => none
  | .CopyVecVec, [.Vectorv xs, .Litv (.IntLit off), .Litv (.IntLit len)] =>
    match copy_array (xs, off) len none with
    | none => subErr
    | some cs => ret (.Vectorv cs)
  | .CopyVecArr, [.Vectorv xs, .Litv (.IntLit off), .Litv (.IntLit len), .Loc _ dst, .Litv (.IntLit dstoff)] =>
    match store_lookup dst s with
    | some (.Varray ds) =>
      match copy_array (xs, off) len (some (ds, dstoff)) with
      | none => subErr
      | some cs => update dst (.Varray cs)
    | _ => none
  | .CopyArrVec, [.Loc _ src, .Litv (.IntLit off), .Litv (.IntLit len)] =>
    match store_lookup src s with
    | some (.Varray xs) =>
      match copy_array (xs, off) len none with
      | none => subErr
      | some cs => ret (.Vectorv cs)
    | _ => none
  | .CopyArrArr, [.Loc _ src, .Litv (.IntLit off), .Litv (.IntLit len), .Loc _ dst, .Litv (.IntLit dstoff)] =>
    match store_lookup src s, store_lookup dst s with
    | some (.Varray xs), some (.Varray ds) =>
      match copy_array (xs, off) len (some (ds, dstoff)) with
      | none => subErr
      | some cs => update dst (.Varray cs)
    | _, _ => none
  | .XorAw8Str_unsafe, [.Loc _ dst, .Litv (.StrLit str)] =>
    match store_lookup dst s with
    | some (.W8array bs) =>
      (xor_bytes (chars_to_ws (mlstring.explode str)) bs).bind fun cs => update dst (.W8array cs)
    | _ => none
  | .Implode, [x] => (v_to_char_list x).bind fun cs => litRet (.StrLit (.implode cs))
  | .Explode, [.Litv (.StrLit str)] => ret (list_to_v ((mlstring.explode str).map fun c => .Litv (.Char c)))
  | .Strsub, [.Litv (.StrLit str), .Litv (.IntLit i)] |
    .Strsub_unsafe, [.Litv (.StrLit str), .Litv (.IntLit i)] =>
    if index i (mlstring.strlen str) then litRet (.Char (mlstring.strsub str i.toNat))
    else badIndex (o = .Strsub_unsafe)
  | .StrScanEq, [.Litv (.IntLit start), .Litv (.IntLit stop), .Litv (.Char c), .Litv (.StrLit str)] |
    .StrScanNeq, [.Litv (.IntLit start), .Litv (.IntLit stop), .Litv (.Char c), .Litv (.StrLit str)] =>
    if range start stop (mlstring.strlen str) then
      let scan := if o = .StrScanEq then mlstring.scan_eq else mlstring.scan_neq
      ret (nat_to_v (scan start.toNat stop.toNat c str))
    else subErr
  | .Strlen, [.Litv (.StrLit str)] => ret (nat_to_v (mlstring.strlen str))
  | .Strcat, [x] => (v_to_list x).bind fun xs => (vs_to_string xs).bind fun str => litRet (.StrLit str)
  | .VfromList, [x] => (v_to_list x).bind fun xs => ret (.Vectorv xs)
  | .Vsub, [.Vectorv xs, .Litv (.IntLit i)] | .Vsub_unsafe, [.Vectorv xs, .Litv (.IntLit i)] =>
    if i < 0 then badIndex (o = .Vsub_unsafe)
    else match xs[i.toNat]? with | some x => ret x | none => badIndex (o = .Vsub_unsafe)
  | .Vlength, [.Vectorv xs] => ret (nat_to_v xs.length)
  | .Aalloc, [.Litv (.IntLit n), x] =>
    if n < 0 then subErr else alloc (.Varray (List.replicate n.toNat x))
  | .AallocEmpty, [.Conv none []] => alloc (.Varray [])
  | .AallocFixed, xs => alloc (.Varray xs)
  | .Asub, [.Loc _ n, .Litv (.IntLit i)] | .Asub_unsafe, [.Loc _ n, .Litv (.IntLit i)] =>
    match store_lookup n s with
    | some (.Varray xs) =>
      if i < 0 then badIndex (o = .Asub_unsafe)
      else match xs[i.toNat]? with | some x => ret x | none => badIndex (o = .Asub_unsafe)
    | _ => none
  | .Alength, [.Loc _ n] =>
    match store_lookup n s with | some (.Varray xs) => ret (nat_to_v xs.length) | _ => none
  | .Aupdate, [.Loc _ n, .Litv (.IntLit i), x] | .Aupdate_unsafe, [.Loc _ n, .Litv (.IntLit i), x] =>
    match store_lookup n s with
    | some (.Varray xs) =>
      if index i xs.length then update n (.Varray (xs.set i.toNat x))
      else badIndex (o = .Aupdate_unsafe)
    | _ => none
  | .ConfigGC, [.Litv (.IntLit _), .Litv (.IntLit _)] => ret unitVal
  | .FFI n, [.Litv (.StrLit conf), .Loc _ l] =>
    match store_lookup l s with
    | some (.W8array xs) =>
      match ffi.call_FFI f (.ExtCall n) (chars_to_ws (mlstring.explode conf)) xs with
      | .FFI_return f' ys => (store_assign l (.W8array ys) s).map fun s' => ((s', f'), .Rval unitVal)
      | .FFI_final e => some (st, .Rerr (.Rabort (.Rffi_error e)))
    | _ => none
  | .Env_id, [.Env _ (gen, id)] => ret (.Conv none [nat_to_v gen, nat_to_v id])
  | .Env_id, [.Conv none [gen, id]] => ret (.Conv none [gen, id])
  | .ThunkOp t, xs => thunk_op st t xs
  | .Arith a ty, xs => if ∀ x ∈ xs, check_type ty x then (do_arith a ty xs).bind fromSum else none
  | .UnsafeIndexArith a, xs => (do_unsafe_index_arith s a xs).bind fromSum
  | .UnsafeIndexTest t, xs => (do_unsafe_index_test s t xs).bind fun b => ret (Boolv b)
  | .FromTo a b, [x] => if check_type a x then (do_conversion x a b).bind fromSum else none
  | .Test t ty, [x, y] => fromEq (do_test t ty x y)
  | _, _ => none

/- HOL4: Definition do_log_def:
  do_log l v e =
    if l = Andalso ∧ v = Boolv T ∨ l = Orelse ∧ v = Boolv F then SOME (Exp e)
    else if l = Andalso ∧ v = Boolv F ∨ l = Orelse ∧ v = Boolv T then SOME (Val v)
    else NONE -/
noncomputable def do_log (l : lop) (x : v) (e : exp) : Option exp_or_val := by
  classical
  exact if (l = .Andalso ∧ x = Boolv true) ∨ (l = .Orelse ∧ x = Boolv false) then some (.Exp e)
  else if (l = .Andalso ∧ x = Boolv false) ∨ (l = .Orelse ∧ x = Boolv true) then some (.Val x)
  else none

/- HOL4: Definition do_if_def:
  do_if v e1 e2 =
    if v = Boolv T then SOME e1 else if v = Boolv F then SOME e2 else NONE -/
noncomputable def do_if (x : v) (a b : exp) : Option exp := by
  classical
  exact if x = Boolv true then some a else if x = Boolv false then some b else none

/- HOL4: Definition build_constrs_def:
  build_constrs stamp condefs =
    MAPi (λpos (conN,ts). (conN,LENGTH ts,TypeStamp conN stamp pos)) condefs -/
def build_constrs (n : Nat) (xs : List (conN × List ast_t)) : List (conN × Nat × stamp) :=
  mllist.mapi (fun pos (c, ts) => (c, ts.length, .TypeStamp c n pos)) 0 xs

/- HOL4: Definition build_tdefs_def:
  build_tdefs next_stamp ([]:(tvarN list # mlstring # (mlstring # ast_t list) list) list) =
    ((alist_to_ns []):((mlstring),(mlstring),(num#stamp))namespace) ∧
  build_tdefs next_stamp ((tvs,tn,condefs)::tds) =
    nsAppend (build_tdefs (next_stamp + 1) tds)
      (alist_to_ns (REVERSE (build_constrs next_stamp condefs))) -/
def build_tdefs (n : Nat) : type_def → env_ctor
  | [] => nsEmpty
  | (_, _, cs) :: ds =>
    nsAppend (build_tdefs (n + 1) ds) («namespace».alist_to_ns (build_constrs n cs).reverse)

/- HOL4: Definition check_dup_ctors_def:
  check_dup_ctors ((tvs,tn,condefs):(tvarN)list#mlstring#(mlstring#(ast_t)list)list) ⇔
    ALL_DISTINCT
      (let x2 = [] in
         FOLDR (λ(n,ts) x2. if T then n::x2 else x2) x2 condefs) -/
def check_dup_ctors (d : List tvarN × typeN × List (conN × List ast_t)) : Prop :=
  (d.2.2.map Prod.fst).Nodup

/- HOL4: Definition combine_dec_result_def:
  combine_dec_result env (r:((v sem_env),'a)result) =
    case r of
    | Rval env' => Rval <|v := nsAppend env'.v env.v; c := nsAppend env'.c env.c|>
    | Rerr e => Rerr e -/
def combine_dec_result (env : sem_env v) : result (sem_env v) α → result (sem_env v) α
  | .Rval e => .Rval ⟨nsAppend e.v env.v, nsAppend e.c env.c⟩
  | .Rerr e => .Rerr e

/- HOL4: Definition extend_dec_env_def:
  extend_dec_env new_env (env: v sem_env) =
    <|c := nsAppend new_env.c env.c; v := nsAppend new_env.v env.v|> -/
def extend_dec_env (new env : sem_env v) : sem_env v := ⟨nsAppend new.v env.v, nsAppend new.c env.c⟩

/- HOL4: Definition open_dec_env_def:
  open_dec_env path (env:v sem_env) =
    case nsOpen path env.v of
    | NONE => NONE
    | SOME env_v =>
      case nsOpen path env.c of
      | NONE => NONE
      | SOME env_c => SOME <|v := env_v; c := env_c|> -/
noncomputable def open_dec_env (path : List modN) (env : sem_env v) : Option (sem_env v) := do
  let vs ← nsOpen path env.v
  let cs ← nsOpen path env.c
  return ⟨vs, cs⟩

/- HOL4: Overload "+++" = “extend_dec_env”; -/
scoped infixl:48 " +++ " => extend_dec_env

/- HOL4: v_case_def
⊢ (∀a0 f f0 f1 f2 f3 f4 f5. v_CASE (Litv a0) f f0 f1 f2 f3 f4 f5 = f a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5. v_CASE (Conv a0 a1) f f0 f1 f2 f3 f4 f5 = f0 a0 a1) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5. v_CASE (Closure a0 a1 a2) f f0 f1 f2 f3 f4 f5 = f1 a0 a1 a2) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5. v_CASE (Recclosure a0 a1 a2) f f0 f1 f2 f3 f4 f5 = f2 a0 a1 a2) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5. v_CASE (Loc a0 a1) f f0 f1 f2 f3 f4 f5 = f3 a0 a1) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5. v_CASE (Vectorv a0) f f0 f1 f2 f3 f4 f5 = f4 a0) ∧
  ∀a0 a1 f f0 f1 f2 f3 f4 f5. v_CASE (Env a0 a1) f f0 f1 f2 f3 f4 f5 = f5 a0 a1 -/
abbrev v_CASE {γ : Type w} := (@v.casesOn (fun _ => γ))

/- HOL4: store_v_case_def
⊢ (∀a0 f f0 f1 f2. store_v_CASE (Refv a0) f f0 f1 f2 = f a0) ∧
  (∀a0 f f0 f1 f2. store_v_CASE (W8array a0) f f0 f1 f2 = f0 a0) ∧
  (∀a0 f f0 f1 f2. store_v_CASE (Varray a0) f f0 f1 f2 = f1 a0) ∧
  ∀a0 a1 f f0 f1 f2. store_v_CASE (Thunk a0 a1) f f0 f1 f2 = f2 a0 a1 -/
abbrev store_v_CASE {α : Type u} {γ : Type w} := (@store_v.casesOn α  (fun _ => γ))

/- HOL4: state_case_def
⊢ ∀a0 a1 a2 a3 a4 a5 a6 a7 f. state_CASE (state a0 a1 a2 a3 a4 a5 a6 a7) f = f a0 a1 a2 a3 a4 a5 a6 a7 -/
abbrev state_CASE {σ : Type u} {γ : Type w} := (@state.casesOn σ  (fun _ => γ))

/- HOL4: stamp_case_def
⊢ (∀a0 a1 a2 f f0. stamp_CASE (TypeStamp a0 a1 a2) f f0 = f a0 a1 a2) ∧ ∀a0 f f0. stamp_CASE (ExnStamp a0) f f0 = f0 a0 -/
abbrev stamp_CASE {γ : Type w} := (@stamp.casesOn (fun _ => γ))

/- HOL4: source_eval_state_case_def
⊢ ∀a0 a1 a2 a3 a4 a5 f. source_eval_state_CASE (source_eval_state a0 a1 a2 a3 a4 a5) f = f a0 a1 a2 a3 a4 a5 -/
abbrev source_eval_state_CASE {γ : Type w} := (@source_eval_state.casesOn (fun _ => γ))

/- HOL4: sem_env_case_def
⊢ ∀a0 a1 f. sem_env_CASE (sem_env a0 a1) f = f a0 a1 -/
abbrev sem_env_CASE {α : Type} {γ : Type w} := (@sem_env.casesOn α  (fun _ => γ))

/- HOL4: result_case_def
⊢ (∀a0 f f0. result_CASE (Rval a0) f f0 = f a0) ∧ ∀a0 f f0. result_CASE (Rerr a0) f f0 = f0 a0 -/
abbrev result_CASE {α : Type u} {β : Type v} {γ : Type w} := (@result.casesOn α  β  (fun _ => γ))

/- HOL4: semanticPrimitives$recordtype.state.seldef.refs_fupd updates refs by applying a function to its current value. -/
def state.refs_fupd {σ : Type u} (f : store v → store v) (s : state σ) : state σ :=
  { s with refs := f s.refs }

/- HOL4: semanticPrimitives$recordtype.state.seldef.ptr_eq_oracle_fupd updates ptr_eq_oracle by applying a function to its current value. -/
def state.ptr_eq_oracle_fupd {σ : Type u} (f : (Nat → Nat → Bool) → (Nat → Nat → Bool)) (s : state σ) : state σ :=
  { s with ptr_eq_oracle := f s.ptr_eq_oracle }

/- HOL4: semanticPrimitives$recordtype.state.seldef.next_type_stamp_fupd updates next_type_stamp by applying a function to its current value. -/
def state.next_type_stamp_fupd {σ : Type u} (f : Nat → Nat) (s : state σ) : state σ :=
  { s with next_type_stamp := f s.next_type_stamp }

/- HOL4: semanticPrimitives$recordtype.state.seldef.next_exn_stamp_fupd updates next_exn_stamp by applying a function to its current value. -/
def state.next_exn_stamp_fupd {σ : Type u} (f : Nat → Nat) (s : state σ) : state σ :=
  { s with next_exn_stamp := f s.next_exn_stamp }

/- HOL4: semanticPrimitives$recordtype.state.seldef.ffi_fupd updates ffi by applying a function to its current value. -/
def state.ffi_fupd {σ : Type u} (f : ffi.ffi_state σ → ffi.ffi_state σ) (s : state σ) : state σ :=
  { s with ffi := f s.ffi }

/- HOL4: semanticPrimitives$recordtype.state.seldef.eval_state_fupd updates eval_state by applying a function to its current value. -/
def state.eval_state_fupd {σ : Type u} (f : Option source_eval_state → Option source_eval_state) (s : state σ) : state σ :=
  { s with eval_state := f s.eval_state }

/- HOL4: semanticPrimitives$recordtype.state.seldef.eval_oracle_fupd updates eval_oracle by applying a function to its current value. -/
def state.eval_oracle_fupd {σ : Type u} (f : ((Bool × List ((Nat × Nat) × v) × ((Nat × Nat) × v)) → Bool × (v → store v → (Nat → Nat → Bool) → Nat)) → ((Bool × List ((Nat × Nat) × v) × ((Nat × Nat) × v)) → Bool × (v → store v → (Nat → Nat → Bool) → Nat))) (s : state σ) : state σ :=
  { s with eval_oracle := f s.eval_oracle }

/- HOL4: semanticPrimitives$recordtype.state.seldef.clock_fupd updates clock by applying a function to its current value. -/
def state.clock_fupd {σ : Type u} (f : Nat → Nat) (s : state σ) : state σ :=
  { s with clock := f s.clock }

/- HOL4: semanticPrimitives$recordtype.source_eval_state.seldef.initialised_fupd updates initialised by applying a function to its current value. -/
def source_eval_state.initialised_fupd (f : Bool → Bool) (s : source_eval_state) : source_eval_state :=
  { s with initialised := f s.initialised }

/- HOL4: semanticPrimitives$recordtype.source_eval_state.seldef.init_ok_fupd updates init_ok by applying a function to its current value. -/
def source_eval_state.init_ok_fupd (f : (v → v → Bool) → (v → v → Bool)) (s : source_eval_state) : source_eval_state :=
  { s with init_ok := f s.init_ok }

/- HOL4: semanticPrimitives$recordtype.source_eval_state.seldef.history_fupd updates history by applying a function to its current value. -/
def source_eval_state.history_fupd (f : List ((Nat × Nat) × v) → List ((Nat × Nat) × v)) (s : source_eval_state) : source_eval_state :=
  { s with history := f s.history }

/- HOL4: semanticPrimitives$recordtype.source_eval_state.seldef.env_id_counter_fupd updates env_id_counter by applying a function to its current value. -/
def source_eval_state.env_id_counter_fupd (f : (Nat × Nat × Nat) → (Nat × Nat × Nat)) (s : source_eval_state) : source_eval_state :=
  { s with env_id_counter := f s.env_id_counter }

/- HOL4: semanticPrimitives$recordtype.source_eval_state.seldef.decode_decs_fupd updates decode_decs by applying a function to its current value. -/
def source_eval_state.decode_decs_fupd (f : (v → Option (List dec)) → (v → Option (List dec))) (s : source_eval_state) : source_eval_state :=
  { s with decode_decs := f s.decode_decs }

/- HOL4: semanticPrimitives$recordtype.source_eval_state.seldef.closure_fupd updates closure by applying a function to its current value. -/
def source_eval_state.closure_fupd (f : v → v) (s : source_eval_state) : source_eval_state :=
  { s with closure := f s.closure }

/- HOL4: semanticPrimitives$recordtype.sem_env.seldef.v_fupd updates v by applying a function to its current value. -/
def sem_env.v_fupd {α : Type} (f : «namespace».«namespace» modN varN α → «namespace».«namespace» modN varN α) (s : sem_env α) : sem_env α :=
  { s with v := f s.v }

/- HOL4: semanticPrimitives$recordtype.sem_env.seldef.c_fupd updates c by applying a function to its current value. -/
def sem_env.c_fupd {α : Type} (f : env_ctor → env_ctor) (s : sem_env α) : sem_env α :=
  { s with c := f s.c }

/- HOL4: match_result_case_def
⊢ (∀v v0 f. match_result_CASE No_match v v0 f = v) ∧ (∀v v0 f. match_result_CASE Match_type_error v v0 f = v0) ∧
  ∀a0 v v0 f. match_result_CASE (Match a0) v v0 f = f a0 -/
abbrev match_result_CASE {α : Type u} {γ : Type w} := (@match_result.casesOn α  (fun _ => γ))

/- HOL4: exp_or_val_case_def
⊢ (∀a0 f f0. exp_or_val_CASE (Exp a0) f f0 = f a0) ∧ ∀a0 f f0. exp_or_val_CASE (Val a0) f f0 = f0 a0 -/
abbrev exp_or_val_CASE {γ : Type w} := (@exp_or_val.casesOn (fun _ => γ))

/- HOL4: error_result_case_def
⊢ (∀a0 f f0. error_result_CASE (Rraise a0) f f0 = f a0) ∧ ∀a0 f f0. error_result_CASE (Rabort a0) f f0 = f0 a0 -/
abbrev error_result_CASE {α : Type u} {γ : Type w} := (@error_result.casesOn α  (fun _ => γ))

/- HOL4: eq_result_case_def
⊢ (∀a0 f v. eq_result_CASE (Eq_val a0) f v = f a0) ∧ ∀f v. eq_result_CASE Eq_type_error f v = v -/
abbrev eq_result_CASE {γ : Type w} := (@eq_result.casesOn (fun _ => γ))

/- HOL4: dest_thunk_ret_case_def
⊢ (∀v v0 f. dest_thunk_ret_CASE BadRef v v0 f = v) ∧ (∀v v0 f. dest_thunk_ret_CASE NotThunk v v0 f = v0) ∧
  ∀a0 a1 v v0 f. dest_thunk_ret_CASE (IsThunk a0 a1) v v0 f = f a0 a1 -/
abbrev dest_thunk_ret_CASE {γ : Type w} := (@dest_thunk_ret.casesOn (fun _ => γ))

/- HOL4: cmp_result_case_def
⊢ (∀a0 f v. cmp_result_CASE (Cmp_val a0) f v = f a0) ∧ ∀f v. cmp_result_CASE Cmp_type_error f v = v -/
abbrev cmp_result_CASE {γ : Type w} := (@cmp_result.casesOn (fun _ => γ))

/- HOL4: abort_case_def
⊢ (∀v v0 f. abort_CASE Rtype_error v v0 f = v) ∧ (∀v v0 f. abort_CASE Rtimeout_error v v0 f = v0) ∧
  ∀a0 v v0 f. abort_CASE (Rffi_error a0) v v0 f = f a0 -/
abbrev abort_CASE {γ : Type w} := (@abort.casesOn (fun _ => γ))

/- HOL4: stamp_size_def
⊢ (∀a0 a1 a2. stamp_size (TypeStamp a0 a1 a2) = 1 + (mlstring_size a0 + (a1 + a2))) ∧
  ∀a0. stamp_size (ExnStamp a0) = 1 + a0 -/
def stamp_size : stamp → Nat
  | .TypeStamp a0 a1 a2 => 1 + (mlstring.mlstring_size a0 + (a1 + a2))
  | .ExnStamp a0 => 1 + a0

/- HOL4: sem_env_size_def
⊢ ∀f0 a0 a1.
    sem_env_size f0 (sem_env a0 a1) =
    1 +
    (namespace_size mlstring_size mlstring_size f0 a0 +
     namespace_size mlstring_size mlstring_size (pair_size (λx. x) stamp_size) a1) -/
def sem_env_size (f0 : α → Nat) : sem_env α → Nat
  | .mk a0 a1 => 1 + («namespace».namespace_size mlstring.mlstring_size mlstring.mlstring_size f0 a0 + «namespace».namespace_size mlstring.mlstring_size mlstring.mlstring_size (pair.pair_size (fun n => n) stamp_size) a1)

/- HOL4: v_size_def
⊢ (∀a0. v_size (Litv a0) = 1 + lit_size a0) ∧
  (∀a0 a1. v_size (Conv a0 a1) = 1 + (option_size stamp_size a0 + list_size v_size a1)) ∧
  (∀a0 a1 a2.
     v_size (Closure a0 a1 a2) = 1 + (sem_env_size (λx. x) (sem_envMAP v_size a0) + (mlstring_size a1 + exp_size a2))) ∧
  (∀a0 a1 a2.
     v_size (Recclosure a0 a1 a2) =
     1 +
     (sem_env_size (λx. x) (sem_envMAP v_size a0) +
      (list_size (pair_size mlstring_size (pair_size mlstring_size exp_size)) a1 + mlstring_size a2))) ∧
  (∀a0 a1. v_size (Loc a0 a1) = 1 + (bool_size a0 + a1)) ∧ (∀a0. v_size (Vectorv a0) = 1 + list_size v_size a0) ∧
  ∀a0 a1. v_size (Env a0 a1) = 1 + (sem_env_size (λx. x) (sem_envMAP v_size a0) + pair_size (λx. x) (λx. x) a1) -/
mutual
  def v_size : v → Nat
    | .Litv l => 1 + lit_size l
    | .Conv stamp vs => 1 + (option.option_size stamp_size stamp + list.list_size (fun x => v_size x.val) vs.attach)
    | .Closure env name body => 1 + (v_env_size env + (mlstring.mlstring_size name + exp_size body))
    | .Recclosure env funs name =>
      1 + (v_env_size env + (list.list_size
        (pair.pair_size mlstring.mlstring_size (pair.pair_size mlstring.mlstring_size exp_size))
        funs + mlstring.mlstring_size name))
    | .Loc b n => 1 + (bool.bool_size b + n)
    | .Vectorv vs => 1 + list.list_size (fun x => v_size x.val) vs.attach
    | .Env env n => 1 + (v_env_size env + pair.pair_size (fun n => n) (fun n => n) n)
  termination_by v => sizeOf v
  decreasing_by
    all_goals
      first
      | have h := List.sizeOf_lt_of_mem x.property
        simp_wf <;> omega
      | simp_wf <;> omega

  private def v_env_size : sem_env v → Nat
    | ⟨vals, cons⟩ =>
      1 + (v_namespace_size vals +
        «namespace».namespace_size mlstring.mlstring_size mlstring.mlstring_size
          (pair.pair_size (fun n => n) stamp_size) cons)
  termination_by e => sizeOf e

  private def v_namespace_size : env_val → Nat
    | .Bind vals mods =>
      1 + (list.list_size (fun p => 1 + (mlstring.mlstring_size p.val.1 + v_size p.val.2))
        vals.attach +
        list.list_size (fun p => 1 + (mlstring.mlstring_size p.val.1 + v_namespace_size p.val.2))
          mods.attach)
  termination_by e => sizeOf e
  decreasing_by
    all_goals
      have h := List.sizeOf_lt_of_mem p.property
      have hs := ast.Aux.sizeOf_snd_lt p.val
      simp_wf <;> omega
end

/- HOL4: store_v_size_def
⊢ (∀f0 a0. store_v_size f0 (Refv a0) = 1 + f0 a0) ∧ (∀f0 a0. store_v_size f0 (W8array a0) = 1 + list_size w2n a0) ∧
  (∀f0 a0. store_v_size f0 (Varray a0) = 1 + list_size f0 a0) ∧
  ∀f0 a0 a1. store_v_size f0 (Thunk a0 a1) = 1 + (thunk_mode_size a0 + f0 a1) -/
def store_v_size (f0 : α → Nat) : store_v α → Nat
  | .Refv a0 => 1 + f0 a0
  | .W8array a0 => 1 + list.list_size BitVec.toNat a0
  | .Varray a0 => 1 + list.list_size f0 a0
  | .Thunk a0 a1 => 1 + (thunk_mode_size a0 + f0 a1)

/- HOL4: source_eval_state_size_def
⊢ ∀a0 a1 a2 a3 a4 a5.
    source_eval_state_size (source_eval_state a0 a1 a2 a3 a4 a5) =
    1 +
    (pair_size (λx. x) (pair_size (λx. x) (λx. x)) a1 +
     (bool_size a3 + (v_size a4 + list_size (pair_size (pair_size (λx. x) (λx. x)) v_size) a5))) -/
def source_eval_state_size : source_eval_state → Nat
  | .mk _ a1 _ a3 a4 a5 => 1 + (pair.pair_size (fun n => n) (pair.pair_size (fun n => n) id) a1 + (bool.bool_size a3 + (v_size a4 + list.list_size (pair.pair_size (pair.pair_size (fun n => n) id) v_size) a5)))

/- HOL4: state_size_def
⊢ ∀f0 a0 a1 a2 a3 a4 a5 a6 a7.
    state_size f0 (state a0 a1 a2 a3 a4 a5 a6 a7) =
    1 +
    (a0 +
     (list_size (store_v_size v_size) a1 + (ffi_state_size f0 a2 + (a3 + (a4 + option_size source_eval_state_size a5))))) -/
def state_size (f0 : σ → Nat) : state σ → Nat
  | .mk a0 a1 a2 a3 a4 a5 _ _ => 1 + (a0 + (list.list_size (store_v_size v_size) a1 + (ffi.ffi_state_size f0 a2 + (a3 + (a4 + option.option_size source_eval_state_size a5)))))

/- HOL4: abort_size_def
⊢ abort_size Rtype_error = 0 ∧ abort_size Rtimeout_error = 0 ∧ ∀a0. abort_size (Rffi_error a0) = 1 + final_event_size a0 -/
def abort_size : abort → Nat
  | .Rtype_error => 0
  | .Rtimeout_error => 0
  | .Rffi_error a0 => 1 + ffi.final_event_size a0

/- HOL4: error_result_size_def
⊢ (∀f0 a0. error_result_size f0 (Rraise a0) = 1 + f0 a0) ∧ ∀f0 a0. error_result_size f0 (Rabort a0) = 1 + abort_size a0 -/
def error_result_size (f0 : α → Nat) : error_result α → Nat
  | .Rraise a0 => 1 + f0 a0
  | .Rabort a0 => 1 + abort_size a0

/- HOL4: result_size_def
⊢ (∀f0 f1 a0. result_size f0 f1 (Rval a0) = 1 + f0 a0) ∧
  ∀f0 f1 a0. result_size f0 f1 (Rerr a0) = 1 + error_result_size f1 a0 -/
def result_size (f0 : α → Nat) (f1 : β → Nat) : result α β → Nat
  | .Rval a0 => 1 + f0 a0
  | .Rerr a0 => 1 + error_result_size f1 a0

/- HOL4: match_result_size_def
⊢ (∀f0. match_result_size f0 No_match = 0) ∧ (∀f0. match_result_size f0 Match_type_error = 0) ∧
  ∀f0 a0. match_result_size f0 (Match a0) = 1 + f0 a0 -/
def match_result_size (f0 : α → Nat) : match_result α → Nat
  | .No_match => 0
  | .Match_type_error => 0
  | .Match a0 => 1 + f0 a0

/- HOL4: eq_result_size_def
⊢ (∀a0. eq_result_size (Eq_val a0) = 1 + bool_size a0) ∧ eq_result_size Eq_type_error = 0 -/
def eq_result_size : eq_result → Nat
  | .Eq_val a0 => 1 + bool.bool_size a0
  | .Eq_type_error => 0

/- HOL4: cmp_result_size_def
⊢ (∀a0. cmp_result_size (Cmp_val a0) = 1) ∧ cmp_result_size Cmp_type_error = 0 -/
def cmp_result_size : cmp_result → Nat
  | .Cmp_val _ => 1
  | .Cmp_type_error => 0

/- HOL4: dest_thunk_ret_size_def
⊢ dest_thunk_ret_size BadRef = 0 ∧ dest_thunk_ret_size NotThunk = 0 ∧
  ∀a0 a1. dest_thunk_ret_size (IsThunk a0 a1) = 1 + (thunk_mode_size a0 + v_size a1) -/
def dest_thunk_ret_size : dest_thunk_ret → Nat
  | .BadRef => 0
  | .NotThunk => 0
  | .IsThunk a0 a1 => 1 + (thunk_mode_size a0 + v_size a1)

/- HOL4: exp_or_val_size_def
⊢ (∀a0. exp_or_val_size (Exp a0) = 1 + exp_size a0) ∧ ∀a0. exp_or_val_size (Val a0) = 1 + v_size a0 -/
def exp_or_val_size : exp_or_val → Nat
  | .Exp a0 => 1 + exp_size a0
  | .Val a0 => 1 + v_size a0

/- HOL4: store_vMAP f (Refv a0) = Refv (f a0) ∧ store_vMAP f (W8array a0) = W8array a0 ∧
  store_vMAP f (Varray a0) = Varray (MAP f a0) ∧ store_vMAP f (Thunk a0 a1) = Thunk a0 (f a1) -/
def store_vMAP (f : α → β) : store_v α → store_v β
  | .Refv x => .Refv (f x)
  | .W8array ws => .W8array ws
  | .Varray xs => .Varray (xs.map f)
  | .Thunk m x => .Thunk m (f x)

/- HOL4: store_vSET_def collects the polymorphic fields of a store value. -/
def store_vSET : store_v α → pred_set.Set α
  | .Refv x | .Thunk _ x => pred_set.INSERT x ∅
  | .W8array _ => ∅
  | .Varray xs => list.set xs

/- HOL4: store_vREL = (λR x y.
  ∃z. (∀p. p ∈ store_vSET z ⇒ R (FST p) (SND p)) ∧ store_vMAP FST z = x ∧ store_vMAP SND z = y) -/
def store_vREL (r : α → β → Prop) (x : store_v α) (y : store_v β) : Prop :=
  ∃ z : store_v (α × β), (∀ p ∈ store_vSET z, r p.1 p.2) ∧
    store_vMAP Prod.fst z = x ∧ store_vMAP Prod.snd z = y

/- HOL4: sem_envMAP f (sem_env a0 a1) = sem_env (namespaceMAP I I f a0) a1 -/
def sem_envMAP (f : α → β) (e : sem_env α) : sem_env β :=
  ⟨«namespace».namespaceMAP (fun x => x) (fun x => x) f e.v, e.c⟩

/- HOL4: sem_envSET_def collects the polymorphic fields of a semantic environment. -/
def sem_envSET (e : sem_env α) : pred_set.Set α := «namespace».namespaceSET3 e.v

/- HOL4: sem_envREL = (λR x y.
  ∃z. (∀p. p ∈ sem_envSET z ⇒ R (FST p) (SND p)) ∧ sem_envMAP FST z = x ∧ sem_envMAP SND z = y) -/
def sem_envREL (r : α → β → Prop) (x : sem_env α) (y : sem_env β) : Prop :=
  ∃ z : sem_env (α × β), (∀ p ∈ sem_envSET z, r p.1 p.2) ∧
    sem_envMAP Prod.fst z = x ∧ sem_envMAP Prod.snd z = y

/- HOL4: match_resultMAP f No_match = No_match ∧ match_resultMAP f Match_type_error = Match_type_error ∧
  match_resultMAP f (Match a0) = Match (f a0) -/
def match_resultMAP (f : α → β) : match_result α → match_result β
  | .No_match => .No_match
  | .Match_type_error => .Match_type_error
  | .Match x => .Match (f x)

/- HOL4: match_resultSET_def collects the polymorphic fields of a match result. -/
def match_resultSET : match_result α → pred_set.Set α
  | .Match x => pred_set.INSERT x ∅
  | _ => ∅

/- HOL4: match_resultREL = (λR x y.
  ∃z. (∀p. p ∈ match_resultSET z ⇒ R (FST p) (SND p)) ∧ match_resultMAP FST z = x ∧ match_resultMAP SND z = y) -/
def match_resultREL (r : α → β → Prop) (x : match_result α) (y : match_result β) : Prop :=
  ∃ z : match_result (α × β), (∀ p ∈ match_resultSET z, r p.1 p.2) ∧
    match_resultMAP Prod.fst z = x ∧ match_resultMAP Prod.snd z = y

/- HOL4: error_resultMAP f (Rraise a0) = Rraise (f a0) ∧ error_resultMAP f (Rabort a0) = Rabort a0 -/
def error_resultMAP (f : α → β) : error_result α → error_result β
  | .Rraise x => .Rraise (f x)
  | .Rabort a => .Rabort a

/- HOL4: error_resultSET_def collects the polymorphic fields of the raised error. -/
def error_resultSET : error_result α → pred_set.Set α
  | .Rraise x => pred_set.INSERT x ∅
  | .Rabort _ => ∅

/- HOL4: error_resultREL = (λR x y.
  ∃z. (∀p. p ∈ error_resultSET z ⇒ R (FST p) (SND p)) ∧ error_resultMAP FST z = x ∧ error_resultMAP SND z = y) -/
def error_resultREL (r : α → β → Prop) (x : error_result α) (y : error_result β) : Prop :=
  ∃ z : error_result (α × β), (∀ p ∈ error_resultSET z, r p.1 p.2) ∧
    error_resultMAP Prod.fst z = x ∧ error_resultMAP Prod.snd z = y

/- HOL4: resultMAP f1 f2 = result_ABS ∘ SUM_MAP f1 (error_resultMAP f2) ∘ result_REP -/
def resultMAP (f : α → γ) (g : β → δ) : result α β → result γ δ
  | .Rval x => .Rval (f x)
  | .Rerr e => .Rerr (error_resultMAP g e)

/- HOL4: resultSET1_def collects the polymorphic fields of a successful result. -/
def resultSET1 : result α β → pred_set.Set α
  | .Rval x => pred_set.INSERT x ∅
  | .Rerr _ => ∅

/- HOL4: resultSET2_def collects the polymorphic fields of an error result. -/
def resultSET2 : result α β → pred_set.Set β
  | .Rval _ => ∅
  | .Rerr e => error_resultSET e

/- HOL4: resultREL =
  (λR1 R2 x y.
     ∃z. (∀p. p ∈ resultSET1 z ⇒ R1 (FST p) (SND p)) ∧ (∀p. p ∈ resultSET2 z ⇒ R2 (FST p) (SND p)) ∧
         resultMAP FST FST z = x ∧ resultMAP SND SND z = y) -/
def resultREL (r : α → γ → Prop) (q : β → δ → Prop) (x : result α β) (y : result γ δ) : Prop :=
  ∃ z : result (α × γ) (β × δ),
    (∀ p ∈ resultSET1 z, r p.1 p.2) ∧ (∀ p ∈ resultSET2 z, q p.1 p.2) ∧
    resultMAP Prod.fst Prod.fst z = x ∧ resultMAP Prod.snd Prod.snd z = y

section

set_option maxRecDepth 2048

/- HOL4: semanticPrimitives$v_CONS takes the right-associated sum of constructor argument products. -/
abbrev vRep :=
  Sum ast.lit
    (Sum (Option semanticPrimitives.stamp × List semanticPrimitives.v)
    (Sum (semanticPrimitives.sem_env semanticPrimitives.v × ast.varN × ast.exp)
    (Sum (semanticPrimitives.sem_env semanticPrimitives.v × (List (ast.varN × ast.varN × ast.exp)) × ast.varN)
    (Sum (Bool × Nat)
    (Sum (List semanticPrimitives.v) (semanticPrimitives.sem_env semanticPrimitives.v × (Nat × Nat)))))))

/- HOL4: semanticPrimitives$v_CONS. -/
def v_CONS : vRep → semanticPrimitives.v
  | .inl (x0) => .Litv x0
  | .inr (.inl (x0, x1)) => .Conv x0 x1
  | .inr (.inr (.inl (x0, x1, x2))) => .Closure x0 x1 x2
  | .inr (.inr (.inr (.inl (x0, x1, x2)))) => .Recclosure x0 x1 x2
  | .inr (.inr (.inr (.inr (.inl (x0, x1))))) => .Loc x0 x1
  | .inr (.inr (.inr (.inr (.inr (.inl (x0)))))) => .Vectorv x0
  | .inr (.inr (.inr (.inr (.inr (.inr ((x0, x1))))))) => .Env x0 x1

/- HOL4: semanticPrimitives$store_v_CONS takes the right-associated sum of constructor argument products. -/
abbrev store_vRep (α : Type u) :=
  Sum α (Sum (List (BitVec 8)) (Sum (List α) (ast.thunk_mode × α)))

/- HOL4: semanticPrimitives$store_v_CONS = store_v_ABS. -/
def store_v_CONS {α : Type u} : store_vRep α  → semanticPrimitives.store_v α 
  | .inl (x0) => .Refv x0
  | .inr (.inl (x0)) => .W8array x0
  | .inr (.inr (.inl (x0))) => .Varray x0
  | .inr (.inr (.inr ((x0, x1)))) => .Thunk x0 x1

/- HOL4: semanticPrimitives$store_v_ABS is the abstraction in store_v_ABSREP. -/
abbrev store_v_ABS {α : Type u} : store_vRep α  → semanticPrimitives.store_v α  := store_v_CONS

/- HOL4: semanticPrimitives$store_v_REP is the representation in store_v_ABSREP. -/
def store_v_REP {α : Type u} : semanticPrimitives.store_v α  → store_vRep α 
  | .Refv x0 => .inl (x0)
  | .W8array x0 => .inr (.inl (x0))
  | .Varray x0 => .inr (.inr (.inl (x0)))
  | .Thunk x0 x1 => .inr (.inr (.inr ((x0, x1))))

/- HOL4: semanticPrimitives$state_CONS takes the right-associated sum of constructor argument products. -/
abbrev stateRep (σ : Type u) :=
  Nat × semanticPrimitives.store semanticPrimitives.v × _root_.ffi.ffi_state σ × Nat × Nat × Option semanticPrimitives.source_eval_state × (Nat → Nat → Bool) × (Bool × List ((Nat × Nat) × semanticPrimitives.v) × (Nat × Nat) × semanticPrimitives.v → Bool × (semanticPrimitives.v → semanticPrimitives.store semanticPrimitives.v → (Nat → Nat → Bool) → Nat))

/- HOL4: semanticPrimitives$state_CONS = state_ABS. -/
def state_CONS {σ : Type u} : stateRep σ  → semanticPrimitives.state σ 
  | (x0, x1, x2, x3, x4, x5, x6, x7) => .mk x0 x1 x2 x3 x4 x5 x6 x7

/- HOL4: semanticPrimitives$state_ABS is the abstraction in state_ABSREP. -/
abbrev state_ABS {σ : Type u} : stateRep σ  → semanticPrimitives.state σ  := state_CONS

/- HOL4: semanticPrimitives$state_REP is the representation in state_ABSREP. -/
def state_REP {σ : Type u} : semanticPrimitives.state σ  → stateRep σ 
  | .mk x0 x1 x2 x3 x4 x5 x6 x7 => (x0, x1, x2, x3, x4, x5, x6, x7)

/- HOL4: semanticPrimitives$stamp_CONS takes the right-associated sum of constructor argument products. -/
abbrev stampRep :=
  Sum (ast.conN × Nat × Nat) Nat

/- HOL4: semanticPrimitives$stamp_CONS = stamp_ABS. -/
def stamp_CONS : stampRep → semanticPrimitives.stamp
  | .inl (x0, x1, x2) => .TypeStamp x0 x1 x2
  | .inr (x0) => .ExnStamp x0

/- HOL4: semanticPrimitives$stamp_ABS is the abstraction in stamp_ABSREP. -/
abbrev stamp_ABS : stampRep → semanticPrimitives.stamp := stamp_CONS

/- HOL4: semanticPrimitives$stamp_REP is the representation in stamp_ABSREP. -/
def stamp_REP : semanticPrimitives.stamp → stampRep
  | .TypeStamp x0 x1 x2 => .inl (x0, x1, x2)
  | .ExnStamp x0 => .inr (x0)

/- HOL4: semanticPrimitives$source_eval_state_CONS takes the right-associated sum of constructor argument products. -/
abbrev source_eval_stateRep :=
  (semanticPrimitives.v → Option (List ast.dec)) × (Nat × Nat × Nat) × (semanticPrimitives.v → semanticPrimitives.v → Bool) × Bool × semanticPrimitives.v × (List ((Nat × Nat) × semanticPrimitives.v))

/- HOL4: semanticPrimitives$source_eval_state_CONS = source_eval_state_ABS. -/
def source_eval_state_CONS : source_eval_stateRep → semanticPrimitives.source_eval_state
  | (x0, x1, x2, x3, x4, x5) => .mk x0 x1 x2 x3 x4 x5

/- HOL4: semanticPrimitives$source_eval_state_ABS is the abstraction in source_eval_state_ABSREP. -/
abbrev source_eval_state_ABS : source_eval_stateRep → semanticPrimitives.source_eval_state := source_eval_state_CONS

/- HOL4: semanticPrimitives$source_eval_state_REP is the representation in source_eval_state_ABSREP. -/
def source_eval_state_REP : semanticPrimitives.source_eval_state → source_eval_stateRep
  | .mk x0 x1 x2 x3 x4 x5 => (x0, x1, x2, x3, x4, x5)

/- HOL4: semanticPrimitives$sem_env_CONS takes the right-associated sum of constructor argument products. -/
abbrev sem_envRep (α : Type) :=
  «namespace».«namespace» ast.modN ast.varN α × («namespace».«namespace» ast.modN ast.conN (Nat × semanticPrimitives.stamp))

/- HOL4: semanticPrimitives$sem_env_CONS = sem_env_ABS. -/
def sem_env_CONS {α : Type} : sem_envRep α  → semanticPrimitives.sem_env α 
  | (x0, x1) => .mk x0 x1

/- HOL4: semanticPrimitives$sem_env_ABS is the abstraction in sem_env_ABSREP. -/
abbrev sem_env_ABS {α : Type} : sem_envRep α  → semanticPrimitives.sem_env α  := sem_env_CONS

/- HOL4: semanticPrimitives$sem_env_REP is the representation in sem_env_ABSREP. -/
def sem_env_REP {α : Type} : semanticPrimitives.sem_env α  → sem_envRep α 
  | .mk x0 x1 => (x0, x1)

/- HOL4: semanticPrimitives$result_CONS takes the right-associated sum of constructor argument products. -/
abbrev resultRep (α : Type u) (β : Type v) :=
  Sum α (semanticPrimitives.error_result β)

/- HOL4: semanticPrimitives$result_CONS = result_ABS. -/
def result_CONS {α : Type u} {β : Type v} : resultRep α  β  → semanticPrimitives.result α  β 
  | .inl (x0) => .Rval x0
  | .inr (x0) => .Rerr x0

/- HOL4: semanticPrimitives$result_ABS is the abstraction in result_ABSREP. -/
abbrev result_ABS {α : Type u} {β : Type v} : resultRep α  β  → semanticPrimitives.result α  β  := result_CONS

/- HOL4: semanticPrimitives$result_REP is the representation in result_ABSREP. -/
def result_REP {α : Type u} {β : Type v} : semanticPrimitives.result α  β  → resultRep α  β 
  | .Rval x0 => .inl (x0)
  | .Rerr x0 => .inr (x0)

/- HOL4: semanticPrimitives$match_result_CONS takes the right-associated sum of constructor argument products. -/
abbrev match_resultRep (α : Type u) :=
  Sum Unit (Sum Unit α)

/- HOL4: semanticPrimitives$match_result_CONS = match_result_ABS. -/
def match_result_CONS {α : Type u} : match_resultRep α  → semanticPrimitives.match_result α 
  | .inl () => .No_match
  | .inr (.inl ()) => .Match_type_error
  | .inr (.inr (x0)) => .Match x0

/- HOL4: semanticPrimitives$match_result_ABS is the abstraction in match_result_ABSREP. -/
abbrev match_result_ABS {α : Type u} : match_resultRep α  → semanticPrimitives.match_result α  := match_result_CONS

/- HOL4: semanticPrimitives$match_result_REP is the representation in match_result_ABSREP. -/
def match_result_REP {α : Type u} : semanticPrimitives.match_result α  → match_resultRep α 
  | .No_match => .inl ()
  | .Match_type_error => .inr (.inl ())
  | .Match x0 => .inr (.inr (x0))

/- HOL4: semanticPrimitives$exp_or_val_CONS takes the right-associated sum of constructor argument products. -/
abbrev exp_or_valRep :=
  Sum ast.exp semanticPrimitives.v

/- HOL4: semanticPrimitives$exp_or_val_CONS = exp_or_val_ABS. -/
def exp_or_val_CONS : exp_or_valRep → semanticPrimitives.exp_or_val
  | .inl (x0) => .Exp x0
  | .inr (x0) => .Val x0

/- HOL4: semanticPrimitives$exp_or_val_ABS is the abstraction in exp_or_val_ABSREP. -/
abbrev exp_or_val_ABS : exp_or_valRep → semanticPrimitives.exp_or_val := exp_or_val_CONS

/- HOL4: semanticPrimitives$exp_or_val_REP is the representation in exp_or_val_ABSREP. -/
def exp_or_val_REP : semanticPrimitives.exp_or_val → exp_or_valRep
  | .Exp x0 => .inl (x0)
  | .Val x0 => .inr (x0)

/- HOL4: semanticPrimitives$error_result_CONS takes the right-associated sum of constructor argument products. -/
abbrev error_resultRep (α : Type u) :=
  Sum α semanticPrimitives.abort

/- HOL4: semanticPrimitives$error_result_CONS = error_result_ABS. -/
def error_result_CONS {α : Type u} : error_resultRep α  → semanticPrimitives.error_result α 
  | .inl (x0) => .Rraise x0
  | .inr (x0) => .Rabort x0

/- HOL4: semanticPrimitives$error_result_ABS is the abstraction in error_result_ABSREP. -/
abbrev error_result_ABS {α : Type u} : error_resultRep α  → semanticPrimitives.error_result α  := error_result_CONS

/- HOL4: semanticPrimitives$error_result_REP is the representation in error_result_ABSREP. -/
def error_result_REP {α : Type u} : semanticPrimitives.error_result α  → error_resultRep α 
  | .Rraise x0 => .inl (x0)
  | .Rabort x0 => .inr (x0)

/- HOL4: semanticPrimitives$eq_result_CONS takes the right-associated sum of constructor argument products. -/
abbrev eq_resultRep :=
  Sum Bool Unit

/- HOL4: semanticPrimitives$eq_result_CONS = eq_result_ABS. -/
def eq_result_CONS : eq_resultRep → semanticPrimitives.eq_result
  | .inl (x0) => .Eq_val x0
  | .inr (()) => .Eq_type_error

/- HOL4: semanticPrimitives$eq_result_ABS is the abstraction in eq_result_ABSREP. -/
abbrev eq_result_ABS : eq_resultRep → semanticPrimitives.eq_result := eq_result_CONS

/- HOL4: semanticPrimitives$eq_result_REP is the representation in eq_result_ABSREP. -/
def eq_result_REP : semanticPrimitives.eq_result → eq_resultRep
  | .Eq_val x0 => .inl (x0)
  | .Eq_type_error => .inr (())

/- HOL4: semanticPrimitives$dest_thunk_ret_CONS takes the right-associated sum of constructor argument products. -/
abbrev dest_thunk_retRep :=
  Sum Unit (Sum Unit (ast.thunk_mode × semanticPrimitives.v))

/- HOL4: semanticPrimitives$dest_thunk_ret_CONS = dest_thunk_ret_ABS. -/
def dest_thunk_ret_CONS : dest_thunk_retRep → semanticPrimitives.dest_thunk_ret
  | .inl () => .BadRef
  | .inr (.inl ()) => .NotThunk
  | .inr (.inr ((x0, x1))) => .IsThunk x0 x1

/- HOL4: semanticPrimitives$dest_thunk_ret_ABS is the abstraction in dest_thunk_ret_ABSREP. -/
abbrev dest_thunk_ret_ABS : dest_thunk_retRep → semanticPrimitives.dest_thunk_ret := dest_thunk_ret_CONS

/- HOL4: semanticPrimitives$dest_thunk_ret_REP is the representation in dest_thunk_ret_ABSREP. -/
def dest_thunk_ret_REP : semanticPrimitives.dest_thunk_ret → dest_thunk_retRep
  | .BadRef => .inl ()
  | .NotThunk => .inr (.inl ())
  | .IsThunk x0 x1 => .inr (.inr ((x0, x1)))

/- HOL4: semanticPrimitives$cmp_result_CONS takes the right-associated sum of constructor argument products. -/
abbrev cmp_resultRep :=
  Sum Int Unit

/- HOL4: semanticPrimitives$cmp_result_CONS = cmp_result_ABS. -/
def cmp_result_CONS : cmp_resultRep → semanticPrimitives.cmp_result
  | .inl (x0) => .Cmp_val x0
  | .inr (()) => .Cmp_type_error

/- HOL4: semanticPrimitives$cmp_result_ABS is the abstraction in cmp_result_ABSREP. -/
abbrev cmp_result_ABS : cmp_resultRep → semanticPrimitives.cmp_result := cmp_result_CONS

/- HOL4: semanticPrimitives$cmp_result_REP is the representation in cmp_result_ABSREP. -/
def cmp_result_REP : semanticPrimitives.cmp_result → cmp_resultRep
  | .Cmp_val x0 => .inl (x0)
  | .Cmp_type_error => .inr (())

/- HOL4: semanticPrimitives$abort_CONS takes the right-associated sum of constructor argument products. -/
abbrev abortRep :=
  Sum Unit (Sum Unit ffi.final_event)

/- HOL4: semanticPrimitives$abort_CONS = abort_ABS. -/
def abort_CONS : abortRep → semanticPrimitives.abort
  | .inl () => .Rtype_error
  | .inr (.inl ()) => .Rtimeout_error
  | .inr (.inr (x0)) => .Rffi_error x0

/- HOL4: semanticPrimitives$abort_ABS is the abstraction in abort_ABSREP. -/
abbrev abort_ABS : abortRep → semanticPrimitives.abort := abort_CONS

/- HOL4: semanticPrimitives$abort_REP is the representation in abort_ABSREP. -/
def abort_REP : semanticPrimitives.abort → abortRep
  | .Rtype_error => .inl ()
  | .Rtimeout_error => .inr (.inl ())
  | .Rffi_error x0 => .inr (.inr (x0))

end

/- HOL4: check_exp_constructors envc (Open path e) ⇔
  ∃opened. nsOpen path envc = SOME opened ∧
    check_exp_constructors (nsAppend opened envc) e -/
theorem check_exp_constructors_open (envc : env_ctor) (path : List modN) (e : exp) :
    check_exp_constructors envc (.Open path e) ↔
      ∃ opened, nsOpen path envc = some opened ∧ check_exp_constructors (nsAppend opened envc) e := by sorry

/- HOL4: compare_int i j = 0 ⇔ i = j -/
theorem compare_int_eq_zero (i j : Int) : compare_int i j = 0 ↔ i = j := by sorry

/- HOL4: ∀l1 l2.
    (case compare_lit l1 l2 of
       Cmp_val n => Eq_val (n = 0)
     | Cmp_type_error => Eq_type_error) =
    if lit_same_type l1 l2 then Eq_val (l1 = l2) else Eq_type_error -/
theorem compare_lit_eq :
    ∀ l1 l2,
      (match compare_lit l1 l2 with
       | .Cmp_val n => eq_result.Eq_val (decide (n = 0))
       | .Cmp_type_error => eq_result.Eq_type_error) =
      if lit_same_type l1 l2 then .Eq_val (decide (l1 = l2)) else .Eq_type_error := by sorry

/- HOL4: ∀cn1 cn2.
    (case compare_stamp cn1 cn2 of
       Cmp_val n => Eq_val (n = 0)
     | Cmp_type_error => Eq_type_error) =
    if ctor_same_type cn1 cn2 then Eq_val (cn1 = cn2) else Eq_type_error -/
theorem compare_stamp_eq :
    ∀ cn1 cn2,
      (match compare_stamp cn1 cn2 with
       | .Cmp_val n => eq_result.Eq_val (decide (n = 0))
       | .Cmp_type_error => eq_result.Eq_type_error) =
      if ctor_same_type cn1 cn2 then .Eq_val (decide (cn1 = cn2)) else .Eq_type_error := by sorry

/- HOL4: (∀v1 v2.
    (case do_compare v1 v2 of
       Cmp_val n => Eq_val (n = 0)
     | Cmp_type_error => Eq_type_error) = do_eq v1 v2) ∧
  (∀vs1 vs2.
    (case do_compare_list vs1 vs2 of
       Cmp_val n => Eq_val (n = 0)
     | Cmp_type_error => Eq_type_error) = do_eq_list vs1 vs2) -/
theorem do_compare_eq :
    (∀ v1 v2,
      (match do_compare v1 v2 with
       | .Cmp_val n => eq_result.Eq_val (decide (n = 0))
       | .Cmp_type_error => eq_result.Eq_type_error) = do_eq v1 v2) ∧
    (∀ vs1 vs2,
      (match do_compare_list vs1 vs2 with
       | .Cmp_val n => eq_result.Eq_val (decide (n = 0))
       | .Cmp_type_error => eq_result.Eq_type_error) = do_eq_list vs1 vs2) := by sorry

/- HOL4: ∀v1 v2.
    (do_eq v1 v2 = Eq_type_error ⇔ do_compare v1 v2 = Cmp_type_error) ∧
    (do_eq v1 v2 = Eq_val T ⇔ do_compare v1 v2 = Cmp_val 0) -/
theorem do_compare_eq_iff :
    ∀ v1 v2,
      (do_eq v1 v2 = .Eq_type_error ↔ do_compare v1 v2 = .Cmp_type_error) ∧
      (do_eq v1 v2 = .Eq_val true ↔ do_compare v1 v2 = .Cmp_val 0) := by sorry

end semanticPrimitives
