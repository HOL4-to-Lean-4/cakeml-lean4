import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives

namespace typeSystem

open ast
open finite_map pred_set
open semanticPrimitives (check_dup_ctors)
open «namespace» (id nsLookup nsAppend nsOpen nsSub nsLift nsSing nsEmpty alist_to_ns)

/- HOL4: Type type_ident = “:num” -/
abbrev type_ident := Nat

/- HOL4: Datatype:
 t =
  
    Tvar tvarN
  
  | Tvar_db num
  


  | Tapp (t list) type_ident -/
inductive t where
  | Tvar : tvarN → t
  | Tvar_db : Nat → t
  | Tapp : List t → type_ident → t
  deriving Inhabited

/- HOL4: Definition Tarray_num_def:
 ((Tarray_num:num) : type_ident= (( 0 : num))) -/
def Tarray_num : type_ident := 0

/- HOL4: Definition Tbool_num_def:
 ((Tbool_num:num) : type_ident= (( 1 : num))) -/
def Tbool_num : type_ident := 1

/- HOL4: Definition Tchar_num_def:
 ((Tchar_num:num) : type_ident= (( 2 : num))) -/
def Tchar_num : type_ident := 2

/- HOL4: Definition Texn_num_def:
 ((Texn_num:num) : type_ident= (( 3 : num))) -/
def Texn_num : type_ident := 3

/- HOL4: Definition Tfn_num_def:
 ((Tfn_num:num) : type_ident= (( 4 : num))) -/
def Tfn_num : type_ident := 4

/- HOL4: Definition Tint_num_def:
 ((Tint_num:num) : type_ident= (( 5 : num))) -/
def Tint_num : type_ident := 5

/- HOL4: Definition Tlist_num_def:
 ((Tlist_num:num) : type_ident= (( 6 : num))) -/
def Tlist_num : type_ident := 6

/- HOL4: Definition Tref_num_def:
 ((Tref_num:num) : type_ident= (( 7 : num))) -/
def Tref_num : type_ident := 7

/- HOL4: Definition Tstring_num_def:
 ((Tstring_num:num) : type_ident= (( 8 : num))) -/
def Tstring_num : type_ident := 8

/- HOL4: Definition Ttup_num_def:
 ((Ttup_num:num) : type_ident= (( 9 : num))) -/
def Ttup_num : type_ident := 9

/- HOL4: Definition Tvector_num_def:
 ((Tvector_num:num) : type_ident= (( 10 : num))) -/
def Tvector_num : type_ident := 10

/- HOL4: Definition Tword64_num_def:
 ((Tword64_num:num) : type_ident= (( 11 : num))) -/
def Tword64_num : type_ident := 11

/- HOL4: Definition Tword8_num_def:
 ((Tword8_num:num) : type_ident= (( 12 : num))) -/
def Tword8_num : type_ident := 12

/- HOL4: Definition Tword8array_num_def:
 ((Tword8array_num:num) : type_ident= (( 13 : num))) -/
def Tword8array_num : type_ident := 13

/- HOL4: Definition Tdouble_num_def:
 ((Tdouble_num:num) : type_ident= (( 14 : num))) -/
def Tdouble_num : type_ident := 14

/- HOL4: Definition prim_type_nums_def:
 prim_type_nums: num list =
 [Tarray_num; Tchar_num; Texn_num; Tfn_num; Tint_num; Tref_num; Tstring_num;
  Ttup_num; Tvector_num; Tword64_num; Tword8_num; Tword8array_num; Tdouble_num;
 ] -/
def prim_type_nums : List Nat := [Tarray_num, Tchar_num, Texn_num, Tfn_num, Tint_num, Tref_num,
  Tstring_num, Ttup_num, Tvector_num, Tword64_num, Tword8_num, Tword8array_num, Tdouble_num]

/- HOL4: Definition Tarray_def:
 ((Tarray:t -> t) t=  (Tapp [t] Tarray_num)) -/
def Tarray (ty : t) : t := .Tapp [ty] Tarray_num

/- HOL4: Definition Tbool_def:
 ((Tbool:t)=  (Tapp [] Tbool_num)) -/
def Tbool : t := .Tapp [] Tbool_num

/- HOL4: Definition Tchar_def:
 ((Tchar:t)=  (Tapp [] Tchar_num)) -/
def Tchar : t := .Tapp [] Tchar_num

/- HOL4: Definition Texn_def:
 ((Texn:t)=  (Tapp [] Texn_num)) -/
def Texn : t := .Tapp [] Texn_num

/- HOL4: Definition Tfn_def:
 ((Tfn:t -> t -> t) t1 t2=  (Tapp [t1;t2] Tfn_num)) -/
def Tfn (t1 t2 : t) : t := .Tapp [t1, t2] Tfn_num

/- HOL4: Definition Tint_def:
 ((Tint:t)=  (Tapp [] Tint_num)) -/
def Tint : t := .Tapp [] Tint_num

/- HOL4: Definition Tlist_def:
 ((Tlist:t -> t) t=  (Tapp [t] Tlist_num)) -/
def Tlist (ty : t) : t := .Tapp [ty] Tlist_num

/- HOL4: Definition Tref_def:
 ((Tref:t -> t) t=  (Tapp [t] Tref_num)) -/
def Tref (ty : t) : t := .Tapp [ty] Tref_num

/- HOL4: Definition Tstring_def:
 ((Tstring:t)=  (Tapp [] Tstring_num)) -/
def Tstring : t := .Tapp [] Tstring_num

/- HOL4: Definition Ttup_def:
 ((Ttup:(t)list -> t) ts=  (Tapp ts Ttup_num)) -/
def Ttup (ts : List t) : t := .Tapp ts Ttup_num

/- HOL4: Definition Tvector_def:
 ((Tvector:t -> t) t=  (Tapp [t] Tvector_num)) -/
def Tvector (ty : t) : t := .Tapp [ty] Tvector_num

/- HOL4: Definition Tword64_def:
 ((Tword64:t)=  (Tapp [] Tword64_num)) -/
def Tword64 : t := .Tapp [] Tword64_num

/- HOL4: Definition Tword8_def:
 ((Tword8:t)=  (Tapp [] Tword8_num)) -/
def Tword8 : t := .Tapp [] Tword8_num

/- HOL4: Definition Tword8array_def:
 ((Tword8array:t)=  (Tapp [] Tword8array_num)) -/
def Tword8array : t := .Tapp [] Tword8array_num

/- HOL4: Definition Tdouble_def:
 ((Tdouble:t)=  (Tapp [] Tdouble_num)) -/
def Tdouble : t := .Tapp [] Tdouble_num

/- HOL4: Definition check_freevars_def:
((check_freevars:num ->(mlstring)list -> t -> bool) dbmax tvs (Tvar tv)=
   (MEM tv tvs))
/\
((check_freevars:num ->(mlstring)list -> t -> bool) dbmax tvs (Tapp ts tn)=
   (EVERY (check_freevars dbmax tvs) ts))
/\
((check_freevars:num ->(mlstring)list -> t -> bool) dbmax tvs (Tvar_db n)=  (n < dbmax)) -/
def check_freevars (dbmax : Nat) (tvs : List tvarN) (x : t) : Prop :=
  match x with
  | .Tvar n => n ∈ tvs
  | .Tapp ts _ => ∀ a : {a // a ∈ ts}, check_freevars dbmax tvs a.val
  | .Tvar_db n => n < dbmax
termination_by sizeOf x
decreasing_by
  have h := List.sizeOf_lt_of_mem a.property
  simp_wf
  omega

/- HOL4: Definition check_freevars_ast_def:
((check_freevars_ast:(mlstring)list -> ast_t -> bool) tvs (Atvar tv)=
   (MEM tv tvs))
/\
((check_freevars_ast:(mlstring)list -> ast_t -> bool) tvs (Attup ts)=
   (EVERY (check_freevars_ast tvs) ts))
/\
((check_freevars_ast:(mlstring)list -> ast_t -> bool) tvs (Atfun t1 t2)=
   (check_freevars_ast tvs t1 /\ check_freevars_ast tvs t2))
/\
((check_freevars_ast:(mlstring)list -> ast_t -> bool) tvs (Atapp ts tn)=
   (EVERY (check_freevars_ast tvs) ts)) -/
def check_freevars_ast (tvs : List tvarN) (x : ast_t) : Prop :=
  match x with
  | .Atvar n => n ∈ tvs
  | .Attup ts | .Atapp ts _ => ∀ a : {a // a ∈ ts}, check_freevars_ast tvs a.val
  | .Atfun a b => check_freevars_ast tvs a ∧ check_freevars_ast tvs b
termination_by sizeOf x
decreasing_by all_goals first | (have h := List.sizeOf_lt_of_mem a.property; simp_wf; omega) | decreasing_tactic

/- HOL4: Definition type_subst_def:
((type_subst:((mlstring),(t))fmap -> t -> t) s (Tvar tv)=
   ((case FLOOKUP s tv of
      NONE => Tvar tv
    | SOME(t) => t
  )))
/\
((type_subst:((mlstring),(t))fmap -> t -> t) s (Tapp ts tn)=
   (Tapp (MAP (type_subst s) ts) tn))
/\
((type_subst:((mlstring),(t))fmap -> t -> t) s (Tvar_db n)=  (Tvar_db n)) -/
def type_subst (s : fmap tvarN t) (x : t) : t :=
  match x with
  | .Tvar n => (FLOOKUP s n).getD x
  | .Tvar_db _ => x
  | .Tapp ts n => .Tapp (ts.attach.map fun a => type_subst s a.val) n
termination_by sizeOf x
decreasing_by
  have h := List.sizeOf_lt_of_mem a.property
  simp_wf
  omega

/- HOL4: Definition deBruijn_inc_def:
((deBruijn_inc:num -> num -> t -> t) skip n (Tvar tv)=  (Tvar tv))
/\
((deBruijn_inc:num -> num -> t -> t) skip n (Tvar_db m)=
   (if m < skip then
    Tvar_db m
  else
    Tvar_db (m + n)))
/\
((deBruijn_inc:num -> num -> t -> t) skip n (Tapp ts tn)=  (Tapp (MAP (deBruijn_inc skip n) ts) tn)) -/
def deBruijn_inc (skip n : Nat) (x : t) : t :=
  match x with
  | .Tvar _ => x
  | .Tvar_db m => if m < skip then x else .Tvar_db (m+n)
  | .Tapp ts c => .Tapp (ts.attach.map fun a => deBruijn_inc skip n a.val) c
termination_by sizeOf x
decreasing_by
  have h := List.sizeOf_lt_of_mem a.property
  simp_wf
  omega

/- HOL4: Definition deBruijn_subst_def:
((deBruijn_subst:num ->(t)list -> t -> t) skip ts (Tvar tv)=  (Tvar tv))
/\
((deBruijn_subst:num ->(t)list -> t -> t) skip ts (Tvar_db n)=
   (if ~ (n < skip) /\ (n < (LENGTH ts + skip)) then
    EL (n - skip) ts
  else if ~ (n < skip) then
    Tvar_db (n - LENGTH ts)
  else
    Tvar_db n))
/\
((deBruijn_subst:num ->(t)list -> t -> t) skip ts (Tapp ts' tn)=
   (Tapp (MAP (deBruijn_subst skip ts) ts') tn)) -/
def deBruijn_subst (skip : Nat) (ts : List t) (x : t) : t :=
  match x with
  | .Tvar _ => x
  | .Tvar_db n =>
    if n < skip then x else (ts[n - skip]?).getD (.Tvar_db (n - ts.length))
  | .Tapp args c => .Tapp (args.attach.map fun a => deBruijn_subst skip ts a.val) c
termination_by sizeOf x
decreasing_by
  have h := List.sizeOf_lt_of_mem a.property
  simp_wf
  omega

/- HOL4: Datatype:
 tenv_val_exp =
    Empty
  
  | Bind_tvar num tenv_val_exp
  
  | Bind_name varN num t tenv_val_exp -/
inductive tenv_val_exp where
  | Empty
  | Bind_tvar : Nat → tenv_val_exp → tenv_val_exp
  | Bind_name : varN → Nat → t → tenv_val_exp → tenv_val_exp
  deriving Inhabited

/- HOL4: Definition bind_tvar_def:
 ((bind_tvar:num -> tenv_val_exp -> tenv_val_exp) tvs tenvE=  (if tvs =( 0 : num) then tenvE else Bind_tvar tvs tenvE)) -/
def bind_tvar (n : Nat) (e : tenv_val_exp) : tenv_val_exp :=
  if n = 0 then e else .Bind_tvar n e

/- HOL4: Definition opt_bind_name_def:
 ((opt_bind_name:(mlstring)option -> num -> t -> tenv_val_exp -> tenv_val_exp) n tvs t tenvE=
   ((case n of
      NONE => tenvE
    | SOME n' => Bind_name n' tvs t tenvE
  ))) -/
def opt_bind_name (n : Option varN) (k : Nat) (ty : t) (e : tenv_val_exp) : tenv_val_exp :=
  match n with | none => e | some x => .Bind_name x k ty e

/- HOL4: Definition tveLookup_def:
((tveLookup:mlstring -> num -> tenv_val_exp ->(num#t)option) n inc Empty=  NONE)
/\
((tveLookup:mlstring -> num -> tenv_val_exp ->(num#t)option) n inc (Bind_tvar tvs tenvE)=  (tveLookup n (inc + tvs) tenvE))
/\
((tveLookup:mlstring -> num -> tenv_val_exp ->(num#t)option) n inc (Bind_name n' tvs t tenvE)=
   (if n' = n then
    SOME (tvs, deBruijn_inc tvs inc t)
  else
    tveLookup n inc tenvE)) -/
def tveLookup (n : varN) (inc : Nat) : tenv_val_exp → Option (Nat × t)
  | .Empty => none
  | .Bind_tvar tvs e => tveLookup n (inc + tvs) e
  | .Bind_name n' tvs ty e => if n' = n then some (tvs, deBruijn_inc tvs inc ty) else tveLookup n inc e

/- HOL4: Type tenv_abbrev = ``: (modN, typeN, ( tvarN list # t)) namespace`` -/
abbrev tenv_abbrev := «namespace».«namespace» modN typeN (List tvarN × t)

/- HOL4: Type tenv_ctor = ``: (modN, conN, ( tvarN list # t list # type_ident)) namespace`` -/
abbrev tenv_ctor := «namespace».«namespace» modN conN (List tvarN × List t × type_ident)

/- HOL4: Type tenv_val = ``: (modN, varN, (num # t)) namespace`` -/
abbrev tenv_val := «namespace».«namespace» modN varN (Nat × t)

/- HOL4: Datatype:
 type_env =
  <| v : tenv_val
   ; c : tenv_ctor
   ; t : tenv_abbrev
   |> -/
structure type_env where
  v : tenv_val
  c : tenv_ctor
  t : tenv_abbrev
  deriving Inhabited

/- HOL4: Definition extend_dec_tenv_def:
 ((extend_dec_tenv:type_env -> type_env -> type_env) tenv' tenv=
   (<| v := (nsAppend tenv'.v tenv.v);
     c := (nsAppend tenv'.c tenv.c);
     t := (nsAppend tenv'.t tenv.t) |>)) -/
def extend_dec_tenv (new old : type_env) : type_env :=
  ⟨nsAppend new.v old.v, nsAppend new.c old.c, nsAppend new.t old.t⟩

/- HOL4: Definition lookup_varE_def:
 ((lookup_varE:((mlstring),(mlstring))id -> tenv_val_exp ->(num#t)option) id tenvE=
   ((case id of
    Short x => tveLookup x(( 0 : num)) tenvE
  | _ => NONE
  ))) -/
def lookup_varE (n : id modN varN) (e : tenv_val_exp) : Option (Nat × t) :=
  match n with | .Short n => tveLookup n 0 e | _ => none

/- HOL4: Definition lookup_var_def:
 ((lookup_var:((modN),(varN))id -> tenv_val_exp -> type_env ->(num#t)option) id tenvE tenv=
   ((case lookup_varE id tenvE of
    SOME x => SOME x
  | NONE => nsLookup tenv.v id
  ))) -/
noncomputable def lookup_var (n : id modN varN) (e : tenv_val_exp) (tenv : type_env) : Option (Nat × t) :=
  (lookup_varE n e).orElse (fun _ => nsLookup tenv.v n)

/- HOL4: Definition open_tenv_def:
  open_tenv path (tenv:type_env) =
    case nsOpen path tenv.v of
    | NONE => NONE
    | SOME env_v =>
      case nsOpen path tenv.c of
      | NONE => NONE
      | SOME env_c =>
        case nsOpen path tenv.t of
        | NONE => NONE
        | SOME env_t => SOME <|v := env_v; c := env_c; t := env_t|> -/
noncomputable def open_tenv (path : List modN) (tenv : type_env) : Option type_env := do
  let v ← nsOpen path tenv.v
  let c ← nsOpen path tenv.c
  let t ← nsOpen path tenv.t
  return ⟨v, c, t⟩

/- HOL4: Definition num_tvs_def:
((num_tvs:tenv_val_exp -> num) Empty= (( 0 : num)))
/\
((num_tvs:tenv_val_exp -> num) (Bind_tvar tvs tenvE)=  (tvs + num_tvs tenvE))
/\
((num_tvs:tenv_val_exp -> num) (Bind_name n tvs t tenvE)=  (num_tvs tenvE)) -/
def num_tvs : tenv_val_exp → Nat
  | .Empty => 0
  | .Bind_tvar n e => n + num_tvs e
  | .Bind_name _ _ _ e => num_tvs e

/- HOL4: Definition tveMask_def:
  tveMask hidden Empty = Empty ∧
  tveMask hidden (Bind_tvar tvs tenvE) =
    Bind_tvar tvs (tveMask hidden tenvE) ∧
  tveMask hidden (Bind_name n tvs t tenvE) =
    if hidden n then tveMask hidden tenvE
    else Bind_name n tvs t (tveMask hidden tenvE) -/
noncomputable def tveMask (hidden : varN → Prop) (e : tenv_val_exp) : tenv_val_exp := by
  classical
  exact match e with
  | .Empty => .Empty
  | .Bind_tvar n tail => .Bind_tvar n (tveMask hidden tail)
  | .Bind_name n k t tail => if hidden n then tveMask hidden tail else .Bind_name n k t (tveMask hidden tail)
termination_by structural e

/- HOL4: Definition bind_var_list_def:
((bind_var_list:num ->(mlstring#t)list -> tenv_val_exp -> tenv_val_exp) tvs [] tenvE=  tenvE)
/\
((bind_var_list:num ->(mlstring#t)list -> tenv_val_exp -> tenv_val_exp) tvs ((n,t)::binds) tenvE=
 (Bind_name n tvs t (bind_var_list tvs binds tenvE))) -/
def bind_var_list (k : Nat) (xs : List (varN × t)) (e : tenv_val_exp) : tenv_val_exp :=
  xs.foldr (fun (n, ty) env => .Bind_name n k ty env) e

/- HOL4: Definition t_of_def[simp]:
  t_of BoolT       = Tbool   ∧
  t_of IntT        = Tint    ∧
  t_of CharT       = Tchar   ∧
  t_of StrT        = Tstring ∧
  t_of (WordT W8)  = Tword8  ∧
  t_of (WordT W64) = Tword64 ∧
  t_of Float64T    = Tdouble -/
def t_of : prim_type → t
  | .BoolT => Tbool
  | .IntT => Tint
  | .CharT => Tchar
  | .StrT => Tstring
  | .WordT .W8 => Tword8
  | .WordT .W64 => Tword64
  | .Float64T => Tdouble

/- HOL4: Definition supported_test_def[simp]:
  supported_test Equal       ty = T ∧
  supported_test (Compare _) ty = MEM ty [IntT; CharT; WordT W8; Float64T; StrT] ∧
  supported_test _           ty = (ty = StrT) -/
def supported_test : test → prim_type → Prop
  | .Equal, _ => True
  | .Compare _, ty => ty ∈ [.IntT, .CharT, .WordT .W8, .Float64T, .StrT]
  | .AltCompare _, ty => ty = .StrT

/- HOL4: Definition supported_arith_def[simp]:
  (supported_arith a IntT =
     if MEM a [Add; Sub; Mul; Div TowardsZero; Div RoundDown;
               Mod TowardsZero; Mod RoundDown] then SOME (2:num) else NONE) ∧
  (supported_arith a Float64T =
     if MEM a [Absolute; Neg; Sqrt] then SOME 1 else
     if MEM a [Add; Sub; Mul; Div TowardsZero; Div RoundDown] then SOME 2 else
     if MEM a [FMA] then SOME 3 else NONE) ∧
  (supported_arith a (WordT _) =
     if MEM a [Add; Sub; And; Or; Xor;
               Shift Lsl; Shift Lsr; Shift Asr; Shift Ror]
     then SOME 2 else NONE) ∧
  (supported_arith a BoolT =
     if MEM a [Not] then SOME 1 else NONE) ∧
  (supported_arith a (ty:prim_type) = NONE) -/
def supported_arith : arith → prim_type → Option Nat
  | .Add, .IntT | .Sub, .IntT | .Mul, .IntT | .Div _, .IntT | .Mod _, .IntT => some 2
  | .Absolute, .Float64T | .Neg, .Float64T | .Sqrt, .Float64T => some 1
  | .Add, .Float64T | .Sub, .Float64T | .Mul, .Float64T | .Div _, .Float64T => some 2
  | .FMA, .Float64T => some 3
  | .Add, .WordT _ | .Sub, .WordT _ | .And, .WordT _ | .Or, .WordT _ |
    .Xor, .WordT _ | .Shift _, .WordT _ => some 2
  | .Not, .BoolT => some 1
  | _, _ => none

/- HOL4: Definition supported_conversion_def[simp]:
  
  (supported_conversion (WordT W8) IntT = T) ∧
  (supported_conversion (WordT W64) IntT = T) ∧
  
  (supported_conversion IntT (WordT W8) = T) ∧
  (supported_conversion IntT (WordT W64) = T) ∧
  
  (supported_conversion CharT IntT = T) ∧
  (supported_conversion IntT CharT = T) ∧
  
  (supported_conversion CharT (WordT W8) = T) ∧
  (supported_conversion (WordT W8) CharT = T) ∧
  
  (supported_conversion Float64T (WordT W64) = T) ∧
  (supported_conversion (WordT W64) Float64T = T) ∧
  (supported_conversion (from_ty:prim_type) (to_ty:prim_type) = F) -/
def supported_conversion : prim_type → prim_type → Prop
  | .WordT _, .IntT | .IntT, .WordT _ | .CharT, .IntT | .IntT, .CharT |
    .CharT, .WordT .W8 | .WordT .W8, .CharT | .Float64T, .WordT .W64 | .WordT .W64, .Float64T => True
  | _, _ => False

/- HOL4: Definition type_op_def:
 (type_op:op -> t list -> t -> bool) op ts t=
   case (op,ts) of
      (Opapp, [t1; t2]) => t1 = Tfn t2 t
    | (Equality, [t1; t2]) => (t1 = t2) /\ (t = Tbool)
    | (PolyCompare, [t1; t2]) => (t1 = t2) /\ (t = Tint)
    | (PtrEq, [t1; t2]) => (t1 = t2) /\ (t = Tbool)
    | (Arith a ty, ts) => EVERY (λarg. arg = t_of ty) ts /\ (t = t_of ty) /\
                          supported_arith a ty = SOME (LENGTH ts)
    | (FromTo ty1 ty2, [t1]) => (t1 = t_of ty1) /\ (t = t_of ty2) /\
                                supported_conversion ty1 ty2
    | (Test test ty, [t1; t2]) => (t1 = t2) /\ (t = Tbool) /\ (t1 = t_of ty) /\
                                  supported_test test ty
    | (Opassign, [t1; t2]) => (t1 = Tref t2) /\ (t = Ttup [])
    | (Opref, [t1]) => t = Tref t1
    | (Opderef, [t1]) => t1 = Tref t
    | (Aw8alloc, [t1; t2]) => (t1 = Tint) /\ (t2 = Tword8) /\ (t = Tword8array)
    | (Aw8sub, [t1; t2]) => (t1 = Tword8array) /\ (t2 = Tint) /\ (t = Tword8)
    | (Aw8ScanEq, [t1; t2; t3; t4]) =>
        (t1 = Tint) /\ (t2 = Tint) /\ (t3 = Tword8) /\ (t4 = Tword8array) /\ (t = Tint)
    | (Aw8ScanNeq, [t1; t2; t3; t4]) =>
        (t1 = Tint) /\ (t2 = Tint) /\ (t3 = Tword8) /\ (t4 = Tword8array) /\ (t = Tint)
    | (Aw8length, [t1]) => (t1 = Tword8array) /\ (t = Tint)
    | (Aw8update, [t1; t2; t3]) => (t1 = Tword8array) /\ (t2 = Tint) /\ (t3 = Tword8) /\ (t = Ttup [])
    | (Aw8subBit, [t1; t2]) => (t1 = Tword8array) /\ (t2 = Tint) /\ (t = Tbool)
    | (Aw8updateBit, [t1; t2; t3]) => (t1 = Tword8array) /\ (t2 = Tint) /\ (t3 = Tbool) /\ (t = Ttup [])
    | (CopyStrStr, [t1; t2; t3]) => (t1 = Tstring) /\ (t2 = Tint) /\ (t3 = Tint) /\ (t = Tstring)
    | (CopyStrAw8, [t1; t2; t3; t4; t5]) =>
      (t1 = Tstring) /\ (t2 = Tint) /\ (t3 = Tint) /\ (t4 = Tword8array) /\ (t5 = Tint) /\ (t = Ttup [])
    | (CopyAw8Str, [t1; t2; t3]) => (t1 = Tword8array) /\ (t2 = Tint) /\ (t3 = Tint) /\ (t = Tstring)
    | (CopyAw8Aw8, [t1; t2; t3; t4; t5]) =>
      (t1 = Tword8array) /\ (t2 = Tint) /\ (t3 = Tint) /\ (t4 = Tword8array) /\ (t5 = Tint) /\ (t = Ttup [])
    | (CopyVecVec, [t1; t2; t3]) =>
      (∃a. t1 = Tvector a ∧ t = Tvector a) ∧ (t2 = Tint) ∧ (t3 = Tint)
    | (CopyVecArr, [t1; t2; t3; t4; t5]) =>
      (∃a. t1 = Tvector a ∧ t4 = Tarray a) ∧
      (t2 = Tint) ∧ (t3 = Tint) ∧ (t5 = Tint) ∧ (t = Ttup [])
    | (CopyArrVec, [t1; t2; t3]) =>
      (∃a. t1 = Tarray a ∧ t = Tvector a) ∧ (t2 = Tint) ∧ (t3 = Tint)
    | (CopyArrArr, [t1; t2; t3; t4; t5]) =>
      (∃a. t1 = Tarray a ∧ t4 = Tarray a) ∧
      (t2 = Tint) ∧ (t3 = Tint) ∧ (t5 = Tint) ∧ (t = Ttup [])
    | (Implode, [t1]) => (t1 = Tlist Tchar) /\ (t = Tstring)
    | (Explode, [t1]) => (t1 = Tstring) /\ (t = Tlist Tchar)
    | (Strsub, [t1; t2]) => (t1 = Tstring) /\ (t2 = Tint) /\ (t = Tchar)
    | (StrScanEq, [t1; t2; t3; t4]) =>
        (t1 = Tint) /\ (t2 = Tint) /\ (t3 = Tchar) /\ (t4 = Tstring) /\ (t = Tint)
    | (StrScanNeq, [t1; t2; t3; t4]) =>
        (t1 = Tint) /\ (t2 = Tint) /\ (t3 = Tchar) /\ (t4 = Tstring) /\ (t = Tint)
    | (Strlen, [t1]) => (t1 = Tstring) /\ (t = Tint)
    | (Strcat, [t1]) => (t1 = Tlist Tstring) /\ (t = Tstring)
    | (VfromList, [Tapp [t1] ctor]) => (ctor = Tlist_num) /\ (t = Tvector t1)
    | (Vsub, [t1; t2]) => (t2 = Tint) /\ (Tvector t = t1)
    | (Vlength, [Tapp [t1] ctor]) => (ctor = Tvector_num) /\ (t = Tint)
    | (Aalloc, [t1; t2]) => (t1 = Tint) /\ (t = Tarray t2)
    | (AallocEmpty, [t1]) => (t1 = Ttup []) /\ (? t2. t = Tarray t2)
    | (Asub, [t1; t2]) => (t2 = Tint) /\ (Tarray t = t1)
    | (Alength, [Tapp [t1] ctor]) => (ctor = Tarray_num) /\ (t = Tint)
    | (Aupdate, [t1; t2; t3]) => (t1 = Tarray t3) /\ (t2 = Tint) /\ (t = Ttup [])
    | (ConfigGC, [t1;t2]) => (t1 = Tint) /\ (t2 = Tint) /\ (t = Ttup [])
    | (FFI n, [t1;t2]) => (t1 = Tstring) /\ (t2 = Tword8array) /\ (t = Ttup [])
    | (ListAppend, [Tapp [t1] ctor; t2]) => (ctor = Tlist_num) /\ (t2 = Tapp [t1] ctor) /\ (t = t2)
    | _ => F -/
def type_op (o : op) (args : List t) (t : t) : Prop :=
  match o, args with
  | .Opapp, [t1, t2] => t1 = Tfn t2 t
  | .Equality, [t1, t2] => (t1 = t2) ∧ (t = Tbool)
  | .PolyCompare, [t1, t2] => (t1 = t2) ∧ (t = Tint)
  | .PtrEq, [t1, t2] => (t1 = t2) ∧ (t = Tbool)
  | .Arith a ty, ts => (∀ arg ∈ ts, arg = t_of ty) ∧ (t = t_of ty) ∧
                          supported_arith a ty = some ts.length
  | .FromTo ty1 ty2, [t1] => (t1 = t_of ty1) ∧ (t = t_of ty2) ∧
                                supported_conversion ty1 ty2
  | .Test test ty, [t1, t2] => (t1 = t2) ∧ (t = Tbool) ∧ (t1 = t_of ty) ∧
                                  supported_test test ty
  | .Opassign, [t1, t2] => (t1 = Tref t2) ∧ (t = Ttup [])
  | .Opref, [t1] => t = Tref t1
  | .Opderef, [t1] => t1 = Tref t
  | .Aw8alloc, [t1, t2] => (t1 = Tint) ∧ (t2 = Tword8) ∧ (t = Tword8array)
  | .Aw8sub, [t1, t2] => (t1 = Tword8array) ∧ (t2 = Tint) ∧ (t = Tword8)
  | .Aw8ScanEq, [t1, t2, t3, t4] =>
        (t1 = Tint) ∧ (t2 = Tint) ∧ (t3 = Tword8) ∧ (t4 = Tword8array) ∧ (t = Tint)
  | .Aw8ScanNeq, [t1, t2, t3, t4] =>
        (t1 = Tint) ∧ (t2 = Tint) ∧ (t3 = Tword8) ∧ (t4 = Tword8array) ∧ (t = Tint)
  | .Aw8length, [t1] => (t1 = Tword8array) ∧ (t = Tint)
  | .Aw8update, [t1, t2, t3] => (t1 = Tword8array) ∧ (t2 = Tint) ∧ (t3 = Tword8) ∧ (t = Ttup [])
  | .Aw8subBit, [t1, t2] => (t1 = Tword8array) ∧ (t2 = Tint) ∧ (t = Tbool)
  | .Aw8updateBit, [t1, t2, t3] => (t1 = Tword8array) ∧ (t2 = Tint) ∧ (t3 = Tbool) ∧ (t = Ttup [])
  | .CopyStrStr, [t1, t2, t3] => (t1 = Tstring) ∧ (t2 = Tint) ∧ (t3 = Tint) ∧ (t = Tstring)
  | .CopyStrAw8, [t1, t2, t3, t4, t5] =>
      (t1 = Tstring) ∧ (t2 = Tint) ∧ (t3 = Tint) ∧ (t4 = Tword8array) ∧ (t5 = Tint) ∧ (t = Ttup [])
  | .CopyAw8Str, [t1, t2, t3] => (t1 = Tword8array) ∧ (t2 = Tint) ∧ (t3 = Tint) ∧ (t = Tstring)
  | .CopyAw8Aw8, [t1, t2, t3, t4, t5] =>
      (t1 = Tword8array) ∧ (t2 = Tint) ∧ (t3 = Tint) ∧ (t4 = Tword8array) ∧ (t5 = Tint) ∧ (t = Ttup [])
  | .CopyVecVec, [t1, t2, t3] =>
      (∃ a, t1 = Tvector a ∧ t = Tvector a) ∧ (t2 = Tint) ∧ (t3 = Tint)
  | .CopyVecArr, [t1, t2, t3, t4, t5] =>
      (∃ a, t1 = Tvector a ∧ t4 = Tarray a) ∧
      (t2 = Tint) ∧ (t3 = Tint) ∧ (t5 = Tint) ∧ (t = Ttup [])
  | .CopyArrVec, [t1, t2, t3] =>
      (∃ a, t1 = Tarray a ∧ t = Tvector a) ∧ (t2 = Tint) ∧ (t3 = Tint)
  | .CopyArrArr, [t1, t2, t3, t4, t5] =>
      (∃ a, t1 = Tarray a ∧ t4 = Tarray a) ∧
      (t2 = Tint) ∧ (t3 = Tint) ∧ (t5 = Tint) ∧ (t = Ttup [])
  | .Implode, [t1] => (t1 = Tlist Tchar) ∧ (t = Tstring)
  | .Explode, [t1] => (t1 = Tstring) ∧ (t = Tlist Tchar)
  | .Strsub, [t1, t2] => (t1 = Tstring) ∧ (t2 = Tint) ∧ (t = Tchar)
  | .StrScanEq, [t1, t2, t3, t4] =>
        (t1 = Tint) ∧ (t2 = Tint) ∧ (t3 = Tchar) ∧ (t4 = Tstring) ∧ (t = Tint)
  | .StrScanNeq, [t1, t2, t3, t4] =>
        (t1 = Tint) ∧ (t2 = Tint) ∧ (t3 = Tchar) ∧ (t4 = Tstring) ∧ (t = Tint)
  | .Strlen, [t1] => (t1 = Tstring) ∧ (t = Tint)
  | .Strcat, [t1] => (t1 = Tlist Tstring) ∧ (t = Tstring)
  | .VfromList, [.Tapp [t1] ctor] => (ctor = Tlist_num) ∧ (t = Tvector t1)
  | .Vsub, [t1, t2] => (t2 = Tint) ∧ (Tvector t = t1)
  | .Vlength, [.Tapp [t1] ctor] => (ctor = Tvector_num) ∧ (t = Tint)
  | .Aalloc, [t1, t2] => (t1 = Tint) ∧ (t = Tarray t2)
  | .AallocEmpty, [t1] => (t1 = Ttup []) ∧ (∃ t2, t = Tarray t2)
  | .Asub, [t1, t2] => (t2 = Tint) ∧ (Tarray t = t1)
  | .Alength, [.Tapp [t1] ctor] => (ctor = Tarray_num) ∧ (t = Tint)
  | .Aupdate, [t1, t2, t3] => (t1 = Tarray t3) ∧ (t2 = Tint) ∧ (t = Ttup [])
  | .ConfigGC, [t1,t2] => (t1 = Tint) ∧ (t2 = Tint) ∧ (t = Ttup [])
  | .FFI _, [t1,t2] => (t1 = Tstring) ∧ (t2 = Tword8array) ∧ (t = Ttup [])
  | .ListAppend, [.Tapp [t1] ctor, t2] => (ctor = Tlist_num) ∧ (t2 = .Tapp [t1] ctor) ∧ (t = t2)
  | _, _ => False

/- HOL4: Definition check_type_names_def:
((check_type_names:((mlstring),(mlstring),((mlstring)list#t))namespace -> ast_t -> bool) tenvT (Atvar tv)=
   T)
/\
((check_type_names:((mlstring),(mlstring),((mlstring)list#t))namespace -> ast_t -> bool) tenvT (Attup ts)=
   (EVERY (check_type_names tenvT) ts))
/\
((check_type_names:((mlstring),(mlstring),((mlstring)list#t))namespace -> ast_t -> bool) tenvT (Atfun t1 t2)=
   (check_type_names tenvT t1 /\ check_type_names tenvT t2))
/\
((check_type_names:((mlstring),(mlstring),((mlstring)list#t))namespace -> ast_t -> bool) tenvT (Atapp ts tn)=
   ((case nsLookup tenvT tn of
    SOME (tvs, _) => LENGTH tvs = LENGTH ts
  | NONE => F
  ) /\
  EVERY (check_type_names tenvT) ts)) -/
def check_type_names (env : tenv_abbrev) (x : ast_t) : Prop :=
  match x with
  | .Atvar _ => True
  | .Attup ts => ∀ a : {a // a ∈ ts}, check_type_names env a.val
  | .Atfun a b => check_type_names env a ∧ check_type_names env b
  | .Atapp ts n =>
    (∃ tvs ty, nsLookup env n = some (tvs, ty) ∧ tvs.length = ts.length) ∧
    ∀ a : {a // a ∈ ts}, check_type_names env a.val
termination_by sizeOf x
decreasing_by all_goals first | (have h := List.sizeOf_lt_of_mem a.property; simp_wf; omega) | decreasing_tactic

/- HOL4: Definition type_name_subst_def:
((type_name_subst:((mlstring),(mlstring),((mlstring)list#t))namespace -> ast_t -> t) tenvT (Atvar tv)=  (Tvar tv))
/\
((type_name_subst:((mlstring),(mlstring),((mlstring)list#t))namespace -> ast_t -> t) tenvT (Attup ts)=
   (Ttup (MAP (type_name_subst tenvT) ts)))
/\
((type_name_subst:((mlstring),(mlstring),((mlstring)list#t))namespace -> ast_t -> t) tenvT (Atfun t1 t2)=
   (Tfn (type_name_subst tenvT t1) (type_name_subst tenvT t2)))
/\
((type_name_subst:((mlstring),(mlstring),((mlstring)list#t))namespace -> ast_t -> t) tenvT (Atapp ts tc)=
   (let args = (MAP (type_name_subst tenvT) ts) in
  (case nsLookup tenvT tc of
    SOME (tvs, t) => type_subst (alist_to_fmap (ZIP (tvs, args))) t
  | NONE => Ttup args 
  ))) -/
noncomputable def type_name_subst (env : tenv_abbrev) (x : ast_t) : t :=
  match x with
  | .Atvar n => .Tvar n
  | .Attup ts => Ttup (ts.attach.map fun a => type_name_subst env a.val)
  | .Atfun a b => Tfn (type_name_subst env a) (type_name_subst env b)
  | .Atapp ts n =>
    let args := ts.attach.map fun a => type_name_subst env a.val
    match nsLookup env n with
    | some (tvs, ty) => type_subst (alist.alist_to_fmap (tvs.zip args)) ty
    | none => Ttup args
termination_by sizeOf x
decreasing_by all_goals first | (have h := List.sizeOf_lt_of_mem a.property; simp_wf; omega) | decreasing_tactic

/- HOL4: Definition check_ctor_tenv_def:
 ((check_ctor_tenv:((modN),(typeN),((tvarN)list#t))namespace ->((tvarN)list#mlstring#(conN#(ast_t)list)list)list -> bool) tenvT []=  T)
/\ ((check_ctor_tenv:((modN),(typeN),((tvarN)list#t))namespace ->((tvarN)list#mlstring#(conN#(ast_t)list)list)list -> bool) tenvT ((tvs,tn,ctors)::tds)=
   (check_dup_ctors (tvs,tn,ctors) /\
  ALL_DISTINCT tvs /\
  EVERY
    (\ (cn,ts) .  EVERY (check_freevars_ast tvs) ts /\ EVERY (check_type_names tenvT) ts)
    ctors /\
  ~ (MEM tn (MAP (\p .
  (case (p ) of ( (_,tn,_) ) => tn )) tds)) /\
  check_ctor_tenv tenvT tds)) -/
def check_ctor_tenv (env : tenv_abbrev) : type_def → Prop
  | [] => True
  | (tvs, tn, cs) :: ds =>
    check_dup_ctors (tvs, tn, cs) ∧ tvs.Nodup ∧
    (∀ c ∈ cs, ∀ a ∈ c.2, check_freevars_ast tvs a ∧ check_type_names env a) ∧
    tn ∉ ds.map (fun d => d.2.1) ∧ check_ctor_tenv env ds

/- HOL4: Definition build_ctor_tenv_def:
 (build_ctor_tenv tenvT [] []=  (alist_to_ns []))
/\ (build_ctor_tenv tenvT ((tvs,tn,ctors)::tds) (id::ids)=
   (nsAppend
    (build_ctor_tenv tenvT tds ids)
    (alist_to_ns
      (REVERSE
        (MAP
          (\ (cn,ts) .  (cn,(tvs,MAP (type_name_subst tenvT) ts, id)))
          ctors)))))
/\ (build_ctor_tenv tenvT _ _=  (alist_to_ns [])) -/
noncomputable def build_ctor_tenv (env : tenv_abbrev) : type_def → List Nat → tenv_ctor
  | (tvs, _, cs) :: ds, i :: is =>
    nsAppend (build_ctor_tenv env ds is)
      (alist_to_ns ((cs.map fun (c, ts) => (c, tvs, ts.map (type_name_subst env), i)).reverse))
  | _, _ => alist_to_ns []

/- HOL4: Definition is_value_def:
((is_value:exp -> bool) (Lit _)=  T)
/\
((is_value:exp -> bool) (Con _ es)=  (EVERY is_value es))
/\
((is_value:exp -> bool) (Var _)=  T)
/\
((is_value:exp -> bool) (Fun _ _)=  T)
/\
((is_value:exp -> bool) (Tannot e _)=  (is_value e))
/\
((is_value:exp -> bool) (Lannot e _)=  (is_value e))
/\
((is_value:exp -> bool) (Open _ e)=  (is_value e))
/\
((is_value:exp -> bool) _=  F) -/
def is_value (e : exp) : Prop :=
  match e with
  | .Lit _ | .Ident _ | .Fun _ _ => True
  | .Con _ es => ∀ a : {a // a ∈ es}, is_value a.val
  | .Tannot e _ | .Lannot e _ | .Open _ e => is_value e
  | _ => False
termination_by sizeOf e
decreasing_by all_goals first | (have h := List.sizeOf_lt_of_mem a.property; simp_wf; omega) | decreasing_tactic

/- HOL4: Inductive type_p:
(! tvs tenv t.
(check_freevars tvs [] t)
==>
type_p tvs tenv Pany t [])

/\ (! tvs tenv n t.
(check_freevars tvs [] t)
==>
type_p tvs tenv (Pvar n) t [(n,t)])

/\ (! tvs tenv n.
T
==>
type_p tvs tenv (Plit (IntLit n)) Tint [])

/\ (! tvs tenv c.
T
==>
type_p tvs tenv (Plit (Char c)) Tchar [])

/\ (! tvs tenv s.
T
==>
type_p tvs tenv (Plit (StrLit s)) Tstring [])

/\ (! tvs tenv w.
T
==>
type_p tvs tenv (Plit (Word8 w)) Tword8 [])

/\ (! tvs tenv w.
T
==>
type_p tvs tenv (Plit (Word64 w)) Tword64 [])

/\ (! tvs tenv cn ps ts tvs' tn ts' bindings.
(EVERY (check_freevars tvs []) ts' /\
(LENGTH ts' = LENGTH tvs') /\
type_ps tvs tenv ps (MAP (type_subst (alist_to_fmap (ZIP (tvs', ts')))) ts) bindings /\
(nsLookup tenv.c cn = SOME (tvs', ts, tn)))
==>
type_p tvs tenv (Pcon (SOME cn) ps) (Tapp ts' tn) bindings)

/\ (! tvs tenv ps ts bindings.
(type_ps tvs tenv ps ts bindings)
==>
type_p tvs tenv (Pcon NONE ps) (Ttup ts) bindings)

/\ (! tvs tenv p t bindings.
(type_p tvs tenv p t bindings)
==>
type_p tvs tenv (Pref p) (Tref t) bindings)

/\ (!tvs tenv pat v t bindings.
(type_p tvs tenv pat t bindings)
==>
type_p tvs tenv (Pas pat v) t (bindings ++ [(v,t)]))

/\ (! tvs tenv p t bindings.
(check_freevars_ast [] t /\
check_type_names tenv.t t /\
type_p tvs tenv p (type_name_subst tenv.t t) bindings)
==>
type_p tvs tenv (Ptannot p t) (type_name_subst tenv.t t) bindings)

/\ (! tvs tenv.
T
==>
type_ps tvs tenv [] [] [])

/\ (! tvs tenv p ps t ts bindings bindings'.
(type_p tvs tenv p t bindings /\
type_ps tvs tenv ps ts bindings')
==>
type_ps tvs tenv (p::ps) (t::ts) (bindings'++bindings)) -/
mutual
  inductive type_p : Nat → type_env → pat → t → List (varN × t) → Prop where
    | any : check_freevars k [] ty → type_p k env .Pany ty []
    | var : check_freevars k [] ty → type_p k env (.Pvar n) ty [(n, ty)]
    | int : type_p k env (.Plit (.IntLit n)) Tint []
    | chr : type_p k env (.Plit (.Char c)) Tchar []
    | str : type_p k env (.Plit (.StrLit s)) Tstring []
    | word8 : type_p k env (.Plit (.Word8 w)) Tword8 []
    | word64 : type_p k env (.Plit (.Word64 w)) Tword64 []
    | con {env : type_env} {ts args : List t} {tvs : List tvarN} :
        (∀ ty ∈ args, check_freevars k [] ty) → args.length = tvs.length →
        type_ps k env ps (ts.map (type_subst (alist.alist_to_fmap (tvs.zip args)))) bs →
        nsLookup env.c cn = some (tvs, ts, tn) →
        type_p k env (.Pcon (some cn) ps) (.Tapp args tn) bs
    | tuple : type_ps k env ps ts bs → type_p k env (.Pcon none ps) (Ttup ts) bs
    | ref : type_p k env p ty bs → type_p k env (.Pref p) (Tref ty) bs
    | alias : type_p k env p ty bs → type_p k env (.Pas p n) ty (bs ++ [(n, ty)])
    | annot {env : type_env} :
        check_freevars_ast [] aty → check_type_names env.t aty →
        type_p k env p (type_name_subst env.t aty) bs →
        type_p k env (.Ptannot p aty) (type_name_subst env.t aty) bs

  inductive type_ps : Nat → type_env → List pat → List t → List (varN × t) → Prop where
    | nil : type_ps k env [] [] []
    | cons : type_p k env p ty bs → type_ps k env ps ts bs' →
        type_ps k env (p :: ps) (ty :: ts) (bs' ++ bs)
end

/- HOL4: Definition type_shape_def:
  type_shape tvs tenv AnyA t = T ∧
  type_shape tvs tenv (PrimA ty) t = (t = t_of ty) ∧
  type_shape tvs tenv (ConsA cn) t =
    (∃n bindings.
       type_p tvs tenv (Pcon (SOME cn) (REPLICATE n Pany)) t bindings) ∧
  type_shape tvs tenv (TupleA sas) t =
    (∃ts. t = Ttup ts ∧ type_shapes tvs tenv sas ts) ∧
  type_shape tvs tenv (ListA sa) t =
    (∃t1. t = Tlist t1 ∧ type_shape tvs tenv sa t1) ∧
  type_shapes tvs tenv [] [] = T ∧
  type_shapes tvs tenv (sa::sas) (t::ts) =
    (type_shape tvs tenv sa t ∧ type_shapes tvs tenv sas ts) ∧
  type_shapes tvs tenv _ _ = F -/
mutual
  def type_shape (k : Nat) (e : type_env) : shape_assert → t → Prop
    | .AnyA, _ => True
    | .PrimA p, ty => ty = t_of p
    | .ConsA cn, ty => ∃ n bs, type_p k e (.Pcon (some cn) (List.replicate n .Pany)) ty bs
    | .TupleA sas, ty => ∃ ts, ty = Ttup ts ∧ type_shapes k e sas ts
    | .ListA sa, ty => ∃ a, ty = Tlist a ∧ type_shape k e sa a
  termination_by s _ => sizeOf s
  def type_shapes (k : Nat) (e : type_env) : List shape_assert → List t → Prop
    | [], [] => True
    | s :: ss, ty :: ts => type_shape k e s ty ∧ type_shapes k e ss ts
    | _, _ => False
  termination_by ss _ => sizeOf ss
end

/- HOL4: Inductive type_e:
(! tenv tenvE n.
T
==>
type_e tenv tenvE (Lit (IntLit n)) Tint)

/\ (! tenv tenvE c.
T
==>
type_e tenv tenvE (Lit (Char c)) Tchar)

/\ (! tenv tenvE s.
T
==>
type_e tenv tenvE (Lit (StrLit s)) Tstring)

/\ (! tenv tenvE w.
T
==>
type_e tenv tenvE (Lit (Word8 w)) Tword8)

/\ (! tenv tenvE w.
T
==>
type_e tenv tenvE (Lit (Word64 w)) Tword64)

/\ (! tenv tenvE w.
T
==>
type_e tenv tenvE (Lit (Float64 w)) Tdouble)

/\ (! tenv tenvE e t.
(check_freevars (num_tvs tenvE) [] t /\
type_e tenv tenvE e Texn)
==>
type_e tenv tenvE (Raise e) t)


/\ (! tenv tenvE e pes t.
(type_e tenv tenvE e t /\ ~ (pes = []) /\
(! ((p,e) :: LIST_TO_SET pes). ? bindings.
   ALL_DISTINCT (pat_bindings p) /\
   type_p (num_tvs tenvE) tenv p Texn bindings /\
   type_e tenv (bind_var_list(( 0 : num)) bindings tenvE) e t))
==>
type_e tenv tenvE (Handle e pes) t)

/\ (! tenv tenvE cn es tvs tn ts' ts.
(EVERY (check_freevars (num_tvs tenvE) []) ts' /\
(LENGTH tvs = LENGTH ts') /\
type_es tenv tenvE es (MAP (type_subst (alist_to_fmap (ZIP (tvs, ts')))) ts) /\
(nsLookup tenv.c cn = SOME (tvs, ts, tn)))
==>
type_e tenv tenvE (Con (SOME cn) es) (Tapp ts' tn))

/\ (! tenv tenvE es ts.
(type_es tenv tenvE es ts)
==>
type_e tenv tenvE (Con NONE es) (Ttup ts))

/\ (! tenv tenvE n t targs tvs.
((tvs = LENGTH targs) /\
EVERY (check_freevars (num_tvs tenvE) []) targs /\
(lookup_var n tenvE tenv = SOME (tvs,t)))
==>
type_e tenv tenvE (Var n) (deBruijn_subst(( 0 : num)) targs t))

/\ (! tenv tenvE n e t1 t2.
(check_freevars (num_tvs tenvE) [] t1 /\
type_e tenv (Bind_name n(( 0 : num)) t1 tenvE) e t2)
==>
type_e tenv tenvE (Fun n e) (Tfn t1 t2))

/\ (! tenv tenvE op es ts t.
(type_es tenv tenvE es ts /\
type_op op ts t /\
check_freevars (num_tvs tenvE) [] t)
==>
type_e tenv tenvE (App op es) t)

/\ (! tenv tenvE l e1 e2.
(type_e tenv tenvE e1 Tbool /\
type_e tenv tenvE e2 Tbool)
==>
type_e tenv tenvE (Log l e1 e2) Tbool)

/\ (! tenv tenvE e1 e2 e3 t.
(type_e tenv tenvE e1 Tbool /\
type_e tenv tenvE e2 t /\
type_e tenv tenvE e3 t)
==>
type_e tenv tenvE (If e1 e2 e3) t)

/\ (! tenv tenvE e pes t1 t2.
(type_e tenv tenvE e t1 /\ ~ (pes = []) /\
(! ((p,e) :: LIST_TO_SET pes) . ? bindings.
   ALL_DISTINCT (pat_bindings p) /\
   type_p (num_tvs tenvE) tenv p t1 bindings /\
   type_e tenv (bind_var_list(( 0 : num)) bindings tenvE) e t2))
==>
type_e tenv tenvE (Mat e pes) t2)

/\ (! tenv tenvE n e1 e2 t1 t2.
(type_e tenv tenvE e1 t1 /\
type_e tenv (opt_bind_name n(( 0 : num)) t1 tenvE) e2 t2)
==>
type_e tenv tenvE (Let n e1 e2) t2)











/\ (! tenv tenvE funs e t bindings.
(type_funs tenv (bind_var_list(( 0 : num)) bindings tenvE) funs bindings /\
type_e tenv (bind_var_list(( 0 : num)) bindings tenvE) e t)
==>
type_e tenv tenvE (Letrec funs e) t)

/\ (! tenv tenvE e t.
(check_freevars_ast [] t /\
check_type_names tenv.t t /\
type_e tenv tenvE e (type_name_subst tenv.t t))
==>
type_e tenv tenvE (Tannot e t) (type_name_subst tenv.t t))

/\ (! tenv tenvE e l t.
(type_e tenv tenvE e t)
==>
type_e tenv tenvE (Lannot e l) t)

/\ (! tenv tenvE path opened e t.
(open_tenv path tenv = SOME opened /\
type_e (extend_dec_tenv opened tenv)
  (tveMask (\n. IS_SOME (nsLookup opened.v (Short n))) tenvE) e t)
==>
type_e tenv tenvE (Open path e) t)

/\ (! tenv tenvE e sa t.
(type_e tenv tenvE e t /\
type_shape (num_tvs tenvE) tenv sa t)
==>
type_e tenv tenvE (Assert e sa) t)

/\ (! tenv tenvE.
T
==>
type_es tenv tenvE [] [])

/\ (! tenv tenvE e es t ts.
(type_e tenv tenvE e t /\
type_es tenv tenvE es ts)
==>
type_es tenv tenvE (e::es) (t::ts))

/\ (! tenv tenvE.
T
==>
type_funs tenv tenvE [] [])

/\ (! tenv tenvE fn n e funs bindings t1 t2.
(check_freevars (num_tvs tenvE) [] (Tfn t1 t2) /\
type_e tenv (Bind_name n(( 0 : num)) t1 tenvE) e t2 /\
type_funs tenv tenvE funs bindings /\
(ALOOKUP bindings fn = NONE))
==>
type_funs tenv tenvE ((fn, n, e)::funs) ((fn, Tfn t1 t2)::bindings)) -/
mutual
  inductive type_e : type_env → tenv_val_exp → exp → t → Prop where
    | int : type_e env ctx (.Lit (.IntLit n)) Tint
    | chr : type_e env ctx (.Lit (.Char c)) Tchar
    | str : type_e env ctx (.Lit (.StrLit s)) Tstring
    | word8 : type_e env ctx (.Lit (.Word8 w)) Tword8
    | word64 : type_e env ctx (.Lit (.Word64 w)) Tword64
    | float64 : type_e env ctx (.Lit (.Float64 w)) Tdouble
    | raise : check_freevars (num_tvs ctx) [] ty → type_e env ctx e Texn →
        type_e env ctx (.Raise e) ty
    | handle {pes : List (pat × exp)} :
        (bs : pat × exp → List (varN × t)) →
        type_e env ctx e ty → pes ≠ [] →
        (∀ q ∈ pes, (pat_bindings q.1).Nodup ∧ type_p (num_tvs ctx) env q.1 Texn (bs q)) →
        (∀ q ∈ pes, type_e env (bind_var_list 0 (bs q) ctx) q.2 ty) →
        type_e env ctx (.Handle e pes) ty
    | con {env : type_env} {ts args : List t} {tvs : List tvarN} :
        (∀ a ∈ args, check_freevars (num_tvs ctx) [] a) → tvs.length = args.length →
        type_es env ctx es (ts.map (type_subst (alist.alist_to_fmap (tvs.zip args)))) →
        nsLookup env.c cn = some (tvs, ts, tn) →
        type_e env ctx (.Con (some cn) es) (.Tapp args tn)
    | tuple : type_es env ctx es ts → type_e env ctx (.Con none es) (Ttup ts)
    | var {args : List t} : k = args.length → (∀ a ∈ args, check_freevars (num_tvs ctx) [] a) →
        lookup_var n ctx env = some (k, ty) → type_e env ctx (.Ident n) (deBruijn_subst 0 args ty)
    | fn : check_freevars (num_tvs ctx) [] a → type_e env (.Bind_name n 0 a ctx) e b →
        type_e env ctx (.Fun n e) (Tfn a b)
    | app : type_es env ctx es ts → type_op o ts ty → check_freevars (num_tvs ctx) [] ty →
        type_e env ctx (.App o es) ty
    | log : type_e env ctx a Tbool → type_e env ctx b Tbool → type_e env ctx (.Log l a b) Tbool
    | ite : type_e env ctx c Tbool → type_e env ctx a ty → type_e env ctx b ty →
        type_e env ctx (.If c a b) ty
    | mat {pes : List (pat × exp)} :
        (bs : pat × exp → List (varN × t)) →
        type_e env ctx e ty → pes ≠ [] →
        (∀ q ∈ pes, (pat_bindings q.1).Nodup ∧ type_p (num_tvs ctx) env q.1 ty (bs q)) →
        (∀ q ∈ pes, type_e env (bind_var_list 0 (bs q) ctx) q.2 out) →
        type_e env ctx (.Mat e pes) out
    | letIn : type_e env ctx a ty → type_e env (opt_bind_name n 0 ty ctx) b out →
        type_e env ctx (.Let n a b) out
    | letrec : type_funs env (bind_var_list 0 bs ctx) fs bs →
        type_e env (bind_var_list 0 bs ctx) e ty → type_e env ctx (.Letrec fs e) ty
    | annot {env : type_env} : check_freevars_ast [] aty → check_type_names env.t aty →
        type_e env ctx e (type_name_subst env.t aty) →
        type_e env ctx (.Tannot e aty) (type_name_subst env.t aty)
    | loc : type_e env ctx e ty → type_e env ctx (.Lannot e l) ty
    | openIn {opened : type_env} : open_tenv path env = some opened →
        type_e (extend_dec_tenv opened env) (tveMask (fun n => (nsLookup opened.v (.Short n)).isSome) ctx) e ty →
        type_e env ctx (.Open path e) ty
    | assertion : type_e env ctx e ty → type_shape (num_tvs ctx) env sa ty →
        type_e env ctx (.Assert e sa) ty

  inductive type_es : type_env → tenv_val_exp → List exp → List t → Prop where
    | nil : type_es env ctx [] []
    | cons : type_e env ctx e ty → type_es env ctx es ts → type_es env ctx (e :: es) (ty :: ts)

  inductive type_funs : type_env → tenv_val_exp → List (varN × varN × exp) → List (varN × t) → Prop where
    | nil : type_funs env ctx [] []
    | cons : check_freevars (num_tvs ctx) [] (Tfn a b) →
        type_e env (.Bind_name n 0 a ctx) e b → type_funs env ctx fs bs →
        alist.ALOOKUP bs f = none →
        type_funs env ctx ((f, n, e) :: fs) ((f, Tfn a b) :: bs)
end

/- HOL4: Definition tenv_add_tvs_def:
 ((tenv_add_tvs:num ->(mlstring#t)list ->(mlstring#(num#t))list) tvs bindings=
   (MAP (\ (n,t) .  (n,(tvs,t))) bindings)) -/
def tenv_add_tvs (k : Nat) (bs : List (varN × t)) : List (varN × Nat × t) :=
  bs.map fun (n, ty) => (n, k, ty)

/- HOL4: Definition type_pe_determ_def:
 ((type_pe_determ:type_env -> tenv_val_exp -> pat -> exp -> bool) tenv tenvE p e=
   (! t1 tenv1 t2 tenv2.
    (type_p(( 0 : num)) tenv p t1 tenv1 /\ type_e tenv tenvE e t1 /\
    type_p(( 0 : num)) tenv p t2 tenv2 /\ type_e tenv tenvE e t2)
    ==>
    (tenv1 = tenv2))) -/
def type_pe_determ (e : type_env) (ctx : tenv_val_exp) (p : pat) (x : exp) : Prop :=
  ∀ a as b bs, type_p 0 e p a as → type_e e ctx x a → type_p 0 e p b bs → type_e e ctx x b → as = bs

/- HOL4: Definition tscheme_inst_def:
 ((tscheme_inst:num#t -> num#t -> bool) (tvs_spec, t_spec) (tvs_impl, t_impl)=
   (? subst.
    (LENGTH subst = tvs_impl) /\
    check_freevars tvs_impl [] t_impl /\
    EVERY (check_freevars tvs_spec []) subst /\
    (deBruijn_subst(( 0 : num)) subst t_impl = t_spec))) -/
def tscheme_inst (spec impl : Nat × t) : Prop :=
  ∃ subst : List t, subst.length = impl.1 ∧ check_freevars impl.1 [] impl.2 ∧
    (∀ a ∈ subst, check_freevars spec.1 [] a) ∧ deBruijn_subst 0 subst impl.2 = spec.2

/- HOL4: Definition tenvLift_def:
 ((tenvLift:mlstring -> type_env -> type_env) mn tenv=
   (<| v := (nsLift mn tenv.v); c := (nsLift mn tenv.c); t := (nsLift mn tenv.t)  |>)) -/
def tenvLift (m : modN) (e : type_env) : type_env := ⟨nsLift m e.v, nsLift m e.c, nsLift m e.t⟩

/- HOL4: Inductive type_d:
(! extra_checks tvs tenv p e t bindings locs.
(is_value e /\
ALL_DISTINCT (pat_bindings p) /\
type_p tvs tenv p t bindings /\
type_e tenv (bind_tvar tvs Empty) e t /\
(extra_checks ==>
  (! tvs' bindings' t'.
    (type_p tvs' tenv p t' bindings' /\
    type_e tenv (bind_tvar tvs' Empty) e t') ==>
      EVERY2 tscheme_inst (MAP SND (tenv_add_tvs tvs' bindings')) (MAP SND (tenv_add_tvs tvs bindings)))))
==>
type_d extra_checks tenv (Dlet locs p e)
  {}
  <| v := (alist_to_ns (tenv_add_tvs tvs bindings)); c := nsEmpty; t := nsEmpty |>)

/\ (! extra_checks tenv p e t bindings locs.
(



(extra_checks ==> (~ (is_value e) /\ type_pe_determ tenv Empty p e)) /\
ALL_DISTINCT (pat_bindings p) /\
type_p(( 0 : num)) tenv p t bindings /\
type_e tenv Empty e t)
==>
type_d extra_checks tenv (Dlet locs p e)
  {} <| v := (alist_to_ns (tenv_add_tvs(( 0 : num)) bindings)); c := nsEmpty; t := nsEmpty |>)

/\ (! extra_checks tenv funs bindings tvs locs.
(type_funs tenv (bind_var_list(( 0 : num)) bindings (bind_tvar tvs Empty)) funs bindings /\
(extra_checks ==>
  (! tvs' bindings'.
    type_funs tenv (bind_var_list(( 0 : num)) bindings' (bind_tvar tvs' Empty)) funs bindings' ==>
      EVERY2 tscheme_inst (MAP SND (tenv_add_tvs tvs' bindings')) (MAP SND (tenv_add_tvs tvs bindings)))))
==>
type_d extra_checks tenv (Dletrec locs funs)
  {} <| v := (alist_to_ns (tenv_add_tvs tvs bindings)); c := nsEmpty; t := nsEmpty |>)

/\ (! extra_checks tenv tdefs type_identities tenvT locs.
(ALL_DISTINCT type_identities /\
DISJOINT (LIST_TO_SET type_identities)
         (LIST_TO_SET (Tlist_num :: (Tbool_num :: prim_type_nums))) /\
check_ctor_tenv (nsAppend tenvT tenv.t) tdefs /\
(LENGTH type_identities = LENGTH tdefs) /\
(tenvT = alist_to_ns (MAP2
                      (\ (tvs,tn,ctors) i .
                        (tn, (tvs, Tapp (MAP Tvar tvs) i)))
                      tdefs type_identities)))
==>
type_d extra_checks tenv (Dtype locs tdefs)
  (LIST_TO_SET type_identities)
  <| v := nsEmpty; c := (build_ctor_tenv (nsAppend tenvT tenv.t) tdefs type_identities); t := tenvT |>)

/\ (! extra_checks tenv tvs tn t locs.
(check_freevars_ast tvs t /\
check_type_names tenv.t t /\
ALL_DISTINCT tvs)
==>
type_d extra_checks tenv (Dtabbrev locs tvs tn t)
  {}
  <| v := nsEmpty; c := nsEmpty; t := (nsSing tn (tvs,type_name_subst tenv.t t)) |>)

/\ (! extra_checks tenv cn ts locs.
(EVERY (check_freevars_ast []) ts /\
EVERY (check_type_names tenv.t) ts)
==>
type_d extra_checks tenv (Dexn locs cn ts)
  {}
  <| v := nsEmpty;
     c := (nsSing cn ([], MAP (type_name_subst tenv.t) ts, Texn_num));
     t := nsEmpty |>)

/\ (! extra_checks tenv locs path opened.
(open_tenv path tenv = SOME opened)
==>
type_d extra_checks tenv (Dopen locs path) {} opened)

/\ (! extra_checks tenv mn ds decls tenv'.
(type_ds extra_checks tenv ds decls tenv')
==>
type_d extra_checks tenv (Dmod mn ds) decls (tenvLift mn tenv'))

/\ (! extra_checks tenv lds ds tenv1 tenv2 decls1 decls2.
(type_ds extra_checks tenv lds decls1 tenv1 /\
type_ds extra_checks (extend_dec_tenv tenv1 tenv) ds decls2 tenv2 /\
DISJOINT decls1 decls2)
==>
type_d extra_checks tenv (Dlocal lds ds) (decls1 UNION decls2) tenv2)


/\ (! extra_checks tenv.
T
==>
type_ds extra_checks tenv []
  {}
  <| v := nsEmpty; c := nsEmpty; t := nsEmpty |>)

/\ (! extra_checks tenv d ds tenv1 tenv2 decls1 decls2.
(type_d extra_checks tenv d decls1 tenv1 /\
type_ds extra_checks (extend_dec_tenv tenv1 tenv) ds decls2 tenv2 /\
DISJOINT decls1 decls2)
==>
type_ds extra_checks tenv (d::ds)
  (decls1 UNION decls2) (extend_dec_tenv tenv2 tenv1)) -/
mutual
  inductive type_d : Prop → type_env → dec → Set type_ident → type_env → Prop where
    | letValue :
        is_value e → (pat_bindings p).Nodup → type_p k env p ty bs → type_e env (bind_tvar k .Empty) e ty →
        (extra → ∀ k' bs' ty', type_p k' env p ty' bs' → type_e env (bind_tvar k' .Empty) e ty' →
          list.LIST_REL tscheme_inst ((tenv_add_tvs k' bs').map Prod.snd) ((tenv_add_tvs k bs).map Prod.snd)) →
        type_d extra env (.Dlet l p e) ∅ ⟨alist_to_ns (tenv_add_tvs k bs), nsEmpty, nsEmpty⟩
    | letMono : (extra → ¬is_value e ∧ type_pe_determ env .Empty p e) →
        (pat_bindings p).Nodup → type_p 0 env p ty bs → type_e env .Empty e ty →
        type_d extra env (.Dlet l p e) ∅ ⟨alist_to_ns (tenv_add_tvs 0 bs), nsEmpty, nsEmpty⟩
    | letrec :
        type_funs env (bind_var_list 0 bs (bind_tvar k .Empty)) fs bs →
        (extra → ∀ k' bs', type_funs env (bind_var_list 0 bs' (bind_tvar k' .Empty)) fs bs' →
          list.LIST_REL tscheme_inst ((tenv_add_tvs k' bs').map Prod.snd) ((tenv_add_tvs k bs).map Prod.snd)) →
        type_d extra env (.Dletrec l fs) ∅ ⟨alist_to_ns (tenv_add_tvs k bs), nsEmpty, nsEmpty⟩
    | dtype {env : type_env} {ids : List type_ident} {ds : type_def} :
        ids.Nodup → DISJOINT (list.set ids) (list.set (Tlist_num :: Tbool_num :: prim_type_nums)) →
        check_ctor_tenv (nsAppend tyenv env.t) ds → ids.length = ds.length →
        tyenv = alist_to_ns (List.zipWith (fun (vs, n, _) i => (n, vs, .Tapp (vs.map t.Tvar) i)) ds ids) →
        type_d extra env (.Dtype l ds) (list.set ids)
          ⟨nsEmpty, build_ctor_tenv (nsAppend tyenv env.t) ds ids, tyenv⟩
    | abbrevType {env : type_env} :
        check_freevars_ast tvs aty → check_type_names env.t aty → tvs.Nodup →
        type_d extra env (.Dtabbrev l tvs n aty) ∅
          ⟨nsEmpty, nsEmpty, nsSing n (tvs, type_name_subst env.t aty)⟩
    | exn {env : type_env} : (∀ a ∈ ts, check_freevars_ast [] a) → (∀ a ∈ ts, check_type_names env.t a) →
        type_d extra env (.Dexn l cn ts) ∅
          ⟨nsEmpty, nsSing cn ([], ts.map (type_name_subst env.t), Texn_num), nsEmpty⟩
    | openDecl : open_tenv path env = some opened → type_d extra env (.Dopen l path) ∅ opened
    | modDecl : type_ds extra env ds ids e → type_d extra env (.Dmod m ds) ids (tenvLift m e)
    | localDecl : type_ds extra env ds₁ ids₁ e₁ → type_ds extra (extend_dec_tenv e₁ env) ds₂ ids₂ e₂ →
        DISJOINT ids₁ ids₂ → type_d extra env (.Dlocal ds₁ ds₂) (UNION ids₁ ids₂) e₂

  inductive type_ds : Prop → type_env → List dec → Set type_ident → type_env → Prop where
    | nil : type_ds extra env [] ∅ ⟨nsEmpty, nsEmpty, nsEmpty⟩
    | cons : type_d extra env d ids₁ e₁ → type_ds extra (extend_dec_tenv e₁ env) ds ids₂ e₂ →
        DISJOINT ids₁ ids₂ → type_ds extra env (d :: ds) (UNION ids₁ ids₂) (extend_dec_tenv e₂ e₁)
end

/- HOL4: Definition tscheme_inst2_def:
 ((tscheme_inst2:'a -> num#t -> num#t -> bool) _ ts1 ts2=  (tscheme_inst ts1 ts2)) -/
abbrev tscheme_inst2 (_ : α) := tscheme_inst

/- HOL4: Definition weak_tenv_def:
 ((weak_tenv:type_env -> type_env -> bool) tenv_impl tenv_spec=
   (nsSub tscheme_inst2 tenv_spec.v tenv_impl.v /\
  nsSub (\i x y .  (case (i ,x ,y ) of ( _ , x , y ) => x = y )) tenv_spec.c tenv_impl.c)) -/
def weak_tenv (impl spec : type_env) : Prop :=
  nsSub tscheme_inst2 spec.v impl.v ∧ nsSub (fun _ a b => a = b) spec.c impl.c

/- HOL4: type_env_case_def
⊢ ∀a0 a1 a2 f. type_env_CASE (type_env a0 a1 a2) f = f a0 a1 a2 -/
abbrev type_env_CASE {γ : Type w} := (@type_env.casesOn (fun _ => γ))

/- HOL4: tenv_val_exp_case_def
⊢ (∀v f f0. tenv_val_exp_CASE Empty v f f0 = v) ∧
  (∀a0 a1 v f f0. tenv_val_exp_CASE (Bind_tvar a0 a1) v f f0 = f a0 a1) ∧
  ∀a0 a1 a2 a3 v f f0. tenv_val_exp_CASE (Bind_name a0 a1 a2 a3) v f f0 = f0 a0 a1 a2 a3 -/
abbrev tenv_val_exp_CASE {γ : Type w} := (@tenv_val_exp.casesOn (fun _ => γ))

/- HOL4: t_case_def
⊢ (∀a0 f f0 f1. t_CASE (Tvar a0) f f0 f1 = f a0) ∧ (∀a0 f f0 f1. t_CASE (Tvar_db a0) f f0 f1 = f0 a0) ∧
  ∀a0 a1 f f0 f1. t_CASE (Tapp a0 a1) f f0 f1 = f1 a0 a1 -/
abbrev t_CASE {γ : Type w} := (@t.casesOn (fun _ => γ))

/- HOL4: typeSystem$recordtype.type_env.seldef.v_fupd updates v by applying a function to its current value. -/
def type_env.v_fupd (f : tenv_val → tenv_val) (s : type_env) : type_env :=
  { s with v := f s.v }

/- HOL4: typeSystem$recordtype.type_env.seldef.t_fupd updates t by applying a function to its current value. -/
def type_env.t_fupd (f : tenv_abbrev → tenv_abbrev) (s : type_env) : type_env :=
  { s with t := f s.t }

/- HOL4: typeSystem$recordtype.type_env.seldef.c_fupd updates c by applying a function to its current value. -/
def type_env.c_fupd (f : tenv_ctor → tenv_ctor) (s : type_env) : type_env :=
  { s with c := f s.c }

/- HOL4: t_size_def
⊢ (∀a0. t_size (Tvar a0) = 1 + mlstring_size a0) ∧ (∀a0. t_size (Tvar_db a0) = 1 + a0) ∧
  ∀a0 a1. t_size (Tapp a0 a1) = 1 + (list_size t_size a0 + a1) -/
def t_size : t → Nat
  | .Tvar a0 => 1 + mlstring.mlstring_size a0
  | .Tvar_db a0 => 1 + a0
  | .Tapp a0 a1 => 1 + (list.list_size (fun x => t_size x.val) a0.attach + a1)
termination_by x => sizeOf x
decreasing_by
  all_goals
    first
    | have h := List.sizeOf_lt_of_mem x.property
      simp_wf <;> omega
    | simp_wf <;> omega

/- HOL4: tenv_val_exp_size_def
⊢ tenv_val_exp_size Empty = 0 ∧ (∀a0 a1. tenv_val_exp_size (Bind_tvar a0 a1) = 1 + (a0 + tenv_val_exp_size a1)) ∧
  ∀a0 a1 a2 a3.
    tenv_val_exp_size (Bind_name a0 a1 a2 a3) = 1 + (mlstring_size a0 + (a1 + (t_size a2 + tenv_val_exp_size a3))) -/
def tenv_val_exp_size : tenv_val_exp → Nat
  | .Empty => 0
  | .Bind_tvar a0 a1 => 1 + (a0 + tenv_val_exp_size a1)
  | .Bind_name a0 a1 a2 a3 => 1 + (mlstring.mlstring_size a0 + (a1 + (t_size a2 + tenv_val_exp_size a3)))

/- HOL4: type_env_size_def
⊢ ∀a0 a1 a2.
    type_env_size (type_env a0 a1 a2) =
    1 +
    (namespace_size mlstring_size mlstring_size (pair_size (λx. x) t_size) a0 +
     (namespace_size mlstring_size mlstring_size
        (pair_size (list_size mlstring_size) (pair_size (list_size t_size) (λx. x))) a1 +
      namespace_size mlstring_size mlstring_size (pair_size (list_size mlstring_size) t_size) a2)) -/
def type_env_size : type_env → Nat
  | .mk a0 a1 a2 => 1 + («namespace».namespace_size mlstring.mlstring_size mlstring.mlstring_size (pair.pair_size (fun n => n) t_size) a0 + («namespace».namespace_size mlstring.mlstring_size mlstring.mlstring_size (pair.pair_size (list.list_size mlstring.mlstring_size) (pair.pair_size (list.list_size t_size) (fun n => n))) a1 + «namespace».namespace_size mlstring.mlstring_size mlstring.mlstring_size (pair.pair_size (list.list_size mlstring.mlstring_size) t_size) a2))

section

set_option maxRecDepth 2048

/- HOL4: typeSystem$type_env_CONS takes the right-associated sum of constructor argument products. -/
abbrev type_envRep :=
  typeSystem.tenv_val × typeSystem.tenv_ctor × typeSystem.tenv_abbrev

/- HOL4: typeSystem$type_env_CONS = type_env_ABS. -/
def type_env_CONS : type_envRep → typeSystem.type_env
  | (x0, x1, x2) => .mk x0 x1 x2

/- HOL4: typeSystem$type_env_ABS is the abstraction in type_env_ABSREP. -/
abbrev type_env_ABS : type_envRep → typeSystem.type_env := type_env_CONS

/- HOL4: typeSystem$type_env_REP is the representation in type_env_ABSREP. -/
def type_env_REP : typeSystem.type_env → type_envRep
  | .mk x0 x1 x2 => (x0, x1, x2)

/- HOL4: typeSystem$tenv_val_exp_CONS takes the right-associated sum of constructor argument products. -/
abbrev tenv_val_expRep :=
  Sum Unit (Sum (Nat × typeSystem.tenv_val_exp) (ast.varN × Nat × typeSystem.t × typeSystem.tenv_val_exp))

/- HOL4: typeSystem$tenv_val_exp_CONS. -/
def tenv_val_exp_CONS : tenv_val_expRep → typeSystem.tenv_val_exp
  | .inl () => .Empty
  | .inr (.inl (x0, x1)) => .Bind_tvar x0 x1
  | .inr (.inr ((x0, x1, x2, x3))) => .Bind_name x0 x1 x2 x3

/- HOL4: typeSystem$t_CONS takes the right-associated sum of constructor argument products. -/
abbrev tRep :=
  Sum ast.tvarN (Sum Nat (List typeSystem.t × typeSystem.type_ident))

/- HOL4: typeSystem$t_CONS. -/
def t_CONS : tRep → typeSystem.t
  | .inl (x0) => .Tvar x0
  | .inr (.inl (x0)) => .Tvar_db x0
  | .inr (.inr ((x0, x1))) => .Tapp x0 x1

end

/- HOL4: open_tenv path tenv = SOME opened ⇒
  nsOpen path tenv.v = SOME opened.v ∧
  nsOpen path tenv.c = SOME opened.c ∧
  nsOpen path tenv.t = SOME opened.t -/
theorem open_tenv_success_components (path : List modN) (tenv opened : type_env)
    (h : open_tenv path tenv = some opened) :
    nsOpen path tenv.v = some opened.v ∧ nsOpen path tenv.c = some opened.c ∧
    nsOpen path tenv.t = some opened.t := by sorry

/- HOL4: ∀tenvE n inc.
    tveLookup n inc (tveMask hidden tenvE) =
      if hidden n then NONE else tveLookup n inc tenvE -/
theorem tveLookup_tveMask (hidden : varN → Prop) (tenvE : tenv_val_exp) (n : varN) (inc : Nat) :
    tveLookup n inc (tveMask hidden tenvE) =
      @ite _ (hidden n) (Classical.propDecidable _) none (tveLookup n inc tenvE) := by sorry

/- HOL4: ∀tenvE. num_tvs (tveMask hidden tenvE) = num_tvs tenvE -/
theorem num_tvs_tveMask (hidden : varN → Prop) (tenvE : tenv_val_exp) :
    num_tvs (tveMask hidden tenvE) = num_tvs tenvE := by sorry

/- HOL4: tveMask hidden (bind_tvar tvs tenvE) = bind_tvar tvs (tveMask hidden tenvE) -/
theorem tveMask_bind_tvar (hidden : varN → Prop) (tvs : Nat) (tenvE : tenv_val_exp) :
    tveMask hidden (bind_tvar tvs tenvE) = bind_tvar tvs (tveMask hidden tenvE) := by sorry

end typeSystem
