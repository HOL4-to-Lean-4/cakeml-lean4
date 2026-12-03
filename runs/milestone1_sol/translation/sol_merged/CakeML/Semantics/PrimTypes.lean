import CakeML.Semantics.Evaluate
import CakeML.Semantics.TypeSystem

namespace primTypes

open ast semanticPrimitives evaluate typeSystem
open «namespace» (nsEmpty nsSing alist_to_ns nsAppend)

/- HOL4: Definition prim_types_program_def:
  prim_types_program =
   [Dexn NoLocs «Bind» [];
    Dexn NoLocs «Chr» [];
    Dexn NoLocs «Div» [];
    Dexn NoLocs «Subscript» [];
    Dtype NoLocs [([],«bool»,[(«False»,[]); («True»,[])])];
    Dtype NoLocs
          [([«'a»],«list»,
            [(«[]»,[]); («::»,[Atvar «'a»; Atapp [Atvar «'a»] (Short «list»)])])]] -/
def prim_types_program : List dec :=
  [.Dexn .NoLocs (mlstring.ofString "Bind") [],
   .Dexn .NoLocs (mlstring.ofString "Chr") [],
   .Dexn .NoLocs (mlstring.ofString "Div") [],
   .Dexn .NoLocs (mlstring.ofString "Subscript") [],
   .Dtype .NoLocs [([], mlstring.ofString "bool",
      [(mlstring.ofString "False", []), (mlstring.ofString "True", [])])],
   .Dtype .NoLocs [([mlstring.ofString "'a"], mlstring.ofString "list",
      [(mlstring.ofString "[]", []),
       (mlstring.ofString "::", [.Atvar (mlstring.ofString "'a"),
         .Atapp [.Atvar (mlstring.ofString "'a")] (.Short (mlstring.ofString "list"))])])]]

/- HOL4: Definition add_to_sem_env_def:
  add_to_sem_env (st:'ffi state,env) prog =
  case evaluate_decs st env prog of
    (st,Rval env') => SOME (st,extend_dec_env env' env)
  | (st,Rerr _) => NONE -/
noncomputable def add_to_sem_env (st : state σ × sem_env v) (prog : List dec) :
    Option (state σ × sem_env v) :=
  match evaluate_decs st.1 st.2 prog with
  | (st', .Rval e) => some (st', extend_dec_env e st.2)
  | (_, .Rerr _) => none

/- HOL4: Definition prim_sem_env_def:
  prim_sem_env (ffi:'ffi ffi_state) =
  add_to_sem_env
  (<|clock := 0; ffi := ffi; refs := []; next_type_stamp := 0;
     next_exn_stamp := 0; eval_state := NONE; ptr_eq_oracle := (K (K F));
     eval_oracle := K (F,K (K (K 0)));
   |>,
   <|v := nsEmpty; c := nsEmpty|>) prim_types_program -/
noncomputable def prim_sem_env (ffiState : ffi.ffi_state σ) : Option (state σ × sem_env v) :=
  add_to_sem_env
    (⟨0, [], ffiState, 0, 0, none, fun _ _ => false, fun _ => (false, fun _ _ _ => 0)⟩, ⟨nsEmpty, nsEmpty⟩)
    prim_types_program

/- HOL4: Definition prim_tenv_def:
  prim_tenv =
     <|c :=
         alist_to_ns
           (REVERSE
              [(«Bind»,[],[],Texn_num); («Chr»,[],[],Texn_num);
               («Div»,[],[],Texn_num); («Subscript»,[],[],Texn_num);
               («False»,[],[],Tbool_num); («True»,[],[],Tbool_num);
               («[]»,[«'a»],[],Tlist_num);
               («::»,[«'a»],[Tvar «'a»; Tlist (Tvar «'a»)],Tlist_num)]);
       v := nsEmpty;
       t :=
         alist_to_ns
           (REVERSE
              [(«array»,[«'a»],Tapp [Tvar «'a»] Tarray_num);
               («bool»,[],Tapp [] Tbool_num);
               («char»,[],Tapp [] Tchar_num);
               («double»,[],Tapp [] Tdouble_num);
               («exn»,[],Tapp [] Texn_num);
               («int»,[],Tapp [] Tint_num);
               (* Tfn is ->, specially handled *)
               («list»,[«'a»],Tapp [Tvar «'a»] Tlist_num);
               («ref»,[«'a»],Tapp [Tvar «'a»] Tref_num);
               («string»,[],Tapp [] Tstring_num);
               («unit»,[],Tapp [] Ttup_num);
               (* pairs are specially handled *)
               («vector»,[«'a»],Tapp [Tvar «'a»] Tvector_num);
               («word64»,[],Tapp [] Tword64_num);
               («word8»,[],Tapp [] Tword8_num);
               («word8array»,[],Tapp [] Tword8array_num)])|> -/
def prim_tenv : type_env :=
  let s := mlstring.ofString
  let a := t.Tvar (s "'a")
  { v := nsEmpty
    c := alist_to_ns ([
      (s "Bind", [], [], Texn_num), (s "Chr", [], [], Texn_num),
      (s "Div", [], [], Texn_num), (s "Subscript", [], [], Texn_num),
      (s "False", [], [], Tbool_num), (s "True", [], [], Tbool_num),
      (s "[]", [s "'a"], [], Tlist_num),
      (s "::", [s "'a"], [a, Tlist a], Tlist_num)].reverse)
    t := alist_to_ns ([
      (s "array", [s "'a"], Tarray a), (s "bool", [], Tbool),
      (s "char", [], Tchar), (s "double", [], Tdouble), (s "exn", [], Texn),
      (s "int", [], Tint), (s "list", [s "'a"], Tlist a), (s "ref", [s "'a"], Tref a),
      (s "string", [], Tstring), (s "unit", [], Ttup []),
      (s "vector", [s "'a"], Tvector a), (s "word64", [], Tword64),
      (s "word8", [], Tword8), (s "word8array", [], Tword8array)].reverse) }

/- HOL4: Definition prim_type_ids_def:
  prim_type_ids = set (Tlist_num::Tbool_num::prim_type_nums) -/
def prim_type_ids : pred_set.Set Nat := list.set (Tlist_num :: Tbool_num :: prim_type_nums)

end primTypes
