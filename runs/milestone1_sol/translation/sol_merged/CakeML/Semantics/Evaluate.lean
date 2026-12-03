import CakeML.Semantics.FpSem
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.SemanticPrimitives

namespace evaluate

open ast semanticPrimitives
open «namespace» (nsLookup nsBind nsEmpty nsOptBind nsAppend alist_to_ns nsLift nsSing)

private def limitClock (before after : state σ) : state σ :=
  {after with clock := min after.clock before.clock}

/- HOL4: Definition fix_clock_def:
  fix_clock s (s',res) =
    (s' with clock := if s'.clock ≤ s.clock then s'.clock else s.clock, res) -/
def fix_clock (st : state σ) (out : state σ × α) : state σ × α :=
  (limitClock st out.1, out.2)

/- HOL4: Definition dec_clock_def:
  dec_clock s = (s with clock := s.clock − 1) -/
def dec_clock (st : state σ) : state σ := {st with clock := st.clock - 1}

/- HOL4: Definition skip_ptr_eq_def:
  skip_ptr_eq (k:num) (po:num -> num -> bool) = (0 =+ shift_seq k (po 0)) po -/
def skip_ptr_eq (k : Nat) (p : Nat → Nat → Bool) (epoch i : Nat) : Bool :=
  if epoch = 0 then p 0 (i + k) else p epoch i

/- HOL4: Definition do_eval_res_def:
  do_eval_res vs (s:'ffi state) :
    'ffi state # (v + v sem_env # dec list, v) result =
    case do_eval vs s.eval_state of
    | NONE => (s,Rerr (Rabort Rtype_error))
    | SOME (env1,decs,es1) =>
      case (s.eval_state,vs) of
      | (SOME es,[Env env id; decs_v]) =>
        if FST (s.eval_oracle (es.initialised,es.history,(id,decs_v))) then
          (s with <| eval_state := es1
                   ; ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |>,
           Rval (INR (env1,decs)))
        else
          (s with ptr_eq_oracle :=
             skip_ptr_eq
               (SND (s.eval_oracle (es.initialised,es.history,(id,decs_v)))
                  es.closure s.refs s.ptr_eq_oracle)
               s.ptr_eq_oracle,
           Rval (INL (Conv NONE [Env env id;
                                 Litv (StrLit «Compiler error»)])))
      | _ => (s,Rerr (Rabort Rtype_error)) -/
noncomputable def do_eval_res (vs : List v) (s : state σ) :
    state σ × result (Sum v (sem_env v × List dec)) v :=
  match do_eval vs s.eval_state with
  | none => (s, .Rerr (.Rabort .Rtype_error))
  | some (env₁, ds, es₁) =>
    match s.eval_state, vs with
    | some es, [.Env env id, ds_v] =>
      let (ok, consume) := s.eval_oracle (es.initialised, es.history, (id, ds_v))
      if ok then
        ({s with eval_state := es₁, ptr_eq_oracle := misc.shift_seq 1 s.ptr_eq_oracle},
         .Rval (.inr (env₁, ds)))
      else
        ({s with ptr_eq_oracle := skip_ptr_eq (consume es.closure s.refs s.ptr_eq_oracle) s.ptr_eq_oracle},
         .Rval (.inl (.Conv none [.Env env id, .Litv (.StrLit (mlstring.ofString "Compiler error"))])))
    | _, _ => (s, .Rerr (.Rabort .Rtype_error))

/- HOL4: Definition list_result_def[simp]:
  list_result (Rval v) = Rval [v] ∧
  list_result (Rerr e) = Rerr e -/
def list_result : result α β → result (List α) β
  | .Rval x => .Rval [x]
  | .Rerr e => .Rerr e

/- HOL4: Definition sing_env_def:
  sing_env n v =
    <| v := nsBind n v nsEmpty; c := nsEmpty |> : v sem_env -/
def sing_env (n : varN) (x : v) : sem_env v := ⟨nsBind n x nsEmpty, nsEmpty⟩

private def typeError (s : state σ) : state σ × result α v := (s, .Rerr (.Rabort .Rtype_error))
private def timeout (s : state σ) : state σ × result α v := (s, .Rerr (.Rabort .Rtimeout_error))

namespace Aux

theorem reverseAuxSize [SizeOf α] (xs acc : List α) :
    sizeOf (xs.reverseAux acc) + 1 = sizeOf xs + sizeOf acc := by
  induction xs generalizing acc with
  | nil => simp [List.reverseAux, Nat.add_comm]
  | cons x xs ih =>
    simp only [List.reverseAux, ih, List.cons.sizeOf_spec]
    omega

theorem reverseSize [SizeOf α] (xs : List α) : sizeOf xs.reverse = sizeOf xs := by
  have h := reverseAuxSize xs []
  simp only [List.nil.sizeOf_spec] at h
  change sizeOf (xs.reverseAux []) = sizeOf xs
  omega

theorem listSizePos [SizeOf α] (xs : List α) : 0 < sizeOf xs := by
  cases xs <;> simp <;> omega

theorem clockLe (before after : state σ) : (limitClock before after).clock ≤ before.clock :=
  Nat.min_le_right _ _

theorem decClockLt (st : state σ) (n : Nat) (hle : st.clock ≤ n) (hne : st.clock ≠ 0) :
    (dec_clock st).clock < n := by
  change st.clock - 1 < n
  omega

end Aux

set_option hygiene false in
local macro "clock_decreasing" : tactic =>
  `(tactic| all_goals
      (simp_wf
       simp [Prod.lex_def, limitClock, dec_clock, Aux.reverseSize] <;>
       first
       | omega
       | (left; assumption)
       | (simp [limitClock] at *; omega)
       | (have h := Aux.listSizePos tail; omega)))

/- HOL4: Definition evaluate_def[nocompute]:
  evaluate st env [] = ((st:'ffi state),Rval [])
  ∧
  evaluate st env (e1::e2::es) =
    (case fix_clock st (evaluate st env [e1]) of
       (st',Rval v1) =>
         (case evaluate st' env (e2::es) of
            (st'',Rval vs) => (st'',Rval (HD v1::vs))
          | (st'',Rerr v8) => (st'',Rerr v8))
     | (st',Rerr v10) => (st',Rerr v10))
  ∧
  evaluate st env [Lit l] = (st,Rval [Litv l])
  ∧
  evaluate st env [Raise e] =
    (case evaluate st env [e] of
       (st',Rval v) => (st',Rerr (Rraise (HD v)))
     | (st',Rerr v8) => (st',Rerr v8))
  ∧
  evaluate st env [Handle e pes] =
    (case fix_clock st (evaluate st env [e]) of
       (st',Rval v7) => (st',Rval v7)
     | (st',Rerr (Rraise v)) =>
       if can_pmatch_all env.c st'.refs (MAP FST pes) v then
         evaluate_match st' env v pes v
       else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr (Rabort v12)) => (st',Rerr (Rabort v12)))
  ∧
  evaluate st env [Con cn es] =
    (if do_con_check env.c cn (LENGTH es) then
       case evaluate st env (REVERSE es) of
         (st',Rval vs) =>
           (case build_conv env.c cn (REVERSE vs) of
              NONE => (st',Rerr (Rabort Rtype_error))
            | SOME v => (st',Rval [v]))
       | (st',Rerr v8) => (st',Rerr v8)
     else (st,Rerr (Rabort Rtype_error)))
  ∧
  evaluate st env [Var n] =
    (case nsLookup env.v n of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME v => (st,Rval [v]))
  ∧
  evaluate st env [Fun x e] = (st,Rval [Closure env x e])
  ∧
  evaluate st env [App op es] =
   (case fix_clock st (evaluate st env (REVERSE es)) of
    (st', Rval vs) =>
    if op = Opapp then
        (case do_opapp (REVERSE vs) of
          SOME (env',e) =>
            if st'.clock = 0 then
              (st', Rerr (Rabort Rtimeout_error))
            else
              evaluate (dec_clock st') env'  [e]
        | NONE => (st', Rerr (Rabort Rtype_error))
        )
    else if op = ThunkOp ForceThunk then
        (case dest_thunk (REVERSE vs) st'.refs of
         | BadRef => (st', Rerr (Rabort Rtype_error))
         | NotThunk => (st', Rerr (Rabort Rtype_error))
         | IsThunk Evaluated v => (st', Rval [v])
         | IsThunk NotEvaluated f =>
            (case do_opapp [f; Conv NONE []] of
             | SOME (env',e) =>
                 if st'.clock = 0 then (st', Rerr (Rabort Rtimeout_error)) else
                   (case evaluate (dec_clock st') env' [e] of
                    | (st2, Rval vs2) =>
                        (case update_thunk (REVERSE vs) st2.refs vs2 of
                         | NONE => (st2, Rerr (Rabort Rtype_error))
                         | SOME refs => (st2 with refs := refs, Rval vs2))
                    | (st2, Rerr e) => (st2, Rerr e))
             | NONE => (st', Rerr (Rabort Rtype_error))))
    else if op = Eval then
      (case do_eval_init (REVERSE vs) st'.eval_state of
       | SOME es => (st' with eval_state := SOME es, Rval [Conv NONE []])
       | NONE =>
        (case fix_clock st' (do_eval_res (REVERSE vs) st') of
          (st1, Rval (INL v)) => (st1, Rval [v])
        | (st1, Rval (INR (env1, decs))) =>
            if st1.clock = 0 then
              (st1, Rerr (Rabort Rtimeout_error))
            else
              (case fix_clock (dec_clock st1)
                      (evaluate_decs (dec_clock st1) env1 decs) of
                (st2, Rval env2) => (case declare_env st2.eval_state
                  (extend_dec_env env2 env1) of
                  SOME (x, es2) => (( st2 with<| eval_state :=
                    (reset_env_generation st'.eval_state es2) |>),
                    Rval [Conv NONE [x; Litv (StrLit «»)]])
                | NONE => (st2, Rerr (Rabort Rtype_error)))
              | (st2, Rerr (Rabort a)) => (st2, Rerr (Rabort a))
              | (st2, Rerr e) => (( st2 with<| eval_state :=
                  (reset_env_generation st'.eval_state st2.eval_state) |>), Rerr e))
        | (st1, Rerr e) => (st1, Rerr e)))
    else if op = PtrEq then
       (case REVERSE vs of
          [v1; v2] =>
            (case do_eq v1 v2 of
               Eq_type_error => (st', Rerr (Rabort Rtype_error))
             | Eq_val b =>
                 (st' with ptr_eq_oracle :=
                    (0 =+ shift_seq 1 (st'.ptr_eq_oracle 0)) st'.ptr_eq_oracle,
                  Rval [Boolv (b ∧ st'.ptr_eq_oracle 0 0)]))
        | _ => (st', Rerr (Rabort Rtype_error)))
    else
        (case do_app (st'.refs,st'.ffi) op (REVERSE vs) of
          NONE => (st', Rerr (Rabort Rtype_error))
        | SOME ((refs,ffi),r) =>
            (( st' with<| refs := refs; ffi := ffi |>), list_result r))
    | res => res)
  ∧
  evaluate st env [Log lop e1 e2] =
    (case fix_clock st (evaluate st env [e1]) of
       (st',Rval v1) =>
         (case do_log lop (HD v1) e2 of
            NONE => (st',Rerr (Rabort Rtype_error))
          | SOME (Exp e) => evaluate st' env [e]
          | SOME (Val v) => (st',Rval [v]))
     | (st',Rerr v9) => (st',Rerr v9))
  ∧
  evaluate st env [If e1 e2 e3] =
    (case fix_clock st (evaluate st env [e1]) of
       (st',Rval v) =>
         (case do_if (HD v) e2 e3 of
            NONE => (st',Rerr (Rabort Rtype_error))
          | SOME e => evaluate st' env [e])
     | (st',Rerr v8) => (st',Rerr v8))
  ∧
  evaluate st env [Mat e pes] =
    (case fix_clock st (evaluate st env [e]) of
       (st',Rval v) =>
         if can_pmatch_all env.c st'.refs (MAP FST pes) (HD v) then
           evaluate_match st' env (HD v) pes bind_exn_v
         else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr v8) => (st',Rerr v8))
  ∧
  evaluate st env [Let xo e1 e2] =
    (case fix_clock st (evaluate st env [e1]) of
       (st',Rval v) =>
         evaluate st' (env with v := nsOptBind xo (HD v) env.v) [e2]
     | (st',Rerr v8) => (st',Rerr v8))
  ∧
  evaluate st env [Letrec funs e] =
    (if ALL_DISTINCT (MAP (λ(x,y,z). x) funs) then
       evaluate st (env with v := build_rec_env funs env env.v) [e]
     else (st,Rerr (Rabort Rtype_error)))
  ∧
  evaluate st env [Tannot e t] = evaluate st env [e]
  ∧
  evaluate st env [Lannot e l] = evaluate st env [e]
  ∧
  evaluate st env [Open path e] =
    (case open_dec_env path env of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME opened => evaluate st (extend_dec_env opened env) [e])
  ∧
  evaluate st env [Assert e sa] =
    (case evaluate st env [e] of
       (st',Rval v) =>
         if check_shape env.c sa (HD v) then (st',Rval v)
         else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr err) => (st',Rerr err))
  ∧
  evaluate_match st env v [] err_v = (st,Rerr (Rraise err_v))
  ∧
  evaluate_match st env v ((p,e)::pes) err_v =
    (if ALL_DISTINCT (pat_bindings p) then
       case pmatch env.c st.refs p v [] of
         No_match => evaluate_match st env v pes err_v
       | Match_type_error => (st,Rerr (Rabort Rtype_error))
       | Match env_v' =>
         evaluate st (env with v := nsAppend (alist_to_ns env_v') env.v) [e]
     else (st,Rerr (Rabort Rtype_error)))
  ∧
  evaluate_decs st env [] = (st,Rval <|v := nsEmpty; c := nsEmpty|>)
  ∧
  evaluate_decs st env (d1::d2::ds) =
    (case fix_clock st (evaluate_decs st env [d1]) of
       (st1,Rval env1) =>
         (case evaluate_decs st1 (extend_dec_env env1 env) (d2::ds) of
            (st2,r) => (st2,combine_dec_result env1 r))
     | (st1,Rerr v7) => (st1,Rerr v7))
  ∧
  (* Check constructor applications in their lexical scope, even in bodies
     that this declaration does not evaluate. *)
  evaluate_decs st env [Dlet locs p e] =
    (if ALL_DISTINCT (pat_bindings p) ∧
        check_exp_constructors env.c e
     then
       case evaluate st env [e] of
         (st',Rval v) =>
           (st',
            case pmatch env.c st'.refs p (HD v) [] of
              No_match => Rerr (Rraise bind_exn_v)
            | Match_type_error => Rerr (Rabort Rtype_error)
            | Match new_vals =>
              Rval <|v := alist_to_ns new_vals; c := nsEmpty|>)
       | (st',Rerr err) => (st',Rerr err)
     else (st,Rerr (Rabort Rtype_error)))
  ∧
  evaluate_decs st env [Dletrec locs funs] =
    (st,
     if ALL_DISTINCT (MAP (λ(x,y,z). x) funs) ∧
        EVERY (λ(f,n,e). check_exp_constructors env.c e) funs
     then
       Rval <|v := build_rec_env funs env nsEmpty; c := nsEmpty|>
     else Rerr (Rabort Rtype_error))
  ∧
  evaluate_decs st env [Dtype locs tds] =
    (if EVERY check_dup_ctors tds then
       (st with next_type_stamp := st.next_type_stamp + LENGTH tds,
        Rval <|v := nsEmpty; c := build_tdefs st.next_type_stamp tds|>)
     else (st,Rerr (Rabort Rtype_error)))
  ∧
  evaluate_decs st env [Dtabbrev locs tvs tn t] =
    (st,Rval <|v := nsEmpty; c := nsEmpty|>)
  ∧
  evaluate_decs st env [Denv n] =
    (case declare_env st.eval_state env of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME (x,es') =>
       (st with eval_state := es',Rval <|v := nsSing n x; c := nsEmpty|>))
  ∧
  evaluate_decs st env [Dexn locs cn ts] =
    (st with next_exn_stamp := st.next_exn_stamp + 1,
     Rval
       <|v := nsEmpty;
         c := nsSing cn (LENGTH ts,ExnStamp st.next_exn_stamp)|>)
  ∧
  evaluate_decs st env [Dopen locs path] =
    (case open_dec_env path env of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME opened => (st,Rval opened))
  ∧
  evaluate_decs st env [Dmod mn ds] =
    (case evaluate_decs st env ds of
       (st',r) =>
         (st',
          case r of
            Rval env' =>
              Rval <|v := nsLift mn env'.v; c := nsLift mn env'.c|>
          | Rerr err => Rerr err))
  ∧
  evaluate_decs st env [Dlocal lds ds] =
    case fix_clock st (evaluate_decs st env lds) of
      (st1,Rval env1) => evaluate_decs st1 (extend_dec_env env1 env) ds
    | (st1,Rerr v7) => (st1,Rerr v7) -/
mutual
  noncomputable def evaluate (st : state σ) (env : sem_env v) (es : List exp) :
      state σ × result (List v) v := by
    classical
    exact match es with
    | [] => (st, .Rval [])
    | e₁ :: e₂ :: tail =>
      match evaluate st env [e₁] with
      | (raw, .Rval xs) =>
        let st' := limitClock st raw
        match evaluate st' env (e₂ :: tail) with
        | (out, .Rval ys) => (out, .Rval (list.HD xs :: ys))
        | (out, .Rerr e) => (out, .Rerr e)
      | (raw, .Rerr err) => (limitClock st raw, .Rerr err)
    | [.Lit l] => (st, .Rval [.Litv l])
    | [.Raise e] =>
      match evaluate st env [e] with
      | (st', .Rval xs) => (st', .Rerr (.Rraise (list.HD xs)))
      | (st', .Rerr err) => (st', .Rerr err)
    | [.Handle ex cases] =>
      let (raw, r) := evaluate st env [ex]
      let st' := limitClock st raw
      match r with
      | .Rval xs => (st', .Rval xs)
      | .Rerr (.Rraise x) =>
        if can_pmatch_all env.c st'.refs (cases.map Prod.fst) x then evaluate_match st' env x cases x
        else typeError st'
      | .Rerr (.Rabort err) => (st', .Rerr (.Rabort err))
    | [.Con cn xs] =>
      if do_con_check env.c cn xs.length then
        match evaluate st env xs.reverse with
        | (st', .Rval ys) =>
          match build_conv env.c cn ys.reverse with
          | none => typeError st'
          | some v => (st', .Rval [v])
        | (st', .Rerr err) => (st', .Rerr err)
      else typeError st
    | [.Ident n] =>
      match nsLookup env.v n with
      | none => typeError st
      | some x => (st, .Rval [x])
    | [.Fun x e] => (st, .Rval [.Closure env x e])
    | [.App o xs] =>
      let (raw, r) := evaluate st env xs.reverse
      let st' := limitClock st raw
      match r with
      | .Rerr e => (st', .Rerr e)
      | .Rval ys =>
        let args := ys.reverse
        match o with
        | .Opapp =>
          match do_opapp args with
          | none => typeError st'
          | some (fenv, e) =>
            if hc : st'.clock = 0 then timeout st' else
              have hclock := Aux.decClockLt st' st.clock (Aux.clockLe st raw) hc
              evaluate (dec_clock st') fenv [e]
        | .ThunkOp .ForceThunk =>
          match dest_thunk args st'.refs with
          | .BadRef | .NotThunk => typeError st'
          | .IsThunk .Evaluated x => (st', .Rval [x])
          | .IsThunk .NotEvaluated f =>
            match do_opapp [f, .Conv none []] with
            | none => typeError st'
            | some (fenv, e) =>
              if hc : st'.clock = 0 then timeout st'
              else
                have hclock := Aux.decClockLt st' st.clock (Aux.clockLe st raw) hc
                match evaluate (dec_clock st') fenv [e] with
                | (st₂, .Rval out) =>
                  match update_thunk args st₂.refs out with
                  | none => typeError st₂
                  | some rs => ({st₂ with refs := rs}, .Rval out)
                | (st₂, .Rerr err) => (st₂, .Rerr err)
        | .Eval =>
          match do_eval_init args st'.eval_state with
          | some es => ({st' with eval_state := some es}, .Rval [.Conv none []])
          | none =>
            let (raw₁, r₁) := do_eval_res args st'
            let st₁ := limitClock st' raw₁
            match r₁ with
            | .Rval (.inl x) => (st₁, .Rval [x])
            | .Rval (.inr (env₁, ds)) =>
              if hc : st₁.clock = 0 then timeout st₁
              else
                have hclock := Aux.decClockLt st₁ st.clock
                  (Nat.le_trans (Aux.clockLe st' raw₁) (Aux.clockLe st raw)) hc
                let (raw₂, r₂) := evaluate_decs (dec_clock st₁) env₁ ds
                let st₂ := limitClock (dec_clock st₁) raw₂
                match r₂ with
                | .Rval env₂ =>
                  match declare_env st₂.eval_state (extend_dec_env env₂ env₁) with
                  | none => typeError st₂
                  | some (x, es₂) =>
                    ({st₂ with eval_state := reset_env_generation st'.eval_state es₂},
                     .Rval [.Conv none [x, .Litv (.StrLit (.implode []))]])
                | .Rerr (.Rabort a) => (st₂, .Rerr (.Rabort a))
                | .Rerr err =>
                  ({st₂ with eval_state := reset_env_generation st'.eval_state st₂.eval_state}, .Rerr err)
            | .Rerr err => (st₁, .Rerr err)
        | .PtrEq =>
          match args with
          | [v₁, v₂] =>
            match do_eq v₁ v₂ with
            | .Eq_type_error => typeError st'
            | .Eq_val b =>
              ({st' with ptr_eq_oracle := skip_ptr_eq 1 st'.ptr_eq_oracle},
               .Rval [Boolv (b && st'.ptr_eq_oracle 0 0)])
          | _ => typeError st'
        | _ =>
          match do_app (st'.refs, st'.ffi) o args with
          | none => typeError st'
          | some ((refs, ffi), r) => ({st' with refs := refs, ffi := ffi}, list_result r)
    | [.Log op e₁ e₂] =>
      let (raw, r) := evaluate st env [e₁]
      let st' := limitClock st raw
      match r with
      | .Rerr err => (st', .Rerr err)
      | .Rval vs =>
        if (op = .Andalso ∧ list.HD vs = Boolv true) ∨ (op = .Orelse ∧ list.HD vs = Boolv false) then
          evaluate st' env [e₂]
        else if (op = .Andalso ∧ list.HD vs = Boolv false) ∨ (op = .Orelse ∧ list.HD vs = Boolv true) then
          (st', .Rval [list.HD vs])
        else typeError st'
    | [.If c t f] =>
      let (raw, r) := evaluate st env [c]
      let st' := limitClock st raw
      match r with
      | .Rerr err => (st', .Rerr err)
      | .Rval vs =>
        if list.HD vs = Boolv true then evaluate st' env [t]
        else if list.HD vs = Boolv false then evaluate st' env [f]
        else typeError st'
    | [.Mat e cases] =>
      let (raw, r) := evaluate st env [e]
      let st' := limitClock st raw
      match r with
      | .Rerr err => (st', .Rerr err)
      | .Rval vs =>
        let x := list.HD vs
        if can_pmatch_all env.c st'.refs (cases.map Prod.fst) x then evaluate_match st' env x cases bind_exn_v
        else typeError st'
    | [.Let name e₁ e₂] =>
      let (raw, r) := evaluate st env [e₁]
      let st' := limitClock st raw
      match r with
      | .Rerr err => (st', .Rerr err)
      | .Rval vs => evaluate st' {env with v := nsOptBind name (list.HD vs) env.v} [e₂]
    | [.Letrec fs e] =>
      if (fs.map Prod.fst).Nodup then evaluate st {env with v := build_rec_env fs env env.v} [e]
      else typeError st
    | [.Tannot e _] | [.Lannot e _] => evaluate st env [e]
    | [.Open path e] =>
      match open_dec_env path env with
      | none => typeError st
      | some opened => evaluate st (extend_dec_env opened env) [e]
    | [.Assert e sa] =>
      match evaluate st env [e] with
      | (st', .Rval vs) =>
        if check_shape env.c sa (list.HD vs) then (st', .Rval vs) else typeError st'
      | (st', .Rerr err) => (st', .Rerr err)
  termination_by (st.clock, sizeOf es)
  decreasing_by clock_decreasing

  noncomputable def evaluate_match (st : state σ) (env : sem_env v) (x : v)
      (ps : List (pat × exp)) (err : v) : state σ × result (List v) v := by
    classical
    exact match ps with
    | [] => (st, .Rerr (.Rraise err))
    | (p, e) :: tail =>
      if (pat_bindings p).Nodup then
        match pmatch env.c st.refs p x [] with
        | .No_match => evaluate_match st env x tail err
        | .Match_type_error => typeError st
        | .Match vs => evaluate st {env with v := nsAppend (alist_to_ns vs) env.v} [e]
      else typeError st
  termination_by (st.clock, sizeOf ps)
  decreasing_by clock_decreasing

  noncomputable def evaluate_decs (st : state σ) (env : sem_env v) (ds : List dec) :
      state σ × result (sem_env v) v := by
    classical
    exact match ds with
    | [] => (st, .Rval ⟨nsEmpty, nsEmpty⟩)
    | d₁ :: d₂ :: tail =>
      let (raw, r) := evaluate_decs st env [d₁]
      let st₁ := limitClock st raw
      match r with
      | .Rerr err => (st₁, .Rerr err)
      | .Rval env₁ =>
        let (st₂, r₂) := evaluate_decs st₁ (extend_dec_env env₁ env) (d₂ :: tail)
        (st₂, combine_dec_result env₁ r₂)
    | [.Dlet _ p e] =>
      if (pat_bindings p).Nodup ∧ check_exp_constructors env.c e then
        match evaluate st env [e] with
        | (st', .Rval vs) =>
          match pmatch env.c st'.refs p (list.HD vs) [] with
          | .No_match => (st', .Rerr (.Rraise bind_exn_v))
          | .Match_type_error => typeError st'
          | .Match vals => (st', .Rval ⟨alist_to_ns vals, nsEmpty⟩)
        | (st', .Rerr err) => (st', .Rerr err)
      else typeError st
    | [.Dletrec _ fs] =>
      if (fs.map Prod.fst).Nodup ∧ (∀ f ∈ fs, check_exp_constructors env.c f.2.2)
      then (st, .Rval ⟨build_rec_env fs env nsEmpty, nsEmpty⟩)
      else typeError st
    | [.Dtype _ tds] =>
      if ∀ t ∈ tds, check_dup_ctors t then
        ({st with next_type_stamp := st.next_type_stamp + tds.length},
         .Rval ⟨nsEmpty, build_tdefs st.next_type_stamp tds⟩)
      else typeError st
    | [.Dtabbrev _ _ _ _] => (st, .Rval ⟨nsEmpty, nsEmpty⟩)
    | [.Denv n] =>
      match declare_env st.eval_state env with
      | none => typeError st
      | some (x, es) => ({st with eval_state := es}, .Rval ⟨nsSing n x, nsEmpty⟩)
    | [.Dexn _ cn ts] =>
      ({st with next_exn_stamp := st.next_exn_stamp + 1},
       .Rval ⟨nsEmpty, nsSing cn (ts.length, .ExnStamp st.next_exn_stamp)⟩)
    | [.Dopen _ path] =>
      match open_dec_env path env with
      | none => typeError st
      | some opened => (st, .Rval opened)
    | [.Dmod n ds] =>
      match evaluate_decs st env ds with
      | (st', .Rval inner) => (st', .Rval ⟨nsLift n inner.v, nsLift n inner.c⟩)
      | (st', .Rerr err) => (st', .Rerr err)
    | [.Dlocal localDecs body] =>
      let (raw, r) := evaluate_decs st env localDecs
      let st₁ := limitClock st raw
      match r with
      | .Rval env₁ => evaluate_decs st₁ (extend_dec_env env₁ env) body
      | .Rerr err => (st₁, .Rerr err)
  termination_by (st.clock, sizeOf ds)
  decreasing_by clock_decreasing
end

/- HOL4: fix_clock s x = (s1,res) ==> s1.clock <= s.clock -/
theorem fix_clock_IMP (s : state σ) (s1 : state τ) (x : state τ × α) (res : α) :
    fix_clock (state.clock_fupd (fun _ => s.clock) x.1) x = (s1, res) →
    s1.clock ≤ s.clock := by sorry

/- HOL4: (∀(s1:'ffi state) env e r s2.
     evaluate s1 env e = (s2,r) ⇒ s2.clock ≤ s1.clock) ∧
  (∀(s1:'ffi state) env v p v' r s2.
     evaluate_match s1 env v p v' = (s2,r) ⇒ s2.clock ≤ s1.clock) ∧
  (∀(s1:'ffi state) env ds r s2.
     evaluate_decs s1 env ds = (s2,r) ⇒ s2.clock ≤ s1.clock) -/
theorem evaluate_clock {σ : Type} :
    (∀ (s1 : state σ) env e r s2, evaluate s1 env e = (s2, r) → s2.clock ≤ s1.clock) ∧
    (∀ (s1 : state σ) env x p x' r s2, evaluate_match s1 env x p x' = (s2, r) → s2.clock ≤ s1.clock) ∧
    (∀ (s1 : state σ) env ds r s2, evaluate_decs s1 env ds = (s2, r) → s2.clock ≤ s1.clock) := by sorry

/- HOL4: fix_clock s (do_eval_res vs s) = do_eval_res vs s -/
theorem fix_clock_do_eval_res (s : state σ) (vs : List v) :
    fix_clock s (do_eval_res vs s) = do_eval_res vs s := by sorry

/- HOL4: fix_clock s1 (evaluate s1 env e) = evaluate s1 env e /\
   fix_clock s1 (evaluate_decs s1 env ds) = evaluate_decs s1 env ds -/
theorem fix_clock_evaluate (s1 : state σ) (env : sem_env v) (e : List exp) (ds : List dec) :
    fix_clock s1 (evaluate s1 env e) = evaluate s1 env e ∧
    fix_clock s1 (evaluate_decs s1 env ds) = evaluate_decs s1 env ds := by sorry

/- HOL4: (∀st env. evaluate st env [] = (st,Rval [])) ∧
  (∀st es env e2 e1.
     evaluate st env (e1::e2::es) =
     case evaluate st env [e1] of
       (st',Rval v1) =>
         (case evaluate st' env (e2::es) of
            (st'',Rval vs) => (st'',Rval (HD v1::vs))
          | (st'',Rerr v8) => (st'',Rerr v8))
     | (st',Rerr v10) => (st',Rerr v10)) ∧ (∀st l env. evaluate st env [Lit l] = (st,Rval [Litv l])) ∧
  (∀st env e.
     evaluate st env [Raise e] =
     case evaluate st env [e] of (st',Rval v) => (st',Rerr (Rraise (HD v))) | (st',Rerr v8) => (st',Rerr v8)) ∧
  (∀st pes env e.
     evaluate st env [Handle e pes] =
     case evaluate st env [e] of
       (st',Rval v7) => (st',Rval v7)
     | (st',Rerr (Rraise v)) =>
       if can_pmatch_all env.c st'.refs (MAP FST pes) v then evaluate_match st' env v pes v
       else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr (Rabort v12)) => (st',Rerr (Rabort v12))) ∧
  (∀st es env cn.
     evaluate st env [Con cn es] =
     if do_con_check env.c cn (LENGTH es) then
       case evaluate st env (REVERSE es) of
         (st',Rval vs) =>
           (case build_conv env.c cn (REVERSE vs) of NONE => (st',Rerr (Rabort Rtype_error)) | SOME v => (st',Rval [v]))
       | (st',Rerr v8) => (st',Rerr v8)
     else (st,Rerr (Rabort Rtype_error))) ∧
  (∀st n env.
     evaluate st env [Var n] = case nsLookup env.v n of NONE => (st,Rerr (Rabort Rtype_error)) | SOME v => (st,Rval [v])) ∧
  (∀x st env e. evaluate st env [Fun x e] = (st,Rval [Closure env x e])) ∧
  (∀st op es env.
     evaluate st env [App op es] =
     case evaluate st env (REVERSE es) of
       (st',Rval vs) =>
         if op = Opapp then
           case do_opapp (REVERSE vs) of
             NONE => (st',Rerr (Rabort Rtype_error))
           | SOME (env',e) =>
             if st'.clock = 0 then (st',Rerr (Rabort Rtimeout_error)) else evaluate (dec_clock st') env' [e]
         else if op = ThunkOp ForceThunk then
           case dest_thunk (REVERSE vs) st'.refs of
             BadRef => (st',Rerr (Rabort Rtype_error))
           | NotThunk => (st',Rerr (Rabort Rtype_error))
           | IsThunk Evaluated v => (st',Rval [v])
           | IsThunk NotEvaluated v =>
             case do_opapp [v; Conv NONE []] of
               NONE => (st',Rerr (Rabort Rtype_error))
             | SOME (env',e) =>
               if st'.clock = 0 then (st',Rerr (Rabort Rtimeout_error))
               else
                 case evaluate (dec_clock st') env' [e] of
                   (st2,Rval vs2) =>
                     (case update_thunk (REVERSE vs) st2.refs vs2 of
                        NONE => (st2,Rerr (Rabort Rtype_error))
                      | SOME refs => (st2 with refs := refs,Rval vs2))
                 | (st2,Rerr e) => (st2,Rerr e)
         else if op = Eval then
           case do_eval_init (REVERSE vs) st'.eval_state of
             NONE =>
               (case do_eval_res (REVERSE vs) st' of
                  (st1,Rval (INL v)) => (st1,Rval [v])
                | (st1,Rval (INR (env1,decs))) =>
                  if st1.clock = 0 then (st1,Rerr (Rabort Rtimeout_error))
                  else
                    (case evaluate_decs (dec_clock st1) env1 decs of
                       (st2,Rval env2) =>
                         (case declare_env st2.eval_state (env2 +++ env1) of
                            NONE => (st2,Rerr (Rabort Rtype_error))
                          | SOME (x,es2) =>
                            (st2 with eval_state := reset_env_generation st'.eval_state es2,
                             Rval [Conv NONE [x; Litv (StrLit «»)]]))
                     | (st2,Rerr (Rraise v7)) =>
                       (st2 with eval_state := reset_env_generation st'.eval_state st2.eval_state,Rerr (Rraise v7))
                     | (st2,Rerr (Rabort a)) => (st2,Rerr (Rabort a)))
                | (st1,Rerr e) => (st1,Rerr e))
           | SOME es' => (st' with eval_state := SOME es',Rval [Conv NONE []])
         else if op = PtrEq then
           case REVERSE vs of
             [] => (st',Rerr (Rabort Rtype_error))
           | [v1] => (st',Rerr (Rabort Rtype_error))
           | [v1; v2] =>
             (case do_eq v1 v2 of
                Eq_val b =>
                  (st' with ptr_eq_oracle := st'.ptr_eq_oracle⦇0 ↦ shift_seq 1 (st'.ptr_eq_oracle 0)⦈,
                   Rval [Boolv (b ∧ st'.ptr_eq_oracle 0 0)])
              | Eq_type_error => (st',Rerr (Rabort Rtype_error)))
           | v1::v2::v12::v13 => (st',Rerr (Rabort Rtype_error))
         else
           (case do_app (st'.refs,st'.ffi) op (REVERSE vs) of
              NONE => (st',Rerr (Rabort Rtype_error))
            | SOME ((refs,ffi),r) => (st' with <|refs := refs; ffi := ffi|>,list_result r))
     | (st',Rerr v17) => (st',Rerr v17)) ∧
  (∀st lop env e2 e1.
     evaluate st env [Log lop e1 e2] =
     case evaluate st env [e1] of
       (st',Rval v1) =>
         (case do_log lop (HD v1) e2 of
            NONE => (st',Rerr (Rabort Rtype_error))
          | SOME (Exp e) => evaluate st' env [e]
          | SOME (Val v) => (st',Rval [v]))
     | (st',Rerr v9) => (st',Rerr v9)) ∧
  (∀st env e3 e2 e1.
     evaluate st env [If e1 e2 e3] =
     case evaluate st env [e1] of
       (st',Rval v) =>
         (case do_if (HD v) e2 e3 of NONE => (st',Rerr (Rabort Rtype_error)) | SOME e => evaluate st' env [e])
     | (st',Rerr v8) => (st',Rerr v8)) ∧
  (∀st pes env e.
     evaluate st env [Mat e pes] =
     case evaluate st env [e] of
       (st',Rval v) =>
         if can_pmatch_all env.c st'.refs (MAP FST pes) (HD v) then evaluate_match st' env (HD v) pes bind_exn_v
         else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr v8) => (st',Rerr v8)) ∧
  (∀xo st env e2 e1.
     evaluate st env [Let xo e1 e2] =
     case evaluate st env [e1] of
       (st',Rval v) => evaluate st' (env with v := nsOptBind xo (HD v) env.v) [e2]
     | (st',Rerr v8) => (st',Rerr v8)) ∧
  (∀st funs env e.
     evaluate st env [Letrec funs e] =
     if ALL_DISTINCT (MAP (λ(x,y,z). x) funs) then evaluate st (env with v := build_rec_env funs env env.v) [e]
     else (st,Rerr (Rabort Rtype_error))) ∧ (∀t st env e. evaluate st env [Tannot e t] = evaluate st env [e]) ∧
  (∀st l env e. evaluate st env [Lannot e l] = evaluate st env [e]) ∧
  (∀st path env e.
     evaluate st env [Open path e] =
     case open_dec_env path env of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME opened => evaluate st (opened +++ env) [e]) ∧
  (∀st sa env e.
     evaluate st env [Assert e sa] =
     case evaluate st env [e] of
       (st',Rval v) => if check_shape env.c sa (HD v) then (st',Rval v) else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr err) => (st',Rerr err)) ∧
  (∀v st err_v env. evaluate_match st env v [] err_v = (st,Rerr (Rraise err_v))) ∧
  (∀v st pes p err_v env e.
     evaluate_match st env v ((p,e)::pes) err_v =
     if ALL_DISTINCT (pat_bindings p) then
       case pmatch env.c st.refs p v [] of
         No_match => evaluate_match st env v pes err_v
       | Match_type_error => (st,Rerr (Rabort Rtype_error))
       | Match env_v' => evaluate st (env with v := nsAppend (alist_to_ns env_v') env.v) [e]
     else (st,Rerr (Rabort Rtype_error))) ∧
  (∀st env. evaluate_decs st env [] = (st,Rval <|v := nsEmpty; c := nsEmpty|>)) ∧
  (∀st env ds d2 d1.
     evaluate_decs st env (d1::d2::ds) =
     case evaluate_decs st env [d1] of
       (st1,Rval env1) => (case evaluate_decs st1 (env1 +++ env) (d2::ds) of (st2,r) => (st2,combine_dec_result env1 r))
     | (st1,Rerr v7) => (st1,Rerr v7)) ∧
  (∀st p locs env e.
     evaluate_decs st env [Dlet locs p e] =
     if ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e then
       case evaluate st env [e] of
         (st',Rval v) =>
           (st',
            case pmatch env.c st'.refs p (HD v) [] of
              No_match => Rerr (Rraise bind_exn_v)
            | Match_type_error => Rerr (Rabort Rtype_error)
            | Match new_vals => Rval <|v := alist_to_ns new_vals; c := nsEmpty|>)
       | (st',Rerr err) => (st',Rerr err)
     else (st,Rerr (Rabort Rtype_error))) ∧
  (∀st locs funs env.
     evaluate_decs st env [Dletrec locs funs] =
     (st,
      if ALL_DISTINCT (MAP (λ(x,y,z). x) funs) ∧ EVERY (λ(f,n,e). check_exp_constructors env.c e) funs then
        Rval <|v := build_rec_env funs env nsEmpty; c := nsEmpty|>
      else Rerr (Rabort Rtype_error))) ∧
  (∀tds st locs env.
     evaluate_decs st env [Dtype locs tds] =
     if EVERY check_dup_ctors tds then
       (st with next_type_stamp := st.next_type_stamp + LENGTH tds,
        Rval <|v := nsEmpty; c := build_tdefs st.next_type_stamp tds|>)
     else (st,Rerr (Rabort Rtype_error))) ∧
  (∀tvs tn t st locs env. evaluate_decs st env [Dtabbrev locs tvs tn t] = (st,Rval <|v := nsEmpty; c := nsEmpty|>)) ∧
  (∀st n env.
     evaluate_decs st env [Denv n] =
     case declare_env st.eval_state env of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME (x,es') => (st with eval_state := es',Rval <|v := nsSing n x; c := nsEmpty|>)) ∧
  (∀ts st locs env cn.
     evaluate_decs st env [Dexn locs cn ts] =
     (st with next_exn_stamp := st.next_exn_stamp + 1,
      Rval <|v := nsEmpty; c := nsSing cn (LENGTH ts,ExnStamp st.next_exn_stamp)|>)) ∧
  (∀st path locs env.
     evaluate_decs st env [Dopen locs path] =
     case open_dec_env path env of NONE => (st,Rerr (Rabort Rtype_error)) | SOME opened => (st,Rval opened)) ∧
  (∀st mn env ds.
     evaluate_decs st env [Dmod mn ds] =
     case evaluate_decs st env ds of
       (st',r) =>
         (st',case r of Rval env' => Rval <|v := nsLift mn env'.v; c := nsLift mn env'.c|> | Rerr err => Rerr err)) ∧
  ∀st lds env ds.
    evaluate_decs st env [Dlocal lds ds] =
    case evaluate_decs st env lds of
      (st1,Rval env1) => evaluate_decs st1 (env1 +++ env) ds
    | (st1,Rerr v7) => (st1,Rerr v7) -/
theorem full_evaluate_def {σ : Type} : (by
  classical
  exact
    (∀ (st : state σ) env, evaluate st env [] = (st, result.Rval [])) ∧
    (∀ (st : state σ) es env e2 e1,
      evaluate st env (e1 :: e2 :: es) =
        match evaluate st env [e1] with
        | (st', result.Rval v1) =>
          match evaluate st' env (e2 :: es) with
          | (st'', result.Rval vs) => (st'', result.Rval (list.HD v1 :: vs))
          | (st'', result.Rerr err) => (st'', result.Rerr err)
        | (st', result.Rerr err) => (st', result.Rerr err)) ∧
    (∀ (st : state σ) l env, evaluate st env [.Lit l] = (st, result.Rval [.Litv l])) ∧
    (∀ (st : state σ) env e,
      evaluate st env [.Raise e] =
        match evaluate st env [e] with
        | (st', result.Rval vs) => (st', result.Rerr (error_result.Rraise (list.HD vs)))
        | (st', result.Rerr err) => (st', result.Rerr err)) ∧
    (∀ (st : state σ) pes env e,
      evaluate st env [.Handle e pes] =
        match evaluate st env [e] with
        | (st', result.Rval vs) => (st', result.Rval vs)
        | (st', result.Rerr (error_result.Rraise x)) =>
          if can_pmatch_all env.c st'.refs (pes.map Prod.fst) x then evaluate_match st' env x pes x
          else (st', result.Rerr (error_result.Rabort abort.Rtype_error))
        | (st', result.Rerr (error_result.Rabort a)) => (st', result.Rerr (error_result.Rabort a))) ∧
    (∀ (st : state σ) es env cn,
      evaluate st env [.Con cn es] =
        if do_con_check env.c cn es.length then
          match evaluate st env es.reverse with
          | (st', result.Rval vs) =>
            match build_conv env.c cn vs.reverse with
            | none => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
            | some x => (st', result.Rval [x])
          | (st', result.Rerr err) => (st', result.Rerr err)
        else (st, result.Rerr (error_result.Rabort abort.Rtype_error))) ∧
    (∀ (st : state σ) n env,
      evaluate st env [.Ident n] =
        match nsLookup env.v n with
        | none => (st, result.Rerr (error_result.Rabort abort.Rtype_error))
        | some x => (st, result.Rval [x])) ∧
    (∀ (x : varN) (st : state σ) env e, evaluate st env [.Fun x e] = (st, result.Rval [.Closure env x e])) ∧
    (∀ (st : state σ) o es env,
      evaluate st env [.App o es] =
        match evaluate st env es.reverse with
        | (st', result.Rval vs) =>
          if o = ast.op.Opapp then
            match do_opapp vs.reverse with
            | none => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
            | some (env', e) =>
              if st'.clock = 0 then (st', result.Rerr (error_result.Rabort abort.Rtimeout_error))
              else evaluate (dec_clock st') env' [e]
          else if o = ast.op.ThunkOp ast.thunk_op.ForceThunk then
            match dest_thunk vs.reverse st'.refs with
            | .BadRef => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
            | .NotThunk => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
            | .IsThunk .Evaluated x => (st', result.Rval [x])
            | .IsThunk .NotEvaluated x =>
              match do_opapp [x, .Conv none []] with
              | none => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
              | some (env', e) =>
                if st'.clock = 0 then (st', result.Rerr (error_result.Rabort abort.Rtimeout_error))
                else
                  match evaluate (dec_clock st') env' [e] with
                  | (st2, result.Rval vs2) =>
                    match update_thunk vs.reverse st2.refs vs2 with
                    | none => (st2, result.Rerr (error_result.Rabort abort.Rtype_error))
                    | some refs => ({st2 with refs := refs}, result.Rval vs2)
                  | (st2, result.Rerr err) => (st2, result.Rerr err)
          else if o = ast.op.Eval then
            match do_eval_init vs.reverse st'.eval_state with
            | none =>
              match do_eval_res vs.reverse st' with
              | (st1, result.Rval (.inl x)) => (st1, result.Rval [x])
              | (st1, result.Rval (.inr (env1, decs))) =>
                if st1.clock = 0 then (st1, result.Rerr (error_result.Rabort abort.Rtimeout_error))
                else
                  match evaluate_decs (dec_clock st1) env1 decs with
                  | (st2, result.Rval env2) =>
                    match declare_env st2.eval_state (extend_dec_env env2 env1) with
                    | none => (st2, result.Rerr (error_result.Rabort abort.Rtype_error))
                    | some (x, es2) =>
                      ({st2 with eval_state := reset_env_generation st'.eval_state es2},
                       result.Rval [.Conv none [x, .Litv (.StrLit (mlstring.ofString ""))]])
                  | (st2, result.Rerr (error_result.Rraise x)) =>
                    ({st2 with eval_state := reset_env_generation st'.eval_state st2.eval_state}, result.Rerr (error_result.Rraise x))
                  | (st2, result.Rerr (error_result.Rabort a)) => (st2, result.Rerr (error_result.Rabort a))
              | (st1, result.Rerr err) => (st1, result.Rerr err)
            | some es' => ({st' with eval_state := some es'}, result.Rval [.Conv none []])
          else if o = ast.op.PtrEq then
            match vs.reverse with
            | [] | [_] => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
            | [v1, v2] =>
              match do_eq v1 v2 with
              | .Eq_val b =>
                ({st' with ptr_eq_oracle := skip_ptr_eq 1 st'.ptr_eq_oracle},
                 result.Rval [Boolv (b && st'.ptr_eq_oracle 0 0)])
              | .Eq_type_error => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
            | _ :: _ :: _ :: _ => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
          else
            match do_app (st'.refs, st'.ffi) o vs.reverse with
            | none => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
            | some ((refs, f), r) => ({st' with refs := refs, ffi := f}, list_result r)
        | (st', result.Rerr err) => (st', result.Rerr err)) ∧
    (∀ (st : state σ) lop env e2 e1,
      evaluate st env [.Log lop e1 e2] =
        match evaluate st env [e1] with
        | (st', result.Rval v1) =>
          match do_log lop (list.HD v1) e2 with
          | none => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
          | some (.Exp e) => evaluate st' env [e]
          | some (.Val x) => (st', result.Rval [x])
        | (st', result.Rerr err) => (st', result.Rerr err)) ∧
    (∀ (st : state σ) env e3 e2 e1,
      evaluate st env [.If e1 e2 e3] =
        match evaluate st env [e1] with
        | (st', result.Rval vs) =>
          match do_if (list.HD vs) e2 e3 with
          | none => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
          | some e => evaluate st' env [e]
        | (st', result.Rerr err) => (st', result.Rerr err)) ∧
    (∀ (st : state σ) pes env e,
      evaluate st env [.Mat e pes] =
        match evaluate st env [e] with
        | (st', result.Rval vs) =>
          if can_pmatch_all env.c st'.refs (pes.map Prod.fst) (list.HD vs) then
            evaluate_match st' env (list.HD vs) pes bind_exn_v
          else (st', result.Rerr (error_result.Rabort abort.Rtype_error))
        | (st', result.Rerr err) => (st', result.Rerr err)) ∧
    (∀ (xo : Option varN) (st : state σ) env e2 e1,
      evaluate st env [.Let xo e1 e2] =
        match evaluate st env [e1] with
        | (st', result.Rval vs) => evaluate st' {env with v := nsOptBind xo (list.HD vs) env.v} [e2]
        | (st', result.Rerr err) => (st', result.Rerr err)) ∧
    (∀ (st : state σ) funs env e,
      evaluate st env [.Letrec funs e] =
        if (funs.map Prod.fst).Nodup then evaluate st {env with v := build_rec_env funs env env.v} [e]
        else (st, result.Rerr (error_result.Rabort abort.Rtype_error))) ∧
    (∀ (ty : ast_t) (st : state σ) env e, evaluate st env [.Tannot e ty] = evaluate st env [e]) ∧
    (∀ (st : state σ) l env e, evaluate st env [.Lannot e l] = evaluate st env [e]) ∧
    (∀ (st : state σ) path env e,
      evaluate st env [.Open path e] =
        match open_dec_env path env with
        | none => (st, result.Rerr (error_result.Rabort abort.Rtype_error))
        | some opened => evaluate st (extend_dec_env opened env) [e]) ∧
    (∀ (st : state σ) sa env e,
      evaluate st env [.Assert e sa] =
        match evaluate st env [e] with
        | (st', result.Rval vs) => if check_shape env.c sa (list.HD vs) then (st', result.Rval vs)
          else (st', result.Rerr (error_result.Rabort abort.Rtype_error))
        | (st', result.Rerr err) => (st', result.Rerr err)) ∧
    (∀ (x : v) (st : state σ) err_v env, evaluate_match st env x [] err_v = (st, result.Rerr (error_result.Rraise err_v))) ∧
    (∀ (x : v) (st : state σ) pes p err_v env e,
      evaluate_match st env x ((p, e) :: pes) err_v =
      if (pat_bindings p).Nodup then
        match pmatch env.c st.refs p x [] with
        | .No_match => evaluate_match st env x pes err_v
        | .Match_type_error => (st, result.Rerr (error_result.Rabort abort.Rtype_error))
        | .Match env_v' => evaluate st {env with v := nsAppend (alist_to_ns env_v') env.v} [e]
      else (st, result.Rerr (error_result.Rabort abort.Rtype_error))) ∧
    (∀ (st : state σ) env, evaluate_decs st env [] = (st, result.Rval ⟨nsEmpty, nsEmpty⟩)) ∧
    (∀ (st : state σ) env ds d2 d1,
      evaluate_decs st env (d1 :: d2 :: ds) =
      match evaluate_decs st env [d1] with
      | (st1, result.Rval env1) =>
        match evaluate_decs st1 (extend_dec_env env1 env) (d2 :: ds) with
        | (st2, r) => (st2, combine_dec_result env1 r)
      | (st1, result.Rerr err) => (st1, result.Rerr err)) ∧
    (∀ (st : state σ) p locs env e,
      evaluate_decs st env [.Dlet locs p e] =
      if (pat_bindings p).Nodup ∧ check_exp_constructors env.c e then
        match evaluate st env [e] with
        | (st', result.Rval vs) =>
          (st', match pmatch env.c st'.refs p (list.HD vs) [] with
            | .No_match => result.Rerr (error_result.Rraise bind_exn_v)
            | .Match_type_error => result.Rerr (error_result.Rabort abort.Rtype_error)
            | .Match new_vals => result.Rval ⟨alist_to_ns new_vals, nsEmpty⟩)
        | (st', result.Rerr err) => (st', result.Rerr err)
      else (st, result.Rerr (error_result.Rabort abort.Rtype_error))) ∧
    (∀ (st : state σ) locs funs env,
      evaluate_decs st env [.Dletrec locs funs] =
      (st, if (funs.map Prod.fst).Nodup ∧ list.EVERY (fun (_, _, e) => check_exp_constructors env.c e) funs then
        result.Rval ⟨build_rec_env funs env nsEmpty, nsEmpty⟩ else result.Rerr (error_result.Rabort abort.Rtype_error))) ∧
    (∀ (tds : type_def) (st : state σ) locs env,
      evaluate_decs st env [.Dtype locs tds] =
      if list.EVERY check_dup_ctors tds then
        ({st with next_type_stamp := st.next_type_stamp + tds.length},
          result.Rval ⟨nsEmpty, build_tdefs st.next_type_stamp tds⟩)
      else (st, result.Rerr (error_result.Rabort abort.Rtype_error))) ∧
    (∀ (tvs : List tvarN) (tn : typeN) (ty : ast_t) (st : state σ) locs env,
      evaluate_decs st env [.Dtabbrev locs tvs tn ty] = (st, result.Rval ⟨nsEmpty, nsEmpty⟩)) ∧
    (∀ (st : state σ) n env,
      evaluate_decs st env [.Denv n] =
      match declare_env st.eval_state env with
      | none => (st, result.Rerr (error_result.Rabort abort.Rtype_error))
      | some (x, es') => ({st with eval_state := es'}, result.Rval ⟨nsSing n x, nsEmpty⟩)) ∧
    (∀ (ts : List ast_t) (st : state σ) locs env cn,
      evaluate_decs st env [.Dexn locs cn ts] =
      ({st with next_exn_stamp := st.next_exn_stamp + 1},
        result.Rval ⟨nsEmpty, nsSing cn (ts.length, .ExnStamp st.next_exn_stamp)⟩)) ∧
    (∀ (st : state σ) path locs env,
      evaluate_decs st env [.Dopen locs path] =
      match open_dec_env path env with
      | none => (st, result.Rerr (error_result.Rabort abort.Rtype_error))
      | some opened => (st, result.Rval opened)) ∧
    (∀ (st : state σ) mn env ds,
      evaluate_decs st env [.Dmod mn ds] =
      match evaluate_decs st env ds with
      | (st', r) => (st', match r with
        | result.Rval env' => result.Rval ⟨nsLift mn env'.v, nsLift mn env'.c⟩
        | result.Rerr err => result.Rerr err)) ∧
    ∀ (st : state σ) lds env ds,
      evaluate_decs st env [.Dlocal lds ds] =
      match evaluate_decs st env lds with
      | (st1, result.Rval env1) => evaluate_decs st1 (extend_dec_env env1 env) ds
      | (st1, result.Rerr err) => (st1, result.Rerr err)) := by sorry

/- HOL4: ∀P0 P1 P2.
    (∀st env. P0 st env []) ∧
    (∀st env e1 e2 es.
       (∀st' v3 v1. evaluate st env [e1] = (st',v3) ∧ v3 = Rval v1 ⇒ P0 st' env (e2::es)) ∧ P0 st env [e1] ⇒
       P0 st env (e1::e2::es)) ∧ (∀st env l. P0 st env [Lit l]) ∧ (∀st env e. P0 st env [e] ⇒ P0 st env [Raise e]) ∧
    (∀st env e pes.
       (∀st' v2 v4 v.
          evaluate st env [e] = (st',v2) ∧ v2 = Rerr v4 ∧ v4 = Rraise v ∧ can_pmatch_all env.c st'.refs (MAP FST pes) v ⇒
          P1 st' env v pes v) ∧ P0 st env [e] ⇒
       P0 st env [Handle e pes]) ∧
    (∀st env cn es. (do_con_check env.c cn (LENGTH es) ⇒ P0 st env (REVERSE es)) ⇒ P0 st env [Con cn es]) ∧
    (∀st env n. P0 st env [Var n]) ∧ (∀st env x e. P0 st env [Fun x e]) ∧
    (∀st env op es.
       (∀st' v11 vs v env' e.
          evaluate st env (REVERSE es) = (st',v11) ∧ v11 = Rval vs ∧ op = Opapp ∧ do_opapp (REVERSE vs) = SOME v ∧
          v = (env',e) ∧ st'.clock ≠ 0 ⇒
          P0 (dec_clock st') env' [e]) ∧
       (∀st' v11 vs st1 v3 v5 v9 env1 decs.
          evaluate st env (REVERSE es) = (st',v11) ∧ v11 = Rval vs ∧ op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op = Eval ∧
          do_eval_init (REVERSE vs) st'.eval_state = NONE ∧ do_eval_res (REVERSE vs) st' = (st1,v3) ∧ v3 = Rval v5 ∧
          v5 = INR v9 ∧ v9 = (env1,decs) ∧ st1.clock ≠ 0 ⇒
          P2 (dec_clock st1) env1 decs) ∧
       (∀st' v11 vs v2 v v' env' e.
          evaluate st env (REVERSE es) = (st',v11) ∧ v11 = Rval vs ∧ op ≠ Opapp ∧ op = ThunkOp ForceThunk ∧
          dest_thunk (REVERSE vs) st'.refs = IsThunk v2 v ∧ v2 = NotEvaluated ∧ do_opapp [v; Conv NONE []] = SOME v' ∧
          v' = (env',e) ∧ st'.clock ≠ 0 ⇒
          P0 (dec_clock st') env' [e]) ∧ P0 st env (REVERSE es) ⇒
       P0 st env [App op es]) ∧
    (∀st env lop e1 e2.
       (∀st' v3 v1 v1' e.
          evaluate st env [e1] = (st',v3) ∧ v3 = Rval v1 ∧ do_log lop (HD v1) e2 = SOME v1' ∧ v1' = Exp e ⇒
          P0 st' env [e]) ∧ P0 st env [e1] ⇒
       P0 st env [Log lop e1 e2]) ∧
    (∀st env e1 e2 e3.
       (∀st' v2 v e. evaluate st env [e1] = (st',v2) ∧ v2 = Rval v ∧ do_if (HD v) e2 e3 = SOME e ⇒ P0 st' env [e]) ∧
       P0 st env [e1] ⇒
       P0 st env [If e1 e2 e3]) ∧
    (∀st env e pes.
       (∀st' v2 v.
          evaluate st env [e] = (st',v2) ∧ v2 = Rval v ∧ can_pmatch_all env.c st'.refs (MAP FST pes) (HD v) ⇒
          P1 st' env (HD v) pes bind_exn_v) ∧ P0 st env [e] ⇒
       P0 st env [Mat e pes]) ∧
    (∀st env xo e1 e2.
       (∀st' v2 v. evaluate st env [e1] = (st',v2) ∧ v2 = Rval v ⇒ P0 st' (env with v := nsOptBind xo (HD v) env.v) [e2]) ∧
       P0 st env [e1] ⇒
       P0 st env [Let xo e1 e2]) ∧
    (∀st env funs e.
       (ALL_DISTINCT (MAP (λ(x,y,z). x) funs) ⇒ P0 st (env with v := build_rec_env funs env env.v) [e]) ⇒
       P0 st env [Letrec funs e]) ∧ (∀st env e t. P0 st env [e] ⇒ P0 st env [Tannot e t]) ∧
    (∀st env e l. P0 st env [e] ⇒ P0 st env [Lannot e l]) ∧
    (∀st env path e.
       (∀opened. open_dec_env path env = SOME opened ⇒ P0 st (opened +++ env) [e]) ⇒ P0 st env [Open path e]) ∧
    (∀st env e sa. P0 st env [e] ⇒ P0 st env [Assert e sa]) ∧ (∀st env v err_v. P1 st env v [] err_v) ∧
    (∀st env v p e pes err_v.
       (∀env_v'.
          ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = Match env_v' ⇒
          P0 st (env with v := nsAppend (alist_to_ns env_v') env.v) [e]) ∧
       (ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = No_match ⇒ P1 st env v pes err_v) ⇒
       P1 st env v ((p,e)::pes) err_v) ∧ (∀st env. P2 st env []) ∧
    (∀st env d1 d2 ds.
       (∀st1 v1 env1. evaluate_decs st env [d1] = (st1,v1) ∧ v1 = Rval env1 ⇒ P2 st1 (env1 +++ env) (d2::ds)) ∧
       P2 st env [d1] ⇒
       P2 st env (d1::d2::ds)) ∧
    (∀st env locs p e.
       (ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e ⇒ P0 st env [e]) ⇒ P2 st env [Dlet locs p e]) ∧
    (∀st env locs funs. P2 st env [Dletrec locs funs]) ∧ (∀st env locs tds. P2 st env [Dtype locs tds]) ∧
    (∀st env locs tvs tn t. P2 st env [Dtabbrev locs tvs tn t]) ∧ (∀st env n. P2 st env [Denv n]) ∧
    (∀st env locs cn ts. P2 st env [Dexn locs cn ts]) ∧ (∀st env locs path. P2 st env [Dopen locs path]) ∧
    (∀st env mn ds. P2 st env ds ⇒ P2 st env [Dmod mn ds]) ∧
    (∀st env lds ds.
       (∀st1 v1 env1. evaluate_decs st env lds = (st1,v1) ∧ v1 = Rval env1 ⇒ P2 st1 (env1 +++ env) ds) ∧ P2 st env lds ⇒
       P2 st env [Dlocal lds ds]) ⇒
    (∀v0 v1 v2. P0 v0 v1 v2) ∧ (∀v0 v1 v2 v3 v4. P1 v0 v1 v2 v3 v4) ∧ ∀v0 v1 v2. P2 v0 v1 v2 -/
theorem full_evaluate_ind {σ : Type} (P1 : state σ → sem_env v → List exp → Prop)
    (P2 : state σ → sem_env v → v → List (pat × exp) → v → Prop)
    (P3 : state σ → sem_env v → List dec → Prop) :
    (∀ st env, P1 st env []) ∧
    (∀ st env e1 e2 es,
      (∀ st' r v1, evaluate st env [e1] = (st', r) ∧ r = .Rval v1 →
        P1 st' env (e2 :: es)) ∧ P1 st env [e1] → P1 st env (e1 :: e2 :: es)) ∧
    (∀ st env l, P1 st env [.Lit l]) ∧
    (∀ st env e, P1 st env [e] → P1 st env [.Raise e]) ∧
    (∀ st env e pes,
      (∀ st' r err x, evaluate st env [e] = (st', r) ∧ r = .Rerr err ∧ err = .Rraise x ∧
        can_pmatch_all env.c st'.refs (pes.map Prod.fst) x → P2 st' env x pes x) ∧
        P1 st env [e] → P1 st env [.Handle e pes]) ∧
    (∀ st env cn es, (do_con_check env.c cn es.length → P1 st env es.reverse) → P1 st env [.Con cn es]) ∧
    (∀ st env n, P1 st env [.Ident n]) ∧
    (∀ st env x e, P1 st env [.Fun x e]) ∧
    (∀ st env o es,
      (∀ st' r vs p env' e,
        evaluate st env es.reverse = (st', r) ∧ r = .Rval vs ∧ o = .Opapp ∧
        do_opapp vs.reverse = some p ∧ p = (env', e) ∧
        st'.clock ≠ 0 → P1 (dec_clock st') env' [e]) ∧
      (∀ st' r vs st1 r1 sum p env1 decs,
        evaluate st env es.reverse = (st', r) ∧ r = .Rval vs ∧
        o ≠ .Opapp ∧ o ≠ .ThunkOp .ForceThunk ∧ o = .Eval ∧
        do_eval_init vs.reverse st'.eval_state = none ∧ do_eval_res vs.reverse st' = (st1, r1) ∧
        r1 = .Rval sum ∧ sum = .inr p ∧ p = (env1, decs) ∧ st1.clock ≠ 0 →
        P3 (dec_clock st1) env1 decs) ∧
      (∀ st' r vs mode x p env' e,
        evaluate st env es.reverse = (st', r) ∧ r = .Rval vs ∧ o ≠ .Opapp ∧ o = .ThunkOp .ForceThunk ∧
        dest_thunk vs.reverse st'.refs = .IsThunk mode x ∧ mode = .NotEvaluated ∧
        do_opapp [x, .Conv none []] = some p ∧ p = (env', e) ∧
        st'.clock ≠ 0 → P1 (dec_clock st') env' [e]) ∧ P1 st env es.reverse →
      P1 st env [.App o es]) ∧
    (∀ st env lop e1 e2,
      (∀ st' r v1 v1' e, evaluate st env [e1] = (st', r) ∧ r = .Rval v1 ∧
        do_log lop (list.HD v1) e2 = some v1' ∧ v1' = .Exp e → P1 st' env [e]) ∧
      P1 st env [e1] → P1 st env [.Log lop e1 e2]) ∧
    (∀ st env e1 e2 e3,
      (∀ st' r vs e, evaluate st env [e1] = (st', r) ∧ r = .Rval vs ∧
        do_if (list.HD vs) e2 e3 = some e → P1 st' env [e]) ∧
      P1 st env [e1] → P1 st env [.If e1 e2 e3]) ∧
    (∀ st env e pes,
      (∀ st' r vs, evaluate st env [e] = (st', r) ∧ r = .Rval vs ∧
        can_pmatch_all env.c st'.refs (pes.map Prod.fst) (list.HD vs) →
        P2 st' env (list.HD vs) pes bind_exn_v) ∧
      P1 st env [e] → P1 st env [.Mat e pes]) ∧
    (∀ st env xo e1 e2,
      (∀ st' r vs, evaluate st env [e1] = (st', r) ∧ r = .Rval vs →
        P1 st' {env with v := nsOptBind xo (list.HD vs) env.v} [e2]) ∧
      P1 st env [e1] → P1 st env [.Let xo e1 e2]) ∧
    (∀ st env funs e,
      ((funs.map Prod.fst).Nodup → P1 st {env with v := build_rec_env funs env env.v} [e]) →
      P1 st env [.Letrec funs e]) ∧
    (∀ st env e ty, P1 st env [e] → P1 st env [.Tannot e ty]) ∧
    (∀ st env e l, P1 st env [e] → P1 st env [.Lannot e l]) ∧
    (∀ st env path e,
      (∀ opened, open_dec_env path env = some opened → P1 st (extend_dec_env opened env) [e]) →
      P1 st env [.Open path e]) ∧
    (∀ st env e sa, P1 st env [e] → P1 st env [.Assert e sa]) ∧
    (∀ st env x err_v, P2 st env x [] err_v) ∧
    (∀ st env x p e pes err_v,
      (∀ env_v', (pat_bindings p).Nodup ∧ pmatch env.c st.refs p x [] = .Match env_v' →
        P1 st {env with v := nsAppend (alist_to_ns env_v') env.v} [e]) ∧
      ((pat_bindings p).Nodup ∧ pmatch env.c st.refs p x [] = .No_match → P2 st env x pes err_v) →
      P2 st env x ((p, e) :: pes) err_v) ∧
    (∀ st env, P3 st env []) ∧
    (∀ st env d1 d2 ds,
      (∀ st1 r env1, evaluate_decs st env [d1] = (st1, r) ∧ r = .Rval env1 →
        P3 st1 (extend_dec_env env1 env) (d2 :: ds)) ∧ P3 st env [d1] →
      P3 st env (d1 :: d2 :: ds)) ∧
    (∀ st env locs p e, ((pat_bindings p).Nodup ∧ check_exp_constructors env.c e → P1 st env [e]) → P3 st env [.Dlet locs p e]) ∧
    (∀ st env locs funs, P3 st env [.Dletrec locs funs]) ∧
    (∀ st env locs tds, P3 st env [.Dtype locs tds]) ∧
    (∀ st env locs tvs tn ty, P3 st env [.Dtabbrev locs tvs tn ty]) ∧
    (∀ st env n, P3 st env [.Denv n]) ∧
    (∀ st env locs cn ts, P3 st env [.Dexn locs cn ts]) ∧
    (∀ st env locs path, P3 st env [.Dopen locs path]) ∧
    (∀ st env mn ds, P3 st env ds → P3 st env [.Dmod mn ds]) ∧
    (∀ st env lds ds,
      (∀ st1 r env1, evaluate_decs st env lds = (st1, r) ∧ r = .Rval env1 →
        P3 st1 (extend_dec_env env1 env) ds) ∧ P3 st env lds →
      P3 st env [.Dlocal lds ds]) →
    (∀ st env es, P1 st env es) ∧ (∀ st env x pes err, P2 st env x pes err) ∧ (∀ st env ds, P3 st env ds) := by sorry

/- HOL4: (∀st env. evaluate st env [] = (st,Rval [])) ∧
  (∀st es env e2 e1.
     evaluate st env (e1::e2::es) =
     case evaluate st env [e1] of
       (st',Rval v1) =>
         (case evaluate st' env (e2::es) of
            (st'',Rval vs) => (st'',Rval (HD v1::vs))
          | (st'',Rerr v8) => (st'',Rerr v8))
     | (st',Rerr v10) => (st',Rerr v10)) ∧ (∀st l env. evaluate st env [Lit l] = (st,Rval [Litv l])) ∧
  (∀st env e.
     evaluate st env [Raise e] =
     case evaluate st env [e] of (st',Rval v) => (st',Rerr (Rraise (HD v))) | (st',Rerr v8) => (st',Rerr v8)) ∧
  (∀st pes env e.
     evaluate st env [Handle e pes] =
     case evaluate st env [e] of
       (st',Rval v7) => (st',Rval v7)
     | (st',Rerr (Rraise v)) =>
       if can_pmatch_all env.c st'.refs (MAP FST pes) v then evaluate_match st' env v pes v
       else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr (Rabort v12)) => (st',Rerr (Rabort v12))) ∧
  (∀st es env cn.
     evaluate st env [Con cn es] =
     if do_con_check env.c cn (LENGTH es) then
       case evaluate st env (REVERSE es) of
         (st',Rval vs) =>
           (case build_conv env.c cn (REVERSE vs) of NONE => (st',Rerr (Rabort Rtype_error)) | SOME v => (st',Rval [v]))
       | (st',Rerr v8) => (st',Rerr v8)
     else (st,Rerr (Rabort Rtype_error))) ∧
  (∀st n env.
     evaluate st env [Var n] = case nsLookup env.v n of NONE => (st,Rerr (Rabort Rtype_error)) | SOME v => (st,Rval [v])) ∧
  (∀x st env e. evaluate st env [Fun x e] = (st,Rval [Closure env x e])) ∧
  (∀st op es env.
     evaluate st env [App op es] =
     case evaluate st env (REVERSE es) of
       (st',Rval vs) =>
         if op = Opapp then
           case do_opapp (REVERSE vs) of
             NONE => (st',Rerr (Rabort Rtype_error))
           | SOME (env',e) =>
             if st'.clock = 0 then (st',Rerr (Rabort Rtimeout_error)) else evaluate (dec_clock st') env' [e]
         else if op = ThunkOp ForceThunk then
           case dest_thunk (REVERSE vs) st'.refs of
             BadRef => (st',Rerr (Rabort Rtype_error))
           | NotThunk => (st',Rerr (Rabort Rtype_error))
           | IsThunk Evaluated v => (st',Rval [v])
           | IsThunk NotEvaluated v =>
             case do_opapp [v; Conv NONE []] of
               NONE => (st',Rerr (Rabort Rtype_error))
             | SOME (env',e) =>
               if st'.clock = 0 then (st',Rerr (Rabort Rtimeout_error))
               else
                 case evaluate (dec_clock st') env' [e] of
                   (st2,Rval vs2) =>
                     (case update_thunk (REVERSE vs) st2.refs vs2 of
                        NONE => (st2,Rerr (Rabort Rtype_error))
                      | SOME refs => (st2 with refs := refs,Rval vs2))
                 | (st2,Rerr e) => (st2,Rerr e)
         else if op = Eval then
           case do_eval_init (REVERSE vs) st'.eval_state of
             NONE =>
               (case do_eval_res (REVERSE vs) st' of
                  (st1,Rval (INL v)) => (st1,Rval [v])
                | (st1,Rval (INR (env1,decs))) =>
                  if st1.clock = 0 then (st1,Rerr (Rabort Rtimeout_error))
                  else
                    (case evaluate_decs (dec_clock st1) env1 decs of
                       (st2,Rval env2) =>
                         (case declare_env st2.eval_state (env2 +++ env1) of
                            NONE => (st2,Rerr (Rabort Rtype_error))
                          | SOME (x,es2) =>
                            (st2 with eval_state := reset_env_generation st'.eval_state es2,
                             Rval [Conv NONE [x; Litv (StrLit «»)]]))
                     | (st2,Rerr (Rraise v7)) =>
                       (st2 with eval_state := reset_env_generation st'.eval_state st2.eval_state,Rerr (Rraise v7))
                     | (st2,Rerr (Rabort a)) => (st2,Rerr (Rabort a)))
                | (st1,Rerr e) => (st1,Rerr e))
           | SOME es' => (st' with eval_state := SOME es',Rval [Conv NONE []])
         else if op = PtrEq then
           case REVERSE vs of
             [] => (st',Rerr (Rabort Rtype_error))
           | [v1] => (st',Rerr (Rabort Rtype_error))
           | [v1; v2] =>
             (case do_eq v1 v2 of
                Eq_val b =>
                  (st' with ptr_eq_oracle := st'.ptr_eq_oracle⦇0 ↦ shift_seq 1 (st'.ptr_eq_oracle 0)⦈,
                   Rval [Boolv (b ∧ st'.ptr_eq_oracle 0 0)])
              | Eq_type_error => (st',Rerr (Rabort Rtype_error)))
           | v1::v2::v12::v13 => (st',Rerr (Rabort Rtype_error))
         else
           (case do_app (st'.refs,st'.ffi) op (REVERSE vs) of
              NONE => (st',Rerr (Rabort Rtype_error))
            | SOME ((refs,ffi),r) => (st' with <|refs := refs; ffi := ffi|>,list_result r))
     | (st',Rerr v17) => (st',Rerr v17)) ∧
  (∀st lop env e2 e1.
     evaluate st env [Log lop e1 e2] =
     case evaluate st env [e1] of
       (st',Rval v1) =>
         (case do_log lop (HD v1) e2 of
            NONE => (st',Rerr (Rabort Rtype_error))
          | SOME (Exp e) => evaluate st' env [e]
          | SOME (Val v) => (st',Rval [v]))
     | (st',Rerr v9) => (st',Rerr v9)) ∧
  (∀st env e3 e2 e1.
     evaluate st env [If e1 e2 e3] =
     case evaluate st env [e1] of
       (st',Rval v) =>
         (case do_if (HD v) e2 e3 of NONE => (st',Rerr (Rabort Rtype_error)) | SOME e => evaluate st' env [e])
     | (st',Rerr v8) => (st',Rerr v8)) ∧
  (∀st pes env e.
     evaluate st env [Mat e pes] =
     case evaluate st env [e] of
       (st',Rval v) =>
         if can_pmatch_all env.c st'.refs (MAP FST pes) (HD v) then evaluate_match st' env (HD v) pes bind_exn_v
         else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr v8) => (st',Rerr v8)) ∧
  (∀xo st env e2 e1.
     evaluate st env [Let xo e1 e2] =
     case evaluate st env [e1] of
       (st',Rval v) => evaluate st' (env with v := nsOptBind xo (HD v) env.v) [e2]
     | (st',Rerr v8) => (st',Rerr v8)) ∧
  (∀st funs env e.
     evaluate st env [Letrec funs e] =
     if ALL_DISTINCT (MAP (λ(x,y,z). x) funs) then evaluate st (env with v := build_rec_env funs env env.v) [e]
     else (st,Rerr (Rabort Rtype_error))) ∧ (∀t st env e. evaluate st env [Tannot e t] = evaluate st env [e]) ∧
  (∀st l env e. evaluate st env [Lannot e l] = evaluate st env [e]) ∧
  (∀st path env e.
     evaluate st env [Open path e] =
     case open_dec_env path env of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME opened => evaluate st (opened +++ env) [e]) ∧
  (∀st sa env e.
     evaluate st env [Assert e sa] =
     case evaluate st env [e] of
       (st',Rval v) => if check_shape env.c sa (HD v) then (st',Rval v) else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr err) => (st',Rerr err)) ∧
  (∀v st err_v env. evaluate_match st env v [] err_v = (st,Rerr (Rraise err_v))) ∧
  ∀v st pes p err_v env e.
    evaluate_match st env v ((p,e)::pes) err_v =
    if ALL_DISTINCT (pat_bindings p) then
      case pmatch env.c st.refs p v [] of
        No_match => evaluate_match st env v pes err_v
      | Match_type_error => (st,Rerr (Rabort Rtype_error))
      | Match env_v' => evaluate st (env with v := nsAppend (alist_to_ns env_v') env.v) [e]
    else (st,Rerr (Rabort Rtype_error)) -/
theorem evaluate_def {σ : Type} : (by
  classical
  exact
    (∀ (st : state σ) env, evaluate st env [] = (st, result.Rval [])) ∧
    (∀ (st : state σ) es env e2 e1,
      evaluate st env (e1 :: e2 :: es) =
        match evaluate st env [e1] with
        | (st', result.Rval v1) =>
          match evaluate st' env (e2 :: es) with
          | (st'', result.Rval vs) => (st'', result.Rval (list.HD v1 :: vs))
          | (st'', result.Rerr err) => (st'', result.Rerr err)
        | (st', result.Rerr err) => (st', result.Rerr err)) ∧
    (∀ (st : state σ) l env, evaluate st env [.Lit l] = (st, result.Rval [.Litv l])) ∧
    (∀ (st : state σ) env e,
      evaluate st env [.Raise e] =
        match evaluate st env [e] with
        | (st', result.Rval vs) => (st', result.Rerr (error_result.Rraise (list.HD vs)))
        | (st', result.Rerr err) => (st', result.Rerr err)) ∧
    (∀ (st : state σ) pes env e,
      evaluate st env [.Handle e pes] =
        match evaluate st env [e] with
        | (st', result.Rval vs) => (st', result.Rval vs)
        | (st', result.Rerr (error_result.Rraise x)) =>
          if can_pmatch_all env.c st'.refs (pes.map Prod.fst) x then evaluate_match st' env x pes x
          else (st', result.Rerr (error_result.Rabort abort.Rtype_error))
        | (st', result.Rerr (error_result.Rabort a)) => (st', result.Rerr (error_result.Rabort a))) ∧
    (∀ (st : state σ) es env cn,
      evaluate st env [.Con cn es] =
        if do_con_check env.c cn es.length then
          match evaluate st env es.reverse with
          | (st', result.Rval vs) =>
            match build_conv env.c cn vs.reverse with
            | none => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
            | some x => (st', result.Rval [x])
          | (st', result.Rerr err) => (st', result.Rerr err)
        else (st, result.Rerr (error_result.Rabort abort.Rtype_error))) ∧
    (∀ (st : state σ) n env,
      evaluate st env [.Ident n] =
        match nsLookup env.v n with
        | none => (st, result.Rerr (error_result.Rabort abort.Rtype_error))
        | some x => (st, result.Rval [x])) ∧
    (∀ (x : varN) (st : state σ) env e, evaluate st env [.Fun x e] = (st, result.Rval [.Closure env x e])) ∧
    (∀ (st : state σ) o es env,
      evaluate st env [.App o es] =
        match evaluate st env es.reverse with
        | (st', result.Rval vs) =>
          if o = ast.op.Opapp then
            match do_opapp vs.reverse with
            | none => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
            | some (env', e) =>
              if st'.clock = 0 then (st', result.Rerr (error_result.Rabort abort.Rtimeout_error))
              else evaluate (dec_clock st') env' [e]
          else if o = ast.op.ThunkOp ast.thunk_op.ForceThunk then
            match dest_thunk vs.reverse st'.refs with
            | .BadRef => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
            | .NotThunk => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
            | .IsThunk .Evaluated x => (st', result.Rval [x])
            | .IsThunk .NotEvaluated x =>
              match do_opapp [x, .Conv none []] with
              | none => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
              | some (env', e) =>
                if st'.clock = 0 then (st', result.Rerr (error_result.Rabort abort.Rtimeout_error))
                else
                  match evaluate (dec_clock st') env' [e] with
                  | (st2, result.Rval vs2) =>
                    match update_thunk vs.reverse st2.refs vs2 with
                    | none => (st2, result.Rerr (error_result.Rabort abort.Rtype_error))
                    | some refs => ({st2 with refs := refs}, result.Rval vs2)
                  | (st2, result.Rerr err) => (st2, result.Rerr err)
          else if o = ast.op.Eval then
            match do_eval_init vs.reverse st'.eval_state with
            | none =>
              match do_eval_res vs.reverse st' with
              | (st1, result.Rval (.inl x)) => (st1, result.Rval [x])
              | (st1, result.Rval (.inr (env1, decs))) =>
                if st1.clock = 0 then (st1, result.Rerr (error_result.Rabort abort.Rtimeout_error))
                else
                  match evaluate_decs (dec_clock st1) env1 decs with
                  | (st2, result.Rval env2) =>
                    match declare_env st2.eval_state (extend_dec_env env2 env1) with
                    | none => (st2, result.Rerr (error_result.Rabort abort.Rtype_error))
                    | some (x, es2) =>
                      ({st2 with eval_state := reset_env_generation st'.eval_state es2},
                       result.Rval [.Conv none [x, .Litv (.StrLit (mlstring.ofString ""))]])
                  | (st2, result.Rerr (error_result.Rraise x)) =>
                    ({st2 with eval_state := reset_env_generation st'.eval_state st2.eval_state}, result.Rerr (error_result.Rraise x))
                  | (st2, result.Rerr (error_result.Rabort a)) => (st2, result.Rerr (error_result.Rabort a))
              | (st1, result.Rerr err) => (st1, result.Rerr err)
            | some es' => ({st' with eval_state := some es'}, result.Rval [.Conv none []])
          else if o = ast.op.PtrEq then
            match vs.reverse with
            | [] | [_] => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
            | [v1, v2] =>
              match do_eq v1 v2 with
              | .Eq_val b =>
                ({st' with ptr_eq_oracle := skip_ptr_eq 1 st'.ptr_eq_oracle},
                 result.Rval [Boolv (b && st'.ptr_eq_oracle 0 0)])
              | .Eq_type_error => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
            | _ :: _ :: _ :: _ => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
          else
            match do_app (st'.refs, st'.ffi) o vs.reverse with
            | none => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
            | some ((refs, f), r) => ({st' with refs := refs, ffi := f}, list_result r)
        | (st', result.Rerr err) => (st', result.Rerr err)) ∧
    (∀ (st : state σ) lop env e2 e1,
      evaluate st env [.Log lop e1 e2] =
        match evaluate st env [e1] with
        | (st', result.Rval v1) =>
          match do_log lop (list.HD v1) e2 with
          | none => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
          | some (.Exp e) => evaluate st' env [e]
          | some (.Val x) => (st', result.Rval [x])
        | (st', result.Rerr err) => (st', result.Rerr err)) ∧
    (∀ (st : state σ) env e3 e2 e1,
      evaluate st env [.If e1 e2 e3] =
        match evaluate st env [e1] with
        | (st', result.Rval vs) =>
          match do_if (list.HD vs) e2 e3 with
          | none => (st', result.Rerr (error_result.Rabort abort.Rtype_error))
          | some e => evaluate st' env [e]
        | (st', result.Rerr err) => (st', result.Rerr err)) ∧
    (∀ (st : state σ) pes env e,
      evaluate st env [.Mat e pes] =
        match evaluate st env [e] with
        | (st', result.Rval vs) =>
          if can_pmatch_all env.c st'.refs (pes.map Prod.fst) (list.HD vs) then
            evaluate_match st' env (list.HD vs) pes bind_exn_v
          else (st', result.Rerr (error_result.Rabort abort.Rtype_error))
        | (st', result.Rerr err) => (st', result.Rerr err)) ∧
    (∀ (xo : Option varN) (st : state σ) env e2 e1,
      evaluate st env [.Let xo e1 e2] =
        match evaluate st env [e1] with
        | (st', result.Rval vs) => evaluate st' {env with v := nsOptBind xo (list.HD vs) env.v} [e2]
        | (st', result.Rerr err) => (st', result.Rerr err)) ∧
    (∀ (st : state σ) funs env e,
      evaluate st env [.Letrec funs e] =
        if (funs.map Prod.fst).Nodup then evaluate st {env with v := build_rec_env funs env env.v} [e]
        else (st, result.Rerr (error_result.Rabort abort.Rtype_error))) ∧
    (∀ (ty : ast_t) (st : state σ) env e, evaluate st env [.Tannot e ty] = evaluate st env [e]) ∧
    (∀ (st : state σ) l env e, evaluate st env [.Lannot e l] = evaluate st env [e]) ∧
    (∀ (st : state σ) path env e,
      evaluate st env [.Open path e] =
        match open_dec_env path env with
        | none => (st, result.Rerr (error_result.Rabort abort.Rtype_error))
        | some opened => evaluate st (extend_dec_env opened env) [e]) ∧
    (∀ (st : state σ) sa env e,
      evaluate st env [.Assert e sa] =
        match evaluate st env [e] with
        | (st', result.Rval vs) => if check_shape env.c sa (list.HD vs) then (st', result.Rval vs)
          else (st', result.Rerr (error_result.Rabort abort.Rtype_error))
        | (st', result.Rerr err) => (st', result.Rerr err)) ∧
    (∀ (x : v) (st : state σ) err_v env, evaluate_match st env x [] err_v = (st, result.Rerr (error_result.Rraise err_v))) ∧
    ∀ (x : v) (st : state σ) pes p err_v env e,
      evaluate_match st env x ((p, e) :: pes) err_v =
      if (pat_bindings p).Nodup then
        match pmatch env.c st.refs p x [] with
        | .No_match => evaluate_match st env x pes err_v
        | .Match_type_error => (st, result.Rerr (error_result.Rabort abort.Rtype_error))
        | .Match env_v' => evaluate st {env with v := nsAppend (alist_to_ns env_v') env.v} [e]
      else (st, result.Rerr (error_result.Rabort abort.Rtype_error))) := by sorry

/- HOL4: (∀v st err_v env. evaluate_match st env v [] err_v = (st,Rerr (Rraise err_v))) ∧
  ∀v st pes p err_v env e.
    evaluate_match st env v ((p,e)::pes) err_v =
    if ALL_DISTINCT (pat_bindings p) then
      case pmatch env.c st.refs p v [] of
        No_match => evaluate_match st env v pes err_v
      | Match_type_error => (st,Rerr (Rabort Rtype_error))
      | Match env_v' => evaluate st (env with v := nsAppend (alist_to_ns env_v') env.v) [e]
    else (st,Rerr (Rabort Rtype_error)) -/
theorem evaluate_match_def {σ : Type} : (by
  classical
  exact
    (∀ (x : v) (st : state σ) err_v env, evaluate_match st env x [] err_v = (st, result.Rerr (error_result.Rraise err_v))) ∧
    ∀ (x : v) (st : state σ) pes p err_v env e,
      evaluate_match st env x ((p, e) :: pes) err_v =
      if (pat_bindings p).Nodup then
        match pmatch env.c st.refs p x [] with
        | .No_match => evaluate_match st env x pes err_v
        | .Match_type_error => (st, result.Rerr (error_result.Rabort abort.Rtype_error))
        | .Match env_v' => evaluate st {env with v := nsAppend (alist_to_ns env_v') env.v} [e]
      else (st, result.Rerr (error_result.Rabort abort.Rtype_error))) := by sorry

/- HOL4: (∀st env. evaluate_decs st env [] = (st,Rval <|v := nsEmpty; c := nsEmpty|>)) ∧
  (∀st env ds d2 d1.
     evaluate_decs st env (d1::d2::ds) =
     case evaluate_decs st env [d1] of
       (st1,Rval env1) => (case evaluate_decs st1 (env1 +++ env) (d2::ds) of (st2,r) => (st2,combine_dec_result env1 r))
     | (st1,Rerr v7) => (st1,Rerr v7)) ∧
  (∀st p locs env e.
     evaluate_decs st env [Dlet locs p e] =
     if ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e then
       case evaluate st env [e] of
         (st',Rval v) =>
           (st',
            case pmatch env.c st'.refs p (HD v) [] of
              No_match => Rerr (Rraise bind_exn_v)
            | Match_type_error => Rerr (Rabort Rtype_error)
            | Match new_vals => Rval <|v := alist_to_ns new_vals; c := nsEmpty|>)
       | (st',Rerr err) => (st',Rerr err)
     else (st,Rerr (Rabort Rtype_error))) ∧
  (∀st locs funs env.
     evaluate_decs st env [Dletrec locs funs] =
     (st,
      if ALL_DISTINCT (MAP (λ(x,y,z). x) funs) ∧ EVERY (λ(f,n,e). check_exp_constructors env.c e) funs then
        Rval <|v := build_rec_env funs env nsEmpty; c := nsEmpty|>
      else Rerr (Rabort Rtype_error))) ∧
  (∀tds st locs env.
     evaluate_decs st env [Dtype locs tds] =
     if EVERY check_dup_ctors tds then
       (st with next_type_stamp := st.next_type_stamp + LENGTH tds,
        Rval <|v := nsEmpty; c := build_tdefs st.next_type_stamp tds|>)
     else (st,Rerr (Rabort Rtype_error))) ∧
  (∀tvs tn t st locs env. evaluate_decs st env [Dtabbrev locs tvs tn t] = (st,Rval <|v := nsEmpty; c := nsEmpty|>)) ∧
  (∀st n env.
     evaluate_decs st env [Denv n] =
     case declare_env st.eval_state env of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME (x,es') => (st with eval_state := es',Rval <|v := nsSing n x; c := nsEmpty|>)) ∧
  (∀ts st locs env cn.
     evaluate_decs st env [Dexn locs cn ts] =
     (st with next_exn_stamp := st.next_exn_stamp + 1,
      Rval <|v := nsEmpty; c := nsSing cn (LENGTH ts,ExnStamp st.next_exn_stamp)|>)) ∧
  (∀st path locs env.
     evaluate_decs st env [Dopen locs path] =
     case open_dec_env path env of NONE => (st,Rerr (Rabort Rtype_error)) | SOME opened => (st,Rval opened)) ∧
  (∀st mn env ds.
     evaluate_decs st env [Dmod mn ds] =
     case evaluate_decs st env ds of
       (st',r) =>
         (st',case r of Rval env' => Rval <|v := nsLift mn env'.v; c := nsLift mn env'.c|> | Rerr err => Rerr err)) ∧
  ∀st lds env ds.
    evaluate_decs st env [Dlocal lds ds] =
    case evaluate_decs st env lds of
      (st1,Rval env1) => evaluate_decs st1 (env1 +++ env) ds
    | (st1,Rerr v7) => (st1,Rerr v7) -/
theorem evaluate_decs_def {σ : Type} : (by
  classical
  exact
    (∀ (st : state σ) env, evaluate_decs st env [] = (st, result.Rval ⟨nsEmpty, nsEmpty⟩)) ∧
    (∀ (st : state σ) env ds d2 d1,
      evaluate_decs st env (d1 :: d2 :: ds) =
      match evaluate_decs st env [d1] with
      | (st1, result.Rval env1) =>
        match evaluate_decs st1 (extend_dec_env env1 env) (d2 :: ds) with
        | (st2, r) => (st2, combine_dec_result env1 r)
      | (st1, result.Rerr err) => (st1, result.Rerr err)) ∧
    (∀ (st : state σ) p locs env e,
      evaluate_decs st env [.Dlet locs p e] =
      if (pat_bindings p).Nodup ∧ check_exp_constructors env.c e then
        match evaluate st env [e] with
        | (st', result.Rval vs) =>
          (st', match pmatch env.c st'.refs p (list.HD vs) [] with
            | .No_match => result.Rerr (error_result.Rraise bind_exn_v)
            | .Match_type_error => result.Rerr (error_result.Rabort abort.Rtype_error)
            | .Match new_vals => result.Rval ⟨alist_to_ns new_vals, nsEmpty⟩)
        | (st', result.Rerr err) => (st', result.Rerr err)
      else (st, result.Rerr (error_result.Rabort abort.Rtype_error))) ∧
    (∀ (st : state σ) locs funs env,
      evaluate_decs st env [.Dletrec locs funs] =
      (st, if (funs.map Prod.fst).Nodup ∧ list.EVERY (fun (_, _, e) => check_exp_constructors env.c e) funs then
        result.Rval ⟨build_rec_env funs env nsEmpty, nsEmpty⟩ else result.Rerr (error_result.Rabort abort.Rtype_error))) ∧
    (∀ (tds : type_def) (st : state σ) locs env,
      evaluate_decs st env [.Dtype locs tds] =
      if list.EVERY check_dup_ctors tds then
        ({st with next_type_stamp := st.next_type_stamp + tds.length},
          result.Rval ⟨nsEmpty, build_tdefs st.next_type_stamp tds⟩)
      else (st, result.Rerr (error_result.Rabort abort.Rtype_error))) ∧
    (∀ (tvs : List tvarN) (tn : typeN) (ty : ast_t) (st : state σ) locs env,
      evaluate_decs st env [.Dtabbrev locs tvs tn ty] = (st, result.Rval ⟨nsEmpty, nsEmpty⟩)) ∧
    (∀ (st : state σ) n env,
      evaluate_decs st env [.Denv n] =
      match declare_env st.eval_state env with
      | none => (st, result.Rerr (error_result.Rabort abort.Rtype_error))
      | some (x, es') => ({st with eval_state := es'}, result.Rval ⟨nsSing n x, nsEmpty⟩)) ∧
    (∀ (ts : List ast_t) (st : state σ) locs env cn,
      evaluate_decs st env [.Dexn locs cn ts] =
      ({st with next_exn_stamp := st.next_exn_stamp + 1},
        result.Rval ⟨nsEmpty, nsSing cn (ts.length, .ExnStamp st.next_exn_stamp)⟩)) ∧
    (∀ (st : state σ) path locs env,
      evaluate_decs st env [.Dopen locs path] =
      match open_dec_env path env with
      | none => (st, result.Rerr (error_result.Rabort abort.Rtype_error))
      | some opened => (st, result.Rval opened)) ∧
    (∀ (st : state σ) mn env ds,
      evaluate_decs st env [.Dmod mn ds] =
      match evaluate_decs st env ds with
      | (st', r) => (st', match r with
        | result.Rval env' => result.Rval ⟨nsLift mn env'.v, nsLift mn env'.c⟩
        | result.Rerr err => result.Rerr err)) ∧
    ∀ (st : state σ) lds env ds,
      evaluate_decs st env [.Dlocal lds ds] =
      match evaluate_decs st env lds with
      | (st1, result.Rval env1) => evaluate_decs st1 (extend_dec_env env1 env) ds
      | (st1, result.Rerr err) => (st1, result.Rerr err)) := by sorry

/- HOL4: ∀P1 P2.
    (∀st env. P1 st env []) ∧
    (∀st env e1 e2 es.
       (∀st' v1. evaluate st env [e1] = (st',Rval v1) ⇒ P1 st' env (e2::es)) ∧ P1 st env [e1] ⇒ P1 st env (e1::e2::es)) ∧
    (∀st env l. P1 st env [Lit l]) ∧ (∀st env e. P1 st env [e] ⇒ P1 st env [Raise e]) ∧
    (∀st env e pes.
       (∀st' v.
          evaluate st env [e] = (st',Rerr (Rraise v)) ∧ can_pmatch_all env.c st'.refs (MAP FST pes) v ⇒
          P2 st' env v pes v) ∧ P1 st env [e] ⇒
       P1 st env [Handle e pes]) ∧
    (∀st env cn es. (do_con_check env.c cn (LENGTH es) ⇒ P1 st env (REVERSE es)) ⇒ P1 st env [Con cn es]) ∧
    (∀st env n. P1 st env [Var n]) ∧ (∀st env x e. P1 st env [Fun x e]) ∧
    (∀st env op es.
       (∀st' vs env' e.
          evaluate st env (REVERSE es) = (st',Rval vs) ∧ op = Opapp ∧ do_opapp (REVERSE vs) = SOME (env',e) ∧
          st'.clock ≠ 0 ⇒
          P1 (dec_clock st') env' [e]) ∧
       (∀st' vs v env' e.
          evaluate st env (REVERSE es) = (st',Rval vs) ∧ op ≠ Opapp ∧ op = ThunkOp ForceThunk ∧
          dest_thunk (REVERSE vs) st'.refs = IsThunk NotEvaluated v ∧ do_opapp [v; Conv NONE []] = SOME (env',e) ∧
          st'.clock ≠ 0 ⇒
          P1 (dec_clock st') env' [e]) ∧ P1 st env (REVERSE es) ⇒
       P1 st env [App op es]) ∧
    (∀st env lop e1 e2.
       (∀st' v1 e. evaluate st env [e1] = (st',Rval v1) ∧ do_log lop (HD v1) e2 = SOME (Exp e) ⇒ P1 st' env [e]) ∧
       P1 st env [e1] ⇒
       P1 st env [Log lop e1 e2]) ∧
    (∀st env e1 e2 e3.
       (∀st' v e. evaluate st env [e1] = (st',Rval v) ∧ do_if (HD v) e2 e3 = SOME e ⇒ P1 st' env [e]) ∧ P1 st env [e1] ⇒
       P1 st env [If e1 e2 e3]) ∧
    (∀st env e pes.
       (∀st' v.
          evaluate st env [e] = (st',Rval v) ∧ can_pmatch_all env.c st'.refs (MAP FST pes) (HD v) ⇒
          P2 st' env (HD v) pes bind_exn_v) ∧ P1 st env [e] ⇒
       P1 st env [Mat e pes]) ∧
    (∀st env xo e1 e2.
       (∀st' v. evaluate st env [e1] = (st',Rval v) ⇒ P1 st' (env with v := nsOptBind xo (HD v) env.v) [e2]) ∧
       P1 st env [e1] ⇒
       P1 st env [Let xo e1 e2]) ∧
    (∀st env funs e.
       (ALL_DISTINCT (MAP (λ(x,y,z). x) funs) ⇒ P1 st (env with v := build_rec_env funs env env.v) [e]) ⇒
       P1 st env [Letrec funs e]) ∧ (∀st env e t. P1 st env [e] ⇒ P1 st env [Tannot e t]) ∧
    (∀st env e l. P1 st env [e] ⇒ P1 st env [Lannot e l]) ∧
    (∀st env path e.
       (∀opened. open_dec_env path env = SOME opened ⇒ P1 st (opened +++ env) [e]) ⇒ P1 st env [Open path e]) ∧
    (∀st env e sa. P1 st env [e] ⇒ P1 st env [Assert e sa]) ∧ (∀st env v err_v. P2 st env v [] err_v) ∧
    (∀st env v p e pes err_v.
       (∀env_v'.
          ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = Match env_v' ⇒
          P1 st (env with v := nsAppend (alist_to_ns env_v') env.v) [e]) ∧
       (ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = No_match ⇒ P2 st env v pes err_v) ⇒
       P2 st env v ((p,e)::pes) err_v) ⇒
    (∀v0 v1 v2. P1 v0 v1 v2) ∧ ∀v0 v1 v2 v3 v4. P2 v0 v1 v2 v3 v4 -/
theorem evaluate_ind {σ : Type} (P1 : state σ → sem_env v → List exp → Prop)
    (P2 : state σ → sem_env v → v → List (pat × exp) → v → Prop) :
    (∀ st env, P1 st env []) ∧
    (∀ st env e1 e2 es,
      (∀ st' v1, evaluate st env [e1] = (st', .Rval v1) →
        P1 st' env (e2 :: es)) ∧ P1 st env [e1] → P1 st env (e1 :: e2 :: es)) ∧
    (∀ st env l, P1 st env [.Lit l]) ∧
    (∀ st env e, P1 st env [e] → P1 st env [.Raise e]) ∧
    (∀ st env e pes,
      (∀ st' x, evaluate st env [e] = (st', .Rerr (.Rraise x)) ∧
        can_pmatch_all env.c st'.refs (pes.map Prod.fst) x → P2 st' env x pes x) ∧
        P1 st env [e] → P1 st env [.Handle e pes]) ∧
    (∀ st env cn es, (do_con_check env.c cn es.length → P1 st env es.reverse) → P1 st env [.Con cn es]) ∧
    (∀ st env n, P1 st env [.Ident n]) ∧
    (∀ st env x e, P1 st env [.Fun x e]) ∧
    (∀ st env o es,
      (∀ st' vs env' e,
        evaluate st env es.reverse = (st', .Rval vs) ∧ o = .Opapp ∧ do_opapp vs.reverse = some (env', e) ∧
        st'.clock ≠ 0 → P1 (dec_clock st') env' [e]) ∧
      (∀ st' vs x env' e,
        evaluate st env es.reverse = (st', .Rval vs) ∧ o ≠ .Opapp ∧ o = .ThunkOp .ForceThunk ∧
        dest_thunk vs.reverse st'.refs = .IsThunk .NotEvaluated x ∧ do_opapp [x, .Conv none []] = some (env', e) ∧
        st'.clock ≠ 0 → P1 (dec_clock st') env' [e]) ∧ P1 st env es.reverse →
      P1 st env [.App o es]) ∧
    (∀ st env lop e1 e2,
      (∀ st' v1 e, evaluate st env [e1] = (st', .Rval v1) ∧
        do_log lop (list.HD v1) e2 = some (.Exp e) → P1 st' env [e]) ∧
      P1 st env [e1] → P1 st env [.Log lop e1 e2]) ∧
    (∀ st env e1 e2 e3,
      (∀ st' vs e, evaluate st env [e1] = (st', .Rval vs) ∧
        do_if (list.HD vs) e2 e3 = some e → P1 st' env [e]) ∧
      P1 st env [e1] → P1 st env [.If e1 e2 e3]) ∧
    (∀ st env e pes,
      (∀ st' vs, evaluate st env [e] = (st', .Rval vs) ∧
        can_pmatch_all env.c st'.refs (pes.map Prod.fst) (list.HD vs) →
        P2 st' env (list.HD vs) pes bind_exn_v) ∧
      P1 st env [e] → P1 st env [.Mat e pes]) ∧
    (∀ st env xo e1 e2,
      (∀ st' vs, evaluate st env [e1] = (st', .Rval vs) →
        P1 st' {env with v := nsOptBind xo (list.HD vs) env.v} [e2]) ∧
      P1 st env [e1] → P1 st env [.Let xo e1 e2]) ∧
    (∀ st env funs e,
      ((funs.map Prod.fst).Nodup → P1 st {env with v := build_rec_env funs env env.v} [e]) →
      P1 st env [.Letrec funs e]) ∧
    (∀ st env e ty, P1 st env [e] → P1 st env [.Tannot e ty]) ∧
    (∀ st env e l, P1 st env [e] → P1 st env [.Lannot e l]) ∧
    (∀ st env path e,
      (∀ opened, open_dec_env path env = some opened → P1 st (extend_dec_env opened env) [e]) →
      P1 st env [.Open path e]) ∧
    (∀ st env e sa, P1 st env [e] → P1 st env [.Assert e sa]) ∧
    (∀ st env x err_v, P2 st env x [] err_v) ∧
    (∀ st env x p e pes err_v,
      (∀ env_v', (pat_bindings p).Nodup ∧ pmatch env.c st.refs p x [] = .Match env_v' →
        P1 st {env with v := nsAppend (alist_to_ns env_v') env.v} [e]) ∧
      ((pat_bindings p).Nodup ∧ pmatch env.c st.refs p x [] = .No_match → P2 st env x pes err_v) →
      P2 st env x ((p, e) :: pes) err_v) →
    (∀ st env es, P1 st env es) ∧ (∀ st env x pes err, P2 st env x pes err) := by sorry

/- HOL4: ∀P2.
    (∀st env v err_v. P2 st env v [] err_v) ∧
    (∀st env v p e pes err_v.
       (ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = No_match ⇒ P2 st env v pes err_v) ⇒
       P2 st env v ((p,e)::pes) err_v) ⇒
    ∀v0 v1 v2 v3 v4. P2 v0 v1 v2 v3 v4 -/
theorem evaluate_match_ind {σ : Type} (P2 : state σ → sem_env v → v → List (pat × exp) → v → Prop) :
    (∀ st env x err_v, P2 st env x [] err_v) ∧
    (∀ st env x p e pes err_v,
      ((pat_bindings p).Nodup ∧ pmatch env.c st.refs p x [] = .No_match → P2 st env x pes err_v) →
      P2 st env x ((p, e) :: pes) err_v) →
    (∀ st env x pes err, P2 st env x pes err) := by sorry

/- HOL4: ∀P. (∀st env. P st env []) ∧
      (∀st env d1 d2 ds.
         (∀st1 env1. evaluate_decs st env [d1] = (st1,Rval env1) ⇒ P st1 (env1 +++ env) (d2::ds)) ∧ P st env [d1] ⇒
         P st env (d1::d2::ds)) ∧ (∀st env locs p e. P st env [Dlet locs p e]) ∧
      (∀st env locs funs. P st env [Dletrec locs funs]) ∧ (∀st env locs tds. P st env [Dtype locs tds]) ∧
      (∀st env locs tvs tn t. P st env [Dtabbrev locs tvs tn t]) ∧ (∀st env n. P st env [Denv n]) ∧
      (∀st env locs cn ts. P st env [Dexn locs cn ts]) ∧ (∀st env locs path. P st env [Dopen locs path]) ∧
      (∀st env mn ds. P st env ds ⇒ P st env [Dmod mn ds]) ∧
      (∀st env lds ds.
         (∀st1 env1. evaluate_decs st env lds = (st1,Rval env1) ⇒ P st1 (env1 +++ env) ds) ∧ P st env lds ⇒
         P st env [Dlocal lds ds]) ⇒
      ∀v0 v1 v2. P v0 v1 v2 -/
theorem evaluate_decs_ind {σ : Type} (P3 : state σ → sem_env v → List dec → Prop) :
    (∀ st env, P3 st env []) ∧
    (∀ st env d1 d2 ds,
      (∀ st1 env1, evaluate_decs st env [d1] = (st1, .Rval env1) →
        P3 st1 (extend_dec_env env1 env) (d2 :: ds)) ∧ P3 st env [d1] →
      P3 st env (d1 :: d2 :: ds)) ∧
    (∀ st env locs p e, P3 st env [.Dlet locs p e]) ∧
    (∀ st env locs funs, P3 st env [.Dletrec locs funs]) ∧
    (∀ st env locs tds, P3 st env [.Dtype locs tds]) ∧
    (∀ st env locs tvs tn ty, P3 st env [.Dtabbrev locs tvs tn ty]) ∧
    (∀ st env n, P3 st env [.Denv n]) ∧
    (∀ st env locs cn ts, P3 st env [.Dexn locs cn ts]) ∧
    (∀ st env locs path, P3 st env [.Dopen locs path]) ∧
    (∀ st env mn ds, P3 st env ds → P3 st env [.Dmod mn ds]) ∧
    (∀ st env lds ds,
      (∀ st1 env1, evaluate_decs st env lds = (st1, .Rval env1) →
        P3 st1 (extend_dec_env env1 env) ds) ∧ P3 st env lds →
      P3 st env [.Dlocal lds ds]) →
    (∀ st env ds, P3 st env ds) := by sorry

end evaluate
