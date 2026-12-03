import CakeML.Prelude.Grammar
import CakeML.Semantics.Evaluate
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Semantics.Proofs.SemanticPrimitivesProps

namespace evaluateProps

open ast semanticPrimitives ffi

/- HOL4: Definition no_ptr_eq_def[simp]:
  (no_ptr_eq (Raise e) = no_ptr_eq e) ∧
  (no_ptr_eq (Handle e pes) =
    (no_ptr_eq e ∧ EVERY (λ(p,e). no_ptr_eq e) pes)) ∧
  (no_ptr_eq (Lit l) = T) ∧
  (no_ptr_eq (Con cn es) = EVERY no_ptr_eq es) ∧
  (no_ptr_eq (Ident n) = T) ∧
  (no_ptr_eq (Fun n e) = T) ∧
  (no_ptr_eq (App op es) =
    (op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op ≠ Eval ∧ op ≠ PtrEq ∧
     EVERY no_ptr_eq es)) ∧
  (no_ptr_eq (Log op e1 e2) = (no_ptr_eq e1 ∧ no_ptr_eq e2)) ∧
  (no_ptr_eq (If e1 e2 e3) =
    (no_ptr_eq e1 ∧ no_ptr_eq e2 ∧ no_ptr_eq e3)) ∧
  (no_ptr_eq (Mat e pes) =
    (no_ptr_eq e ∧ EVERY (λ(p,e). no_ptr_eq e) pes)) ∧
  (no_ptr_eq (Let n e1 e2) = (no_ptr_eq e1 ∧ no_ptr_eq e2)) ∧
  (no_ptr_eq (Letrec funs e) = no_ptr_eq e) ∧
  (no_ptr_eq (Tannot e t) = no_ptr_eq e) ∧
  (no_ptr_eq (Lannot e l) = no_ptr_eq e) ∧
  (no_ptr_eq (Open path e) = no_ptr_eq e) ∧
  (no_ptr_eq (Assert e sa) = no_ptr_eq e)
End -/
mutual
  def no_ptr_eq : exp → Prop
    | .Raise e | .Letrec _ e | .Tannot e _ | .Lannot e _ | .Open _ e | .Assert e _ => no_ptr_eq e
    | .Handle e ps | .Mat e ps => no_ptr_eq e ∧ no_ptr_eq_pes ps
    | .Lit _ | .Ident _ | .Fun _ _ => True
    | .Con _ es => no_ptr_eq_list es
    | .App op es =>
      op ≠ .Opapp ∧ op ≠ .ThunkOp .ForceThunk ∧ op ≠ .Eval ∧ op ≠ .PtrEq ∧ no_ptr_eq_list es
    | .Log _ a b | .Let _ a b => no_ptr_eq a ∧ no_ptr_eq b
    | .If a b c => no_ptr_eq a ∧ no_ptr_eq b ∧ no_ptr_eq c
  termination_by e => sizeOf e

  def no_ptr_eq_list : List exp → Prop
    | [] => True
    | e :: es => no_ptr_eq e ∧ no_ptr_eq_list es
  termination_by es => sizeOf es

  def no_ptr_eq_pes : List (pat × exp) → Prop
    | [] => True
    | (_, e) :: es => no_ptr_eq e ∧ no_ptr_eq_pes es
  termination_by es => sizeOf es
end

/- HOL4: Definition call_FFI_rel_def:
  call_FFI_rel s1 s2 <=> ?n conf bytes t. call_FFI s1 n conf bytes = FFI_return s2 t
End -/
def call_FFI_rel (s₁ s₂ : ffi_state σ) : Prop :=
  ∃ n conf bytes out, call_FFI s₁ n conf bytes = .FFI_return s₂ out

/- HOL4: Definition dest_IO_event_def[simp]:
  dest_IO_event (IO_event s c b) = (s,c,b)
End -/
def dest_IO_event : io_event → ffiname × List (BitVec 8) × List (BitVec 8 × BitVec 8)
  | .IO_event name conf bytes => (name, conf, bytes)

/- HOL4: Definition io_events_mono_def:
  io_events_mono s1 s2 ⇔
    s1.io_events ≼ s2.io_events ∧
    (s2.io_events = s1.io_events ⇒ s2 = s1)
End -/
def io_events_mono (s₁ s₂ : ffi_state σ) : Prop :=
  (∃ rest, s₁.io_events ++ rest = s₂.io_events) ∧
    (s₂.io_events = s₁.io_events → s₂ = s₁)

/- HOL4: Definition is_clock_io_mono_def:
  is_clock_io_mono f s = (case f s of (s', r) =>
        io_events_mono s.ffi s'.ffi
        /\ s'.clock <= s.clock
        /\ s.next_type_stamp <= s'.next_type_stamp
        /\ s.next_exn_stamp <= s'.next_exn_stamp
        /\ LENGTH s.refs <= LENGTH s'.refs
        /\ (!clk. case f (s with clock := clk) of (s'', r') =>
            (~ (r' = Rerr (Rabort Rtimeout_error))
                ==> ~ (r = Rerr (Rabort Rtimeout_error))
                ==> r' = r
                    /\ s'' = (s' with clock := clk - (s.clock - s'.clock)))
            /\ (~ (r = Rerr (Rabort Rtimeout_error))
                ==> (clk >= s.clock - s'.clock
                    <=> ~ (r' = Rerr (Rabort Rtimeout_error))))
            /\ (~ (r' = Rerr (Rabort Rtimeout_error))
                ==> clk <= s.clock
                ==> ~ (r = Rerr (Rabort Rtimeout_error)))
            /\ (clk <= s.clock ==> io_events_mono s''.ffi s'.ffi)
        ))
End -/
def is_clock_io_mono (f : state σ → state σ × result α β) (s : state σ) : Prop :=
  let (s', r) := f s
  let timeout : result α β := .Rerr (.Rabort .Rtimeout_error)
  io_events_mono s.ffi s'.ffi ∧ s'.clock ≤ s.clock ∧
  s.next_type_stamp ≤ s'.next_type_stamp ∧ s.next_exn_stamp ≤ s'.next_exn_stamp ∧
  s.refs.length ≤ s'.refs.length ∧
  ∀ clk,
    let (s'', r') := f { s with clock := clk }
    (r' ≠ timeout → r ≠ timeout →
      r' = r ∧ s'' = { s' with clock := clk - (s.clock - s'.clock) }) ∧
    (r ≠ timeout → (s.clock - s'.clock ≤ clk ↔ r' ≠ timeout)) ∧
    (r' ≠ timeout → clk ≤ s.clock → r ≠ timeout) ∧
    (clk ≤ s.clock → io_events_mono s''.ffi s'.ffi)

/- HOL4: Definition adj_clock_def:
  adj_clock inc dec s = (s with clock := ((s.clock + inc) - dec))
End -/
def adj_clock (inc dec : Nat) (s : state σ) : state σ :=
  { s with clock := s.clock + inc - dec }

open Classical

/- HOL4:
  (∀(st:'ffi state) env es st' res.
    EVERY no_ptr_eq es ∧ evaluate st env es = (st',res) ⇒
    st'.ptr_eq_oracle = st.ptr_eq_oracle ∧
    ∀oracle. evaluate (st with ptr_eq_oracle := oracle) env es =
      (st' with ptr_eq_oracle := oracle,res)) ∧
  (∀(st:'ffi state) env v pes err_v st' res.
    EVERY (λ(p,e). no_ptr_eq e) pes ∧
    evaluate_match st env v pes err_v = (st',res) ⇒
    st'.ptr_eq_oracle = st.ptr_eq_oracle ∧
    ∀oracle. evaluate_match (st with ptr_eq_oracle := oracle)
      env v pes err_v = (st' with ptr_eq_oracle := oracle,res))
-/
theorem evaluate_no_ptr_eq :
  (∀ (st : semanticPrimitives.state σ) env es st' res, (list.EVERY evaluateProps.no_ptr_eq es ∧ evaluate.evaluate st env es = (st', res)) → (st'.ptr_eq_oracle = st.ptr_eq_oracle ∧ (∀ oracle, evaluate.evaluate ({ st with ptr_eq_oracle := oracle }) env es = (({ st' with ptr_eq_oracle := oracle }), res)))) ∧ (∀ (st : semanticPrimitives.state σ) env v pes err_v st' res, (list.EVERY (fun | (p, e) => evaluateProps.no_ptr_eq e) pes ∧ evaluate.evaluate_match st env v pes err_v = (st', res)) → (st'.ptr_eq_oracle = st.ptr_eq_oracle ∧ (∀ oracle, evaluate.evaluate_match ({ st with ptr_eq_oracle := oracle }) env v pes err_v = (({ st' with ptr_eq_oracle := oracle }), res)))) := by sorry

/- HOL4:
  no_ptr_eq e ∧ evaluate st env [e] = (st',res) ⇒
  st'.ptr_eq_oracle = st.ptr_eq_oracle
-/
theorem evaluate_no_ptr_eq_preserves_oracle :
  (evaluateProps.no_ptr_eq e ∧ evaluate.evaluate st env [e] = (st', res)) → st'.ptr_eq_oracle = st.ptr_eq_oracle := by sorry

/- HOL4:
  no_ptr_eq e ∧ evaluate st env [e] = (st',res) ⇒
  evaluate (st with ptr_eq_oracle := oracle) env [e] =
    (st' with ptr_eq_oracle := oracle,res)
-/
theorem evaluate_no_ptr_eq_with_oracle {oracle : Nat → Nat → Bool} :
  (evaluateProps.no_ptr_eq e ∧ evaluate.evaluate st env [e] = (st', res)) → evaluate.evaluate ({ st with ptr_eq_oracle := oracle }) env [e] = (({ st' with ptr_eq_oracle := oracle }), res) := by sorry

/- HOL4:
   (call_FFI st index conf x = FFI_return new_st new_bytes) ==>
    (LENGTH x = LENGTH new_bytes)
-/
theorem call_FFI_LENGTH :
  ffi.call_FFI st index conf x = ffi.ffi_result.FFI_return new_st new_bytes → List.length x = List.length
    new_bytes := by sorry

/- HOL4:
   call_FFI_rel s1 s2 ⇒ (s2.oracle = s1.oracle)
-/
theorem call_FFI_rel_consts :
  evaluateProps.call_FFI_rel s1 s2 → s2.oracle = s1.oracle := by sorry

/- HOL4:
   ∀s1 s2. RTC call_FFI_rel s1 s2 ⇒ (s2.oracle = s1.oracle)
-/
theorem RTC_call_FFI_rel_consts :
  ∀ (s1 : ffi_state σ) s2, relation.RTC evaluateProps.call_FFI_rel s1 s2 → s2.oracle = s1.oracle := by sorry

/- HOL4:
   io_events_mono ffi ffi
-/
theorem io_events_mono_refl :
  evaluateProps.io_events_mono ffi ffi := by sorry

/- HOL4:
   io_events_mono ffi1 ffi2 ∧ io_events_mono ffi2 ffi3 ⇒
   io_events_mono ffi1 ffi3
-/
theorem io_events_mono_trans :
  (evaluateProps.io_events_mono ffi1 ffi2 ∧ evaluateProps.io_events_mono ffi2 ffi3) → evaluateProps.io_events_mono
    ffi1 ffi3 := by sorry

/- HOL4:
   io_events_mono s1 s2 ∧ io_events_mono s2 s1 ⇒ s1 = s2
-/
theorem io_events_mono_antisym :
  (evaluateProps.io_events_mono s1 s2 ∧ evaluateProps.io_events_mono s2 s1) → s1 = s2 := by sorry

/- HOL4:
   ∀s1 s2.
   RTC call_FFI_rel s1 s2 ⇒ io_events_mono s1 s2
-/
theorem call_FFI_rel_io_events_mono :
  ∀ (s1 : ffi_state σ) s2, relation.RTC evaluateProps.call_FFI_rel s1 s2 → evaluateProps.io_events_mono s1 s2 := by sorry

/- HOL4:
   do_app (r,ffi) op vs = SOME ((r',ffi'),res) ⇒
   call_FFI_rel^* ffi ffi'
-/
theorem do_app_call_FFI_rel :
  semanticPrimitives.do_app (r, ffi) oper vs = some ((r', ffi'), res) → relation.RTC evaluateProps.call_FFI_rel
    ffi ffi' := by sorry

/- HOL4:
  do_eval_res vs s = (s1,r) ⇒ s1.ffi = s.ffi
-/
theorem do_eval_res_ffi :
  evaluate.do_eval_res vs s = (s1, r) → s1.ffi = s.ffi := by sorry

/- HOL4:
  do_eval_res vs (s:'a state) = (s1,r) ⇒
  ∀f:'b ffi_state. do_eval_res vs (s with ffi := f) = (s1 with ffi := f,r)
-/
theorem do_eval_res_with_ffi :
  evaluate.do_eval_res vs (s : semanticPrimitives.state α) = (s1, r) → (∀ (f : ffi.ffi_state β),
    evaluate.do_eval_res vs (⟨s.clock, s.refs, f, s.next_type_stamp, s.next_exn_stamp, s.eval_state,
    s.ptr_eq_oracle, s.eval_oracle⟩) = ((⟨s1.clock, s1.refs, f, s1.next_type_stamp, s1.next_exn_stamp,
    s1.eval_state, s1.ptr_eq_oracle, s1.eval_oracle⟩), r)) := by sorry

/- HOL4:
   (∀(s:'ffi state) e exp.
      RTC call_FFI_rel s.ffi (FST (evaluate s e exp)).ffi) ∧
   (∀(s:'ffi state) e v pes errv.
      RTC call_FFI_rel s.ffi (FST (evaluate_match s e v pes errv)).ffi) ∧
   (∀(s:'ffi state) e ds.
      RTC call_FFI_rel s.ffi (FST (evaluate_decs s e ds)).ffi)
-/
theorem evaluate_call_FFI_rel :
  (∀ (s : semanticPrimitives.state σ) e exp, relation.RTC evaluateProps.call_FFI_rel s.ffi (Prod.fst (evaluate.evaluate s e exp)).ffi) ∧ (∀ (s : semanticPrimitives.state σ) e v pes errv, relation.RTC evaluateProps.call_FFI_rel s.ffi (Prod.fst (evaluate.evaluate_match s e v pes errv)).ffi) ∧ (∀ (s : semanticPrimitives.state σ) e ds, relation.RTC evaluateProps.call_FFI_rel s.ffi (Prod.fst (evaluate.evaluate_decs s e ds)).ffi) := by sorry

/- HOL4:
   (∀s e p s' r.
      evaluate s e p = (s',r) ⇒
      RTC call_FFI_rel s.ffi s'.ffi) ∧
   (∀s e v pes errv s' r.
      evaluate_match s e v pes errv = (s',r) ⇒
      RTC call_FFI_rel s.ffi s'.ffi) ∧
   (∀s e p s' r.
      evaluate_decs s e p = (s',r) ⇒
      RTC call_FFI_rel s.ffi s'.ffi)
-/
theorem evaluate_call_FFI_rel_imp :
  (∀ (s : state σ) e p s' r, evaluate.evaluate s e p = (s', r) → relation.RTC evaluateProps.call_FFI_rel s.ffi s'.ffi) ∧ (∀ (s : state τ) e v pes errv s' r, evaluate.evaluate_match s e v pes errv = (s', r) → relation.RTC evaluateProps.call_FFI_rel s.ffi s'.ffi) ∧ (∀ (s : state υ) e p s' r, evaluate.evaluate_decs s e p = (s', r) → relation.RTC evaluateProps.call_FFI_rel s.ffi s'.ffi) := by sorry

/- HOL4:
  ∀s e d.
     RTC call_FFI_rel s.ffi (FST (evaluate_decs s e d)).ffi
-/
theorem evaluate_decs_call_FFI_rel :
  ∀ (s : state σ) e d, relation.RTC evaluateProps.call_FFI_rel s.ffi (Prod.fst (evaluate.evaluate_decs s e d)).ffi := by sorry

/- HOL4:
   ∀s e p s' r.
     evaluate_decs s e p = (s',r) ⇒
     RTC call_FFI_rel s.ffi s'.ffi
-/
theorem evaluate_decs_call_FFI_rel_imp :
  ∀ (s : state σ) e p s' r, evaluate.evaluate_decs s e p = (s', r) → relation.RTC evaluateProps.call_FFI_rel s.ffi
    s'.ffi := by sorry

/- HOL4:
   do_app (r,ffi) op vs = SOME ((r',ffi'),res) ⇒ io_events_mono ffi ffi'
-/
theorem do_app_io_events_mono :
  semanticPrimitives.do_app (r, ffi) oper vs = some ((r', ffi'), res) → evaluateProps.io_events_mono ffi ffi' := by sorry

/- HOL4:
   (∀(s:'ffi state) e exp.
      io_events_mono s.ffi (FST (evaluate s e exp)).ffi) ∧
   (∀(s:'ffi state) e v pes errv.
      io_events_mono s.ffi (FST (evaluate_match s e v pes errv)).ffi) ∧
   (∀s e d.
      io_events_mono s.ffi (FST (evaluate_decs s e d)).ffi)
-/
theorem evaluate_io_events_mono :
  (∀ (s : semanticPrimitives.state σ) e exp, evaluateProps.io_events_mono s.ffi (Prod.fst (evaluate.evaluate s e exp)).ffi) ∧ (∀ (s : semanticPrimitives.state σ) e v pes errv, evaluateProps.io_events_mono s.ffi (Prod.fst (evaluate.evaluate_match s e v pes errv)).ffi) ∧ (∀ (s : state τ) e d, evaluateProps.io_events_mono s.ffi (Prod.fst (evaluate.evaluate_decs s e d)).ffi) := by sorry

/- HOL4:
   (∀s e p s' r.
      evaluate s e p = (s',r) ⇒
      io_events_mono s.ffi s'.ffi) ∧
   (∀s e v pes errv s' r.
      evaluate_match s e v pes errv = (s',r) ⇒
      io_events_mono s.ffi s'.ffi) ∧
   (∀s e p s' r.
     evaluate_decs s e p = (s',r) ⇒
     io_events_mono s.ffi s'.ffi)
-/
theorem evaluate_io_events_mono_imp :
  (∀ (s : state σ) e p s' r, evaluate.evaluate s e p = (s', r) → evaluateProps.io_events_mono s.ffi s'.ffi) ∧ (∀ (s : state τ) e v pes errv s' r, evaluate.evaluate_match s e v pes errv = (s', r) → evaluateProps.io_events_mono s.ffi s'.ffi) ∧ (∀ (s : state υ) e p s' r, evaluate.evaluate_decs s e p = (s', r) → evaluateProps.io_events_mono s.ffi s'.ffi) := by sorry

/- HOL4:
  s = t ==>
  (!s. s.eval_state = t.eval_state /\ s.refs = t.refs /\ s.ffi = t.ffi ==>
    f s = g s) ==>
  (is_clock_io_mono f s <=> is_clock_io_mono g t)
-/
theorem is_clock_io_mono_cong {s t : state σ} {f g : state σ → state σ × result α β} :
  s = t → (∀ s, s.eval_state = t.eval_state ∧ s.refs = t.refs ∧ s.ffi = t.ffi → f s = g s) →
    (is_clock_io_mono f s ↔ is_clock_io_mono g t) := by sorry

/- HOL4:
   is_clock_io_mono (\s. (s,Rval r)) s
-/
theorem is_clock_io_mono_return {s : state σ} {r : α} :
  evaluateProps.is_clock_io_mono (fun s => (s, (result.Rval r : result α β))) s := by sorry

/- HOL4:
   is_clock_io_mono (\s. (s,Rerr r)) s
-/
theorem is_clock_io_mono_err {s : state σ} {r : error_result β} :
  evaluateProps.is_clock_io_mono (fun s => (s, (result.Rerr r : result α β))) s := by sorry

/- HOL4:
   (case x of (a, b) => P a b) = (!a b. x = (a, b) ==> P a b)
-/
theorem pair_CASE_eq_forall {x : α × β} {P : α → β → Prop} :
  (match x with | (a, b) => P a b) ↔ (∀ a b, x = (a, b) → P a b) := by sorry

/- HOL4:
   is_clock_io_mono f s /\ (!s' r. f s = (s', r)
        ==> is_clock_io_mono (g r) s')
    /\ (!s'. g (Rerr (Rabort Rtimeout_error)) s'
        = (s', Rerr (Rabort Rtimeout_error)))
    ==> is_clock_io_mono (\s. case f s of (s', r) => g r s') s
-/
theorem is_clock_io_mono_bind {s : state σ} {f : state σ → state σ × result α β} {g : result α β → state σ → state σ × result γ δ} :
  (evaluateProps.is_clock_io_mono f s ∧ (∀ s' r, f s = (s', r) → evaluateProps.is_clock_io_mono (g r) s') ∧ (∀ s', g (semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error)) s' = (s', semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error)))) → evaluateProps.is_clock_io_mono (fun s => match f s with | (s', r) => g r s') s := by sorry

/- HOL4:
   (~ (s.clock = 0) ==>
        is_clock_io_mono (\s. f (adj_clock 1 0 s)) (dec_clock s))
    ==> is_clock_io_mono (\s. if s.clock = 0
        then (s,Rerr (Rabort Rtimeout_error)) else f s) s
-/
theorem is_clock_io_mono_check {s : state σ} {f : state σ → state σ × result α β} :
  (¬ (s.clock = 0) → evaluateProps.is_clock_io_mono (fun s => f (evaluateProps.adj_clock 1 0 s))
    (evaluate.dec_clock s)) → evaluateProps.is_clock_io_mono (fun s => if s.clock = 0 then (s,
    semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort
    semanticPrimitives.abort.Rtimeout_error)) else f s) s := by sorry

/- HOL4:
  dec_clock (adj_clock 1 0 s) = s
-/
theorem dec_inc_clock :
  evaluate.dec_clock (evaluateProps.adj_clock 1 0 s) = s := by sorry

/- HOL4:
   do_app refs_ffi op vs = SOME res ==>
   LENGTH (FST refs_ffi) <= LENGTH (FST (FST res))
-/
theorem do_app_refs_length :
  semanticPrimitives.do_app refs_ffi oper vs = some res → List.length (Prod.fst refs_ffi) ≤ List.length (Prod.fst
    (Prod.fst res)) := by sorry

/- HOL4:
  ! xs (st:'ffi state).
   is_clock_io_mono (\st'.
    case do_app (st'.refs, st'.ffi) op xs of
      NONE => (st', Rerr (Rabort Rtype_error))
    | SOME ((refs,ffi),r) =>
      (st' with<| refs := refs; ffi := ffi |>, list_result r)) st
-/
theorem is_clock_io_mono_do_app_simple :
  ∀ xs (st : semanticPrimitives.state σ), evaluateProps.is_clock_io_mono (fun st' => match semanticPrimitives.do_app (st'.refs, st'.ffi) oper xs with | none => (st', semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtype_error)) | some ((refs, ffi), r) => (({ st' with refs := refs, ffi := ffi }), evaluate.list_result r)) st := by sorry

/- HOL4:
  !v g. (!st clk. f (st with clock := clk) = f st) /\
  (f st = v \/ f st <> v) /\
  is_clock_io_mono (\st'. g (f st) st') st ==>
  is_clock_io_mono (\st'. g (f st') st') st
-/
theorem is_clock_io_mono_acc_safe {st : state σ} {f : state σ → γ} :
  ∀ (v : γ) (g : γ → state σ → state σ × result α β), ((∀ st clk, f ({ st with clock := clk }) = f st) ∧
      (f st = v ∨ f st ≠ v) ∧ evaluateProps.is_clock_io_mono (fun st' => g (f st) st') st) →
    evaluateProps.is_clock_io_mono (fun st' => g (f st') st') st := by sorry

/- HOL4:
(∀st clk. f (st with clock := clk) ⇔ f st) ∧ is_clock_io_mono (λst'. if f st then j st' else k st') st ⇒
  is_clock_io_mono (λst'. if f st' then j st' else k st') st
-/
theorem is_clock_io_mono_if_safe {st : state σ} {f : state σ → Prop} {j k : state σ → state σ × result α β} :
  ((∀ st clk, f ({ st with clock := clk }) ↔ f st) ∧ evaluateProps.is_clock_io_mono (fun st' => if f st then j st' else k st') st) → evaluateProps.is_clock_io_mono (fun st' => if f st' then j st' else k st') st := by sorry

/- HOL4:
(∀st clk. f (st with clock := clk) = f st) ∧
  is_clock_io_mono (λst'. case f st of NONE => g st' | SOME x => h x st') st ⇒
  is_clock_io_mono (λst'. case f st' of NONE => g st' | SOME x => h x st') st
-/
theorem is_clock_io_mono_option_case_safe {st : state σ} {f : state σ → Option γ} {g : state σ → state σ × result α β} {h : γ → state σ → state σ × result α β} :
  ((∀ st clk, f ({ st with clock := clk }) = f st) ∧ evaluateProps.is_clock_io_mono (fun st' => match f st with | none => g st' | some x => h x st') st) → evaluateProps.is_clock_io_mono (fun st' => match f st' with | none => g st' | some x => h x st') st := by sorry

/- HOL4:
(∀st clk. f (st with clock := clk) = f st) ∧
  is_clock_io_mono (λst'. case f st of No_match => g st' | Match_type_error => h st' | Match env => j env st') st ⇒
  is_clock_io_mono (λst'. case f st' of No_match => g st' | Match_type_error => h st' | Match env => j env st') st
-/
theorem is_clock_io_mono_match_case_safe {st : state σ} {f : state σ → match_result γ} {g h : state σ → state σ × result α β} {j : γ → state σ → state σ × result α β} :
  ((∀ st clk, f ({ st with clock := clk }) = f st) ∧ evaluateProps.is_clock_io_mono (fun st' => match f st with | semanticPrimitives.match_result.No_match => g st' | semanticPrimitives.match_result.Match_type_error => h st' | semanticPrimitives.match_result.Match env => j env st') st) → evaluateProps.is_clock_io_mono (fun st' => match f st' with | semanticPrimitives.match_result.No_match => g st' | semanticPrimitives.match_result.Match_type_error => h st' | semanticPrimitives.match_result.Match env => j env st') st := by sorry

/- HOL4:
(∀st clk. f (st with clock := clk) = f st) ∧
  is_clock_io_mono (λst'. (st',case f st of No_match => g st' | Match_type_error => h st' | Match env => j env st')) st ⇒
  is_clock_io_mono (λst'. (st',case f st' of No_match => g st' | Match_type_error => h st' | Match env => j env st')) st
-/
theorem is_clock_io_mono_match_case_pair_safe {st : state σ} {f : state σ → match_result γ} {g h : state σ → result α β} {j : γ → state σ → result α β} :
  ((∀ st clk, f ({ st with clock := clk }) = f st) ∧ evaluateProps.is_clock_io_mono (fun st' => (st', match f st with | semanticPrimitives.match_result.No_match => g st' | semanticPrimitives.match_result.Match_type_error => h st' | semanticPrimitives.match_result.Match env => j env st')) st) → evaluateProps.is_clock_io_mono (fun st' => (st', match f st' with | semanticPrimitives.match_result.No_match => g st' | semanticPrimitives.match_result.Match_type_error => h st' | semanticPrimitives.match_result.Match env => j env st')) st := by sorry

/- HOL4:
  is_clock_io_mono (λs. do_eval_res vs s) s
-/
theorem is_clock_io_mono_do_eval_res :
  evaluateProps.is_clock_io_mono (fun s => evaluate.do_eval_res vs s) s := by sorry

/- HOL4:
   (!(s : 'ffi state) env es. is_clock_io_mono (\s. evaluate s env es) s) /\
   (!(s : 'ffi state) env v pes err_v.
        is_clock_io_mono (\s. evaluate_match s env v pes err_v) s) /\
   (!(s : 'ffi state) env ds.
        is_clock_io_mono (\s. evaluate_decs s env ds) s)
-/
theorem is_clock_io_mono_evaluate :
  (∀ (s : semanticPrimitives.state σ) env es, evaluateProps.is_clock_io_mono (fun s => evaluate.evaluate s env es) s) ∧ (∀ (s : semanticPrimitives.state σ) env v pes err_v, evaluateProps.is_clock_io_mono (fun s => evaluate.evaluate_match s env v pes err_v) s) ∧ (∀ (s : semanticPrimitives.state σ) env ds, evaluateProps.is_clock_io_mono (fun s => evaluate.evaluate_decs s env ds) s) := by sorry

/- HOL4:
  !s e p. is_clock_io_mono (\s. evaluate_decs s e p) s
-/
theorem is_clock_io_mono_evaluate_decs :
  ∀ (s : state σ) e p, evaluateProps.is_clock_io_mono (fun (s : state σ) => evaluate.evaluate_decs s e p) s := by sorry

/- HOL4:
   (!s. is_clock_io_mono f s)
    ==> f s = (s', r) /\ ~ (r = Rerr (Rabort Rtimeout_error))
    ==> f (s with clock := s.clock + extra)
        = (s' with clock := s'.clock + extra,r)
-/
theorem is_clock_io_mono_extra :
  (∀ s, evaluateProps.is_clock_io_mono f s) → (f s = (s', r) ∧ ¬ (r = semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error))) →
    f ({ s with clock := s.clock + extra }) = (({ s' with clock := s'.clock + extra }), r) := by sorry

/- HOL4:
   (!s. is_clock_io_mono f s)
    ==> io_events_mono (FST(f s)).ffi
     (FST(f (s with clock := s.clock + extra))).ffi
-/
theorem is_clock_io_mono_extra_mono {f : state σ → state σ × result α β} {s : state σ} :
  (∀ s, evaluateProps.is_clock_io_mono f s) → evaluateProps.io_events_mono (Prod.fst (f s)).ffi (Prod.fst (f ({ s with clock := s.clock + extra }))).ffi := by sorry

/- HOL4:
   !(s:'ffi state) env es s' r extra.
    evaluate s env es = (s',r) ∧
    r ≠ Rerr (Rabort Rtimeout_error) ⇒
    evaluate (s with clock := s.clock + extra) env es =
    (s' with clock := s'.clock + extra,r)
-/
theorem evaluate_add_to_clock :
  ∀ (s : semanticPrimitives.state σ) env es s' r extra, (evaluate.evaluate s env es = (s', r) ∧
      r ≠ semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error)) →
    evaluate.evaluate ({ s with clock := s.clock + extra }) env es = (({ s' with clock := s'.clock + extra }), r) := by sorry

/- HOL4:
   !(s:'ffi state) env v pes err_v s' r extra.
    evaluate_match s env v pes err_v = (s', r) ∧
    r ≠ Rerr (Rabort Rtimeout_error) ⇒
    evaluate_match (s with clock := s.clock + extra) env v pes err_v =
      (s' with clock := s'.clock + extra,r)
-/
theorem evaluate_match_add_to_clock :
  ∀ (s : semanticPrimitives.state σ) env v pes err_v s' r extra, (evaluate.evaluate_match s env v pes err_v = (s', r) ∧ r ≠ semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error)) → evaluate.evaluate_match ({ s with clock := s.clock + extra }) env v pes err_v = (({ s' with clock := s'.clock + extra }), r) := by sorry

/- HOL4:
  list_result r = Rval r' ⇔ ∃v. r' = [v] ∧ r = Rval v
-/
theorem list_result_eq_Rval :
  evaluate.list_result r = semanticPrimitives.result.Rval r' ↔ (∃ v, r' = [v] ∧ r = semanticPrimitives.result.Rval
    v) := by sorry

/- HOL4:
  list_result r = Rerr e ⇔ r = Rerr e
-/
theorem list_result_eq_Rerr :
  evaluate.list_result r = semanticPrimitives.result.Rerr e ↔ r = semanticPrimitives.result.Rerr e := by sorry

/- HOL4:
  result_rel (LIST_REL R) Q (list_result r1) (list_result r2) ⇔
  result_rel R Q r1 r2
-/
theorem result_rel_list_result :
  semanticPrimitivesProps.result_rel (list.LIST_REL R) Q (evaluate.list_result r1) (evaluate.list_result r2) ↔
    semanticPrimitivesProps.result_rel R Q r1 r2 := by sorry

/- HOL4:
  list_result x = list_result y ⇒ x = y
-/
theorem list_result_inj :
  evaluate.list_result x = evaluate.list_result y → x = y := by sorry

/- HOL4:
   (∀(s:'ffi state) e p s' r. evaluate s e p = (s',Rval r) ⇒ LENGTH r = LENGTH p) ∧
   (∀(s:'ffi state) e v p er s' r. evaluate_match s e v p er = (s',Rval r) ⇒ LENGTH r = 1) ∧
   (∀(s:'ffi state) e ds s' r. evaluate_decs s e ds = (s',Rval r) ⇒ T)
-/
theorem evaluate_length :
  (∀ (s : semanticPrimitives.state σ) e p s' r, evaluate.evaluate s e p = (s', semanticPrimitives.result.Rval r) → List.length r = List.length p) ∧ (∀ (s : semanticPrimitives.state σ) e v p er s' r, evaluate.evaluate_match s e v p er = (s', semanticPrimitives.result.Rval r) → List.length r = 1) ∧ (∀ (s : semanticPrimitives.state σ) e ds s' r, evaluate.evaluate_decs s e ds = (s', semanticPrimitives.result.Rval r) → True) := by sorry

/- HOL4:
   ∀(s:'ffi state) env. evaluate s env [] = (s,Rval [])
-/
theorem evaluate_nil :
  ∀ (s : semanticPrimitives.state σ) env, evaluate.evaluate s env [] = (s, semanticPrimitives.result.Rval []) := by sorry

/- HOL4:
   ∀(s:'ffi state) env e s' vs. evaluate s env [e] = (s',Rval vs) ⇒ ∃v. vs = [v]
-/
theorem evaluate_sing :
  ∀ (s : semanticPrimitives.state σ) env e s' vs, evaluate.evaluate s env [e] = (s',
    semanticPrimitives.result.Rval vs) → (∃ v, vs = [v]) := by sorry

/- HOL4:
  ∀(s:'ffi state) env e es.
   evaluate s env (e::es) =
     case evaluate s env [e] of
     | (s', Rval vs) =>
      (case evaluate s' env es of
       | (s'', Rval vs') => (s'', Rval (vs++vs'))
       | err => err)
     | err => err
-/
theorem evaluate_cons :
  ∀ (s : semanticPrimitives.state σ) env e es, evaluate.evaluate s env (e :: es) = (match evaluate.evaluate s env [e] with | (s', semanticPrimitives.result.Rval vs) => (match evaluate.evaluate s' env es with | (s'', semanticPrimitives.result.Rval vs') => (s'', semanticPrimitives.result.Rval (vs ++ vs')) | err => err) | err => err) := by sorry

/- HOL4:
  ∀(s:'ffi state) env xs ys.
   evaluate s env (xs ++ ys) =
     case evaluate s env xs of
     | (s', Rval vs) =>
      (case evaluate s' env ys of
       | (s'', Rval vs') => (s'', Rval (vs++vs'))
       | err => err)
     | err => err
-/
theorem evaluate_append :
  ∀ (s : semanticPrimitives.state σ) env xs ys, evaluate.evaluate s env (xs ++ ys) = (match evaluate.evaluate s env xs with | (s', semanticPrimitives.result.Rval vs) => (match evaluate.evaluate s' env ys with | (s'', semanticPrimitives.result.Rval vs') => (s'', semanticPrimitives.result.Rval (vs ++ vs')) | err => err) | err => err) := by sorry

/- HOL4:
   ∀(s:'ffi state) env.
    evaluate_decs s env [] = (s,Rval <| v := nsEmpty; c := nsEmpty |>)
-/
theorem evaluate_decs_nil :
  ∀ (s : semanticPrimitives.state σ) env, evaluate.evaluate_decs s env [] = (s, semanticPrimitives.result.Rval ({ v := «namespace».nsEmpty, c := «namespace».nsEmpty })) := by sorry

/- HOL4:
  ∀(s:'ffi state) env d ds.
   evaluate_decs s env (d::ds) =
     case evaluate_decs s env [d] of
     | (s1, Rval env1) =>
      (case evaluate_decs s1 (extend_dec_env env1 env) ds of
       | (s2, r) => (s2, combine_dec_result env1 r)
       | err => err)
     | err => err
-/
theorem evaluate_decs_cons :
  ∀ (s : state σ) env d ds,
    evaluate.evaluate_decs s env (d :: ds) =
      match evaluate.evaluate_decs s env [d] with
      | (s₁, .Rval env₁) =>
        match evaluate.evaluate_decs s₁ (extend_dec_env env₁ env) ds with
        | (s₂, r) => (s₂, combine_dec_result env₁ r)
      | err => err := by sorry

/- HOL4:
  ∀ds1 s env ds2.
    evaluate_decs s env (ds1 ++ ds2) =
    case evaluate_decs s env ds1 of
      (s1,Rval env1) =>
        (case evaluate_decs s1 (extend_dec_env env1 env) ds2 of
           (s2,r) => (s2,combine_dec_result env1 r))
    | (s1,Rerr v7) => (s1,Rerr v7)
-/
theorem evaluate_decs_append :
  ∀ ds1 (s : state σ) env ds2, evaluate.evaluate_decs s env (ds1 ++ ds2) = (match evaluate.evaluate_decs s env ds1 with | (s1, semanticPrimitives.result.Rval env1) => (match evaluate.evaluate_decs s1 (semanticPrimitives.extend_dec_env env1 env) ds2 with | (s2, r) => (s2, semanticPrimitives.combine_dec_result env1 r)) | (s1, semanticPrimitives.result.Rerr v7) => (s1, semanticPrimitives.result.Rerr v7)) := by sorry

/- HOL4:
   evaluate_match s e v p er = (s',r) ⇒
   ∃r'. r = list_result r'
-/
theorem evaluate_match_list_result {v : semanticPrimitives.v} :
  evaluate.evaluate_match s e v p er = (s', r) → (∃ r', r = evaluate.list_result r') := by sorry

/- HOL4:
   !s e p s' r extra.
   evaluate_decs s e p = (s',r) ∧
   r ≠ Rerr (Rabort Rtimeout_error) ⇒
   evaluate_decs (s with clock := s.clock + extra) e p =
   (s' with clock := s'.clock + extra,r)
-/
theorem evaluate_decs_add_to_clock :
  ∀ (s : state σ) e p s' r extra, (evaluate.evaluate_decs s e p = (s', r) ∧
      r ≠ semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error)) →
    evaluate.evaluate_decs ({ s with clock := s.clock + extra }) e p = (({ s' with clock := s'.clock + extra }), r) := by sorry

/- HOL4:
  !(k:num) k'. ?extra. k = k' + extra ∨ k' = k + extra
-/
theorem add_lemma :
  ∀ (k : Nat) k', ∃ extra, k = k' + extra ∨ k' = k + extra := by sorry

/- HOL4:
  (s with clock := k).ffi = s.ffi
-/
theorem with_clock_ffi {s : state σ} :
  ({ s with clock := k }).ffi = s.ffi := by sorry

/- HOL4:
 !s e p s1 r1 s2 r2 k1 k2.
  evaluate_decs (s with clock := k1) e p = (s1,r1) ∧
  evaluate_decs (s with clock := k2) e p = (s2,r2)
  ⇒
  case (r1,r2) of
  | (Rerr (Rabort Rtimeout_error), Rerr (Rabort Rtimeout_error)) =>
    T
  | (Rerr (Rabort Rtimeout_error), _) =>
    k1 < k2
  | (_, Rerr (Rabort Rtimeout_error)) =>
    k2 < k1
  | _ =>
    s1.ffi = s2.ffi ∧ r1 = r2
-/
theorem evaluate_decs_clock_determ :
  ∀ (s : state σ) e p s₁ r₁ s₂ r₂ k₁ k₂,
    evaluate.evaluate_decs { s with clock := k₁ } e p = (s₁, r₁) ∧
    evaluate.evaluate_decs { s with clock := k₂ } e p = (s₂, r₂) →
      match r₁, r₂ with
      | .Rerr (.Rabort .Rtimeout_error), .Rerr (.Rabort .Rtimeout_error) => True
      | .Rerr (.Rabort .Rtimeout_error), _ => k₁ < k₂
      | _, .Rerr (.Rabort .Rtimeout_error) => k₂ < k₁
      | _, _ => s₁.ffi = s₂.ffi ∧ r₁ = r₂ := by sorry

/- HOL4:
   (∀(s:'ffi state) e d extra.
     io_events_mono (FST(evaluate s e d)).ffi
     (FST(evaluate (s with clock := s.clock + extra) e d)).ffi) ∧
   (∀(s:'ffi state) e v d er extra.
     io_events_mono (FST(evaluate_match s e v d er)).ffi
     (FST(evaluate_match (s with clock := s.clock + extra) e v d er)).ffi)
-/
theorem evaluate_add_to_clock_io_events_mono :
  (∀ (s : semanticPrimitives.state σ) e d extra, evaluateProps.io_events_mono (Prod.fst (evaluate.evaluate s e d)).ffi (Prod.fst (evaluate.evaluate ({ s with clock := s.clock + extra }) e d)).ffi) ∧ (∀ (s : semanticPrimitives.state σ) e v d er extra, evaluateProps.io_events_mono (Prod.fst (evaluate.evaluate_match s e v d er)).ffi (Prod.fst (evaluate.evaluate_match ({ s with clock := s.clock + extra }) e v d er)).ffi) := by sorry

/- HOL4:
   ∀s e d.
    io_events_mono
    (FST(evaluate_decs s e d)).ffi
    (FST(evaluate_decs (s with clock := s.clock + extra) e d)).ffi
-/
theorem evaluate_decs_add_to_clock_io_events_mono :
  ∀ (s : state σ) e d, evaluateProps.io_events_mono (Prod.fst (evaluate.evaluate_decs s e d)).ffi (Prod.fst (evaluate.evaluate_decs ({ s with clock := s.clock + extra }) e d)).ffi := by sorry

/- HOL4:
   ∀k1 k2 s e p.
    k1 ≤ k2 ⇒
    io_events_mono
    (FST (evaluate_decs (s with clock := k1) e p)).ffi
    (FST (evaluate_decs (s with clock := k2) e p)).ffi
-/
theorem evaluate_decs_ffi_mono_clock :
  ∀ k1 k2 (s : state σ) e p, k1 ≤ k2 → evaluateProps.io_events_mono (Prod.fst (evaluate.evaluate_decs ({ s with clock := k1 }) e p)).ffi (Prod.fst (evaluate.evaluate_decs ({ s with clock := k2 }) e p)).ffi := by sorry

/- HOL4:
   (evaluate (s:'ffi state) env es = (s',res1) ==>
    s.next_type_stamp ≤ s'.next_type_stamp) /\
   (evaluate_match (s:'ffi state) env v pes err_v = (s',res2) ==>
    s.next_type_stamp ≤ s'.next_type_stamp) /\
   (evaluate_decs (s:'ffi state) env ds = (s',res3) ==>
    s.next_type_stamp ≤ s'.next_type_stamp)
-/
theorem evaluate_next_type_stamp_mono {v : semanticPrimitives.v} :
  (evaluate.evaluate (s : semanticPrimitives.state σ) env es = (s', res1) → s.next_type_stamp ≤ s'.next_type_stamp) ∧ (evaluate.evaluate_match (s : semanticPrimitives.state σ) env v pes err_v = (s', res2) → s.next_type_stamp ≤ s'.next_type_stamp) ∧ (evaluate.evaluate_decs (s : semanticPrimitives.state σ) env ds = (s', res3) → s.next_type_stamp ≤ s'.next_type_stamp) := by sorry

/- HOL4:
   (evaluate (s:'ffi state) env es = (s',res1) ==>
    s.next_exn_stamp ≤ s'.next_exn_stamp) /\
   (evaluate_match (s:'ffi state) env v pes err_v = (s',res2) ==>
    s.next_exn_stamp ≤ s'.next_exn_stamp) /\
   (evaluate_decs (s:'ffi state) env ds = (s',res3) ==>
    s.next_exn_stamp ≤ s'.next_exn_stamp)
-/
theorem evaluate_next_exn_stamp_mono {v : semanticPrimitives.v} :
  (evaluate.evaluate (s : semanticPrimitives.state σ) env es = (s', res1) → s.next_exn_stamp ≤ s'.next_exn_stamp) ∧ (evaluate.evaluate_match (s : semanticPrimitives.state σ) env v pes err_v = (s', res2) → s.next_exn_stamp ≤ s'.next_exn_stamp) ∧ (evaluate.evaluate_decs (s : semanticPrimitives.state σ) env ds = (s', res3) → s.next_exn_stamp ≤ s'.next_exn_stamp) := by sorry

/- HOL4:
(pair_CASE p f = v ⇔ ∃x y. p = (x,y) ∧ f x y = v) ∧
  (result_CASE x f f0 = v ⇔ (∃a. x = Rval a ∧ f a = v) ∨ ∃e. x = Rerr e ∧ f0 e = v) ∧
  (error_result_CASE x f f0 = v ⇔ (∃a. x = Rraise a ∧ f a = v) ∨ ∃a. x = Rabort a ∧ f0 a = v) ∧
  ((if x then t1 else t2) = v ⇔ (x ⇔ T) ∧ t1 = v ∨ (x ⇔ F) ∧ t2 = v) ∧
  (option_CASE opt nc sc = v ⇔ opt = NONE ∧ nc = v ∨ ∃x. opt = SOME x ∧ sc x = v) ∧
  (list_CASE x v f = v' ⇔ x = [] ∧ v = v' ∨ ∃a l. x = a::l ∧ f a l = v') ∧
  (exp_or_val_CASE x f f0 = v ⇔ (∃e. x = Exp e ∧ f e = v) ∨ ∃v'. x = Val v' ∧ f0 v' = v) ∧
  (match_result_CASE x v v0 f = v' ⇔ x = No_match ∧ v = v' ∨ x = Match_type_error ∧ v0 = v' ∨ ∃a. x = Match a ∧ f a = v')
-/
theorem evaluate_case_eqs {p : α × β} {fp : α → β → γ} {vp : γ}
    {xr : result α β} {fr : α → γ} {fr₀ : error_result β → γ}
    {xe : error_result α} {fe : α → β} {fe₀ : abort → β} {ve : β}
    {xb : Prop} {t₁ t₂ vb : α} {opt : Option α} {nc : β} {sc : α → β}
    {xs : List α} {fl : α → List α → β} {vl : β}
    {xev : exp_or_val} {fexp : exp → α} {fval : v → α}
    {xm : match_result α} {tm : β} {fm : α → β} :
  (pair.pair_CASE p fp = vp ↔ ∃ x y, p = (x, y) ∧ fp x y = vp) ∧
    (result_CASE xr fr fr₀ = vp ↔ (∃ a, xr = .Rval a ∧ fr a = vp) ∨
      (∃ e, xr = .Rerr e ∧ fr₀ e = vp)) ∧
    (error_result_CASE xe fe fe₀ = ve ↔ (∃ a, xe = .Rraise a ∧ fe a = ve) ∨
      (∃ a, xe = .Rabort a ∧ fe₀ a = ve)) ∧
    ((if xb then t₁ else t₂) = vb ↔ ((xb ↔ True) ∧ t₁ = vb) ∨ ((xb ↔ False) ∧ t₂ = vb)) ∧
    (option.option_CASE opt nc sc = ve ↔ (opt = none ∧ nc = ve) ∨ (∃ x, opt = some x ∧ sc x = ve)) ∧
    (list.list_CASE xs ve fl = vl ↔ (xs = [] ∧ ve = vl) ∨ (∃ a l, xs = a :: l ∧ fl a l = vl)) ∧
    (exp_or_val_CASE xev fexp fval = vb ↔ (∃ e, xev = .Exp e ∧ fexp e = vb) ∨
      (∃ v', xev = .Val v' ∧ fval v' = vb)) ∧
    (match_result_CASE xm ve tm fm = vl ↔ (xm = .No_match ∧ ve = vl) ∨
      (xm = .Match_type_error ∧ tm = vl) ∨ (∃ a, xm = .Match a ∧ fm a = vl)) := by sorry

/- HOL4:
  evaluate st env (REVERSE es) = (st', Rval vs) ⇒
  evaluate st env [App PtrEq es] =
  case REVERSE vs of
    [v1; v2] =>
      (case do_eq v1 v2 of
         Eq_type_error => (st', Rerr (Rabort Rtype_error))
       | Eq_val b =>
           (st' with ptr_eq_oracle :=
              (0 =+ shift_seq 1 (st'.ptr_eq_oracle 0)) st'.ptr_eq_oracle,
            Rval [Boolv (b ∧ st'.ptr_eq_oracle 0 0)]))
  | _ => (st', Rerr (Rabort Rtype_error))
-/
theorem evaluate_App_PtrEq :
  evaluate.evaluate st env (List.reverse es) = (st', .Rval vs) →
    evaluate.evaluate st env [.App .PtrEq es] =
      match List.reverse vs with
      | [v₁, v₂] =>
        match do_eq v₁ v₂ with
        | .Eq_type_error => (st', .Rerr (.Rabort .Rtype_error))
        | .Eq_val b =>
          ({ st' with ptr_eq_oracle :=
              combin.UPDATE 0 (misc.shift_seq 1 (st'.ptr_eq_oracle 0)) st'.ptr_eq_oracle },
            .Rval [Boolv (b && st'.ptr_eq_oracle 0 0)])
      | _ => (st', .Rerr (.Rabort .Rtype_error)) := by sorry

/- HOL4:
  evaluate st env [App PtrEq es] = (st', Rval [v]) ⇒
  ∃st1 v1 v2 b.
    evaluate st env (REVERSE es) = (st1, Rval [v2; v1]) ∧
    st' = st1 with ptr_eq_oracle :=
            (0 =+ shift_seq 1 (st1.ptr_eq_oracle 0)) st1.ptr_eq_oracle ∧
    v = Boolv b ∧
    (b ⇒ do_eq v1 v2 = Eq_val T)
-/
theorem ptr_eq_sound {v : semanticPrimitives.v} :
  evaluate.evaluate st env [ast.exp.App ast.op.PtrEq es] = (st', semanticPrimitives.result.Rval [v]) →
    (∃ st1 v1 v2 b, evaluate.evaluate st env (List.reverse es) = (st1, semanticPrimitives.result.Rval [v2, v1]) ∧
      st' = ({ st1 with ptr_eq_oracle := combin.UPDATE 0 (misc.shift_seq 1 (st1.ptr_eq_oracle 0)) st1.ptr_eq_oracle }) ∧
      v = semanticPrimitives.Boolv b ∧ (b = true → semanticPrimitives.do_eq v1 v2 = semanticPrimitives.eq_result.Eq_val true)) := by sorry

/- HOL4:
  do_eval_res vs s = (s1,r) ⇒
  s1.next_type_stamp = s.next_type_stamp ∧
  s1.next_exn_stamp = s.next_exn_stamp ∧
  do_eval_res vs (s with next_type_stamp := k) =
    (s1 with next_type_stamp := k,r) ∧
  do_eval_res vs (s with next_exn_stamp := k) =
    (s1 with next_exn_stamp := k,r)
-/
theorem do_eval_res_stamps :
  evaluate.do_eval_res vs s = (s1, r) → (s1.next_type_stamp = s.next_type_stamp ∧
      s1.next_exn_stamp = s.next_exn_stamp ∧ evaluate.do_eval_res vs ({ s with next_type_stamp := k }) = (({ s1 with next_type_stamp :=
            k }), r) ∧ evaluate.do_eval_res vs ({ s with next_exn_stamp := k }) = (({ s1 with next_exn_stamp :=
            k }), r)) := by sorry

/- HOL4:
  (∀(s0:'a state) env xs s1 res.
     evaluate s0 env xs = (s1,res) ==>
     (s1.next_type_stamp = s0.next_type_stamp ==>
        !k. evaluate (s0 with next_type_stamp := k) env xs =
            (s1 with next_type_stamp := k,res)) ∧
     (s1.next_exn_stamp = s0.next_exn_stamp ==>
        !k. evaluate (s0 with next_exn_stamp := k) env xs =
            (s1 with next_exn_stamp := k,res))) ∧
  (∀(s0:'a state) env v pes errv s1 res.
     evaluate_match s0 env v pes errv = (s1,res) ==>
     (s1.next_type_stamp = s0.next_type_stamp ==>
        !k. evaluate_match (s0 with next_type_stamp := k) env v pes errv =
            (s1 with next_type_stamp := k,res)) ∧
     (s1.next_exn_stamp = s0.next_exn_stamp ==>
        !k. evaluate_match (s0 with next_exn_stamp := k) env v pes errv =
            (s1 with next_exn_stamp := k,res))) ∧
  (∀(s0:'a state) env ds s1 res.
     evaluate_decs s0 env ds = (s1,res) ==>
     (s1.next_type_stamp = s0.next_type_stamp ==>
        !k. evaluate_decs (s0 with next_type_stamp := k) env ds =
            (s1 with next_type_stamp := k,res)) ∧
     (s1.next_exn_stamp = s0.next_exn_stamp ==>
        !k. evaluate_decs (s0 with next_exn_stamp := k) env ds =
            (s1 with next_exn_stamp := k,res)))
-/
theorem evaluate_set_next_stamps :
  (∀ (s0 : semanticPrimitives.state α) env xs s1 res, evaluate.evaluate s0 env xs = (s1, res) → ((s1.next_type_stamp = s0.next_type_stamp → (∀ k, evaluate.evaluate ({ s0 with next_type_stamp := k }) env xs = (({ s1 with next_type_stamp := k }), res))) ∧ (s1.next_exn_stamp = s0.next_exn_stamp → (∀ k, evaluate.evaluate ({ s0 with next_exn_stamp := k }) env xs = (({ s1 with next_exn_stamp := k }), res))))) ∧ (∀ (s0 : semanticPrimitives.state α) env v pes errv s1 res, evaluate.evaluate_match s0 env v pes errv = (s1, res) → ((s1.next_type_stamp = s0.next_type_stamp → (∀ k, evaluate.evaluate_match ({ s0 with next_type_stamp := k }) env v pes errv = (({ s1 with next_type_stamp := k }), res))) ∧ (s1.next_exn_stamp = s0.next_exn_stamp → (∀ k, evaluate.evaluate_match ({ s0 with next_exn_stamp := k }) env v pes errv = (({ s1 with next_exn_stamp := k }), res))))) ∧ (∀ (s0 : semanticPrimitives.state α) env ds s1 res, evaluate.evaluate_decs s0 env ds = (s1, res) → ((s1.next_type_stamp = s0.next_type_stamp → (∀ k, evaluate.evaluate_decs ({ s0 with next_type_stamp := k }) env ds = (({ s1 with next_type_stamp := k }), res))) ∧ (s1.next_exn_stamp = s0.next_exn_stamp → (∀ k, evaluate.evaluate_decs ({ s0 with next_exn_stamp := k }) env ds = (({ s1 with next_exn_stamp := k }), res))))) := by sorry

/- HOL4:
  call_FFI ffi s conf bytes = FFI_return ffi bytes' <=>
  (s = ExtCall «» /\ bytes' = bytes)
-/
theorem call_FFI_return_unchanged :
  _root_.ffi.call_FFI ffi s conf bytes = _root_.ffi.ffi_result.FFI_return ffi bytes' ↔ (s =
    _root_.ffi.ffiname.ExtCall (mlstring.ofString "" ) ∧ bytes' = bytes) := by sorry

/- HOL4:
  do_app (refs, ffi) op vs = SOME ((refs',ffi),r) ==>
  (∀outcome. r ≠ Rerr (Rabort (Rffi_error outcome))) ==>
  !ffi2. do_app (refs, ffi2) op vs = SOME ((refs',ffi2), r)
-/
theorem do_app_ffi_unchanged :
  semanticPrimitives.do_app (refs, ffi) oper vs = some ((refs', ffi), r) → (∀ outcome, r ≠
    semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort (semanticPrimitives.abort.Rffi_error
    outcome))) → (∀ (ffi2 : ffi_state τ), semanticPrimitives.do_app (refs, ffi2) oper vs = some ((refs', ffi2),
    r)) := by sorry

/- HOL4:
  (∀(s:'a state) env e s' r.
     evaluate s env e = (s',r) ∧
     s'.ffi = s.ffi ∧
     (∀outcome. r ≠ Rerr(Rabort(Rffi_error outcome)))
     ⇒
     ∀nffi : 'b ffi_state.
     evaluate (s with ffi := nffi) env e = (s' with ffi := nffi, r)) ∧
  (∀(s:'a state) env v pes errv s' r.
     evaluate_match s env v pes errv = (s',r) ∧
     s'.ffi = s.ffi ∧
     (∀outcome. r ≠ Rerr(Rabort(Rffi_error outcome)))
     ⇒
     ∀nffi : 'b ffi_state.
     evaluate_match (s with ffi := nffi) env v pes errv =
        (s' with ffi := nffi, r)) ∧
  (∀(s:'a state) env ds s' r.
     evaluate_decs s env ds = (s',r) ∧
     s'.ffi = s.ffi ∧
     (∀outcome. r ≠ Rerr(Rabort(Rffi_error outcome)))
     ⇒
     ∀nffi : 'b ffi_state.
     evaluate_decs (s with ffi := nffi) env ds =
        (s' with ffi := nffi, r))
-/
theorem evaluate_ffi_intro :
  (∀ (s : semanticPrimitives.state α) env e s' r, (evaluate.evaluate s env e = (s', r) ∧ s'.ffi = s.ffi ∧ (∀ outcome, r ≠ semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort (semanticPrimitives.abort.Rffi_error outcome)))) → (∀ (nffi : ffi.ffi_state β), evaluate.evaluate (⟨s.clock, s.refs, nffi, s.next_type_stamp, s.next_exn_stamp, s.eval_state, s.ptr_eq_oracle, s.eval_oracle⟩) env e = ((⟨s'.clock, s'.refs, nffi, s'.next_type_stamp, s'.next_exn_stamp, s'.eval_state, s'.ptr_eq_oracle, s'.eval_oracle⟩), r))) ∧ (∀ (s : semanticPrimitives.state α) env v pes errv s' r, (evaluate.evaluate_match s env v pes errv = (s', r) ∧ s'.ffi = s.ffi ∧ (∀ outcome, r ≠ semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort (semanticPrimitives.abort.Rffi_error outcome)))) → (∀ (nffi : ffi.ffi_state β), evaluate.evaluate_match (⟨s.clock, s.refs, nffi, s.next_type_stamp, s.next_exn_stamp, s.eval_state, s.ptr_eq_oracle, s.eval_oracle⟩) env v pes errv = ((⟨s'.clock, s'.refs, nffi, s'.next_type_stamp, s'.next_exn_stamp, s'.eval_state, s'.ptr_eq_oracle, s'.eval_oracle⟩), r))) ∧ (∀ (s : semanticPrimitives.state α) env ds s' r, (evaluate.evaluate_decs s env ds = (s', r) ∧ s'.ffi = s.ffi ∧ (∀ outcome, r ≠ semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort (semanticPrimitives.abort.Rffi_error outcome)))) → (∀ (nffi : ffi.ffi_state β), evaluate.evaluate_decs (⟨s.clock, s.refs, nffi, s.next_type_stamp, s.next_exn_stamp, s.eval_state, s.ptr_eq_oracle, s.eval_oracle⟩) env ds = ((⟨s'.clock, s'.refs, nffi, s'.next_type_stamp, s'.next_exn_stamp, s'.eval_state, s'.ptr_eq_oracle, s'.eval_oracle⟩), r))) := by sorry

/- HOL4:
   is_clock_io_mono f s
    ==> f s = (s', r) /\ ~ (r = Rerr (Rabort Rtimeout_error))
    ==> ?ck0. f (s with clock := ck0) = (s' with clock := ck1, r)
-/
theorem is_clock_io_mono_set_clock :
  evaluateProps.is_clock_io_mono f s → (f s = (s', r) ∧ ¬ (r = semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error))) →
    (∃ ck0, f ({ s with clock := ck0 }) = (({ s' with clock := ck1 }), r)) := by sorry

/- HOL4:
   !(s:'ffi state) env exps s1 res.
      evaluate s env exps = (s1,res) /\
      res <> Rerr (Rabort Rtimeout_error) ==>
      !ck. ?ck1. evaluate (s with clock := ck1) env exps =
                   (s1 with clock := ck,res)
-/
theorem evaluate_set_clock :
  ∀ (s : semanticPrimitives.state σ) env exps s1 res, (evaluate.evaluate s env exps = (s1, res) ∧
      res ≠ semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error)) →
    (∀ ck, ∃ ck1, evaluate.evaluate ({ s with clock := ck1 }) env exps = (({ s1 with clock := ck }), res)) := by sorry

/- HOL4:
   !s env decs s1 res.
      evaluate_decs s env decs = (s1,res) /\
      res <> Rerr (Rabort Rtimeout_error) ==>
      !ck. ?ck1. evaluate_decs (s with clock := ck1) env decs =
                   (s1 with clock := ck,res)
-/
theorem evaluate_decs_set_clock :
  ∀ (s : state σ) env decs s1 res, (evaluate.evaluate_decs s env decs = (s1, res) ∧
      res ≠ semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error)) →
    (∀ ck, ∃ ck1, evaluate.evaluate_decs ({ s with clock := ck1 }) env decs = (({ s1 with clock := ck }), res)) := by sorry

/- HOL4:
   is_clock_io_mono f s
    ==> f s = (s', r) /\ s'.clock = 0 /\ r <> Rerr (Rabort Rtimeout_error)
        /\ s.clock > k
    ==> (?s''. f (s with clock := k) = (s'', Rerr (Rabort Rtimeout_error)) /\
               io_events_mono s''.ffi s'.ffi)
-/
theorem is_clock_io_mono_minimal :
  evaluateProps.is_clock_io_mono f s → (f s = (s', r) ∧ s'.clock = 0 ∧
      r ≠ semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error) ∧
      s.clock > k) → (∃ s'', f ({ s with clock := k }) = (s'', semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error)) ∧
      evaluateProps.io_events_mono s''.ffi s'.ffi) := by sorry

/- HOL4:
   (!(s:'ffi state) env es s' r k.
    evaluate s env es = (s',r) ∧
    s'.clock = 0 ∧
    r ≠ Rerr (Rabort Rtimeout_error) ∧
    s.clock > k
    ==>
    ?s''.
      evaluate (s with clock := k) env es =
      (s'',Rerr (Rabort Rtimeout_error)) /\
      io_events_mono s''.ffi s'.ffi)
-/
theorem evaluate_minimal_clock :
  ∀ (s : semanticPrimitives.state σ) env es s' r k, (evaluate.evaluate s env es = (s', r) ∧
      s'.clock = 0 ∧ r ≠ semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error) ∧
      s.clock > k) → (∃ s'', evaluate.evaluate ({ s with clock := k }) env es = (s'', semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error)) ∧
      evaluateProps.io_events_mono s''.ffi s'.ffi) := by sorry

/- HOL4:
   (!(s:'ffi state) env v pes err_v s' r k.
    evaluate_match s env v pes err_v = (s',r) ∧
    s'.clock = 0 ∧
    r ≠ Rerr (Rabort Rtimeout_error) ∧
    s.clock > k
    ==>
    ?s''.
      evaluate_match (s with clock := k) env v pes err_v =
      (s'',Rerr (Rabort Rtimeout_error)) /\
      io_events_mono s''.ffi s'.ffi)
-/
theorem evaluate_match_minimal_clock :
  ∀ (s : semanticPrimitives.state σ) env v pes err_v s' r k, (evaluate.evaluate_match s env v pes err_v = (s', r) ∧ s'.clock = 0 ∧ r ≠ semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error) ∧ s.clock > k) → (∃ s'', evaluate.evaluate_match ({ s with clock := k }) env v pes err_v = (s'', semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error)) ∧ evaluateProps.io_events_mono s''.ffi s'.ffi) := by sorry

/- HOL4:
   evaluate st env xs = (st', res) /\
   res <> Rerr (Rabort Rtimeout_error) ==>
   !k. ?ck res1 st1.
   evaluate (st with clock := k) env xs = (st1, res1) /\
   (res1 = res /\ st1 = (st' with clock := ck) \/
    res1 = Rerr (Rabort Rtimeout_error) /\
    io_events_mono st1.ffi st'.ffi)
-/
theorem evaluate_set_init_clock :
  (evaluate.evaluate st env xs = (st', res) ∧ res ≠ semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error)) →
    (∀ k, ∃ ck res1 st1, evaluate.evaluate ({ st with clock := k }) env xs = (st1, res1) ∧
      ((res1 = res ∧ st1 = ({ st' with clock := ck })) ∨ (res1 = semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error) ∧
          evaluateProps.io_events_mono st1.ffi st'.ffi))) := by sorry

/- HOL4:
  can_pmatch_all envC refs ps v <=>
  EVERY (\p. pmatch envC refs p v [] <> Match_type_error) ps
-/
theorem can_pmatch_all_EVERY {v : semanticPrimitives.v} :
  semanticPrimitives.can_pmatch_all envC refs ps v ↔ list.EVERY (fun p => semanticPrimitives.pmatch envC refs p v [] ≠ semanticPrimitives.match_result.Match_type_error) ps := by sorry

/- HOL4:
   same_type t1 t2 /\ same_type t1 t3 ==> same_type t2 t3
-/
theorem same_type_trans :
  (semanticPrimitives.same_type t1 t2 ∧ semanticPrimitives.same_type t1 t3) → semanticPrimitives.same_type t2 t3 := by sorry

/- HOL4:
  (∀(s:'ffi state) env es s' r.
     evaluate s env es = (s',r) ⇒ LENGTH s.refs ≤ LENGTH s'.refs) ∧
  (∀(s:'ffi state) env v pes err_v s' r.
     evaluate_match s env v pes err_v = (s',r) ⇒ LENGTH s.refs ≤ LENGTH s'.refs)
-/
theorem evaluate_refs_length_mono :
  (∀ (s : semanticPrimitives.state σ) env es s' r, evaluate.evaluate s env es = (s', r) → List.length s.refs ≤ List.length s'.refs) ∧ (∀ (s : semanticPrimitives.state σ) env v pes err_v s' r, evaluate.evaluate_match s env v pes err_v = (s', r) → List.length s.refs ≤ List.length s'.refs) := by sorry

/- HOL4:
  combine_dec_result env r = Rerr e <=> r = Rerr e
-/
theorem combine_dec_result_eq_Rerr :
  semanticPrimitives.combine_dec_result env r = semanticPrimitives.result.Rerr e ↔ r =
    semanticPrimitives.result.Rerr e := by sorry

/- HOL4:
  do_eval_init vs NONE = NONE ∧ do_eval vs NONE = NONE
-/
theorem do_eval_NONE :
  semanticPrimitives.do_eval_init vs none = none ∧ semanticPrimitives.do_eval vs none = none := by sorry

/- HOL4:
  (! (s:'ffi state) env exps s' res.
     evaluate s env exps = (s', res) /\
     s.eval_state = NONE /\
     res <> Rerr (Rabort Rtype_error) ==>
     s'.eval_state = NONE /\
     evaluate (s with eval_state := es) env exps =
     (s' with eval_state := es, res))
  /\
  (! (s:'ffi state) env x pes err_x s' res.
     evaluate_match s env x pes err_x = (s', res) /\
     s.eval_state = NONE /\
     res <> Rerr (Rabort Rtype_error) ==>
     s'.eval_state = NONE /\
     evaluate_match (s with eval_state := es) env x pes err_x =
     (s' with eval_state := es, res))
  /\
  (! (s:'ffi state) env decs s' res.
     evaluate_decs s env decs = (s', res) /\
     s.eval_state = NONE /\
     res <> Rerr (Rabort Rtype_error) ==>
     s'.eval_state = NONE /\
     evaluate_decs (s with eval_state := es) env decs =
     (s' with eval_state := es, res))
-/
theorem eval_no_eval_simulation :
  (∀ (s : semanticPrimitives.state σ) env exps s' res, (evaluate.evaluate s env exps = (s', res) ∧ s.eval_state = none ∧ res ≠ semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtype_error)) → (s'.eval_state = none ∧ evaluate.evaluate ({ s with eval_state := es }) env exps = (({ s' with eval_state := es }), res))) ∧ (∀ (s : semanticPrimitives.state σ) env x pes err_x s' res, (evaluate.evaluate_match s env x pes err_x = (s', res) ∧ s.eval_state = none ∧ res ≠ semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtype_error)) → (s'.eval_state = none ∧ evaluate.evaluate_match ({ s with eval_state := es }) env x pes err_x = (({ s' with eval_state := es }), res))) ∧ (∀ (s : semanticPrimitives.state σ) env decs s' res, (evaluate.evaluate_decs s env decs = (s', res) ∧ s.eval_state = none ∧ res ≠ semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtype_error)) → (s'.eval_state = none ∧ evaluate.evaluate_decs ({ s with eval_state := es }) env decs = (({ s' with eval_state := es }), res))) := by sorry

/- HOL4:
  (∀(s:'ffi state) env exps s' res.
     evaluate s env exps = (s',res) ∧ s.eval_state = NONE ⇒
     s'.eval_state = NONE ∧
     evaluate (s with eval_oracle := eo) env exps =
       (s' with eval_oracle := eo,res)) ∧
  (∀(s:'ffi state) env x pes err_x s' res.
     evaluate_match s env x pes err_x = (s',res) ∧ s.eval_state = NONE ⇒
     s'.eval_state = NONE ∧
     evaluate_match (s with eval_oracle := eo) env x pes err_x =
       (s' with eval_oracle := eo,res)) ∧
  (∀(s:'ffi state) env decs s' res.
     evaluate_decs s env decs = (s',res) ∧ s.eval_state = NONE ⇒
     s'.eval_state = NONE ∧
     evaluate_decs (s with eval_oracle := eo) env decs =
       (s' with eval_oracle := eo,res))
-/
theorem eval_no_eval_oracle :
  (∀ (s : semanticPrimitives.state σ) env exps s' res, (evaluate.evaluate s env exps = (s', res) ∧ s.eval_state = none) → (s'.eval_state = none ∧ evaluate.evaluate ({ s with eval_oracle := eo }) env exps = (({ s' with eval_oracle := eo }), res))) ∧ (∀ (s : semanticPrimitives.state σ) env x pes err_x s' res, (evaluate.evaluate_match s env x pes err_x = (s', res) ∧ s.eval_state = none) → (s'.eval_state = none ∧ evaluate.evaluate_match ({ s with eval_oracle := eo }) env x pes err_x = (({ s' with eval_oracle := eo }), res))) ∧ (∀ (s : semanticPrimitives.state σ) env decs s' res, (evaluate.evaluate_decs s env decs = (s', res) ∧ s.eval_state = none) → (s'.eval_state = none ∧ evaluate.evaluate_decs ({ s with eval_oracle := eo }) env decs = (({ s' with eval_oracle := eo }), res))) := by sorry

/- HOL4:
  evaluate s0 env xs = (s1, res) /\
  (!outcome. res <> Rerr (Rabort (Rffi_error outcome))) /\
  s1.ffi = s0.ffi /\
  s1.next_type_stamp = s0.next_type_stamp /\
  s1.next_exn_stamp = s0.next_exn_stamp /\
  s0.eval_state = NONE /\
  res <> Rerr (Rabort Rtype_error) /\
  s.refs = s0.refs
  ==>
  ?ck1 ck2.
    evaluate (s with <| clock := ck1; ptr_eq_oracle := s0.ptr_eq_oracle |>)
      env xs =
    (s with <| refs := s1.refs; clock := ck2;
               ptr_eq_oracle := s1.ptr_eq_oracle |>, res)
-/
theorem evaluate_ffi_etc_intro {s0 : state σ} {s : state τ} :
  (evaluate.evaluate s0 env xs = (s1, res) ∧ (∀ outcome, res ≠ semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort (semanticPrimitives.abort.Rffi_error outcome))) ∧
      s1.ffi = s0.ffi ∧ s1.next_type_stamp = s0.next_type_stamp ∧
      s1.next_exn_stamp = s0.next_exn_stamp ∧ s0.eval_state = none ∧
      res ≠ semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtype_error) ∧
      s.refs = s0.refs) → (∃ ck1 ck2, evaluate.evaluate ({ s with clock := ck1, ptr_eq_oracle := s0.ptr_eq_oracle }) env xs =
      (({ s with refs := s1.refs, clock := ck2, ptr_eq_oracle := s1.ptr_eq_oracle }), res)) := by sorry

/- HOL4:
  same_type t1 t2 ==> same_type t2 t1
-/
theorem same_type_sym :
  semanticPrimitives.same_type t1 t2 → semanticPrimitives.same_type t2 t1 := by sorry

/- HOL4:
  (pmatch envC refs Pany v acc <> Match_type_error <=> T) /\
  (pmatch envC refs (Pvar n) v acc <> Match_type_error <=> T) /\
  (pmatch envC refs (Pcon (SOME name) xs) v acc <> Match_type_error <=>
   ?ys t l stamp.
     v = Conv (SOME t) ys /\
     nsLookup envC name = SOME (l,stamp) /\ LENGTH xs = l /\
     same_type stamp t /\
     (t = stamp ==> l = LENGTH ys /\
                    pmatch_list envC refs xs ys acc <> Match_type_error)) /\
  (pmatch envC refs (Pcon NONE xs) v acc <> Match_type_error <=>
   ?ys. v = Conv NONE ys /\ LENGTH xs = LENGTH ys /\
        pmatch_list envC refs xs ys acc <> Match_type_error) /\
  (pmatch_list envC refs [] [] acc <> Match_type_error <=> T) /\
  (pmatch_list envC refs [] (v::vs) acc <> Match_type_error <=> F) /\
  (pmatch_list envC refs (p::ps) [] acc <> Match_type_error <=> F) /\
  (pmatch_list envC refs (p::ps) (v::vs) acc <> Match_type_error <=>
     pmatch envC refs p v acc <> Match_type_error /\
     (!a. pmatch envC refs p v acc = No_match ==>
          pmatch_list envC refs ps vs acc <> Match_type_error) /\
     (!a. pmatch envC refs p v acc = Match a ==>
          pmatch_list envC refs ps vs a <> Match_type_error))
-/
theorem pmatch_not_type_error_EQ [Nonempty α] {v : semanticPrimitives.v} :
  (semanticPrimitives.pmatch envC refs ast.pat.Pany v acc ≠ semanticPrimitives.match_result.Match_type_error ↔ True) ∧ (semanticPrimitives.pmatch envC refs (ast.pat.Pvar n) v acc ≠ semanticPrimitives.match_result.Match_type_error ↔ True) ∧ (semanticPrimitives.pmatch envC refs (ast.pat.Pcon (some name) xs) v acc ≠ semanticPrimitives.match_result.Match_type_error ↔ (∃ ys t l stamp, v = semanticPrimitives.v.Conv (some t) ys ∧ «namespace».nsLookup envC name = some (l, stamp) ∧ List.length xs = l ∧ semanticPrimitives.same_type stamp t ∧ (t = stamp → (l = List.length ys ∧ semanticPrimitives.pmatch_list envC refs xs ys acc ≠ semanticPrimitives.match_result.Match_type_error)))) ∧ (semanticPrimitives.pmatch envC refs (ast.pat.Pcon none xs) v acc ≠ semanticPrimitives.match_result.Match_type_error ↔ (∃ ys, v = semanticPrimitives.v.Conv none ys ∧ List.length xs = List.length ys ∧ semanticPrimitives.pmatch_list envC refs xs ys acc ≠ semanticPrimitives.match_result.Match_type_error)) ∧ (semanticPrimitives.pmatch_list envC refs [] [] acc ≠ semanticPrimitives.match_result.Match_type_error ↔ True) ∧ (semanticPrimitives.pmatch_list envC refs [] (v :: vs) acc ≠ semanticPrimitives.match_result.Match_type_error ↔ False) ∧ (semanticPrimitives.pmatch_list envC refs (p :: ps) [] acc ≠ semanticPrimitives.match_result.Match_type_error ↔ False) ∧ (semanticPrimitives.pmatch_list envC refs (p :: ps) (v :: vs) acc ≠ semanticPrimitives.match_result.Match_type_error ↔ (semanticPrimitives.pmatch envC refs p v acc ≠ semanticPrimitives.match_result.Match_type_error ∧ (∀ (_ : α), semanticPrimitives.pmatch envC refs p v acc = semanticPrimitives.match_result.No_match → semanticPrimitives.pmatch_list envC refs ps vs acc ≠ semanticPrimitives.match_result.Match_type_error) ∧ (∀ a, semanticPrimitives.pmatch envC refs p v acc = semanticPrimitives.match_result.Match a → semanticPrimitives.pmatch_list envC refs ps vs a ≠ semanticPrimitives.match_result.Match_type_error))) := by sorry

/- HOL4:
  do_app (refs,ffi:'ffi ffi_state) op args = SOME ((refs',ffi'),r)
   ⇒
   ?l. ffi'.io_events = ffi.io_events ++ l
-/
theorem do_app_ffi_mono :
  semanticPrimitives.do_app (refs, (ffi : _root_.ffi.ffi_state σ)) oper args = some ((refs', ffi'), r) → (∃ l,
    ffi'.io_events = ffi.io_events ++ l) := by sorry

/- HOL4:
   do_app (refs,ffi:'ffi ffi_state) op args = SOME ((refs',ffi'),r)
   ⇒
   do_app (refs,ffi with io_events := l) op args =
   SOME ((refs',ffi' with io_events := l ++ DROP (LENGTH ffi.io_events) ffi'.io_events),r)
-/
theorem do_app_SOME_ffi_same_oracle_state {ffi : ffi_state σ} :
  do_app (refs, ffi) oper args = some ((refs', ffi'), r) →
    do_app (refs, { ffi with io_events := l }) oper args =
      some ((refs', { ffi' with io_events := l ++ List.drop (List.length ffi.io_events) ffi'.io_events }), r) := by sorry

/- HOL4:
  (!(st:'ffi semanticPrimitives$state) env exp st' res.
    evaluate st env exp = (st',res) ==>
    ?new_io. st'.ffi.io_events = st.ffi.io_events ++ new_io /\
    (!l. evaluate (st with ffi := (st.ffi with io_events := l)) env exp =
    (st' with ffi := (st'.ffi with io_events := l ++ new_io), res))) /\
  (!(st:'ffi semanticPrimitives$state) env v pes err_v st' res.
    evaluate_match st env v pes err_v = (st',res) ==>
    ?new_io. st'.ffi.io_events = st.ffi.io_events ++ new_io /\
    (!l. evaluate_match (st with ffi := (st.ffi with io_events := l)) env
        v pes err_v =
    (st' with ffi := (st'.ffi with io_events := l ++ new_io), res))) /\
  (!(st:'ffi semanticPrimitives$state) env ds st' res.
    evaluate_decs st env ds = (st',res) ==>
    ?new_io. st'.ffi.io_events = st.ffi.io_events ++ new_io /\
    !l. evaluate_decs (st with ffi := (st.ffi with io_events := l)) env ds =
    (st' with ffi := (st'.ffi with io_events := l ++ new_io), res))
-/
theorem evaluate_history_irrelevance :
  (∀ (st : semanticPrimitives.state σ) env exp st' res, evaluate.evaluate st env exp = (st', res) → (∃ new_io, st'.ffi.io_events = st.ffi.io_events ++ new_io ∧ (∀ l, evaluate.evaluate ({ st with ffi := ({ st.ffi with io_events := l }) }) env exp = (({ st' with ffi := ({ st'.ffi with io_events := l ++ new_io }) }), res)))) ∧ (∀ (st : semanticPrimitives.state σ) env v pes err_v st' res, evaluate.evaluate_match st env v pes err_v = (st', res) → (∃ new_io, st'.ffi.io_events = st.ffi.io_events ++ new_io ∧ (∀ l, evaluate.evaluate_match ({ st with ffi := ({ st.ffi with io_events := l }) }) env v pes err_v = (({ st' with ffi := ({ st'.ffi with io_events := l ++ new_io }) }), res)))) ∧ (∀ (st : semanticPrimitives.state σ) env ds st' res, evaluate.evaluate_decs st env ds = (st', res) → (∃ new_io, st'.ffi.io_events = st.ffi.io_events ++ new_io ∧ (∀ l, evaluate.evaluate_decs ({ st with ffi := ({ st.ffi with io_events := l }) }) env ds = (({ st' with ffi := ({ st'.ffi with io_events := l ++ new_io }) }), res)))) := by sorry

/- HOL4:
  (!(st:'ffi semanticPrimitives$state) env exp st' res.
     evaluate (st with ffi := st.ffi with io_events := []) env exp = (st',res)
     ==>
     evaluate st env exp =
     (st' with ffi:= st'.ffi with io_events := st.ffi.io_events ++ st'.ffi.io_events, res)) ∧
  (!(st:'ffi semanticPrimitives$state) env v pes err_v st' res.
     evaluate_match (st with ffi := st.ffi with io_events := []) env v pes err_v = (st',res)
     ==>
     evaluate_match st env v pes err_v =
     (st' with ffi:= st'.ffi with io_events := st.ffi.io_events ++ st'.ffi.io_events, res))
-/
theorem evaluate_add_history :
  (∀ (st : semanticPrimitives.state σ) env exp st' res, evaluate.evaluate ({ st with ffi := ({ st.ffi with io_events := [] }) }) env exp = (st', res) → evaluate.evaluate st env exp = (({ st' with ffi := ({ st'.ffi with io_events := st.ffi.io_events ++ st'.ffi.io_events }) }), res)) ∧ (∀ (st : semanticPrimitives.state σ) env v pes err_v st' res, evaluate.evaluate_match ({ st with ffi := ({ st.ffi with io_events := [] }) }) env v pes err_v = (st', res) → evaluate.evaluate_match st env v pes err_v = (({ st' with ffi := ({ st'.ffi with io_events := st.ffi.io_events ++ st'.ffi.io_events }) }), res)) := by sorry

/- HOL4:
  ∀xs ys f. Apps f (xs ++ ys) = Apps (Apps f xs) ys
-/
theorem Apps_append :
  ∀ xs ys f, ast.Apps f (xs ++ ys) = ast.Apps (ast.Apps f xs) ys := by sorry

/- HOL4:
  ∀xs f (st:'ffi state) env s1 e.
    evaluate st env xs = (s1,Rerr e) ⇒
    evaluate st env [Apps f (REVERSE xs)] = (s1,Rerr e)
-/
theorem evaluate_Apps_Rerr :
  ∀ xs f (st : semanticPrimitives.state σ) env s1 e, evaluate.evaluate st env xs = (s1,
    semanticPrimitives.result.Rerr e) → evaluate.evaluate st env [ast.Apps f (List.reverse xs)] = (s1,
    semanticPrimitives.result.Rerr e) := by sorry

/- HOL4:
  ∀l x ns vs (st: 'ffi state) s1 s2 env env1 e.
    evaluate st env l = (s1,Rval vs) ∧
    evaluate s1 env [x] = (s2,Rval [Closure env1 (HD ns) (Funs (TL ns) e)]) ∧
    LENGTH l = LENGTH ns ∧ ns ≠ [] ∧ LENGTH ns ≤ s2.clock ⇒
    evaluate st env [Apps x (REVERSE l)] =
    evaluate
      (s2 with clock := s2.clock - LENGTH ns)
      (env1 with v := nsAppend (alist_to_ns (ZIP (REVERSE ns,vs))) env1.v) [e]
-/
theorem evaluate_Apps_Funs :
  ∀ l x ns vs (st : state σ) s₁ s₂ env env₁ e,
    evaluate.evaluate st env l = (s₁, .Rval vs) ∧
    evaluate.evaluate s₁ env [x] = (s₂, .Rval [.Closure env₁ (list.HD ns) (Funs (List.tail ns) e)]) ∧
    l.length = ns.length ∧ ns ≠ [] ∧ ns.length ≤ s₂.clock →
    evaluate.evaluate st env [Apps x l.reverse] =
      evaluate.evaluate { s₂ with clock := s₂.clock - ns.length }
        { env₁ with v := «namespace».nsAppend («namespace».alist_to_ns (list.ZIP (ns.reverse, vs))) env₁.v }
        [e] := by sorry

/- HOL4:
  ∀xs vs (st:'ffi state) envs1 f s1 s2.
    evaluate st env xs = (s1,Rval vs) ∧
    evaluate s1 env [f] = (s2,Rerr r) ⇒
    evaluate st env [Apps f (REVERSE xs)] = (s2,Rerr r)
-/
theorem evaluate_Apps_f_err [Nonempty α]  :
  ∀ xs vs (st : semanticPrimitives.state σ) (envs1 : α) f s1 s2, (evaluate.evaluate st env xs = (s1,
    semanticPrimitives.result.Rval vs) ∧ evaluate.evaluate s1 env [f] = (s2, semanticPrimitives.result.Rerr r)) →
    evaluate.evaluate st env [ast.Apps f (List.reverse xs)] = (s2, semanticPrimitives.result.Rerr r) := by sorry

/- HOL4:
  ∀l x ns vs (st: 'ffi state) s1 s2 env env1 e.
    evaluate st env l = (s1,Rval vs) ∧
    evaluate s1 env [x] = (s2,Rval [Closure env1 (HD ns) (Funs (TL ns) e)]) ∧
    LENGTH l = LENGTH ns ∧ ns ≠ [] ∧ s2.clock < LENGTH ns ⇒
    evaluate st env [Apps x (REVERSE l)] =
      (s2 with clock := 0, Rerr (Rabort Rtimeout_error))
-/
theorem evaluate_Apps_Funs_timeout :
  ∀ l x ns vs (st : semanticPrimitives.state σ) s1 s2 env env1 e, (evaluate.evaluate st env l = (s1, semanticPrimitives.result.Rval vs) ∧
      evaluate.evaluate s1 env [x] = (s2, semanticPrimitives.result.Rval [semanticPrimitives.v.Closure env1 (list.HD ns) (ast.Funs (List.tail ns) e)]) ∧
      List.length l = List.length ns ∧ ns ≠ [] ∧ s2.clock < List.length ns) →
    evaluate.evaluate st env [ast.Apps x (List.reverse l)] = (({ s2 with clock := 0 }), semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error)) := by sorry

/- HOL4:
  ∀xs (st:'ffi state) env s1 s2 vs.
    evaluate st env xs = (s1,Rval vs) ∧
    LENGTH xs = SUC (LENGTH ns) ∧
    nsLookup env.v n = SOME clos_v ∧
    do_opapp [clos_v; LAST vs] = SOME (env1,Funs ns e) ⇒
    evaluate st env [Apps (Var n) (REVERSE xs)] =
    if s1.clock < LENGTH xs then
      (s1 with clock := 0,Rerr (Rabort Rtimeout_error))
    else
      evaluate
        (s1 with clock := s1.clock - LENGTH xs)
        (env1 with v := nsAppend (alist_to_ns (ZIP (REVERSE ns,BUTLAST vs))) env1.v) [e]
-/
theorem evaluate_Apps [Nonempty α] :
  ∀ xs (st : state σ) env s₁ (_s₂ : α) vs,
    evaluate.evaluate st env xs = (s₁, .Rval vs) ∧
    xs.length = Nat.succ ns.length ∧ «namespace».nsLookup env.v n = some clos_v ∧
    do_opapp [clos_v, list.LAST vs] = some (env₁, Funs ns e) →
    evaluate.evaluate st env [Apps (Var n) xs.reverse] =
      if s₁.clock < xs.length then
        ({ s₁ with clock := 0 }, .Rerr (.Rabort .Rtimeout_error))
      else
        evaluate.evaluate { s₁ with clock := s₁.clock - xs.length }
          { env₁ with v :=
            «namespace».nsAppend («namespace».alist_to_ns (list.ZIP (ns.reverse, list.FRONT vs))) env₁.v } [e] := by sorry

/- HOL4:
  ∀es.
    (∀e. MEM e es ⇒ ∃v. ∀s:'ffi semanticPrimitives$state.
       evaluate s env [e] = (s,Rval [v])) ⇒
    ∃vs. LENGTH vs = LENGTH es ∧
         ∀s:'ffi semanticPrimitives$state. evaluate s env es = (s,Rval vs)
-/
theorem evaluate_constant_list :
  ∀ es, (∀ e, List.Mem e es → (∃ v, ∀ (s : semanticPrimitives.state σ), evaluate.evaluate s env [e] = (s,
    semanticPrimitives.result.Rval [v]))) → (∃ vs, List.length vs = List.length es ∧ (∀ (s :
    semanticPrimitives.state σ), evaluate.evaluate s env es = (s, semanticPrimitives.result.Rval vs))) := by sorry

/- HOL4:
  ∀es vs.
    LIST_REL (λe v. ∀s:'ffi semanticPrimitives$state.
      evaluate s env [e] = (s,Rval [v])) es vs ⇒
    ∀s:'ffi semanticPrimitives$state. evaluate s env es = (s,Rval vs)
-/
theorem evaluate_known_value_list :
  ∀ es vs, list.LIST_REL (fun e v => ∀ (s : semanticPrimitives.state σ), evaluate.evaluate s env [e] = (s,
    semanticPrimitives.result.Rval [v])) es vs → (∀ (s : semanticPrimitives.state σ), evaluate.evaluate s env es =
    (s, semanticPrimitives.result.Rval vs)) := by sorry

/- HOL4:
  evaluate (s:'ffi semanticPrimitives$state) env [rhs] = (s,Rval [value]) ⇒
  evaluate s env [Let (SOME name) rhs body] =
  evaluate s (env with v := nsBind name value env.v) [body]
-/
theorem evaluate_let_known_value :
  evaluate.evaluate (s : semanticPrimitives.state σ) env [rhs] = (s, semanticPrimitives.result.Rval [value]) →
    evaluate.evaluate s env [ast.exp.Let (some name) rhs body] = evaluate.evaluate s ({ env with v := «namespace».nsBind name value env.v }) [body] := by sorry

/- HOL4:
  ¬ALL_DISTINCT (MAP FST funs) ⇒
  evaluate (s:'ffi semanticPrimitives$state) env [Letrec funs body] =
    (s,Rerr (Rabort Rtype_error))
-/
theorem evaluate_letrec_duplicate :
  ¬ List.Nodup (List.map Prod.fst funs) → evaluate.evaluate (s : semanticPrimitives.state σ) env [ast.exp.Letrec
    funs body] = (s, semanticPrimitives.result.Rerr (semanticPrimitives.error_result.Rabort
    semanticPrimitives.abort.Rtype_error)) := by sorry

/- HOL4:
  ALL_DISTINCT (MAP (λ(f,x,e). f) funs) ⇒
  evaluate (s:'ffi semanticPrimitives$state) env [Letrec funs body] =
  evaluate s (env with v := build_rec_env funs env env.v) [body]
-/
theorem evaluate_letrec_distinct :
  List.Nodup (List.map (fun | (f, x, e) => f) funs) → evaluate.evaluate (s : semanticPrimitives.state σ) env [ast.exp.Letrec funs body] = evaluate.evaluate s ({ env with v := semanticPrimitives.build_rec_env funs env env.v }) [body] := by sorry

/- HOL4:
  (FST (do_eval_res vs s)).clock = s.clock
-/
theorem do_eval_res_clock :
  (Prod.fst (evaluate.do_eval_res vs s)).clock = s.clock := by sorry

end evaluateProps
