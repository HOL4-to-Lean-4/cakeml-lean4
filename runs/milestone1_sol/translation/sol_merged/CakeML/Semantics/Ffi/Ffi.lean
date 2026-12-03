import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring

namespace ffi

/- HOL4: Datatype:
  ffi_outcome = FFI_failed | FFI_diverged -/
inductive ffi_outcome where
  | FFI_failed | FFI_diverged
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  oracle_result = Oracle_return 'ffi (word8 list) | Oracle_final ffi_outcome -/
inductive oracle_result (σ : Type u) where
  | Oracle_return : σ → List (BitVec 8) → oracle_result σ
  | Oracle_final : ffi_outcome → oracle_result σ

instance : Inhabited (oracle_result σ) := ⟨.Oracle_final .FFI_failed⟩

/- HOL4: Datatype:
  shmem_op = MappedRead | MappedWrite -/
inductive shmem_op where
  | MappedRead | MappedWrite
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  ffiname = ExtCall mlstring | SharedMem shmem_op -/
inductive ffiname where
  | ExtCall : mlstring.mlstring → ffiname
  | SharedMem : shmem_op → ffiname
  deriving DecidableEq, Inhabited

/- HOL4: Type oracle_function = “:'ffi -> word8 list -> word8 list -> 'ffi oracle_result” -/
abbrev oracle_function (σ : Type u) := σ → List (BitVec 8) → List (BitVec 8) → oracle_result σ

/- HOL4: Type oracle = “:ffiname -> 'ffi oracle_function” -/
abbrev oracle (σ : Type u) := ffiname → oracle_function σ

/- HOL4: Datatype:
  io_event = IO_event ffiname (word8 list) ((word8 # word8) list) -/
inductive io_event where
  | IO_event : ffiname → List (BitVec 8) → List (BitVec 8 × BitVec 8) → io_event
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  final_event = Final_event ffiname (word8 list) (word8 list) ffi_outcome -/
inductive final_event where
  | Final_event : ffiname → List (BitVec 8) → List (BitVec 8) → ffi_outcome → final_event
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  ffi_state =
  <| oracle      : 'ffi oracle
   ; ffi_state   : 'ffi
   ; io_events   : io_event list
   |> -/
structure ffi_state (σ : Type u) where
  oracle : oracle σ
  ffi_state : σ
  io_events : List io_event

instance [Nonempty σ] : Nonempty (ffi_state σ) :=
  ‹Nonempty σ›.elim fun s => ⟨⟨fun _ _ _ _ => .Oracle_final .FFI_failed, s, []⟩⟩

/- HOL4: Definition initial_ffi_state_def:
  initial_ffi_state oc (ffi:'ffi) =
    <| oracle := oc; ffi_state := ffi; io_events := [] |> -/
def initial_ffi_state (oc : oracle σ) (s : σ) : ffi_state σ := ⟨oc, s, []⟩

/- HOL4: Datatype:
  ffi_result = FFI_return ('ffi ffi_state) (word8 list)
             | FFI_final final_event -/
inductive ffi_result (σ : Type u) where
  | FFI_return : ffi_state σ → List (BitVec 8) → ffi_result σ
  | FFI_final : final_event → ffi_result σ

instance : Inhabited (ffi_result σ) := ⟨.FFI_final default⟩

/- HOL4: Definition call_FFI_def:
  call_FFI (st:'ffi ffi_state) s conf bytes =
    if s ≠ ExtCall «» then
      case st.oracle s st.ffi_state conf bytes of
        Oracle_return ffi' bytes' =>
          if LENGTH bytes' = LENGTH bytes then
            FFI_return
              (st with
               <|ffi_state := ffi';
                 io_events :=
                   st.io_events ++ [IO_event s conf (ZIP (bytes,bytes'))]|>)
              bytes'
          else FFI_final (Final_event s conf bytes FFI_failed)
      | Oracle_final outcome =>
        FFI_final (Final_event s conf bytes outcome)
    else FFI_return st bytes -/
def call_FFI (st : ffi_state σ) (s : ffiname) (conf bytes : List (BitVec 8)) : ffi_result σ :=
  if s = .ExtCall (.implode []) then .FFI_return st bytes
  else
    match st.oracle s st.ffi_state conf bytes with
    | .Oracle_return st' bytes' =>
      if bytes'.length = bytes.length then
        .FFI_return { st with
          ffi_state := st'
          io_events := st.io_events ++ [.IO_event s conf (bytes.zip bytes')] } bytes'
      else .FFI_final (.Final_event s conf bytes .FFI_failed)
    | .Oracle_final outcome => .FFI_final (.Final_event s conf bytes outcome)

/- HOL4: Datatype:
  outcome = Success | Resource_limit_hit | FFI_outcome final_event -/
inductive outcome where
  | Success | Resource_limit_hit
  | FFI_outcome : final_event → outcome
  deriving DecidableEq, Inhabited

/- HOL4: Datatype:
  behaviour =
    (* There cannot be any non-returning FFI calls in a diverging
       exeuction. The list of I/O events can be finite or infinite,
       hence the llist (lazy list) type. *)
    Diverge (io_event llist)
    (* Terminating executions can only perform a finite number of
       FFI calls. The execution can be terminated by a non-returning
       FFI call. *)
  | Terminate outcome (io_event list)
    (* Failure is a behaviour which we prove cannot occur for any
       well-typed program. *)
  | Fail -/
inductive behaviour where
  | Diverge : llist.llist io_event → behaviour
  | Terminate : outcome → List io_event → behaviour
  | Fail
  deriving Inhabited

/- HOL4: Definition trace_oracle_def:
  trace_oracle s io_trace conf input =
    case LHD io_trace of
    | NONE => Oracle_final FFI_failed
    | SOME (IO_event s' conf' bytes2) =>
      if s = s' ∧ MAP FST bytes2 = input ∧ conf = conf' then
        Oracle_return (THE (LTL io_trace)) (MAP SND bytes2)
      else Oracle_final FFI_failed -/
def trace_oracle : oracle (llist.llist io_event) :=
  fun s trace conf input =>
    match llist.LHD trace with
    | none => .Oracle_final .FFI_failed
    | some (.IO_event s' conf' bytes) =>
      if s = s' ∧ bytes.map Prod.fst = input ∧ conf = conf' then
        .Oracle_return (llist.dropSuffix 1 trace) (bytes.map Prod.snd)
      else .Oracle_final .FFI_failed

/- HOL4: shmem_op_case_def
⊢ (∀v0 v1. (case MappedRead of MappedRead => v0 | MappedWrite => v1) = v0) ∧
  ∀v0 v1. (case MappedWrite of MappedRead => v0 | MappedWrite => v1) = v1 -/
abbrev shmem_op_CASE {γ : Type w} := (@shmem_op.casesOn (fun _ => γ))

/- HOL4: shmem_op2num_thm
⊢ shmem_op2num MappedRead = 0 ∧ shmem_op2num MappedWrite = 1 -/
def shmem_op2num : shmem_op → Nat
  | .MappedRead => 0
  | .MappedWrite => 1

/- HOL4: shmem_op_BIJ leaves num2shmem_op unspecified on indices outside the enumeration. -/
noncomputable opaque num2shmem_opOutside : Nat → shmem_op := fun _ => bool.ARB

/- HOL4: shmem_op_BIJ defines the inverse on the shmem_op enumeration. -/
noncomputable def num2shmem_op : Nat → shmem_op
  | 0 => .MappedRead
  | 1 => .MappedWrite
  | n => num2shmem_opOutside n

/- HOL4: ffi$recordtype.ffi_state.seldef.oracle_fupd updates oracle by applying a function to its current value. -/
def ffi_state.oracle_fupd {σ : Type u} (f : ffi.oracle σ → ffi.oracle σ) (s : ffi.ffi_state σ) : ffi.ffi_state σ :=
  { s with oracle := f s.oracle }

/- HOL4: ffi$recordtype.ffi_state.seldef.io_events_fupd updates io_events by applying a function to its current value. -/
def ffi_state.io_events_fupd {σ : Type u} (f : List io_event → List io_event) (s : ffi.ffi_state σ) : ffi.ffi_state σ :=
  { s with io_events := f s.io_events }

/- HOL4: ffi$recordtype.ffi_state.seldef.ffi_state_fupd updates ffi_state by applying a function to its current value. -/
def ffi_state.ffi_state_fupd {σ : Type u} (f : σ → σ) (s : ffi.ffi_state σ) : ffi.ffi_state σ :=
  { s with ffi_state := f s.ffi_state }

/- HOL4: outcome_case_def
⊢ (∀v v0 f. outcome_CASE Success v v0 f = v) ∧ (∀v v0 f. outcome_CASE Resource_limit_hit v v0 f = v0) ∧
  ∀a0 v v0 f. outcome_CASE (FFI_outcome a0) v v0 f = f a0 -/
abbrev outcome_CASE {γ : Type w} := (@outcome.casesOn (fun _ => γ))

/- HOL4: oracle_result_case_def
⊢ (∀a0 a1 f f0. oracle_result_CASE (Oracle_return a0 a1) f f0 = f a0 a1) ∧
  ∀a0 f f0. oracle_result_CASE (Oracle_final a0) f f0 = f0 a0 -/
abbrev oracle_result_CASE {σ : Type u} {γ : Type w} := (@oracle_result.casesOn σ  (fun _ => γ))

/- HOL4: io_event_case_def
⊢ ∀a0 a1 a2 f. io_event_CASE (IO_event a0 a1 a2) f = f a0 a1 a2 -/
abbrev io_event_CASE {γ : Type w} := (@io_event.casesOn (fun _ => γ))

/- HOL4: final_event_case_def
⊢ ∀a0 a1 a2 a3 f. final_event_CASE (Final_event a0 a1 a2 a3) f = f a0 a1 a2 a3 -/
abbrev final_event_CASE {γ : Type w} := (@final_event.casesOn (fun _ => γ))

/- HOL4: ffiname_case_def
⊢ (∀a0 f f0. ffiname_CASE (ExtCall a0) f f0 = f a0) ∧ ∀a0 f f0. ffiname_CASE (SharedMem a0) f f0 = f0 a0 -/
abbrev ffiname_CASE {γ : Type w} := (@ffiname.casesOn (fun _ => γ))

/- HOL4: ffi_state_case_def
⊢ ∀a0 a1 a2 f. ffi_state_CASE (ffi_state a0 a1 a2) f = f a0 a1 a2 -/
abbrev ffi_state_CASE {σ : Type u} {γ : Type w} := (@ffi_state.casesOn σ  (fun _ => γ))

/- HOL4: ffi_result_case_def
⊢ (∀a0 a1 f f0. ffi_result_CASE (FFI_return a0 a1) f f0 = f a0 a1) ∧
  ∀a0 f f0. ffi_result_CASE (FFI_final a0) f f0 = f0 a0 -/
abbrev ffi_result_CASE {σ : Type u} {γ : Type w} := (@ffi_result.casesOn σ  (fun _ => γ))

/- HOL4: ffi_outcome_case_def
⊢ (∀v0 v1. (case FFI_failed of FFI_failed => v0 | FFI_diverged => v1) = v0) ∧
  ∀v0 v1. (case FFI_diverged of FFI_failed => v0 | FFI_diverged => v1) = v1 -/
abbrev ffi_outcome_CASE {γ : Type w} := (@ffi_outcome.casesOn (fun _ => γ))

/- HOL4: ffi_outcome2num_thm
⊢ ffi_outcome2num FFI_failed = 0 ∧ ffi_outcome2num FFI_diverged = 1 -/
def ffi_outcome2num : ffi_outcome → Nat
  | .FFI_failed => 0
  | .FFI_diverged => 1

/- HOL4: ffi_outcome_BIJ leaves num2ffi_outcome unspecified on indices outside the enumeration. -/
noncomputable opaque num2ffi_outcomeOutside : Nat → ffi_outcome := fun _ => bool.ARB

/- HOL4: ffi_outcome_BIJ defines the inverse on the ffi_outcome enumeration. -/
noncomputable def num2ffi_outcome : Nat → ffi_outcome
  | 0 => .FFI_failed
  | 1 => .FFI_diverged
  | n => num2ffi_outcomeOutside n

/- HOL4: behaviour_case_def
⊢ (∀a0 f f0 v. behaviour_CASE (Diverge a0) f f0 v = f a0) ∧
  (∀a0 a1 f f0 v. behaviour_CASE (Terminate a0 a1) f f0 v = f0 a0 a1) ∧ ∀f f0 v. behaviour_CASE Fail f f0 v = v -/
abbrev behaviour_CASE {γ : Type w} := (@behaviour.casesOn (fun _ => γ))

/- HOL4: ffi_outcome_size_def
⊢ ∀x. ffi_outcome_size x = 0 -/
def ffi_outcome_size : ffi_outcome → Nat
  | _ => 0

/- HOL4: shmem_op_size_def
⊢ ∀x. shmem_op_size x = 0 -/
def shmem_op_size : shmem_op → Nat
  | _ => 0

/- HOL4: ffiname_size_def
⊢ (∀a0. ffiname_size (ExtCall a0) = 1 + mlstring_size a0) ∧ ∀a0. ffiname_size (SharedMem a0) = 1 + shmem_op_size a0 -/
def ffiname_size : ffiname → Nat
  | .ExtCall a0 => 1 + mlstring.mlstring_size a0
  | .SharedMem a0 => 1 + shmem_op_size a0

/- HOL4: io_event_size_def
⊢ ∀a0 a1 a2.
    io_event_size (IO_event a0 a1 a2) = 1 + (ffiname_size a0 + (list_size w2n a1 + list_size (pair_size w2n w2n) a2)) -/
def io_event_size : io_event → Nat
  | .IO_event a0 a1 a2 => 1 + (ffiname_size a0 + (list.list_size BitVec.toNat a1 + list.list_size (pair.pair_size BitVec.toNat BitVec.toNat) a2))

/- HOL4: final_event_size_def
⊢ ∀a0 a1 a2 a3.
    final_event_size (Final_event a0 a1 a2 a3) =
    1 + (ffiname_size a0 + (list_size w2n a1 + (list_size w2n a2 + ffi_outcome_size a3))) -/
def final_event_size : final_event → Nat
  | .Final_event a0 a1 a2 a3 => 1 + (ffiname_size a0 + (list.list_size BitVec.toNat a1 + (list.list_size BitVec.toNat a2 + ffi_outcome_size a3)))

/- HOL4: oracle_result_size_def
⊢ (∀f0 a0 a1. oracle_result_size f0 (Oracle_return a0 a1) = 1 + (f0 a0 + list_size w2n a1)) ∧
  ∀f0 a0. oracle_result_size f0 (Oracle_final a0) = 1 + ffi_outcome_size a0 -/
def oracle_result_size (f0 : σ → Nat) : oracle_result σ → Nat
  | .Oracle_return a0 a1 => 1 + (f0 a0 + list.list_size BitVec.toNat a1)
  | .Oracle_final a0 => 1 + ffi_outcome_size a0

/- HOL4: ffi_state_size_def
⊢ ∀f0 a0 a1 a2. ffi_state_size f0 (ffi_state a0 a1 a2) = 1 + (f0 a1 + list_size io_event_size a2) -/
def ffi_state_size (f0 : σ → Nat) : ffi.ffi_state σ → Nat
  | .mk _ a1 a2 => 1 + (f0 a1 + list.list_size io_event_size a2)

/- HOL4: ffi_result_size_def
⊢ (∀f0 a0 a1. ffi_result_size f0 (FFI_return a0 a1) = 1 + (ffi_state_size f0 a0 + list_size w2n a1)) ∧
  ∀f0 a0. ffi_result_size f0 (FFI_final a0) = 1 + final_event_size a0 -/
def ffi_result_size (f0 : σ → Nat) : ffi_result σ → Nat
  | .FFI_return a0 a1 => 1 + (ffi_state_size f0 a0 + list.list_size BitVec.toNat a1)
  | .FFI_final a0 => 1 + final_event_size a0

/- HOL4: outcome_size_def
⊢ outcome_size Success = 0 ∧ outcome_size Resource_limit_hit = 0 ∧
  ∀a0. outcome_size (FFI_outcome a0) = 1 + final_event_size a0 -/
def outcome_size : outcome → Nat
  | .Success => 0
  | .Resource_limit_hit => 0
  | .FFI_outcome a0 => 1 + final_event_size a0

/- HOL4: behaviour_size_def
⊢ (∀a0. behaviour_size (Diverge a0) = 1) ∧
  (∀a0 a1. behaviour_size (Terminate a0 a1) = 1 + (outcome_size a0 + list_size io_event_size a1)) ∧
  behaviour_size Fail = 0 -/
def behaviour_size : behaviour → Nat
  | .Diverge _ => 1
  | .Terminate a0 a1 => 1 + (outcome_size a0 + list.list_size io_event_size a1)
  | .Fail => 0

/- HOL4: oracle_resultMAP f (Oracle_return a0 a1) = Oracle_return (f a0) a1 ∧
  oracle_resultMAP f (Oracle_final a0) = Oracle_final a0 -/
def oracle_resultMAP (f : α → β) : oracle_result α → oracle_result β
  | .Oracle_return x bs => .Oracle_return (f x) bs
  | .Oracle_final o => .Oracle_final o

/- HOL4: oracle_resultSET_def collects the polymorphic fields of an oracle result. -/
def oracle_resultSET : oracle_result α → pred_set.Set α
  | .Oracle_return x _ => pred_set.INSERT x ∅
  | .Oracle_final _ => ∅

/- HOL4: oracle_resultREL = (λR x y.
     ∃z. (∀p. p ∈ oracle_resultSET z ⇒ R (FST p) (SND p)) ∧
         oracle_resultMAP FST z = x ∧ oracle_resultMAP SND z = y) -/
def oracle_resultREL (r : α → β → Prop) (x : oracle_result α) (y : oracle_result β) : Prop :=
  ∃ z : oracle_result (α × β), (∀ p ∈ oracle_resultSET z, r p.1 p.2) ∧
    oracle_resultMAP Prod.fst z = x ∧ oracle_resultMAP Prod.snd z = y

section

set_option maxRecDepth 2048

/- HOL4: ffi$outcome_CONS takes the right-associated sum of constructor argument products. -/
abbrev outcomeRep :=
  Sum Unit (Sum Unit ffi.final_event)

/- HOL4: ffi$outcome_CONS = outcome_ABS. -/
def outcome_CONS : outcomeRep → ffi.outcome
  | .inl () => .Success
  | .inr (.inl ()) => .Resource_limit_hit
  | .inr (.inr (x0)) => .FFI_outcome x0

/- HOL4: ffi$outcome_ABS is the abstraction in outcome_ABSREP. -/
abbrev outcome_ABS : outcomeRep → ffi.outcome := outcome_CONS

/- HOL4: ffi$outcome_REP is the representation in outcome_ABSREP. -/
def outcome_REP : ffi.outcome → outcomeRep
  | .Success => .inl ()
  | .Resource_limit_hit => .inr (.inl ())
  | .FFI_outcome x0 => .inr (.inr (x0))

/- HOL4: ffi$oracle_result_CONS takes the right-associated sum of constructor argument products. -/
abbrev oracle_resultRep (σ : Type u) :=
  Sum (σ × List (BitVec 8)) ffi.ffi_outcome

/- HOL4: ffi$oracle_result_CONS = oracle_result_ABS. -/
def oracle_result_CONS {σ : Type u} : oracle_resultRep σ  → ffi.oracle_result σ 
  | .inl (x0, x1) => .Oracle_return x0 x1
  | .inr (x0) => .Oracle_final x0

/- HOL4: ffi$oracle_result_ABS is the abstraction in oracle_result_ABSREP. -/
abbrev oracle_result_ABS {σ : Type u} : oracle_resultRep σ  → ffi.oracle_result σ  := oracle_result_CONS

/- HOL4: ffi$oracle_result_REP is the representation in oracle_result_ABSREP. -/
def oracle_result_REP {σ : Type u} : ffi.oracle_result σ  → oracle_resultRep σ 
  | .Oracle_return x0 x1 => .inl (x0, x1)
  | .Oracle_final x0 => .inr (x0)

/- HOL4: ffi$io_event_CONS takes the right-associated sum of constructor argument products. -/
abbrev io_eventRep :=
  ffi.ffiname × List (BitVec 8) × (List (BitVec 8 × BitVec 8))

/- HOL4: ffi$io_event_CONS = io_event_ABS. -/
def io_event_CONS : io_eventRep → ffi.io_event
  | (x0, x1, x2) => .IO_event x0 x1 x2

/- HOL4: ffi$io_event_ABS is the abstraction in io_event_ABSREP. -/
abbrev io_event_ABS : io_eventRep → ffi.io_event := io_event_CONS

/- HOL4: ffi$io_event_REP is the representation in io_event_ABSREP. -/
def io_event_REP : ffi.io_event → io_eventRep
  | .IO_event x0 x1 x2 => (x0, x1, x2)

/- HOL4: ffi$final_event_CONS takes the right-associated sum of constructor argument products. -/
abbrev final_eventRep :=
  ffi.ffiname × List (BitVec 8) × List (BitVec 8) × ffi.ffi_outcome

/- HOL4: ffi$final_event_CONS = final_event_ABS. -/
def final_event_CONS : final_eventRep → ffi.final_event
  | (x0, x1, x2, x3) => .Final_event x0 x1 x2 x3

/- HOL4: ffi$final_event_ABS is the abstraction in final_event_ABSREP. -/
abbrev final_event_ABS : final_eventRep → ffi.final_event := final_event_CONS

/- HOL4: ffi$final_event_REP is the representation in final_event_ABSREP. -/
def final_event_REP : ffi.final_event → final_eventRep
  | .Final_event x0 x1 x2 x3 => (x0, x1, x2, x3)

/- HOL4: ffi$ffiname_CONS takes the right-associated sum of constructor argument products. -/
abbrev ffinameRep :=
  Sum mlstring.mlstring ffi.shmem_op

/- HOL4: ffi$ffiname_CONS = ffiname_ABS. -/
def ffiname_CONS : ffinameRep → ffi.ffiname
  | .inl (x0) => .ExtCall x0
  | .inr (x0) => .SharedMem x0

/- HOL4: ffi$ffiname_ABS is the abstraction in ffiname_ABSREP. -/
abbrev ffiname_ABS : ffinameRep → ffi.ffiname := ffiname_CONS

/- HOL4: ffi$ffiname_REP is the representation in ffiname_ABSREP. -/
def ffiname_REP : ffi.ffiname → ffinameRep
  | .ExtCall x0 => .inl (x0)
  | .SharedMem x0 => .inr (x0)

/- HOL4: ffi$ffi_state_CONS takes the right-associated sum of constructor argument products. -/
abbrev ffi_stateRep (σ : Type u) :=
  ffi.oracle σ × σ × List ffi.io_event

/- HOL4: ffi$ffi_state_CONS = ffi_state_ABS. -/
def ffi_state_CONS {σ : Type u} : ffi_stateRep σ  → ffi.ffi_state σ 
  | (x0, x1, x2) => .mk x0 x1 x2

/- HOL4: ffi$ffi_state_ABS is the abstraction in ffi_state_ABSREP. -/
abbrev ffi_state_ABS {σ : Type u} : ffi_stateRep σ  → ffi.ffi_state σ  := ffi_state_CONS

/- HOL4: ffi$ffi_state_REP is the representation in ffi_state_ABSREP. -/
def ffi_state_REP {σ : Type u} : ffi.ffi_state σ  → ffi_stateRep σ 
  | .mk x0 x1 x2 => (x0, x1, x2)

/- HOL4: ffi$ffi_result_CONS takes the right-associated sum of constructor argument products. -/
abbrev ffi_resultRep (σ : Type u) :=
  Sum (ffi.ffi_state σ × List (BitVec 8)) ffi.final_event

/- HOL4: ffi$ffi_result_CONS = ffi_result_ABS. -/
def ffi_result_CONS {σ : Type u} : ffi_resultRep σ  → ffi.ffi_result σ 
  | .inl (x0, x1) => .FFI_return x0 x1
  | .inr (x0) => .FFI_final x0

/- HOL4: ffi$ffi_result_ABS is the abstraction in ffi_result_ABSREP. -/
abbrev ffi_result_ABS {σ : Type u} : ffi_resultRep σ  → ffi.ffi_result σ  := ffi_result_CONS

/- HOL4: ffi$ffi_result_REP is the representation in ffi_result_ABSREP. -/
def ffi_result_REP {σ : Type u} : ffi.ffi_result σ  → ffi_resultRep σ 
  | .FFI_return x0 x1 => .inl (x0, x1)
  | .FFI_final x0 => .inr (x0)

/- HOL4: ffi$behaviour_CONS takes the right-associated sum of constructor argument products. -/
abbrev behaviourRep :=
  Sum (llist.llist ffi.io_event) (Sum (ffi.outcome × List ffi.io_event) Unit)

/- HOL4: ffi$behaviour_CONS = behaviour_ABS. -/
def behaviour_CONS : behaviourRep → ffi.behaviour
  | .inl (x0) => .Diverge x0
  | .inr (.inl (x0, x1)) => .Terminate x0 x1
  | .inr (.inr (())) => .Fail

/- HOL4: ffi$behaviour_ABS is the abstraction in behaviour_ABSREP. -/
abbrev behaviour_ABS : behaviourRep → ffi.behaviour := behaviour_CONS

/- HOL4: ffi$behaviour_REP is the representation in behaviour_ABSREP. -/
def behaviour_REP : ffi.behaviour → behaviourRep
  | .Diverge x0 => .inl (x0)
  | .Terminate x0 x1 => .inr (.inl (x0, x1))
  | .Fail => .inr (.inr (()))

end

end ffi
