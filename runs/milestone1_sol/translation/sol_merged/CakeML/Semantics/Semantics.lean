import CakeML.Semantics.PrimTypes
import CakeML.Semantics.CmlPtreeConversion
import CakeML.Prelude.LprefixLub

namespace semantics

open ast grammar gram lexer_fun primTypes typeSystem evaluate semanticPrimitives
open pred_set
open «namespace» (id)

/- HOL4: Definition parse_def:
  parse toks =
    case some pt. valid_lptree cmlG pt ∧ ptree_head pt = NT (mkNT nTopLevelDecs) ∧
                  real_fringe pt = MAP (TOK ## I) toks
    of
     | NONE => NONE
     | SOME p => ptree_TopLevelDecs p -/
noncomputable def parse (toks : List (tokens.token × location.locs)) : Option (List ast.dec) :=
  (option.someSuch fun pt =>
    valid_lptree cmlG pt ∧ ptree_head pt = NN .nTopLevelDecs ∧
      real_fringe pt = toks.map (fun (tk, loc) => (TK tk, loc))).bind
    cmlPtreeConversion.ptree_TopLevelDecs

/- HOL4: Datatype:
  state = <| (* Type system state *)
             tenv : type_env;
             type_ids : type_ident set;
             (* Semantics state *)
             sem_st : 'ffi semanticPrimitives$state;
             sem_env : v sem_env |> -/
structure state (σ : Type u) where
  tenv : type_env
  type_ids : pred_set.Set type_ident
  sem_st : semanticPrimitives.state σ
  sem_env : sem_env v

/- HOL4: Definition can_type_prog_def:
  can_type_prog state prog ⇔
    ∃new_tids new_tenv.
      DISJOINT state.type_ids new_tids ∧
      type_ds T state.tenv prog new_tids new_tenv -/
def can_type_prog (st : state σ) (prog : List dec) : Prop :=
  ∃ ids env, DISJOINT st.type_ids ids ∧ type_ds True st.tenv prog ids env

/- HOL4: Definition evaluate_prog_with_clock_def:
  evaluate_prog_with_clock st env k prog =
    let (st',r) =
      evaluate_decs (st with clock := k) env prog
    in (st'.ffi,r) -/
noncomputable def evaluate_prog_with_clock (st : semanticPrimitives.state σ) (env : sem_env v)
    (k : Nat) (prog : List dec) : ffi.ffi_state σ × result (sem_env v) v :=
  let (st', r) := evaluate_decs { st with clock := k } env prog
  (st'.ffi, r)

/- HOL4: Definition semantics_determ_def:
  (semantics_determ st env prog (Terminate outcome io_list) ⇔
    (* there is a clock for which evaluation terminates, either internally or via
       FFI, and the accumulated io events match the given io_list *)
    (?k ffi r.
      evaluate_prog_with_clock st env k prog = (ffi,r) ∧
      (case r of
       | Rerr (Rabort (Rffi_error outcome')) =>
         outcome = FFI_outcome (outcome')
       | r => r ≠ Rerr (Rabort Rtimeout_error) ∧ outcome = Success) ∧
      (io_list = ffi.io_events) ∧
      (r ≠ Rerr (Rabort Rtype_error)))) ∧
  (semantics_determ st env prog (Diverge io_trace) ⇔
    (* for all clocks, evaluation times out *)
    (!k. ?ffi.
      (evaluate_prog_with_clock st env k prog =
          (ffi, Rerr (Rabort Rtimeout_error)))) ∧
    (* the io_trace is the least upper bound of the set of traces
       produced for each clock *)
     lprefix_lub
       (IMAGE
         (λk. fromList (FST (evaluate_prog_with_clock st env k prog)).io_events)
         UNIV)
       io_trace) ∧
  (semantics_determ st env prog Fail ⇔
    (* there is a clock for which evaluation produces a runtime type error *)
    ∃k.
      SND(evaluate_prog_with_clock st env k prog) = Rerr (Rabort Rtype_error)) -/
def semantics_determ (st : semanticPrimitives.state σ) (env : sem_env v)
    (prog : List dec) : ffi.behaviour → Prop
  | .Terminate outcome events =>
    ∃ k f r, evaluate_prog_with_clock st env k prog = (f, r) ∧
      (match r with
      | .Rerr (.Rabort (.Rffi_error final)) => outcome = .FFI_outcome final
      | r => r ≠ .Rerr (.Rabort .Rtimeout_error) ∧ outcome = .Success) ∧
      events = f.io_events ∧ r ≠ .Rerr (.Rabort .Rtype_error)
  | .Diverge trace =>
    (∀ k, ∃ f, evaluate_prog_with_clock st env k prog = (f, .Rerr (.Rabort .Rtimeout_error))) ∧
      lprefix_lub.lprefix_lub
        (IMAGE (fun k => llist.fromList (evaluate_prog_with_clock st env k prog).1.io_events) UNIV)
        trace
  | .Fail =>
    ∃ k, (evaluate_prog_with_clock st env k prog).2 = .Rerr (.Rabort .Rtype_error)

/- HOL4: Definition semantics_prog_def:
  semantics_prog st env prog b ⇔
    (* the pointer equality and eval oracles are adversarial: a program
       behaves as it does under some oracles *)
    ∃po eo. semantics_determ (st with <| ptr_eq_oracle := po;
                                         eval_oracle := eo |>) env prog b -/
def semantics_prog (st : semanticPrimitives.state σ) (env : sem_env v)
    (prog : List dec) (b : ffi.behaviour) : Prop :=
  ∃ po eo, semantics_determ { st with ptr_eq_oracle := po, eval_oracle := eo } env prog b

/- HOL4: Datatype:
  semantics = CannotParse | IllTyped | Execute (behaviour set) -/
inductive semantics where
  | CannotParse | IllTyped
  | Execute : pred_set.Set ffi.behaviour → semantics
  deriving Inhabited

/- HOL4: Definition semantics_def:
  semantics state prelude input =
    case parse (lexer_fun input) of
    | NONE => CannotParse
    | SOME prog =>
      if can_type_prog state (prelude ++ prog)
      then Execute (semantics_prog state.sem_st state.sem_env (prelude ++ prog))
      else IllTyped -/
noncomputable def semantics_def (st : state σ) (prelude : List dec) (input : string.string) :
    semantics := by
  classical
  exact match parse (lexer_fun input) with
    | none => .CannotParse
    | some prog =>
      if can_type_prog st (prelude ++ prog) then
        .Execute (semantics_prog st.sem_st st.sem_env (prelude ++ prog))
      else .IllTyped

/- HOL4: Definition semantics_init_def:
  semantics_init ffi =
    semantics <| sem_st := FST (THE (prim_sem_env ffi));
                 sem_env := SND(THE (prim_sem_env ffi));
                 tenv := prim_tenv;
                 type_ids := prim_type_ids |> -/
noncomputable def semantics_init (foreign : ffi.ffi_state σ) : List dec → string.string → semantics :=
  letI : Nonempty (semanticPrimitives.state σ × sem_env v) :=
    ⟨⟨0, [], foreign, 0, 0, none, fun _ _ => false, fun _ => (false, fun _ _ _ => 0)⟩, default⟩
  let (st, env) := option.THE (prim_sem_env foreign)
  semantics_def ⟨prim_tenv, prim_type_ids, st, env⟩

/- HOL4: state_case_def
⊢ ∀a0 a1 a2 a3 f. state_CASE (state a0 a1 a2 a3) f = f a0 a1 a2 a3 -/
abbrev state_CASE {σ : Type u} {γ : Type w} := (@state.casesOn σ  (fun _ => γ))

/- HOL4: semantics_case_def
⊢ (∀v v0 f. semantics_CASE CannotParse v v0 f = v) ∧ (∀v v0 f. semantics_CASE IllTyped v v0 f = v0) ∧
  ∀a0 v v0 f. semantics_CASE (Execute a0) v v0 f = f a0 -/
abbrev semantics_CASE {γ : Type w} := (@semantics.casesOn (fun _ => γ))

/- HOL4: semantics$recordtype.state.seldef.type_ids_fupd updates type_ids by applying a function to its current value. -/
def state.type_ids_fupd {σ : Type u} (f : pred_set.Set type_ident → pred_set.Set type_ident) (s : state σ) : state σ :=
  { s with type_ids := f s.type_ids }

/- HOL4: semantics$recordtype.state.seldef.tenv_fupd updates tenv by applying a function to its current value. -/
def state.tenv_fupd {σ : Type u} (f : type_env → type_env) (s : state σ) : state σ :=
  { s with tenv := f s.tenv }

/- HOL4: semantics$recordtype.state.seldef.sem_st_fupd updates sem_st by applying a function to its current value. -/
def state.sem_st_fupd {σ : Type u} (f : semanticPrimitives.state σ → semanticPrimitives.state σ) (s : state σ) : state σ :=
  { s with sem_st := f s.sem_st }

/- HOL4: semantics$recordtype.state.seldef.sem_env_fupd updates sem_env by applying a function to its current value. -/
def state.sem_env_fupd {σ : Type u} (f : semanticPrimitives.sem_env v → semanticPrimitives.sem_env v) (s : state σ) : state σ :=
  { s with sem_env := f s.sem_env }

/- HOL4: state_size_def
⊢ ∀f0 a0 a1 a2 a3.
    state_size f0 (state a0 a1 a2 a3) = 1 + (type_env_size a0 + (state_size f0 a2 + sem_env_size v_size a3)) -/
def state_size (f0 : σ → Nat) : state σ → Nat
  | .mk a0 _ a2 a3 => 1 + (typeSystem.type_env_size a0 + (semanticPrimitives.state_size f0 a2 + semanticPrimitives.sem_env_size semanticPrimitives.v_size a3))

/- HOL4: semantics_size_def
⊢ semantics_size CannotParse = 0 ∧ semantics_size IllTyped = 0 ∧ ∀a0. semantics_size (Execute a0) = 1 -/
def semantics_size : semantics → Nat
  | .CannotParse => 0
  | .IllTyped => 0
  | .Execute _ => 1

section

set_option maxRecDepth 2048

/- HOL4: semantics$state_CONS takes the right-associated sum of constructor argument products. -/
abbrev stateRep (σ : Type u) :=
  typeSystem.type_env × pred_set.Set typeSystem.type_ident × semanticPrimitives.state σ × semanticPrimitives.sem_env semanticPrimitives.v

/- HOL4: semantics$state_CONS = state_ABS. -/
def state_CONS {σ : Type u} : stateRep σ  → semantics.state σ 
  | (x0, x1, x2, x3) => .mk x0 x1 x2 x3

/- HOL4: semantics$state_ABS is the abstraction in state_ABSREP. -/
abbrev state_ABS {σ : Type u} : stateRep σ  → semantics.state σ  := state_CONS

/- HOL4: semantics$state_REP is the representation in state_ABSREP. -/
def state_REP {σ : Type u} : semantics.state σ  → stateRep σ 
  | .mk x0 x1 x2 x3 => (x0, x1, x2, x3)

/- HOL4: semantics$semantics_CONS takes the right-associated sum of constructor argument products. -/
abbrev semanticsRep :=
  Sum Unit (Sum Unit (pred_set.Set ffi.behaviour))

/- HOL4: semantics$semantics_CONS = semantics_ABS. -/
def semantics_CONS : semanticsRep → semantics.semantics
  | .inl () => .CannotParse
  | .inr (.inl ()) => .IllTyped
  | .inr (.inr (x0)) => .Execute x0

/- HOL4: semantics$semantics_ABS is the abstraction in semantics_ABSREP. -/
abbrev semantics_ABS : semanticsRep → semantics.semantics := semantics_CONS

/- HOL4: semantics$semantics_REP is the representation in semantics_ABSREP. -/
def semantics_REP : semantics.semantics → semanticsRep
  | .CannotParse => .inl ()
  | .IllTyped => .inr (.inl ())
  | .Execute x0 => .inr (.inr (x0))

end

end semantics
