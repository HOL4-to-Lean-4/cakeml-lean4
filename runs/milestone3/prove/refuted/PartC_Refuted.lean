import CakeML.Semantics.AltSemantics.Proofs.BigSmallEquiv

open HOL ast semanticPrimitives smallStep bigSmallInvariants bigSmallEquiv

namespace Aux.M3PartC

def forceState (k : Nat) : state Unit :=
  ⟨k,[Thunk NotEvaluated (Conv none [])],⟨fun _ _ _ ws => ffi.Oracle_return () ws,(),[]⟩,
   0,0,none,fun _ _ => False,fun _ => (False,fun _ _ _ => 0)⟩

theorem force_frame_has_no_result (ck : Prop) (env : sem_env v) (k : Nat) (r) :
    ¬ evaluate_ctxt ck env (forceState k) (Cforce 0) (Loc False 1) r := by
  intro h
  cases h with
  | forceStoreBad _ hs => simp [forceState,store_assign,LENGTH,EL,HD,store_v_same_type] at hs
  | forceStoreValue hn _ => simp [forceState,dest_thunk,store_lookup,LENGTH] at hn

theorem force_stack_has_no_result (k : Nat) (r) :
    ¬ evaluate_ctxts True (forceState k) [(Cforce 0,empty_dec_env)] (Rval (Loc False 1)) r := by
  intro h
  cases h with | value hf _ => exact force_frame_has_no_result _ _ _ _ hf

theorem force_state_has_no_result (r) :
    ¬ evaluate_state True (empty_dec_env,forceState 0,smallStep.Val (Loc False 1),[(Cforce 0,empty_dec_env)]) r := by
  intro h
  cases h with | value hc => exact force_stack_has_no_result _ _ hc

end Aux.M3PartC

open Aux.M3PartC

theorem Refuted.evaluate_ctxts_T_total :
    ¬ (∀ {φ : Type}, ∀ cs s res, ∃ r, evaluate_ctxts (φ := φ) True s cs res r) := by
  intro h
  obtain ⟨r,hr⟩ := @h Unit [(Cforce 0,empty_dec_env)] (forceState 0) (Rval (Loc False 1))
  exact force_stack_has_no_result _ r hr

theorem Refuted.evaluate_state_T_total :
    ¬ (∀ {φ : Type}, ∀ env s ev cs, ∃ r, evaluate_state (φ := φ) True (env,s,ev,cs) r) := by
  intro h
  obtain ⟨r,hr⟩ := @h Unit empty_dec_env (forceState 0) (smallStep.Val (Loc False 1)) [(Cforce 0,empty_dec_env)]
  exact force_state_has_no_result r hr

theorem Refuted.evaluate_dec_state_T_total :
    ¬ (∀ {φ : Type}, ∀ env s, ∃ r, evaluate_dec_state (φ := φ) True env s r) := by
  intro h
  obtain ⟨r,hr⟩ := @h Unit empty_dec_env (forceState 0,
    ExpVal empty_dec_env (smallStep.Val (Loc False 1)) [(Cforce 0,empty_dec_env)] NoLocs Pany,[])
  cases hr <;> exact force_state_has_no_result _ (by assumption)

theorem Refuted.evaluate_ctxt_T_total :
    ¬ (∀ {φ : Type}, ∀ env s c v, ∃ r, evaluate_ctxt (φ := φ) True env s c v r) := by
  intro h
  obtain ⟨r,hr⟩ := @h Unit empty_dec_env (forceState 0) (Cforce 0) (Loc False 1)
  exact force_frame_has_no_result _ _ _ _ hr

theorem Refuted.one_step_backward_type_error :
    ¬ (∀ {φ : Type}, ∀ a ck, ∀ env s e c, e_step (φ := φ) (env,to_small_st s,e,c) = Eabort a →
      evaluate_state ck (env,s,e,c) (s,Rerr (Rabort a))) := by
  intro h
  have he := @h Unit Rtype_error True empty_dec_env (forceState 0) (smallStep.Val (Loc False 1))
    [(Cforce 0,empty_dec_env)] (by simp [e_step,«continue»,to_small_st,forceState,dest_thunk,store_lookup,LENGTH])
  cases he with
  | value hc =>
    cases hc with
    | value hf _ => exact force_frame_has_no_result _ _ _ _ hf
