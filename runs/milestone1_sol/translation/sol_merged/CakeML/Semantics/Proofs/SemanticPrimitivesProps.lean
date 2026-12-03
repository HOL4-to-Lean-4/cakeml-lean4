import CakeML.Semantics.SemanticPrimitives

namespace semanticPrimitivesProps

open ast semanticPrimitives pred_set
open «namespace» (id)

/- HOL4: Definition shift_lookup_def[simp]:
  (shift_lookup Lsl = word_lsl) ∧
  (shift_lookup Lsr = word_lsr) ∧
  (shift_lookup Asr = word_asr) ∧
  (shift_lookup Ror = word_ror)
End -/
def shift_lookup : shift → BitVec w → Nat → BitVec w
  | .Lsl => BitVec.shiftLeft
  | .Lsr => fun x n => x >>> n
  | .Asr => BitVec.sshiftRight
  | .Ror => BitVec.rotateRight

/- HOL4: Definition do_shift_def[simp]:
  (do_shift sh n W8 (Word8 w) = SOME (Word8 (shift_lookup sh w n))) ∧
  (do_shift sh n W64 (Word64 w) = SOME (Word64 (shift_lookup sh w n))) ∧
  (do_shift _ _ _ _ = NONE)
End -/
def do_shift (sh : shift) (n : Nat) : word_size → lit → Option lit
  | .W8, .Word8 x => some (.Word8 (shift_lookup sh x n))
  | .W64, .Word64 x => some (.Word64 (shift_lookup sh x n))
  | _, _ => none

/- HOL4: Definition map_error_result_def[simp]:
  (map_error_result f (Rraise e) = Rraise (f e)) ∧
  (map_error_result f (Rabort a) = Rabort a)
End -/
def map_error_result (f : α → β) : error_result α → error_result β
  | .Rraise x => .Rraise (f x)
  | .Rabort x => .Rabort x

/- HOL4: Definition map_result_def[simp]:
  (map_result f1 f2 (Rval v) = Rval (f1 v)) ∧
  (map_result f1 f2 (Rerr e) = Rerr (map_error_result f2 e))
End -/
def map_result (f : α → γ) (g : β → δ) : result α β → result γ δ
  | .Rval x => .Rval (f x)
  | .Rerr e => .Rerr (map_error_result g e)

/- HOL4: Definition exc_rel_def[simp]:
  (exc_rel R (Rraise v1) (Rraise v2) = R v1 v2) ∧
  (exc_rel _ (Rabort a1) (Rabort a2) ⇔ a1 = a2) ∧
  (exc_rel _ _ _ = F)
End -/
def exc_rel (r : α → β → Prop) : error_result α → error_result β → Prop
  | .Rraise x, .Rraise y => r x y
  | .Rabort x, .Rabort y => x = y
  | _, _ => False

/- HOL4: Definition result_rel_def[simp]:
(result_rel R1 _ (Rval v1) (Rval v2) = R1 v1 v2) ∧
(result_rel _ R2 (Rerr e1) (Rerr e2) = exc_rel R2 e1 e2) ∧
(result_rel _ _ _ _ = F)
End -/
def result_rel (r : α → γ → Prop) (q : β → δ → Prop) : result α β → result γ δ → Prop
  | .Rval x, .Rval y => r x y
  | .Rerr x, .Rerr y => exc_rel q x y
  | _, _ => False

/- HOL4: Definition every_error_result_def[simp]:
  (every_error_result P (Rraise e) = P e) ∧
  (every_error_result P (Rabort a) = T)
End -/
def every_error_result (p : α → Prop) : error_result α → Prop
  | .Rraise x => p x
  | .Rabort _ => True

/- HOL4: Definition every_result_def[simp]:
  (every_result P1 P2 (Rval v) = (P1 v)) ∧
  (every_result P1 P2 (Rerr e) = (every_error_result P2 e))
End -/
def every_result (p : α → Prop) (q : β → Prop) : result α β → Prop
  | .Rval x => p x
  | .Rerr e => every_error_result q e

/- HOL4: Definition map_sv_def[simp]:
  map_sv f (Refv v) = Refv (f v) ∧
  map_sv _ (W8array w) = (W8array w) ∧
  map_sv f (Varray vs) = (Varray (MAP f vs)) ∧
  map_sv f (Thunk m v) = (Thunk m (f v))
End -/
def map_sv (f : α → β) : store_v α → store_v β
  | .Refv x => .Refv (f x)
  | .W8array ws => .W8array ws
  | .Varray xs => .Varray (xs.map f)
  | .Thunk m x => .Thunk m (f x)

/- HOL4: dest_Refv is unspecified on store values other than Refv. -/
noncomputable opaque dest_RefvOutside [Nonempty α] : store_v α → α := fun _ => bool.ARB

/- HOL4: Definition dest_Refv_def[simp]:
  dest_Refv (Refv v) = v
End -/
noncomputable def dest_Refv [Nonempty α] : store_v α → α
  | .Refv x => x
  | x => dest_RefvOutside x

/- HOL4: Definition is_Refv_def[simp]:
  is_Refv (Refv _) = T ∧
  is_Refv _ = F
End -/
def is_Refv : store_v α → Prop
  | .Refv _ => True
  | _ => False

/- HOL4: Definition sv_every_def[simp]:
  sv_every P (Refv v) = P v ∧
  sv_every P (Varray vs) = EVERY P vs ∧
  sv_every P (Thunk m v) = P v ∧
  sv_every P _ = T
End -/
def sv_every (p : α → Prop) : store_v α → Prop
  | .Refv x | .Thunk _ x => p x
  | .Varray xs => ∀ x ∈ xs, p x
  | .W8array _ => True

/- HOL4: Definition sv_rel_def[simp]:
  sv_rel R (Refv v1) (Refv v2) = R v1 v2 ∧
  sv_rel R (W8array w1) (W8array w2) = (w1 = w2) ∧
  sv_rel R (Varray vs1) (Varray vs2) = LIST_REL R vs1 vs2 ∧
  sv_rel R (Thunk m1 v1) (Thunk m2 v2) = (m1 = m2 ∧ R v1 v2) ∧
  sv_rel R _ _ = F
End -/
def sv_rel (r : α → β → Prop) : store_v α → store_v β → Prop
  | .Refv x, .Refv y => r x y
  | .W8array xs, .W8array ys => xs = ys
  | .Varray xs, .Varray ys => list.LIST_REL r xs ys
  | .Thunk m x, .Thunk n y => m = n ∧ r x y
  | _, _ => False

/- HOL4: Definition store_v_vs_def[simp]:
  store_v_vs (Refv v) = [v] ∧
  store_v_vs (Varray vs) = vs ∧
  store_v_vs (W8array _) = [] ∧
  store_v_vs (Thunk _ v) = [v]
End -/
def store_v_vs : store_v α → List α
  | .Refv x | .Thunk _ x => [x]
  | .Varray xs => xs
  | .W8array _ => []

/- HOL4: Definition store_vs_def:
  store_vs s = FLAT (MAP store_v_vs s)
End -/
def store_vs (s : store α) : List α := s.flatMap store_v_vs

/- HOL4: Definition map_match_def[simp]:
  (map_match f (Match env) = Match (f env)) ∧
  (map_match f x = x)
End -/
def map_match (f : α → α) : match_result α → match_result α
  | .Match x => .Match (f x)
  | x => x

/- HOL4: Definition ctors_of_tdef_def[simp]:
  ctors_of_tdef (_,_,condefs) = MAP FST condefs
End -/
def ctors_of_tdef (d : List tvarN × typeN × List (conN × List ast_t)) : List conN :=
  d.2.2.map Prod.fst

/- HOL4: Definition ctors_of_dec_def[simp]:
  ctors_of_dec (Dtype locs tds) = FLAT (MAP ctors_of_tdef tds) ∧
  ctors_of_dec (Dexn locs s _) = [s] ∧
  ctors_of_dec _ = []
End -/
def ctors_of_dec : dec → List conN
  | .Dtype _ ds => ds.flatMap ctors_of_tdef
  | .Dexn _ s _ => [s]
  | _ => []

/- HOL4: FV_def provides no equation for Open. -/
noncomputable opaque FV_open : List modN → exp → Set (id modN varN) := fun _ _ => bool.ARB

/- HOL4: Definition FV_def[simp]:
  (FV (Raise e) = FV e) ∧
  (FV (Handle e pes) = FV e ∪ FV_pes pes) ∧
  (FV (Lit _) = {}) ∧
  (FV (Con _ ls) = FV_list ls) ∧
  (FV (Var id) = {id}) ∧
  (FV (Fun x e) = FV e DIFF {Short x}) ∧
  (FV (App _ es) = FV_list es) ∧
  (FV (Log _ e1 e2) = FV e1 ∪ FV e2) ∧
  (FV (If e1 e2 e3) = FV e1 ∪ FV e2 ∪ FV e3) ∧
  (FV (Mat e pes) = FV e ∪ FV_pes pes) ∧
  (FV (Let xo e b) = FV e ∪ (FV b DIFF (case xo of NONE => {} | SOME x => {Short x}))) ∧
  (FV (Letrec defs b) = FV_defs defs ∪ FV b DIFF set (MAP (Short o FST) defs)) ∧
  (FV (Tannot e t) = FV e) ∧
  (FV (Lannot e l) = FV e) ∧
  (FV (Assert e sa) = FV e) ∧
  (FV_list [] = {}) ∧
  (FV_list (e::es) = FV e ∪ FV_list es) ∧
  (FV_pes [] = {}) ∧
  (FV_pes ((p,e)::pes) =
     (FV e DIFF (IMAGE Short (set (pat_bindings p)))) ∪ FV_pes pes) ∧
  (FV_defs [] = {}) ∧
  (FV_defs ((_,x,e)::defs) =
     (FV e DIFF {Short x}) ∪ FV_defs defs)
End -/
mutual
  noncomputable def FV : exp → Set (id modN varN)
    | .Raise e | .Tannot e _ | .Lannot e _ | .Assert e _ => FV e
    | .Handle e pes | .Mat e pes => UNION (FV e) (FV_pes pes)
    | .Lit _ => ∅
    | .Con _ es | .App _ es => FV_list es
    | .Ident n => INSERT n ∅
    | .Fun x e => DIFF (FV e) (INSERT (.Short x) ∅)
    | .Log _ a b => UNION (FV a) (FV b)
    | .If a b c => UNION (FV a) (UNION (FV b) (FV c))
    | .Let xo e b =>
      UNION (FV e) (DIFF (FV b) (match xo with | none => ∅ | some x => INSERT (.Short x) ∅))
    | .Letrec defs b =>
      DIFF (UNION (FV_defs defs) (FV b)) (list.set (defs.map fun d => .Short d.1))
    | .Open path e => FV_open path e
  termination_by e => sizeOf e

  noncomputable def FV_list : List exp → Set (id modN varN)
    | [] => ∅
    | e :: es => UNION (FV e) (FV_list es)
  termination_by es => sizeOf es

  noncomputable def FV_pes : List (pat × exp) → Set (id modN varN)
    | [] => ∅
    | (p, e) :: rest => UNION (DIFF (FV e) (IMAGE id.Short (list.set (pat_bindings p)))) (FV_pes rest)
  termination_by pes => sizeOf pes

  noncomputable def FV_defs : List (varN × varN × exp) → Set (id modN varN)
    | [] => ∅
    | (_, x, e) :: rest => UNION (DIFF (FV e) (INSERT (.Short x) ∅)) (FV_defs rest)
  termination_by defs => sizeOf defs
end

/- HOL4: Overload SFV = ``λe. {x | Short x ∈ FV e}`` -/
def SFV (e : exp) : Set varN := fun x => id.Short x ∈ FV e

/- HOL4: FV_dec_def provides no equations for Dmod, Dlocal, Denv or Dopen. -/
noncomputable opaque FV_decOutside : dec → Set (id modN varN) := fun _ => bool.ARB

/- HOL4: Definition FV_dec_def[simp]:
  (FV_dec (Dlet locs p e) = FV (Mat e [(p,Lit ARB)])) ∧
  (FV_dec (Dletrec locs defs) = FV (Letrec defs (Lit ARB)))∧
  (FV_dec (Dtype _ _) = {}) ∧
  (FV_dec (Dtabbrev _ _ _ _) = {}) ∧
  (FV_dec (Dexn _ _ _) = {})
End -/
noncomputable def FV_dec : dec → Set (id modN varN)
  | .Dlet _ p e => FV (.Mat e [(p, .Lit bool.ARB)])
  | .Dletrec _ fs => FV (.Letrec fs (.Lit bool.ARB))
  | .Dtype _ _ | .Dtabbrev _ _ _ _ | .Dexn _ _ _ => ∅
  | d => FV_decOutside d

/- HOL4: Definition is_clos_def:
  (is_clos (Closure _ _ _) ⇔ T) ∧
  (is_clos (Recclosure _ _ _) ⇔ T) ∧
  (is_clos _ ⇔ F)
End -/
def is_clos : v → Prop
  | .Closure _ _ _ | .Recclosure _ _ _ => True
  | _ => False

/- HOL4: Definition simple_val_rel_def:
  simple_val_rel vr ⇔
  ∀x y. vr x y ⇔
  case y of
    Conv stmp ys =>
    ∃xs. x = Conv stmp xs ∧ LIST_REL vr xs ys
  | Vectorv ys =>
    ∃xs. x = Vectorv xs ∧ LIST_REL vr xs ys
  | Closure _ _ _ => is_clos x
  | Recclosure _ _ _ => is_clos x
  | Env envy id => ∃envx. x = Env envx id
  | gv => x = y
End -/
def simple_val_rel (r : v → v → Prop) : Prop :=
  ∀ x y, r x y ↔
    match y with
    | .Conv s ys => ∃ xs, x = .Conv s xs ∧ list.LIST_REL r xs ys
    | .Vectorv ys => ∃ xs, x = .Vectorv xs ∧ list.LIST_REL r xs ys
    | .Closure _ _ _ | .Recclosure _ _ _ => is_clos x
    | .Env _ n => ∃ env, x = .Env env n
    | _ => x = y

/- HOL4: Definition shape_val_rel_def:
  shape_val_rel vr ⇔
    (∀l y. vr (Litv l) y ⇔ y = Litv l) ∧
    (∀b n y. vr (Loc b n) y ⇔ y = Loc b n) ∧
    (∀stmp xs y. vr (Conv stmp xs) y ⇔ ∃ys. y = Conv stmp ys ∧ LIST_REL vr xs ys) ∧
    (∀xs y. vr (Vectorv xs) y ⇔ ∃ys. y = Vectorv ys ∧ LIST_REL vr xs ys) ∧
    (∀env n e y. vr (Closure env n e) y ⇒ is_clos y) ∧
    (∀env fs n y. vr (Recclosure env fs n) y ⇒ is_clos y) ∧
    (∀env id y. vr (Env env id) y ⇒ ∃env'. y = Env env' id)
End -/
def shape_val_rel (r : v → v → Prop) : Prop :=
  (∀ l y, r (.Litv l) y ↔ y = .Litv l) ∧
  (∀ b n y, r (.Loc b n) y ↔ y = .Loc b n) ∧
  (∀ s xs y, r (.Conv s xs) y ↔ ∃ ys, y = .Conv s ys ∧ list.LIST_REL r xs ys) ∧
  (∀ xs y, r (.Vectorv xs) y ↔ ∃ ys, y = .Vectorv ys ∧ list.LIST_REL r xs ys) ∧
  (∀ env n e y, r (.Closure env n e) y → is_clos y) ∧
  (∀ env fs n y, r (.Recclosure env fs n) y → is_clos y) ∧
  (∀ env n y, r (.Env env n) y → ∃ env', y = .Env env' n)

/- HOL4: LIST_REL R src1 src2 ∧
  OPTREL (λd1 d2. SND d1 = SND d2 ∧ LIST_REL R (FST d1) (FST d2)) dst1 dst2 ⇒
  OPTREL (LIST_REL R)
    (copy_array (src1,off) len dst1) (copy_array (src2,off) len dst2) -/
theorem LIST_REL_copy_array (R : α → β → Prop)
    (src1 : List α) (src2 : List β) (off len : Int)
    (dst1 : Option (List α × Int)) (dst2 : Option (List β × Int)) :
    list.LIST_REL R src1 src2 ∧
    option.OPTREL (fun d1 d2 => d1.2 = d2.2 ∧ list.LIST_REL R d1.1 d2.1) dst1 dst2 →
    option.OPTREL (list.LIST_REL R) (copy_array (src1, off) len dst1)
      (copy_array (src2, off) len dst2) := by sorry

/- HOL4: LIST_REL R src1 src2 ∧ LIST_REL R dst1 dst2 ∧
  copy_array (src2,off) len (SOME (dst2,dstoff)) = SOME copied2 ⇒
  ∃copied1. copy_array (src1,off) len (SOME (dst1,dstoff)) = SOME copied1 ∧
            LIST_REL R copied1 copied2 -/
theorem LIST_REL_copy_array_SOME (R : α → β → Prop) :
    list.LIST_REL R src1 src2 ∧ list.LIST_REL R dst1 dst2 ∧
    copy_array (src2, off) len (some (dst2, dstoff)) = some copied2 →
    ∃ copied1, copy_array (src1, off) len (some (dst1, dstoff)) = some copied1 ∧
      list.LIST_REL R copied1 copied2 := by sorry

/- HOL4: LIST_REL R src1 src2 ∧ LIST_REL R dst1 dst2 ∧
  copy_array (src1,off) len (SOME (dst1,dstoff)) = SOME copied1 ⇒
  ∃copied2. copy_array (src2,off) len (SOME (dst2,dstoff)) = SOME copied2 ∧
            LIST_REL R copied1 copied2 -/
theorem LIST_REL_copy_array_SOME_forward (R : α → β → Prop) :
    list.LIST_REL R src1 src2 ∧ list.LIST_REL R dst1 dst2 ∧
    copy_array (src1, off) len (some (dst1, dstoff)) = some copied1 →
    ∃ copied2, copy_array (src2, off) len (some (dst2, dstoff)) = some copied2 ∧
      list.LIST_REL R copied1 copied2 := by sorry

/- HOL4: EVERY P src ∧ OPTION_ALL (EVERY P o FST) dst ∧
  copy_array (src,off) len dst = SOME copied ⇒ EVERY P copied -/
theorem EVERY_copy_array (P : α → Prop) :
    list.EVERY P src ∧ option.OPTION_ALL (list.EVERY P ∘ Prod.fst) dst ∧
    copy_array (src, off) len dst = some copied → list.EVERY P copied := by sorry

/- HOL4: (env:'v sem_env) with v := env.v = env -/
theorem with_same_v (env : sem_env α) : {env with v := env.v} = env := by sorry

/- HOL4: !(env : 'a sem_env).
  <| v := env.v; c := env.c |> = env -/
theorem unchanged_env (env : sem_env α) : (⟨env.v, env.c⟩ : sem_env α) = env := by sorry

/- HOL4: (st:'ffi semanticPrimitives$state) with clock := st.clock = st -/
theorem with_same_clock (st : state σ) : {st with clock := st.clock} = st := by sorry

/- HOL4: Boolv b1 = Boolv b2 ⇔ (b1 = b2) -/
theorem Boolv_11 (b1 b2 : Bool) : Boolv b1 = Boolv b2 ↔ b1 = b2 := by sorry

/- HOL4: !env1 env2 env3.
    extend_dec_env env1 (extend_dec_env env2 env3)
    =
    extend_dec_env (extend_dec_env env1 env2) env3 -/
theorem extend_dec_env_assoc (env1 env2 env3 : sem_env v) :
    extend_dec_env env1 (extend_dec_env env2 env3) =
      extend_dec_env (extend_dec_env env1 env2) env3 := by sorry

/- HOL4: ∀l. lit_same_type l l -/
theorem lit_same_type_refl (l : lit) : lit_same_type l l := by sorry

/- HOL4: ∀l1 l2. lit_same_type l1 l2 ⇒ lit_same_type l2 l1 -/
theorem lit_same_type_sym (l1 l2 : lit) : lit_same_type l1 l2 → lit_same_type l2 l1 := by sorry

/- HOL4: (!(cenv : env_ctor) (st : v store) p v env env' env''.
    (pmatch cenv st p v env = Match env') ⇒
    (pmatch cenv st p v (env++env'') = Match (env'++env''))) ∧
 (!(cenv : env_ctor) (st : v store) ps v env env' env''.
    (pmatch_list cenv st ps v env = Match env') ⇒
    (pmatch_list cenv st ps v (env++env'') = Match (env'++env''))) -/
theorem pmatch_append :
    (∀ cenv st p x env env' env'', pmatch cenv st p x env = .Match env' →
      pmatch cenv st p x (env ++ env'') = .Match (env' ++ env'')) ∧
    (∀ cenv st ps xs env env' env'', pmatch_list cenv st ps xs env = .Match env' →
      pmatch_list cenv st ps xs (env ++ env'') = .Match (env' ++ env'')) := by sorry

/- HOL4: (!cenv s p v env env' env''.
  pmatch cenv s p v env = Match env'
  ⇒
  ?env''. env' = env'' ++ env ∧ MAP FST env'' = pat_bindings p) ∧
 (!cenv s ps vs env env' env''.
  pmatch_list cenv s ps vs env = Match env'
  ⇒
  ?env''. env' = env'' ++ env ∧ MAP FST env'' = pats_bindings ps) -/
theorem pmatch_extend :
    (∀ cenv s p x env env' (_ : α), pmatch cenv s p x env = .Match env' →
      ∃ env'', env' = env'' ++ env ∧ env''.map Prod.fst = pat_bindings p) ∧
    (∀ cenv s ps xs env env' (_ : β), pmatch_list cenv s ps xs env = .Match env' →
      ∃ env'', env' = env'' ++ env ∧ env''.map Prod.fst = pats_bindings ps) := by sorry

/- HOL4: (∀ns st pat v env m ns'.
    (pmatch ns st pat v env = No_match
   ⇒ pmatch (nsAppend ns ns') st pat v env = No_match) ∧
    (pmatch ns st pat v env = Match m
   ⇒ pmatch (nsAppend ns ns') st pat v env = Match m)) ∧
  (∀ns st pats vs env m ns'.
    (pmatch_list ns st pats vs env = No_match
   ⇒ pmatch_list (nsAppend ns ns') st pats vs env = No_match) ∧
    (pmatch_list ns st pats vs env = Match m
   ⇒ pmatch_list (nsAppend ns ns') st pats vs env = Match m)) -/
theorem pmatch_nsAppend :
    (∀ ns st p x env m ns',
      (pmatch ns st p x env = .No_match → pmatch («namespace».nsAppend ns ns') st p x env = .No_match) ∧
      (pmatch ns st p x env = .Match m → pmatch («namespace».nsAppend ns ns') st p x env = .Match m)) ∧
    (∀ ns st ps xs env m ns',
      (pmatch_list ns st ps xs env = .No_match → pmatch_list («namespace».nsAppend ns ns') st ps xs env = .No_match) ∧
      (pmatch_list ns st ps xs env = .Match m → pmatch_list («namespace».nsAppend ns ns') st ps xs env = .Match m)) := by sorry

/- HOL4: ∀ns st pat v env m ns'. pmatch ns st pat v env = No_match ⇒ pmatch (nsAppend ns ns') st pat v env = No_match -/
theorem pmatch_nsAppend_No_match (ns : env_ctor) (st : store v) (p : pat) (x : v)
    (env m : List (varN × v)) (ns' : env_ctor) :
    pmatch ns st p x env = .No_match →
      pmatch («namespace».nsAppend ns ns') st p x env = .No_match := by sorry

/- HOL4: ∀ns st pat v env m ns'. pmatch ns st pat v env = Match m ⇒ pmatch (nsAppend ns ns') st pat v env = Match m -/
theorem pmatch_nsAppend_Match (ns : env_ctor) (st : store v) (p : pat) (x : v)
    (env m : List (varN × v)) (ns' : env_ctor) :
    pmatch ns st p x env = .Match m →
      pmatch («namespace».nsAppend ns ns') st p x env = .Match m := by sorry

/- HOL4: (!envc store p v env env' env2.
    (pmatch envc store p v env = Match env' ⇔
     pmatch envc store p v (env++env2) = Match (env'++env2)) ∧
    (pmatch envc store p v env = No_match ⇔
     pmatch envc store p v (env++env2) = No_match) ∧
    (pmatch envc store p v env = Match_type_error ⇔
     pmatch envc store p v (env++env2) = Match_type_error)) ∧
  (!envc store ps vs env env' env2.
    (pmatch_list envc store ps vs env = Match env' ⇔
     pmatch_list envc store ps vs (env++env2) = Match (env'++env2)) ∧
    (pmatch_list envc store ps vs env = No_match ⇔
     pmatch_list envc store ps vs (env++env2) = No_match) ∧
    (pmatch_list envc store ps vs env = Match_type_error ⇔
     pmatch_list envc store ps vs (env++env2) = Match_type_error)) -/
theorem pmatch_acc :
    (∀ envc st p x env env' env2,
      (pmatch envc st p x env = .Match env' ↔ pmatch envc st p x (env ++ env2) = .Match (env' ++ env2)) ∧
      (pmatch envc st p x env = .No_match ↔ pmatch envc st p x (env ++ env2) = .No_match) ∧
      (pmatch envc st p x env = .Match_type_error ↔ pmatch envc st p x (env ++ env2) = .Match_type_error)) ∧
    (∀ envc st ps xs env env' env2,
      (pmatch_list envc st ps xs env = .Match env' ↔ pmatch_list envc st ps xs (env ++ env2) = .Match (env' ++ env2)) ∧
      (pmatch_list envc st ps xs env = .No_match ↔ pmatch_list envc st ps xs (env ++ env2) = .No_match) ∧
      (pmatch_list envc st ps xs env = .Match_type_error ↔ pmatch_list envc st ps xs (env ++ env2) = .Match_type_error)) := by sorry

/- HOL4: pair_CASE x f = v ⇔ ?x1 x2. x = (x1,x2) ∧ f x1 x2 = v -/
theorem pair_case_eq (x : α × β) (f : α → β → γ) (r : γ) :
    pair.pair_CASE x f = r ↔ ∃ x1 x2, x = (x1, x2) ∧ f x1 x2 = r := by sorry

/- HOL4: !f v z. (let (x,y) = z in f x y) = v ⇔ ∃x1 x2. z = (x1,x2) ∧ (f x1 x2 = v) -/
theorem pair_lam_lem (f : α → β → γ) (r : γ) (z : α × β) :
    (let (x, y) := z; f x y) = r ↔ ∃ x1 x2, z = (x1, x2) ∧ f x1 x2 = r := by sorry

/- HOL4: do_app (s,t) op vs = SOME (st',v) ⇔
  (∃a ty v'.
     op = Arith a ty ∧ EVERY (check_type ty) vs ∧ do_arith a ty vs = SOME v' ∧
     (case v' of INL exn => SOME ((s,t),Rerr (Rraise exn)) | INR res => SOME ((s,t),Rval res)) = SOME (st',v)) ∨
  (∃a'' v'.
     op = UnsafeIndexArith a'' ∧ do_unsafe_index_arith s a'' vs = SOME v' ∧
     (case v' of INL exn => SOME ((s,t),Rerr (Rraise exn)) | INR res => SOME ((s,t),Rval res)) = SOME (st',v)) ∨
  (∃test result.
     op = UnsafeIndexTest test ∧ do_unsafe_index_test s test vs = SOME result ∧ (s,t) = st' ∧ Rval (Boolv result) = v) ∨
  (∃ty1 ty2 v'¹⁰' l.
     op = FromTo ty1 ty2 ∧ vs = v'¹⁰'::l ∧
     (¬check_type ty1 v'¹⁰' ∨
      ∃v'.
        l = [] ∧ do_conversion v'¹⁰' ty1 ty2 = SOME v' ∧
        (case v' of INL exn => SOME ((s,t),Rerr (Rraise exn)) | INR res => SOME ((s,t),Rval res)) = SOME (st',v)) ∧
     check_type ty1 v'¹⁰') ∨
  (∃v1 v2 b. op = Equality ∧ vs = [v1; v2] ∧ do_eq v1 v2 = Eq_val b ∧ (s,t) = st' ∧ Rval (Boolv b) = v) ∨
  (∃v1' v2' n.
     op = PolyCompare ∧ vs = [v1'; v2'] ∧ do_compare v1' v2' = Cmp_val n ∧ (s,t) = st' ∧ Rval (Litv (IntLit n)) = v) ∨
  (∃test' test_ty v1'' v2'' b.
     op = Test test' test_ty ∧ vs = [v1''; v2''] ∧ do_test test' test_ty v1'' v2'' = Eq_val b ∧ (s,t) = st' ∧
     Rval (Boolv b) = v) ∨
  (∃b lnum v' s'.
     op = Opassign ∧ vs = [Loc b lnum; v'] ∧ store_assign lnum (Refv v') s = SOME s' ∧ (s',t) = st' ∧
     v = Rval (Conv NONE [])) ∨
  (∃v' s' n. op = Opref ∧ vs = [v'] ∧ store_alloc (Refv v') s = (s',n) ∧ (s',t) = st' ∧ Rval (Loc T n) = v) ∨
  (∃b' n v'. op = Opderef ∧ vs = [Loc b' n] ∧ store_lookup n s = SOME (Refv v') ∧ (s,t) = st' ∧ Rval v' = v) ∨
  (∃v190 w n'.
     op = Aw8alloc ∧ vs = Litv (IntLit n')::Litv (Word8 w)::v190 ∧
     (¬(n' < 0) ∨ v190 = [] ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
     (n' < 0 ∨
      ∃s' lnum.
        v190 = [] ∧ store_alloc (W8array (REPLICATE (Num (ABS n')) w)) s = (s',lnum) ∧ (s',t) = st' ∧
        Rval (Loc T lnum) = v)) ∨
  (∃v302 lnum' v310 i.
     op = Aw8sub ∧ vs = Loc v302 lnum'::Litv (IntLit i)::v310 ∧
     (¬(i < 0) ∨ ∃ws. v310 = [] ∧ store_lookup lnum' s = SOME (W8array ws) ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
     (i < 0 ∨
      ∃ws.
        v310 = [] ∧ store_lookup lnum' s = SOME (W8array ws) ∧
        (¬(Num (ABS i) ≥ LENGTH ws) ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
        (Num (ABS i) ≥ LENGTH ws ∨ (s,t) = st' ∧ Rval (Litv (Word8 ws❲Num (ABS i)❳)) = v))) ∨
  (∃v382 n'' ws.
     op = Aw8length ∧ vs = [Loc v382 n''] ∧ store_lookup n'' s = SOME (W8array ws) ∧ (s,t) = st' ∧
     Rval (Litv (IntLit (&LENGTH ws))) = v) ∨
  (∃v430 lnum'³' w' end start ws.
     op = Aw8ScanEq ∧ vs = [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w'); Loc v430 lnum'³'] ∧
     store_lookup lnum'³' s = SOME (W8array ws) ∧
     ((¬(0 ≤ start) ∨ ¬(start ≤ &LENGTH ws) ∨ ¬(0 ≤ end) ∨ ¬(end ≤ &LENGTH ws)) ∨
      (¬(Num end ≤ Num start) ∨ (s,t) = st' ∧ Rval (Litv (IntLit (&Num end))) = v) ∧
      (Num end ≤ Num start ∨
       (s,t) = st' ∧
       Rval (Litv (IntLit (&(Num start + LENGTH (FST (SPLITP (λx. x = w') (DROP (Num start) (TAKE (Num end) ws)))))))) =
       v)) ∧ (0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v))) ∨
  (∃v598 lnum'⁴' w'' end' start' ws.
     op = Aw8ScanNeq ∧ vs = [Litv (IntLit start'); Litv (IntLit end'); Litv (Word8 w''); Loc v598 lnum'⁴'] ∧
     store_lookup lnum'⁴' s = SOME (W8array ws) ∧
     ((¬(0 ≤ start') ∨ ¬(start' ≤ &LENGTH ws) ∨ ¬(0 ≤ end') ∨ ¬(end' ≤ &LENGTH ws)) ∨
      (¬(Num end' ≤ Num start') ∨ (s,t) = st' ∧ Rval (Litv (IntLit (&Num end'))) = v) ∧
      (Num end' ≤ Num start' ∨
       (s,t) = st' ∧
       Rval
         (Litv (IntLit (&(Num start' + LENGTH (FST (SPLITP (λx. x ≠ w'') (DROP (Num start') (TAKE (Num end') ws)))))))) =
       v)) ∧
     (0 ≤ start' ∧ start' ≤ &LENGTH ws ∧ 0 ≤ end' ∧ end' ≤ &LENGTH ws ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v))) ∨
  (∃v754 lnum'⁵' v766 w'³' i''.
     op = Aw8update ∧ vs = Loc v754 lnum'⁵'::Litv (IntLit i'')::Litv (Word8 w'³')::v766 ∧
     (¬(i'' < 0) ∨
      ∃ws. v766 = [] ∧ store_lookup lnum'⁵' s = SOME (W8array ws) ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
     (i'' < 0 ∨
      ∃ws.
        v766 = [] ∧ store_lookup lnum'⁵' s = SOME (W8array ws) ∧
        (¬(Num (ABS i'') ≥ LENGTH ws) ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
        (Num (ABS i'') ≥ LENGTH ws ∨
         ∃s'.
           store_assign lnum'⁵' (W8array ws❲Num (ABS i'') ↦ w'³'❳) s = SOME s' ∧ (s',t) = st' ∧ v = Rval (Conv NONE [])))) ∨
  (∃v878 lnum'⁷' i'⁴' ws.
     op = Aw8subBit ∧ vs = [Loc v878 lnum'⁷'; Litv (IntLit i'⁴')] ∧ store_lookup lnum'⁷' s = SOME (W8array ws) ∧
     ((¬(0 ≤ i'⁴') ∨ ¬(i'⁴' < &(8 * LENGTH ws))) ∨
      (s,t) = st' ∧ Rval (Boolv (ws❲Num i'⁴' DIV 8❳ ' (Num i'⁴' MOD 8))) = v) ∧
     (0 ≤ i'⁴' ∧ i'⁴' < &(8 * LENGTH ws) ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v))) ∨
  (∃v958 lnum'⁸' v965 v'' l.
     op = Aw8updateBit ∧ vs = Loc v958 lnum'⁸'::v965::v''::l ∧ (v'' = Boolv T ∨ v'' = Boolv F) ∧
     (v'' ≠ Boolv T ∧ v'' ≠ Boolv F ∨
      ∃i'⁵' ws.
        v965 = Litv (IntLit i'⁵') ∧ l = [] ∧ store_lookup lnum'⁸' s = SOME (W8array ws) ∧
        ((¬(0 ≤ i'⁵') ∨ ¬(i'⁵' < &(8 * LENGTH ws))) ∨
         ∃s'.
           store_assign lnum'⁸' (W8array ws❲Num i'⁵' DIV 8 ↦ (Num i'⁵' MOD 8 :+ v'' = Boolv T) ws❲Num i'⁵' DIV 8❳❳) s =
           SOME s' ∧ (s',t) = st' ∧ v = Rval (Conv NONE [])) ∧
        (0 ≤ i'⁵' ∧ i'⁵' < &(8 * LENGTH ws) ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)))) ∨
  (∃len off str.
     op = CopyStrStr ∧ vs = [Litv (StrLit str); Litv (IntLit off); Litv (IntLit len)] ∧ (s,t) = st' ∧
     (copy_array (explode str,off) len NONE = NONE ∧ v = Rerr (Rraise sub_exn_v) ∨
      ∃cs. copy_array (explode str,off) len NONE = SOME cs ∧ Rval (Litv (StrLit (implode cs))) = v)) ∨
  (∃v1190 dst dstoff len' off' str' ws.
     op = CopyStrAw8 ∧
     vs = [Litv (StrLit str'); Litv (IntLit off'); Litv (IntLit len'); Loc v1190 dst; Litv (IntLit dstoff)] ∧
     store_lookup dst s = SOME (W8array ws) ∧
     (copy_array (explode str',off') len' (SOME (ws_to_chars ws,dstoff)) = NONE ∧ (s,t) = st' ∧
      v = Rerr (Rraise sub_exn_v) ∨
      ∃cs s'.
        copy_array (explode str',off') len' (SOME (ws_to_chars ws,dstoff)) = SOME cs ∧
        store_assign dst (W8array (chars_to_ws cs)) s = SOME s' ∧ (s',t) = st' ∧ v = Rval (Conv NONE []))) ∨
  (∃v1390 src len'' off'' ws.
     op = CopyAw8Str ∧ vs = [Loc v1390 src; Litv (IntLit off''); Litv (IntLit len'')] ∧
     store_lookup src s = SOME (W8array ws) ∧ (s,t) = st' ∧
     (copy_array (ws,off'') len'' NONE = NONE ∧ v = Rerr (Rraise sub_exn_v) ∨
      ∃ws'. copy_array (ws,off'') len'' NONE = SOME ws' ∧ Rval (Litv (StrLit (implode (ws_to_chars ws')))) = v)) ∨
  (∃v1514 src' v1554 dst' dstoff' len'³' off'³' ws ds.
     op = CopyAw8Aw8 ∧
     vs = [Loc v1514 src'; Litv (IntLit off'³'); Litv (IntLit len'³'); Loc v1554 dst'; Litv (IntLit dstoff')] ∧
     store_lookup src' s = SOME (W8array ws) ∧ store_lookup dst' s = SOME (W8array ds) ∧
     (copy_array (ws,off'³') len'³' (SOME (ds,dstoff')) = NONE ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v) ∨
      ∃ws' s'.
        copy_array (ws,off'³') len'³' (SOME (ds,dstoff')) = SOME ws' ∧ store_assign dst' (W8array ws') s = SOME s' ∧
        (s',t) = st' ∧ v = Rval (Conv NONE []))) ∨
  (∃len'⁴' off'⁴' vs'.
     op = CopyVecVec ∧ vs = [Vectorv vs'; Litv (IntLit off'⁴'); Litv (IntLit len'⁴')] ∧ (s,t) = st' ∧
     (copy_array (vs',off'⁴') len'⁴' NONE = NONE ∧ v = Rerr (Rraise sub_exn_v) ∨
      ∃cs. copy_array (vs',off'⁴') len'⁴' NONE = SOME cs ∧ Rval (Vectorv cs) = v)) ∨
  (∃v1850 dst'' dstoff'' len'⁵' off'⁵' vs' ws.
     op = CopyVecArr ∧
     vs = [Vectorv vs'; Litv (IntLit off'⁵'); Litv (IntLit len'⁵'); Loc v1850 dst''; Litv (IntLit dstoff'')] ∧
     store_lookup dst'' s = SOME (Varray ws) ∧
     (copy_array (vs',off'⁵') len'⁵' (SOME (ws,dstoff'')) = NONE ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v) ∨
      ∃cs s'.
        copy_array (vs',off'⁵') len'⁵' (SOME (ws,dstoff'')) = SOME cs ∧ store_assign dst'' (Varray cs) s = SOME s' ∧
        (s',t) = st' ∧ v = Rval (Conv NONE []))) ∨
  (∃v2038 src'' len'⁶' off'⁶' ws.
     op = CopyArrVec ∧ vs = [Loc v2038 src''; Litv (IntLit off'⁶'); Litv (IntLit len'⁶')] ∧
     store_lookup src'' s = SOME (Varray ws) ∧ (s,t) = st' ∧
     (copy_array (ws,off'⁶') len'⁶' NONE = NONE ∧ v = Rerr (Rraise sub_exn_v) ∨
      ∃ws'. copy_array (ws,off'⁶') len'⁶' NONE = SOME ws' ∧ Rval (Vectorv ws') = v)) ∨
  (∃v2162 src'³' v2202 dst'³' dstoff'³' len'⁷' off'⁷' ws ds.
     op = CopyArrArr ∧
     vs = [Loc v2162 src'³'; Litv (IntLit off'⁷'); Litv (IntLit len'⁷'); Loc v2202 dst'³'; Litv (IntLit dstoff'³')] ∧
     store_lookup src'³' s = SOME (Varray ws) ∧ store_lookup dst'³' s = SOME (Varray ds) ∧
     (copy_array (ws,off'⁷') len'⁷' (SOME (ds,dstoff'³')) = NONE ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v) ∨
      ∃ws' s'.
        copy_array (ws,off'⁷') len'⁷' (SOME (ds,dstoff'³')) = SOME ws' ∧ store_assign dst'³' (Varray ws') s = SOME s' ∧
        (s',t) = st' ∧ v = Rval (Conv NONE []))) ∨
  (∃v2362 dst'⁴' str_arg bs new_bs s'.
     op = XorAw8Str_unsafe ∧ vs = [Loc v2362 dst'⁴'; Litv (StrLit str_arg)] ∧
     store_lookup dst'⁴' s = SOME (W8array bs) ∧ xor_bytes (MAP (n2w ∘ ORD) (explode str_arg)) bs = SOME new_bs ∧
     store_assign dst'⁴' (W8array new_bs) s = SOME s' ∧ (s',t) = st' ∧ v = Rval (Conv NONE [])) ∨
  (∃v'⁴' ls.
     op = Implode ∧ vs = [v'⁴'] ∧ v_to_char_list v'⁴' = SOME ls ∧ (s,t) = st' ∧ Rval (Litv (StrLit (implode ls))) = v) ∨
  (∃str.
     op = Explode ∧ vs = [Litv (StrLit str)] ∧ (s,t) = st' ∧
     Rval (list_to_v (MAP (λc. Litv (Char c)) (explode str))) = v) ∨
  (∃v2433 v2438 i'⁸'.
     op = Strsub ∧ vs = v2433::Litv (IntLit i'⁸')::v2438 ∧
     (¬(i'⁸' < 0) ∨ ∃str''. v2433 = Litv (StrLit str'') ∧ v2438 = [] ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
     (i'⁸' < 0 ∨
      ∃str''.
        v2433 = Litv (StrLit str'') ∧ v2438 = [] ∧
        (¬(Num (ABS i'⁸') ≥ strlen str'') ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
        (Num (ABS i'⁸') ≥ strlen str'' ∨ (s,t) = st' ∧ Rval (Litv (Char (explode str'')❲Num (ABS i'⁸')❳)) = v))) ∨
  (∃str'⁶'. op = Strlen ∧ vs = [Litv (StrLit str'⁶')] ∧ (s,t) = st' ∧ Rval (Litv (IntLit (&strlen str'⁶'))) = v) ∨
  (∃v2586 str'⁴' c end'' start''.
     op = StrScanEq ∧ vs = Litv (IntLit start'')::Litv (IntLit end'')::Litv (Char c)::Litv (StrLit str'⁴')::v2586 ∧
     ((¬(0 ≤ start'') ∨ ¬(start'' ≤ &strlen str'⁴') ∨ ¬(0 ≤ end'') ∨ ¬(end'' ≤ &strlen str'⁴')) ∨
      v2586 = [] ∧ (s,t) = st' ∧ Rval (Litv (IntLit (&scan_eq (Num start'') (Num end'') c str'⁴'))) = v) ∧
     (0 ≤ start'' ∧ start'' ≤ &strlen str'⁴' ∧ 0 ≤ end'' ∧ end'' ≤ &strlen str'⁴' ∨
      v2586 = [] ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v))) ∨
  (∃v2766 str'⁵' c' end'³' start'³'.
     op = StrScanNeq ∧ vs = Litv (IntLit start'³')::Litv (IntLit end'³')::Litv (Char c')::Litv (StrLit str'⁵')::v2766 ∧
     ((¬(0 ≤ start'³') ∨ ¬(start'³' ≤ &strlen str'⁵') ∨ ¬(0 ≤ end'³') ∨ ¬(end'³' ≤ &strlen str'⁵')) ∨
      v2766 = [] ∧ (s,t) = st' ∧ Rval (Litv (IntLit (&scan_neq (Num start'³') (Num end'³') c' str'⁵'))) = v) ∧
     (0 ≤ start'³' ∧ start'³' ≤ &strlen str'⁵' ∧ 0 ≤ end'³' ∧ end'³' ≤ &strlen str'⁵' ∨
      v2766 = [] ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v))) ∨
  (∃v'⁵' vs' str.
     op = Strcat ∧ vs = [v'⁵'] ∧ v_to_list v'⁵' = SOME vs' ∧ vs_to_string vs' = SOME str ∧ (s,t) = st' ∧
     Rval (Litv (StrLit str)) = v) ∨
  (∃v'⁶' vs'. op = VfromList ∧ vs = [v'⁶'] ∧ v_to_list v'⁶' = SOME vs' ∧ (s,t) = st' ∧ Rval (Vectorv vs') = v) ∨
  (∃v2949 v2954 i'¹¹'.
     op = Vsub ∧ vs = v2949::Litv (IntLit i'¹¹')::v2954 ∧
     (¬(i'¹¹' < 0) ∨ ∃vs'³'. v2949 = Vectorv vs'³' ∧ v2954 = [] ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
     (i'¹¹' < 0 ∨
      ∃vs'³'.
        v2949 = Vectorv vs'³' ∧ v2954 = [] ∧
        (¬(Num (ABS i'¹¹') ≥ LENGTH vs'³') ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
        (Num (ABS i'¹¹') ≥ LENGTH vs'³' ∨ (s,t) = st' ∧ Rval vs'³'❲Num (ABS i'¹¹')❳ = v))) ∨
  (∃vs'⁴'. op = Vlength ∧ vs = [Vectorv vs'⁴'] ∧ (s,t) = st' ∧ Rval (Litv (IntLit (&LENGTH vs'⁴'))) = v) ∨
  (∃v'⁷' v3070 n'³'.
     op = Aalloc ∧ vs = Litv (IntLit n'³')::v'⁷'::v3070 ∧
     (¬(n'³' < 0) ∨ v3070 = [] ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
     (n'³' < 0 ∨
      ∃s' lnum.
        v3070 = [] ∧ store_alloc (Varray (REPLICATE (Num (ABS n'³')) v'⁷')) s = (s',lnum) ∧ (s',t) = st' ∧
        Rval (Loc T lnum) = v)) ∨
  (∃s' lnum.
     op = AallocEmpty ∧ vs = [Conv NONE []] ∧ store_alloc (Varray []) s = (s',lnum) ∧ (s',t) = st' ∧
     Rval (Loc T lnum) = v) ∨
  (∃s' lnum. op = AallocFixed ∧ store_alloc (Varray vs) s = (s',lnum) ∧ (s',t) = st' ∧ Rval (Loc T lnum) = v) ∨
  (∃v3184 lnum'¹¹' v3192 i'¹²'.
     op = Asub ∧ vs = Loc v3184 lnum'¹¹'::Litv (IntLit i'¹²')::v3192 ∧
     (¬(i'¹²' < 0) ∨
      ∃vs. v3192 = [] ∧ store_lookup lnum'¹¹' s = SOME (Varray vs) ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
     (i'¹²' < 0 ∨
      ∃vs.
        v3192 = [] ∧ store_lookup lnum'¹¹' s = SOME (Varray vs) ∧
        (¬(Num (ABS i'¹²') ≥ LENGTH vs) ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
        (Num (ABS i'¹²') ≥ LENGTH vs ∨ (s,t) = st' ∧ Rval vs❲Num (ABS i'¹²')❳ = v))) ∨
  (∃v3264 n'⁴' ws.
     op = Alength ∧ vs = [Loc v3264 n'⁴'] ∧ store_lookup n'⁴' s = SOME (Varray ws) ∧ (s,t) = st' ∧
     Rval (Litv (IntLit (&LENGTH ws))) = v) ∨
  (∃v3300 lnum'¹³' v'⁸' v3312 i'¹⁴'.
     op = Aupdate ∧ vs = Loc v3300 lnum'¹³'::Litv (IntLit i'¹⁴')::v'⁸'::v3312 ∧
     (¬(i'¹⁴' < 0) ∨
      ∃vs. v3312 = [] ∧ store_lookup lnum'¹³' s = SOME (Varray vs) ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
     (i'¹⁴' < 0 ∨
      ∃vs.
        v3312 = [] ∧ store_lookup lnum'¹³' s = SOME (Varray vs) ∧
        (¬(Num (ABS i'¹⁴') ≥ LENGTH vs) ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
        (Num (ABS i'¹⁴') ≥ LENGTH vs ∨
         ∃s'.
           store_assign lnum'¹³' (Varray vs❲Num (ABS i'¹⁴') ↦ v'⁸'❳) s = SOME s' ∧ (s',t) = st' ∧
           v = Rval (Conv NONE [])))) ∨
  (∃v3364 i'⁹' str'³'.
     op = Strsub_unsafe ∧ vs = Litv (StrLit str'³')::Litv (IntLit i'⁹')::v3364 ∧
     ((¬(0 ≤ i'⁹') ∨ ¬(Num i'⁹' < strlen str'³')) ∨
      v3364 = [] ∧ (s,t) = st' ∧ Rval (Litv (Char (explode str'³')❲Num i'⁹'❳)) = v) ∧ 0 ≤ i'⁹' ∧
     Num i'⁹' < strlen str'³') ∨
  (∃v3456 i'¹⁰' vs''.
     op = Vsub_unsafe ∧ vs = Vectorv vs''::Litv (IntLit i'¹⁰')::v3456 ∧
     ((¬(0 ≤ i'¹⁰') ∨ ¬(Num i'¹⁰' < LENGTH vs'')) ∨ v3456 = [] ∧ (s,t) = st' ∧ Rval vs''❲Num i'¹⁰'❳ = v) ∧ 0 ≤ i'¹⁰' ∧
     Num i'¹⁰' < LENGTH vs'') ∨
  (∃v3556 lnum'¹²' v3564 i'¹³'.
     op = Asub_unsafe ∧ vs = Loc v3556 lnum'¹²'::Litv (IntLit i'¹³')::v3564 ∧ ¬(i'¹³' < 0) ∧
     (i'¹³' < 0 ∨
      ∃vs.
        v3564 = [] ∧ store_lookup lnum'¹²' s = SOME (Varray vs) ∧ ¬(Num (ABS i'¹³') ≥ LENGTH vs) ∧
        (Num (ABS i'¹³') ≥ LENGTH vs ∨ (s,t) = st' ∧ Rval vs❲Num (ABS i'¹³')❳ = v))) ∨
  (∃v3636 lnum'¹⁴' v'⁹' v3648 i'¹⁵'.
     op = Aupdate_unsafe ∧ vs = Loc v3636 lnum'¹⁴'::Litv (IntLit i'¹⁵')::v'⁹'::v3648 ∧ ¬(i'¹⁵' < 0) ∧
     (i'¹⁵' < 0 ∨
      ∃vs.
        v3648 = [] ∧ store_lookup lnum'¹⁴' s = SOME (Varray vs) ∧ ¬(Num (ABS i'¹⁵') ≥ LENGTH vs) ∧
        (Num (ABS i'¹⁵') ≥ LENGTH vs ∨
         ∃s'.
           store_assign lnum'¹⁴' (Varray vs❲Num (ABS i'¹⁵') ↦ v'⁹'❳) s = SOME s' ∧ (s',t) = st' ∧
           v = Rval (Conv NONE [])))) ∨
  (∃v3720 lnum'' v3728 i'.
     op = Aw8sub_unsafe ∧ vs = Loc v3720 lnum''::Litv (IntLit i')::v3728 ∧ ¬(i' < 0) ∧
     (i' < 0 ∨
      ∃ws.
        v3728 = [] ∧ store_lookup lnum'' s = SOME (W8array ws) ∧ ¬(Num (ABS i') ≥ LENGTH ws) ∧
        (Num (ABS i') ≥ LENGTH ws ∨ (s,t) = st' ∧ Rval (Litv (Word8 ws❲Num (ABS i')❳)) = v))) ∨
  (∃v3800 lnum'⁶' v3812 w'⁴' i'³'.
     op = Aw8update_unsafe ∧ vs = Loc v3800 lnum'⁶'::Litv (IntLit i'³')::Litv (Word8 w'⁴')::v3812 ∧ ¬(i'³' < 0) ∧
     (i'³' < 0 ∨
      ∃ws.
        v3812 = [] ∧ store_lookup lnum'⁶' s = SOME (W8array ws) ∧ ¬(Num (ABS i'³') ≥ LENGTH ws) ∧
        (Num (ABS i'³') ≥ LENGTH ws ∨
         ∃s'.
           store_assign lnum'⁶' (W8array ws❲Num (ABS i'³') ↦ w'⁴'❳) s = SOME s' ∧ (s',t) = st' ∧ v = Rval (Conv NONE [])))) ∨
  (∃v3924 lnum'⁹' i'⁶' ws.
     op = Aw8subBit_unsafe ∧ vs = [Loc v3924 lnum'⁹'; Litv (IntLit i'⁶')] ∧ store_lookup lnum'⁹' s = SOME (W8array ws) ∧
     0 ≤ i'⁶' ∧ i'⁶' < &(8 * LENGTH ws) ∧ (s,t) = st' ∧ Rval (Boolv (ws❲Num i'⁶' DIV 8❳ ' (Num i'⁶' MOD 8))) = v) ∨
  (∃v4004 lnum'¹⁰' v'³' i'⁷' ws s'.
     op = Aw8updateBit_unsafe ∧ vs = [Loc v4004 lnum'¹⁰'; Litv (IntLit i'⁷'); v'³'] ∧
     store_lookup lnum'¹⁰' s = SOME (W8array ws) ∧ 0 ≤ i'⁷' ∧ i'⁷' < &(8 * LENGTH ws) ∧
     (v'³' = Boolv T ∨ v'³' = Boolv F) ∧
     store_assign lnum'¹⁰' (W8array ws❲Num i'⁷' DIV 8 ↦ (Num i'⁷' MOD 8 :+ v'³' = Boolv T) ws❲Num i'⁷' DIV 8❳❳) s =
     SOME s' ∧ (s',t) = st' ∧ v = Rval (Conv NONE [])) ∨
  (∃th_op. op = ThunkOp th_op ∧ thunk_op (s,t) th_op vs = SOME (st',v)) ∨
  (∃x1 x2 xs ys.
     op = ListAppend ∧ vs = [x1; x2] ∧ v_to_list x1 = SOME xs ∧ v_to_list x2 = SOME ys ∧ (s,t) = st' ∧
     Rval (list_to_v (xs ++ ys)) = v) ∨
  (∃j i'¹⁶'. op = ConfigGC ∧ vs = [Litv (IntLit i'¹⁶'); Litv (IntLit j)] ∧ (s,t) = st' ∧ v = Rval (Conv NONE [])) ∨
  (∃n'⁵' v4196 lnum'¹⁵' conf ws.
     op = FFI n'⁵' ∧ vs = [Litv (StrLit conf); Loc v4196 lnum'¹⁵'] ∧ store_lookup lnum'¹⁵' s = SOME (W8array ws) ∧
     (case call_FFI t (ExtCall n'⁵') (MAP (n2w ∘ ORD) (explode conf)) ws of
        FFI_return t' ws' =>
          (case store_assign lnum'¹⁵' (W8array ws') s of NONE => NONE | SOME s' => SOME ((s',t'),Rval (Conv NONE [])))
      | FFI_final outcome => SOME ((s,t),Rerr (Rabort (Rffi_error outcome)))) = SOME (st',v)) ∨
  ∃v4247.
    op = Env_id ∧ vs = [v4247] ∧
    ((∃gen' id'. v4247 = Conv NONE [gen'; id'] ∧ (s,t) = st' ∧ Rval (Conv NONE [gen'; id']) = v) ∨
     ∃env gen id. v4247 = Env env (gen,id) ∧ (s,t) = st' ∧ Rval (Conv NONE [nat_to_v gen; nat_to_v id]) = v) -/
theorem do_app_cases (s : store v) (t : ffi.ffi_state σ) (op : ast.op)
    (vs : List v) (st' : store_ffi v σ) (out : result v v) :
    (by
      classical
      exact (do_app (s, t) op vs = some (st', out) ↔ (∃ a ty v', op = ast.op.Arith a ty ∧ list.EVERY (check_type ty) vs ∧ do_arith a ty vs = some v' ∧ (match v' with
          | Sum.inl exn => some ((s, t), result.Rerr (error_result.Rraise exn))
          | Sum.inr res => some ((s, t), result.Rval res)) = some (st', out)) ∨
        (∃ a'' v', op = ast.op.UnsafeIndexArith a'' ∧ do_unsafe_index_arith s a'' vs = some v' ∧ (match v' with
          | Sum.inl exn => some ((s, t), result.Rerr (error_result.Rraise exn))
          | Sum.inr res => some ((s, t), result.Rval res)) = some (st', out)) ∨
        (∃ test b, op = ast.op.UnsafeIndexTest test ∧ do_unsafe_index_test s test vs = some b ∧ (s, t) = st' ∧ result.Rval (Boolv b) = out) ∨
        (∃ ty1 ty2 v'_10' l, op = ast.op.FromTo ty1 ty2 ∧ vs = v'_10' :: l ∧ (¬ check_type ty1 v'_10' ∨
        (∃ v', l = [] ∧ do_conversion v'_10' ty1 ty2 = some v' ∧ (match v' with
          | Sum.inl exn => some ((s, t), result.Rerr (error_result.Rraise exn))
          | Sum.inr res => some ((s, t), result.Rval res)) = some (st', out))) ∧ check_type ty1 v'_10') ∨
        (∃ v1 v2 b, op = ast.op.Equality ∧ vs = [v1, v2] ∧ do_eq v1 v2 = eq_result.Eq_val b ∧ (s, t) = st' ∧ result.Rval (Boolv b) = out) ∨
        (∃ v1' v2' n, op = ast.op.PolyCompare ∧ vs = [v1', v2'] ∧ do_compare v1' v2' = cmp_result.Cmp_val n ∧ (s, t) = st' ∧ result.Rval (v.Litv (ast.lit.IntLit n)) = out) ∨
        (∃ test' test_ty v1'' v2'' b, op = ast.op.Test test' test_ty ∧ vs = [v1'', v2''] ∧ do_test test' test_ty v1'' v2'' = eq_result.Eq_val b ∧ (s, t) = st' ∧ result.Rval (Boolv b) = out) ∨
        (∃ b lnum v' s', op = ast.op.Opassign ∧ vs = [v.Loc b lnum, v'] ∧ store_assign lnum (store_v.Refv v') s = some s' ∧ (s', t) = st' ∧ out = result.Rval (v.Conv none [])) ∨
        (∃ v' s' n, op = ast.op.Opref ∧ vs = [v'] ∧ store_alloc (store_v.Refv v') s = (s', n) ∧ (s', t) = st' ∧ result.Rval (v.Loc true n) = out) ∨
        (∃ b' n v', op = ast.op.Opderef ∧ vs = [v.Loc b' n] ∧ store_lookup n s = some (store_v.Refv v') ∧ (s, t) = st' ∧ result.Rval v' = out) ∨
        (∃ v190 w n', op = ast.op.Aw8alloc ∧ vs = v.Litv (ast.lit.IntLit n') :: v.Litv (ast.lit.Word8 w) :: v190 ∧ (¬ (n' < 0) ∨
        v190 = [] ∧ (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v)) ∧ (n' < 0 ∨
        (∃ s' lnum, v190 = [] ∧ store_alloc (store_v.W8array (List.replicate (Int.natAbs n') w)) s = (s', lnum) ∧ (s', t) = st' ∧ result.Rval (v.Loc true lnum) = out))) ∨
        (∃ v302 lnum' v310 i, op = ast.op.Aw8sub ∧ vs = v.Loc v302 lnum' :: v.Litv (ast.lit.IntLit i) :: v310 ∧ (¬ (i < 0) ∨
        (∃ ws, v310 = [] ∧ store_lookup lnum' s = some (store_v.W8array ws) ∧ (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v))) ∧ (i < 0 ∨
        (∃ ws, v310 = [] ∧ store_lookup lnum' s = some (store_v.W8array ws) ∧ (¬ (Int.natAbs i ≥ List.length ws) ∨
        (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v)) ∧ (Int.natAbs i ≥ List.length ws ∨
        (s, t) = st' ∧ result.Rval (v.Litv (ast.lit.Word8 (list.EL (Int.natAbs i) ws))) = out)))) ∨
        (∃ v382 n'' ws, op = ast.op.Aw8length ∧ vs = [v.Loc v382 n''] ∧ store_lookup n'' s = some (store_v.W8array ws) ∧ (s, t) = st' ∧ result.Rval (v.Litv (ast.lit.IntLit (Int.ofNat (List.length ws)))) = out) ∨
        (∃ v430 lnum'_3' w' stop start ws, op = ast.op.Aw8ScanEq ∧ vs = [v.Litv (ast.lit.IntLit start), v.Litv (ast.lit.IntLit stop), v.Litv (ast.lit.Word8 w'), v.Loc v430 lnum'_3'] ∧ store_lookup lnum'_3' s = some (store_v.W8array ws) ∧ ((¬ (0 ≤ start) ∨
        ¬ (start ≤ Int.ofNat (List.length ws)) ∨
        ¬ (0 ≤ stop) ∨
        ¬ (stop ≤ Int.ofNat (List.length ws))) ∨
        (¬ (Int.natAbs stop ≤ Int.natAbs start) ∨
        (s, t) = st' ∧ result.Rval (v.Litv (ast.lit.IntLit (Int.ofNat (Int.natAbs stop)))) = out) ∧ (Int.natAbs stop ≤ Int.natAbs start ∨
        (s, t) = st' ∧ result.Rval (v.Litv (ast.lit.IntLit (Int.ofNat (Int.natAbs start + List.length (Prod.fst (rich_list.SPLITP (fun x => x = w') (List.drop (Int.natAbs start) (List.take (Int.natAbs stop) ws)))))))) = out)) ∧ (0 ≤ start ∧ start ≤ Int.ofNat (List.length ws) ∧ 0 ≤ stop ∧ stop ≤ Int.ofNat (List.length ws) ∨
        (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v))) ∨
        (∃ v598 lnum'_4' w'' end' start' ws, op = ast.op.Aw8ScanNeq ∧ vs = [v.Litv (ast.lit.IntLit start'), v.Litv (ast.lit.IntLit end'), v.Litv (ast.lit.Word8 w''), v.Loc v598 lnum'_4'] ∧ store_lookup lnum'_4' s = some (store_v.W8array ws) ∧ ((¬ (0 ≤ start') ∨
        ¬ (start' ≤ Int.ofNat (List.length ws)) ∨
        ¬ (0 ≤ end') ∨
        ¬ (end' ≤ Int.ofNat (List.length ws))) ∨
        (¬ (Int.natAbs end' ≤ Int.natAbs start') ∨
        (s, t) = st' ∧ result.Rval (v.Litv (ast.lit.IntLit (Int.ofNat (Int.natAbs end')))) = out) ∧ (Int.natAbs end' ≤ Int.natAbs start' ∨
        (s, t) = st' ∧ result.Rval (v.Litv (ast.lit.IntLit (Int.ofNat (Int.natAbs start' + List.length (Prod.fst (rich_list.SPLITP (fun x => x ≠ w'') (List.drop (Int.natAbs start') (List.take (Int.natAbs end') ws)))))))) = out)) ∧ (0 ≤ start' ∧ start' ≤ Int.ofNat (List.length ws) ∧ 0 ≤ end' ∧ end' ≤ Int.ofNat (List.length ws) ∨
        (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v))) ∨
        (∃ v754 lnum'_5' v766 w'_3' i'', op = ast.op.Aw8update ∧ vs = v.Loc v754 lnum'_5' :: v.Litv (ast.lit.IntLit i'') :: v.Litv (ast.lit.Word8 w'_3') :: v766 ∧ (¬ (i'' < 0) ∨
        (∃ ws, v766 = [] ∧ store_lookup lnum'_5' s = some (store_v.W8array ws) ∧ (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v))) ∧ (i'' < 0 ∨
        (∃ ws, v766 = [] ∧ store_lookup lnum'_5' s = some (store_v.W8array ws) ∧ (¬ (Int.natAbs i'' ≥ List.length ws) ∨
        (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v)) ∧ (Int.natAbs i'' ≥ List.length ws ∨
        (∃ s', store_assign lnum'_5' (store_v.W8array (list.LUPDATE w'_3' (Int.natAbs i'') ws)) s = some s' ∧ (s', t) = st' ∧ out = result.Rval (v.Conv none [])))))) ∨
        (∃ v878 lnum'_7' i'_4' ws, op = ast.op.Aw8subBit ∧ vs = [v.Loc v878 lnum'_7', v.Litv (ast.lit.IntLit i'_4')] ∧ store_lookup lnum'_7' s = some (store_v.W8array ws) ∧ ((¬ (0 ≤ i'_4') ∨
        ¬ (i'_4' < Int.ofNat (8 * List.length ws))) ∨
        (s, t) = st' ∧ result.Rval (Boolv (BitVec.getLsbD (list.EL (Int.natAbs i'_4' / 8) ws) (Int.natAbs i'_4' % 8))) = out) ∧ (0 ≤ i'_4' ∧ i'_4' < Int.ofNat (8 * List.length ws) ∨
        (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v))) ∨
        (∃ v958 lnum'_8' v965 v'' l, op = ast.op.Aw8updateBit ∧ vs = v.Loc v958 lnum'_8' :: v965 :: v'' :: l ∧ (v'' = Boolv true ∨
        v'' = Boolv false) ∧ (v'' ≠ Boolv true ∧ v'' ≠ Boolv false ∨
        (∃ i'_5' ws, v965 = v.Litv (ast.lit.IntLit i'_5') ∧ l = [] ∧ store_lookup lnum'_8' s = some (store_v.W8array ws) ∧ ((¬ (0 ≤ i'_5') ∨
        ¬ (i'_5' < Int.ofNat (8 * List.length ws))) ∨
        (∃ s', store_assign lnum'_8' (store_v.W8array (list.LUPDATE (if v'' = Boolv true then (list.EL (Int.natAbs i'_5' / 8) ws) ||| ((1 : BitVec 8) <<< (Int.natAbs i'_5' % 8)) else (list.EL (Int.natAbs i'_5' / 8) ws) &&& ~~~((1 : BitVec 8) <<< (Int.natAbs i'_5' % 8))) (Int.natAbs i'_5' / 8) ws)) s = some s' ∧ (s', t) = st' ∧ out = result.Rval (v.Conv none []))) ∧ (0 ≤ i'_5' ∧ i'_5' < Int.ofNat (8 * List.length ws) ∨
        (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v))))) ∨
        (∃ len off str, op = ast.op.CopyStrStr ∧ vs = [v.Litv (ast.lit.StrLit str), v.Litv (ast.lit.IntLit off), v.Litv (ast.lit.IntLit len)] ∧ (s, t) = st' ∧ (copy_array (mlstring.explode str, off) len none = none ∧ out = result.Rerr (error_result.Rraise sub_exn_v) ∨
        (∃ cs, copy_array (mlstring.explode str, off) len none = some cs ∧ result.Rval (v.Litv (ast.lit.StrLit (mlstring.mlstring.implode cs))) = out))) ∨
        (∃ v1190 dst dstoff len' off' str' ws, op = ast.op.CopyStrAw8 ∧ vs = [v.Litv (ast.lit.StrLit str'), v.Litv (ast.lit.IntLit off'), v.Litv (ast.lit.IntLit len'), v.Loc v1190 dst, v.Litv (ast.lit.IntLit dstoff)] ∧ store_lookup dst s = some (store_v.W8array ws) ∧ (copy_array (mlstring.explode str', off') len' (some (ws_to_chars ws, dstoff)) = none ∧ (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v) ∨
        (∃ cs s', copy_array (mlstring.explode str', off') len' (some (ws_to_chars ws, dstoff)) = some cs ∧ store_assign dst (store_v.W8array (chars_to_ws cs)) s = some s' ∧ (s', t) = st' ∧ out = result.Rval (v.Conv none [])))) ∨
        (∃ v1390 src len'' off'' ws, op = ast.op.CopyAw8Str ∧ vs = [v.Loc v1390 src, v.Litv (ast.lit.IntLit off''), v.Litv (ast.lit.IntLit len'')] ∧ store_lookup src s = some (store_v.W8array ws) ∧ (s, t) = st' ∧ (copy_array (ws, off'') len'' none = none ∧ out = result.Rerr (error_result.Rraise sub_exn_v) ∨
        (∃ ws', copy_array (ws, off'') len'' none = some ws' ∧ result.Rval (v.Litv (ast.lit.StrLit (mlstring.mlstring.implode (ws_to_chars ws')))) = out))) ∨
        (∃ v1514 src' v1554 dst' dstoff' len'_3' off'_3' ws ds, op = ast.op.CopyAw8Aw8 ∧ vs = [v.Loc v1514 src', v.Litv (ast.lit.IntLit off'_3'), v.Litv (ast.lit.IntLit len'_3'), v.Loc v1554 dst', v.Litv (ast.lit.IntLit dstoff')] ∧ store_lookup src' s = some (store_v.W8array ws) ∧ store_lookup dst' s = some (store_v.W8array ds) ∧ (copy_array (ws, off'_3') len'_3' (some (ds, dstoff')) = none ∧ (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v) ∨
        (∃ ws' s', copy_array (ws, off'_3') len'_3' (some (ds, dstoff')) = some ws' ∧ store_assign dst' (store_v.W8array ws') s = some s' ∧ (s', t) = st' ∧ out = result.Rval (v.Conv none [])))) ∨
        (∃ len'_4' off'_4' vs', op = ast.op.CopyVecVec ∧ vs = [v.Vectorv vs', v.Litv (ast.lit.IntLit off'_4'), v.Litv (ast.lit.IntLit len'_4')] ∧ (s, t) = st' ∧ (copy_array (vs', off'_4') len'_4' none = none ∧ out = result.Rerr (error_result.Rraise sub_exn_v) ∨
        (∃ cs, copy_array (vs', off'_4') len'_4' none = some cs ∧ result.Rval (v.Vectorv cs) = out))) ∨
        (∃ v1850 dst'' dstoff'' len'_5' off'_5' vs' ws, op = ast.op.CopyVecArr ∧ vs = [v.Vectorv vs', v.Litv (ast.lit.IntLit off'_5'), v.Litv (ast.lit.IntLit len'_5'), v.Loc v1850 dst'', v.Litv (ast.lit.IntLit dstoff'')] ∧ store_lookup dst'' s = some (store_v.Varray ws) ∧ (copy_array (vs', off'_5') len'_5' (some (ws, dstoff'')) = none ∧ (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v) ∨
        (∃ cs s', copy_array (vs', off'_5') len'_5' (some (ws, dstoff'')) = some cs ∧ store_assign dst'' (store_v.Varray cs) s = some s' ∧ (s', t) = st' ∧ out = result.Rval (v.Conv none [])))) ∨
        (∃ v2038 src'' len'_6' off'_6' ws, op = ast.op.CopyArrVec ∧ vs = [v.Loc v2038 src'', v.Litv (ast.lit.IntLit off'_6'), v.Litv (ast.lit.IntLit len'_6')] ∧ store_lookup src'' s = some (store_v.Varray ws) ∧ (s, t) = st' ∧ (copy_array (ws, off'_6') len'_6' none = none ∧ out = result.Rerr (error_result.Rraise sub_exn_v) ∨
        (∃ ws', copy_array (ws, off'_6') len'_6' none = some ws' ∧ result.Rval (v.Vectorv ws') = out))) ∨
        (∃ v2162 src'_3' v2202 dst'_3' dstoff'_3' len'_7' off'_7' ws ds, op = ast.op.CopyArrArr ∧ vs = [v.Loc v2162 src'_3', v.Litv (ast.lit.IntLit off'_7'), v.Litv (ast.lit.IntLit len'_7'), v.Loc v2202 dst'_3', v.Litv (ast.lit.IntLit dstoff'_3')] ∧ store_lookup src'_3' s = some (store_v.Varray ws) ∧ store_lookup dst'_3' s = some (store_v.Varray ds) ∧ (copy_array (ws, off'_7') len'_7' (some (ds, dstoff'_3')) = none ∧ (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v) ∨
        (∃ ws' s', copy_array (ws, off'_7') len'_7' (some (ds, dstoff'_3')) = some ws' ∧ store_assign dst'_3' (store_v.Varray ws') s = some s' ∧ (s', t) = st' ∧ out = result.Rval (v.Conv none [])))) ∨
        (∃ v2362 dst'_4' str_arg bs new_bs s', op = ast.op.XorAw8Str_unsafe ∧ vs = [v.Loc v2362 dst'_4', v.Litv (ast.lit.StrLit str_arg)] ∧ store_lookup dst'_4' s = some (store_v.W8array bs) ∧ xor_bytes (chars_to_ws (mlstring.explode str_arg)) bs = some new_bs ∧ store_assign dst'_4' (store_v.W8array new_bs) s = some s' ∧ (s', t) = st' ∧ out = result.Rval (v.Conv none [])) ∨
        (∃ v'_4' ls, op = ast.op.Implode ∧ vs = [v'_4'] ∧ v_to_char_list v'_4' = some ls ∧ (s, t) = st' ∧ result.Rval (v.Litv (ast.lit.StrLit (mlstring.mlstring.implode ls))) = out) ∨
        (∃ str, op = ast.op.Explode ∧ vs = [v.Litv (ast.lit.StrLit str)] ∧ (s, t) = st' ∧ result.Rval (list_to_v (List.map (fun c => v.Litv (ast.lit.Char c)) (mlstring.explode str))) = out) ∨
        (∃ v2433 v2438 i'_8', op = ast.op.Strsub ∧ vs = v2433 :: v.Litv (ast.lit.IntLit i'_8') :: v2438 ∧ (¬ (i'_8' < 0) ∨
        (∃ str'', v2433 = v.Litv (ast.lit.StrLit str'') ∧ v2438 = [] ∧ (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v))) ∧ (i'_8' < 0 ∨
        (∃ str'', v2433 = v.Litv (ast.lit.StrLit str'') ∧ v2438 = [] ∧ (¬ (Int.natAbs i'_8' ≥ mlstring.strlen str'') ∨
        (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v)) ∧ (Int.natAbs i'_8' ≥ mlstring.strlen str'' ∨
        (s, t) = st' ∧ result.Rval (v.Litv (ast.lit.Char (list.EL (Int.natAbs i'_8') (mlstring.explode str'')))) = out)))) ∨
        (∃ str'_6', op = ast.op.Strlen ∧ vs = [v.Litv (ast.lit.StrLit str'_6')] ∧ (s, t) = st' ∧ result.Rval (v.Litv (ast.lit.IntLit (Int.ofNat (mlstring.strlen str'_6')))) = out) ∨
        (∃ v2586 str'_4' c end'' start'', op = ast.op.StrScanEq ∧ vs = v.Litv (ast.lit.IntLit start'') :: v.Litv (ast.lit.IntLit end'') :: v.Litv (ast.lit.Char c) :: v.Litv (ast.lit.StrLit str'_4') :: v2586 ∧ ((¬ (0 ≤ start'') ∨
        ¬ (start'' ≤ Int.ofNat (mlstring.strlen str'_4')) ∨
        ¬ (0 ≤ end'') ∨
        ¬ (end'' ≤ Int.ofNat (mlstring.strlen str'_4'))) ∨
        v2586 = [] ∧ (s, t) = st' ∧ result.Rval (v.Litv (ast.lit.IntLit (Int.ofNat (mlstring.scan_eq (Int.natAbs start'') (Int.natAbs end'') c str'_4')))) = out) ∧ (0 ≤ start'' ∧ start'' ≤ Int.ofNat (mlstring.strlen str'_4') ∧ 0 ≤ end'' ∧ end'' ≤ Int.ofNat (mlstring.strlen str'_4') ∨
        v2586 = [] ∧ (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v))) ∨
        (∃ v2766 str'_5' c' end'_3' start'_3', op = ast.op.StrScanNeq ∧ vs = v.Litv (ast.lit.IntLit start'_3') :: v.Litv (ast.lit.IntLit end'_3') :: v.Litv (ast.lit.Char c') :: v.Litv (ast.lit.StrLit str'_5') :: v2766 ∧ ((¬ (0 ≤ start'_3') ∨
        ¬ (start'_3' ≤ Int.ofNat (mlstring.strlen str'_5')) ∨
        ¬ (0 ≤ end'_3') ∨
        ¬ (end'_3' ≤ Int.ofNat (mlstring.strlen str'_5'))) ∨
        v2766 = [] ∧ (s, t) = st' ∧ result.Rval (v.Litv (ast.lit.IntLit (Int.ofNat (mlstring.scan_neq (Int.natAbs start'_3') (Int.natAbs end'_3') c' str'_5')))) = out) ∧ (0 ≤ start'_3' ∧ start'_3' ≤ Int.ofNat (mlstring.strlen str'_5') ∧ 0 ≤ end'_3' ∧ end'_3' ≤ Int.ofNat (mlstring.strlen str'_5') ∨
        v2766 = [] ∧ (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v))) ∨
        (∃ v'_5' vs' str, op = ast.op.Strcat ∧ vs = [v'_5'] ∧ v_to_list v'_5' = some vs' ∧ vs_to_string vs' = some str ∧ (s, t) = st' ∧ result.Rval (v.Litv (ast.lit.StrLit str)) = out) ∨
        (∃ v'_6' vs', op = ast.op.VfromList ∧ vs = [v'_6'] ∧ v_to_list v'_6' = some vs' ∧ (s, t) = st' ∧ result.Rval (v.Vectorv vs') = out) ∨
        (∃ v2949 v2954 i'_11', op = ast.op.Vsub ∧ vs = v2949 :: v.Litv (ast.lit.IntLit i'_11') :: v2954 ∧ (¬ (i'_11' < 0) ∨
        (∃ vs'_3', v2949 = v.Vectorv vs'_3' ∧ v2954 = [] ∧ (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v))) ∧ (i'_11' < 0 ∨
        (∃ vs'_3', v2949 = v.Vectorv vs'_3' ∧ v2954 = [] ∧ (¬ (Int.natAbs i'_11' ≥ List.length vs'_3') ∨
        (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v)) ∧ (Int.natAbs i'_11' ≥ List.length vs'_3' ∨
        (s, t) = st' ∧ result.Rval (list.EL (Int.natAbs i'_11') vs'_3') = out)))) ∨
        (∃ vs'_4', op = ast.op.Vlength ∧ vs = [v.Vectorv vs'_4'] ∧ (s, t) = st' ∧ result.Rval (v.Litv (ast.lit.IntLit (Int.ofNat (List.length vs'_4')))) = out) ∨
        (∃ v'_7' v3070 n'_3', op = ast.op.Aalloc ∧ vs = v.Litv (ast.lit.IntLit n'_3') :: v'_7' :: v3070 ∧ (¬ (n'_3' < 0) ∨
        v3070 = [] ∧ (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v)) ∧ (n'_3' < 0 ∨
        (∃ s' lnum, v3070 = [] ∧ store_alloc (store_v.Varray (List.replicate (Int.natAbs n'_3') v'_7')) s = (s', lnum) ∧ (s', t) = st' ∧ result.Rval (v.Loc true lnum) = out))) ∨
        (∃ s' lnum, op = ast.op.AallocEmpty ∧ vs = [v.Conv none []] ∧ store_alloc (store_v.Varray []) s = (s', lnum) ∧ (s', t) = st' ∧ result.Rval (v.Loc true lnum) = out) ∨
        (∃ s' lnum, op = ast.op.AallocFixed ∧ store_alloc (store_v.Varray vs) s = (s', lnum) ∧ (s', t) = st' ∧ result.Rval (v.Loc true lnum) = out) ∨
        (∃ v3184 lnum'_11' v3192 i'_12', op = ast.op.Asub ∧ vs = v.Loc v3184 lnum'_11' :: v.Litv (ast.lit.IntLit i'_12') :: v3192 ∧ (¬ (i'_12' < 0) ∨
        (∃ vs, v3192 = [] ∧ store_lookup lnum'_11' s = some (store_v.Varray vs) ∧ (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v))) ∧ (i'_12' < 0 ∨
        (∃ vs, v3192 = [] ∧ store_lookup lnum'_11' s = some (store_v.Varray vs) ∧ (¬ (Int.natAbs i'_12' ≥ List.length vs) ∨
        (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v)) ∧ (Int.natAbs i'_12' ≥ List.length vs ∨
        (s, t) = st' ∧ result.Rval (list.EL (Int.natAbs i'_12') vs) = out)))) ∨
        (∃ v3264 n'_4' ws, op = ast.op.Alength ∧ vs = [v.Loc v3264 n'_4'] ∧ store_lookup n'_4' s = some (store_v.Varray ws) ∧ (s, t) = st' ∧ result.Rval (v.Litv (ast.lit.IntLit (Int.ofNat (List.length ws)))) = out) ∨
        (∃ v3300 lnum'_13' v'_8' v3312 i'_14', op = ast.op.Aupdate ∧ vs = v.Loc v3300 lnum'_13' :: v.Litv (ast.lit.IntLit i'_14') :: v'_8' :: v3312 ∧ (¬ (i'_14' < 0) ∨
        (∃ vs, v3312 = [] ∧ store_lookup lnum'_13' s = some (store_v.Varray vs) ∧ (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v))) ∧ (i'_14' < 0 ∨
        (∃ vs, v3312 = [] ∧ store_lookup lnum'_13' s = some (store_v.Varray vs) ∧ (¬ (Int.natAbs i'_14' ≥ List.length vs) ∨
        (s, t) = st' ∧ out = result.Rerr (error_result.Rraise sub_exn_v)) ∧ (Int.natAbs i'_14' ≥ List.length vs ∨
        (∃ s', store_assign lnum'_13' (store_v.Varray (list.LUPDATE v'_8' (Int.natAbs i'_14') vs)) s = some s' ∧ (s', t) = st' ∧ out = result.Rval (v.Conv none [])))))) ∨
        (∃ v3364 i'_9' str'_3', op = ast.op.Strsub_unsafe ∧ vs = v.Litv (ast.lit.StrLit str'_3') :: v.Litv (ast.lit.IntLit i'_9') :: v3364 ∧ ((¬ (0 ≤ i'_9') ∨
        ¬ (Int.natAbs i'_9' < mlstring.strlen str'_3')) ∨
        v3364 = [] ∧ (s, t) = st' ∧ result.Rval (v.Litv (ast.lit.Char (list.EL (Int.natAbs i'_9') (mlstring.explode str'_3')))) = out) ∧ 0 ≤ i'_9' ∧ Int.natAbs i'_9' < mlstring.strlen str'_3') ∨
        (∃ v3456 i'_10' vs'', op = ast.op.Vsub_unsafe ∧ vs = v.Vectorv vs'' :: v.Litv (ast.lit.IntLit i'_10') :: v3456 ∧ ((¬ (0 ≤ i'_10') ∨
        ¬ (Int.natAbs i'_10' < List.length vs'')) ∨
        v3456 = [] ∧ (s, t) = st' ∧ result.Rval (list.EL (Int.natAbs i'_10') vs'') = out) ∧ 0 ≤ i'_10' ∧ Int.natAbs i'_10' < List.length vs'') ∨
        (∃ v3556 lnum'_12' v3564 i'_13', op = ast.op.Asub_unsafe ∧ vs = v.Loc v3556 lnum'_12' :: v.Litv (ast.lit.IntLit i'_13') :: v3564 ∧ ¬ (i'_13' < 0) ∧ (i'_13' < 0 ∨
        (∃ vs, v3564 = [] ∧ store_lookup lnum'_12' s = some (store_v.Varray vs) ∧ ¬ (Int.natAbs i'_13' ≥ List.length vs) ∧ (Int.natAbs i'_13' ≥ List.length vs ∨
        (s, t) = st' ∧ result.Rval (list.EL (Int.natAbs i'_13') vs) = out)))) ∨
        (∃ v3636 lnum'_14' v'_9' v3648 i'_15', op = ast.op.Aupdate_unsafe ∧ vs = v.Loc v3636 lnum'_14' :: v.Litv (ast.lit.IntLit i'_15') :: v'_9' :: v3648 ∧ ¬ (i'_15' < 0) ∧ (i'_15' < 0 ∨
        (∃ vs, v3648 = [] ∧ store_lookup lnum'_14' s = some (store_v.Varray vs) ∧ ¬ (Int.natAbs i'_15' ≥ List.length vs) ∧ (Int.natAbs i'_15' ≥ List.length vs ∨
        (∃ s', store_assign lnum'_14' (store_v.Varray (list.LUPDATE v'_9' (Int.natAbs i'_15') vs)) s = some s' ∧ (s', t) = st' ∧ out = result.Rval (v.Conv none [])))))) ∨
        (∃ v3720 lnum'' v3728 i', op = ast.op.Aw8sub_unsafe ∧ vs = v.Loc v3720 lnum'' :: v.Litv (ast.lit.IntLit i') :: v3728 ∧ ¬ (i' < 0) ∧ (i' < 0 ∨
        (∃ ws, v3728 = [] ∧ store_lookup lnum'' s = some (store_v.W8array ws) ∧ ¬ (Int.natAbs i' ≥ List.length ws) ∧ (Int.natAbs i' ≥ List.length ws ∨
        (s, t) = st' ∧ result.Rval (v.Litv (ast.lit.Word8 (list.EL (Int.natAbs i') ws))) = out)))) ∨
        (∃ v3800 lnum'_6' v3812 w'_4' i'_3', op = ast.op.Aw8update_unsafe ∧ vs = v.Loc v3800 lnum'_6' :: v.Litv (ast.lit.IntLit i'_3') :: v.Litv (ast.lit.Word8 w'_4') :: v3812 ∧ ¬ (i'_3' < 0) ∧ (i'_3' < 0 ∨
        (∃ ws, v3812 = [] ∧ store_lookup lnum'_6' s = some (store_v.W8array ws) ∧ ¬ (Int.natAbs i'_3' ≥ List.length ws) ∧ (Int.natAbs i'_3' ≥ List.length ws ∨
        (∃ s', store_assign lnum'_6' (store_v.W8array (list.LUPDATE w'_4' (Int.natAbs i'_3') ws)) s = some s' ∧ (s', t) = st' ∧ out = result.Rval (v.Conv none [])))))) ∨
        (∃ v3924 lnum'_9' i'_6' ws, op = ast.op.Aw8subBit_unsafe ∧ vs = [v.Loc v3924 lnum'_9', v.Litv (ast.lit.IntLit i'_6')] ∧ store_lookup lnum'_9' s = some (store_v.W8array ws) ∧ 0 ≤ i'_6' ∧ i'_6' < Int.ofNat (8 * List.length ws) ∧ (s, t) = st' ∧ result.Rval (Boolv (BitVec.getLsbD (list.EL (Int.natAbs i'_6' / 8) ws) (Int.natAbs i'_6' % 8))) = out) ∨
        (∃ v4004 lnum'_10' v'_3' i'_7' ws s', op = ast.op.Aw8updateBit_unsafe ∧ vs = [v.Loc v4004 lnum'_10', v.Litv (ast.lit.IntLit i'_7'), v'_3'] ∧ store_lookup lnum'_10' s = some (store_v.W8array ws) ∧ 0 ≤ i'_7' ∧ i'_7' < Int.ofNat (8 * List.length ws) ∧ (v'_3' = Boolv true ∨
        v'_3' = Boolv false) ∧ store_assign lnum'_10' (store_v.W8array (list.LUPDATE (if v'_3' = Boolv true then (list.EL (Int.natAbs i'_7' / 8) ws) ||| ((1 : BitVec 8) <<< (Int.natAbs i'_7' % 8)) else (list.EL (Int.natAbs i'_7' / 8) ws) &&& ~~~((1 : BitVec 8) <<< (Int.natAbs i'_7' % 8))) (Int.natAbs i'_7' / 8) ws)) s = some s' ∧ (s', t) = st' ∧ out = result.Rval (v.Conv none [])) ∨
        (∃ th_op, op = ast.op.ThunkOp th_op ∧ thunk_op (s, t) th_op vs = some (st', out)) ∨
        (∃ x1 x2 xs ys, op = ast.op.ListAppend ∧ vs = [x1, x2] ∧ v_to_list x1 = some xs ∧ v_to_list x2 = some ys ∧ (s, t) = st' ∧ result.Rval (list_to_v (xs ++ ys)) = out) ∨
        (∃ j i'_16', op = ast.op.ConfigGC ∧ vs = [v.Litv (ast.lit.IntLit i'_16'), v.Litv (ast.lit.IntLit j)] ∧ (s, t) = st' ∧ out = result.Rval (v.Conv none [])) ∨
        (∃ n'_5' v4196 lnum'_15' conf ws, op = ast.op.FFI n'_5' ∧ vs = [v.Litv (ast.lit.StrLit conf), v.Loc v4196 lnum'_15'] ∧ store_lookup lnum'_15' s = some (store_v.W8array ws) ∧ (match ffi.call_FFI t (ffi.ffiname.ExtCall n'_5') (chars_to_ws (mlstring.explode conf)) ws with
          | ffi.ffi_result.FFI_return t' ws' => match store_assign lnum'_15' (store_v.W8array ws') s with
            | none => none
            | some s' => some ((s', t'), result.Rval (v.Conv none []))
          | ffi.ffi_result.FFI_final outcome => some ((s, t), result.Rerr (error_result.Rabort (abort.Rffi_error outcome)))) = some (st', out)) ∨
        (∃ v4247, op = ast.op.Env_id ∧ vs = [v4247] ∧ ((∃ gen' id', v4247 = v.Conv none [gen', id'] ∧ (s, t) = st' ∧ result.Rval (v.Conv none [gen', id']) = out) ∨
        (∃ env gen id, v4247 = v.Env env (gen, id) ∧ (s, t) = st' ∧ result.Rval (v.Conv none [nat_to_v gen, nat_to_v id]) = out))))) := by sorry

/- HOL4: ∀env' vs v.
    (do_opapp vs = SOME (env',v))
    =
  ((∃v2 env'' n e.
    (vs = [Closure env'' n e; v2]) ∧
    (env' = env'' with <| v := nsBind n v2 env''.v |>) ∧ (v = e)) ∨
  (?v2 env'' funs n' n'' e.
    (vs = [Recclosure env'' funs n'; v2]) ∧
    (find_recfun n' funs = SOME (n'',e)) ∧
    (ALL_DISTINCT (MAP (\ (f,x,e). f) funs)) ∧
    (env' = env'' with <| v :=  nsBind n'' v2 (build_rec_env funs env'' env''.v) |> ∧ (v = e)))) -/
theorem do_opapp_cases (env' : sem_env v) (vs : List v) (e0 : exp) :
    do_opapp vs = some (env', e0) ↔
    (∃ v2 env'' n e, vs = [.Closure env'' n e, v2] ∧
      env' = {env'' with v := «namespace».nsBind n v2 env''.v} ∧ e0 = e) ∨
    (∃ v2 env'' funs n' n'' e, vs = [.Recclosure env'' funs n', v2] ∧
      find_recfun n' funs = some (n'', e) ∧ (funs.map Prod.fst).Nodup ∧
      env' = {env'' with v := «namespace».nsBind n'' v2 (build_rec_env funs env'' env''.v)} ∧ e0 = e) := by sorry

/- HOL4: do_app (refs,ffi) op args = NONE ⇒
   do_app (refs,ffi') op args = NONE -/
theorem do_app_NONE_ffi (ffi : ffi.ffi_state σ) (ffi' : _root_.ffi.ffi_state τ) (op : ast.op) :
    do_app (refs, ffi) op args = none → do_app (refs, ffi') op args = none := by sorry

/- HOL4: do_app (refs,ffi) op args = SOME ((refs',ffi),r)
   ∧ (∀outcome. r ≠ Rerr(Rabort(Rffi_error outcome))) ⇒
   do_app (refs,ffi') op args = SOME ((refs',ffi'),r) -/
theorem do_app_SOME_ffi_same (ffi : ffi.ffi_state σ) (ffi' : _root_.ffi.ffi_state τ) (op : ast.op) :
    do_app (refs, ffi) op args = some ((refs', ffi), r) ∧
    (∀ outcome, r ≠ .Rerr (.Rabort (.Rffi_error outcome))) →
    do_app (refs, ffi') op args = some ((refs', ffi'), r) := by sorry

/- HOL4: ∀st ffi op vs st' ffi' res.
    (∀s. op ≠ FFI s) ∧
    do_app (st, ffi) op vs = SOME ((st', ffi'), res)
  ⇒ ffi = ffi' -/
theorem do_app_ffi_unchanged (st : store v) (ffi : ffi.ffi_state σ) (op : op)
    (vs : List v) (st' : store v) (ffi' : _root_.ffi.ffi_state σ) (res : result v v) :
    (∀ s, op ≠ .FFI s) ∧ do_app (st, ffi) op vs = some ((st', ffi'), res) → ffi = ffi' := by sorry

/- HOL4: do_app (st, ffi) op vs = SOME ((st', ffi'), res) ∧
  ffi ≠ ffi' ⇒
  ∃s conf lnum ws ffi_st ws' b.
    op = FFI s ∧
    vs = [Litv (StrLit conf); Loc b lnum] ∧
    store_lookup lnum st = SOME (W8array ws) ∧
    s ≠ «» ∧
    ffi.oracle
       (ExtCall s)
       ffi.ffi_state
       (MAP (λc. n2w $ ORD c) (explode conf))
       ws =
    Oracle_return ffi_st ws' ∧
    LENGTH ws = LENGTH ws' ∧
    st' = LUPDATE (W8array ws') lnum st ∧
    ffi'.oracle = ffi.oracle ∧
    ffi'.ffi_state = ffi_st ∧
    ffi'.io_events =
      ffi.io_events ++
        [IO_event (ExtCall s) (MAP (λc. n2w $ ORD c) (explode conf))
                  (ZIP (ws,ws'))] -/
theorem do_app_ffi_changed (ffi ffi' : _root_.ffi.ffi_state σ) (op : ast.op) :
    do_app (st, ffi) op vs = some ((st', ffi'), res) ∧ ffi ≠ ffi' →
    ∃ s conf lnum ws ffi_st ws' b,
      op = .FFI s ∧ vs = [.Litv (.StrLit conf), .Loc b lnum] ∧
      store_lookup lnum st = some (.W8array ws) ∧ s ≠ mlstring.ofString "" ∧
      ffi.oracle (.ExtCall s) ffi.ffi_state (chars_to_ws (mlstring.explode conf)) ws =
        .Oracle_return ffi_st ws' ∧
      ws.length = ws'.length ∧ st' = list.LUPDATE (.W8array ws') lnum st ∧
      ffi'.oracle = ffi.oracle ∧ ffi'.ffi_state = ffi_st ∧
      ffi'.io_events = ffi.io_events ++
        [_root_.ffi.io_event.IO_event (.ExtCall s) (chars_to_ws (mlstring.explode conf)) (ws.zip ws')] := by sorry

/- HOL4: do_app s op vs = SOME (s', Rerr (Rabort a))
  ⇒
  a ≠ Rtimeout_error -/
theorem do_app_not_timeout (s : store_ffi v σ) (op : ast.op) :
    do_app s op vs = some (s', .Rerr (.Rabort a)) → a ≠ .Rtimeout_error := by sorry

/- HOL4: do_app s op es = SOME (x,Rerr (Rabort a)) ⇒ x = s -/
theorem do_app_type_error (s : store_ffi v σ) (op : ast.op) :
    do_app s op es = some (x, .Rerr (.Rabort a)) → x = s := by sorry

/- HOL4: ∀funs env funs'.
    FOLDR (λ(f,x,e) env'. nsBind f (Recclosure env funs' f) env') env' funs =
    nsAppend (alist_to_ns (MAP (λ(f,n,e). (f, Recclosure env funs' f)) funs)) env' -/
theorem build_rec_env_help_lem (funs : List (varN × α × β)) (env : sem_env v)
    (funs' : List (varN × varN × exp)) (env' : env_val) :
    funs.foldr (fun (f, _, _) rest => «namespace».nsBind f (.Recclosure env funs' f) rest) env' =
      «namespace».nsAppend («namespace».alist_to_ns (funs.map fun (f, _, _) => (f, .Recclosure env funs' f))) env' := by sorry

/- HOL4: ∀funs funs' env env'.
  build_rec_env funs env env' =
  nsAppend (alist_to_ns (MAP (λ(f,n,e). (f, Recclosure env funs f)) funs)) env' -/
theorem build_rec_env_merge (funs : List (varN × varN × exp)) (_ : α)
    (env : sem_env v) (env' : env_val) :
    build_rec_env funs env env' =
      «namespace».nsAppend («namespace».alist_to_ns (funs.map fun (f, _, _) => (f, .Recclosure env funs f))) env' := by sorry

/- HOL4: nsAll2 (λid x y. FST x = FST y) env1 env2 ⇒
  do_con_check env1 cn arity = do_con_check env2 cn arity -/
theorem do_con_check_nsAll2 (env1 env2 : env_ctor) :
    «namespace».nsAll2 (fun _ x y => x.1 = y.1) env1 env2 →
      (do_con_check env1 cn arity ↔ do_con_check env2 cn arity) := by sorry

/- HOL4: ∀env1 e env2.
    nsAll2 (λid x y. FST x = FST y) env1 env2 ⇒
    check_exp_constructors env1 e = check_exp_constructors env2 e -/
theorem check_exp_constructors_nsAll2 (env1 : env_ctor) (e : exp) (env2 : env_ctor) :
    «namespace».nsAll2 (fun _ x y => x.1 = y.1) env1 env2 →
      (check_exp_constructors env1 e ↔ check_exp_constructors env2 e) := by sorry

/- HOL4: !tenvC cn vs l.
  do_con_check tenvC cn l ⇒ ?v. build_conv tenvC cn vs = SOME v -/
theorem do_con_check_build_conv :
    ∀ tenvC cn vs l, do_con_check tenvC cn l → ∃ x, build_conv tenvC cn vs = some x := by sorry

/- HOL4: map_error_result f e = (Rabort a) ⇔ e = Rabort a -/
theorem map_error_result_Rtype_error (f : α → β) (e : error_result α) (a : abort) :
    map_error_result f e = .Rabort a ↔ e = .Rabort a := by sorry

/- HOL4: map_error_result I e = e -/
theorem map_error_result_I (e : error_result α) : map_error_result _root_.id e = e := by sorry

/- HOL4: map_result f1 f2 e = Rval x ⇔ ∃y. e = Rval y ∧ x = f1 y -/
theorem map_result_Rval (f1 : α → γ) (f2 : β → δ) (e : result α β) (x : γ) :
    map_result f1 f2 e = .Rval x ↔ ∃ y, e = .Rval y ∧ x = f1 y := by sorry

/- HOL4: map_result f1 f2 e = Rerr e' ⇔ ∃a. e = Rerr a ∧ map_error_result f2 a = e' -/
theorem map_result_Rerr (f1 : α → γ) (f2 : β → δ) (e : result α β) (e' : error_result δ) :
    map_result f1 f2 e = .Rerr e' ↔ ∃ a, e = .Rerr a ∧ map_error_result f2 a = e' := by sorry

/- HOL4: exc_rel R (Rraise v) e = ∃v'. (e = Rraise v') ∧ R v v' -/
theorem exc_rel_raise1 (R : α → β → Prop) (x : α) (e : error_result β) :
    exc_rel R (.Rraise x) e ↔ ∃ x', e = .Rraise x' ∧ R x x' := by sorry

/- HOL4: exc_rel R e (Rraise v) = ∃v'. (e = Rraise v') ∧ R v' v -/
theorem exc_rel_raise2 (R : α → β → Prop) (e : error_result α) (x : β) :
    exc_rel R e (.Rraise x) ↔ ∃ x', e = .Rraise x' ∧ R x' x := by sorry

/- HOL4: (exc_rel R (Rabort a) e = (e = Rabort a)) -/
theorem exc_rel_type_error1 (R : α → β → Prop) (a : abort) (e : error_result β) :
    exc_rel R (.Rabort a) e ↔ e = .Rabort a := by sorry

/- HOL4: (exc_rel R e (Rabort a) = (e = Rabort a)) -/
theorem exc_rel_type_error2 (R : α → β → Prop) (e : error_result α) (a : abort) :
    exc_rel R e (.Rabort a) ↔ e = .Rabort a := by sorry

/- HOL4: (∀x. R x x) ⇒ ∀x. exc_rel R x x -/
theorem exc_rel_refl (R : α → α → Prop) :
    (∀ x, R x x) → ∀ x, exc_rel R x x := by sorry

/- HOL4: (∀x y z. R x y ∧ R y z ⇒ R x z) ⇒ (∀x y z. exc_rel R x y ∧ exc_rel R y z ⇒ exc_rel R x z) -/
theorem exc_rel_trans (R : α → α → Prop) :
    (∀ x y z, R x y ∧ R y z → R x z) →
      ∀ x y z, exc_rel R x y ∧ exc_rel R y z → exc_rel R x z := by sorry

/- HOL4: result_rel R1 R2 (Rval v) r = ∃v'. (r = Rval v') ∧ R1 v v' -/
theorem result_rel_Rval (R1 : α → γ → Prop) (R2 : β → δ → Prop) (x : α) (r : result γ δ) :
    result_rel R1 R2 (.Rval x) r ↔ ∃ x', r = .Rval x' ∧ R1 x x' := by sorry

/- HOL4: result_rel R1 R2 (Rerr e) r = ∃e'. (r = Rerr e') ∧ exc_rel R2 e e' -/
theorem result_rel_Rerr1 (R1 : α → γ → Prop) (R2 : β → δ → Prop) (e : error_result β) (r : result γ δ) :
    result_rel R1 R2 (.Rerr e) r ↔ ∃ e', r = .Rerr e' ∧ exc_rel R2 e e' := by sorry

/- HOL4: result_rel R1 R2 r (Rerr e) = ∃e'. (r = Rerr e') ∧ exc_rel R2 e' e -/
theorem result_rel_Rerr2 (R1 : α → γ → Prop) (R2 : β → δ → Prop) (r : result α β) (e : error_result δ) :
    result_rel R1 R2 r (.Rerr e) ↔ ∃ e', r = .Rerr e' ∧ exc_rel R2 e' e := by sorry

/- HOL4: (∀x. R1 x x) ∧ (∀x. R2 x x) ⇒ ∀x. result_rel R1 R2 x x -/
theorem result_rel_refl (R1 : α → α → Prop) (R2 : β → β → Prop) :
    (∀ x, R1 x x) ∧ (∀ x, R2 x x) → ∀ x, result_rel R1 R2 x x := by sorry

/- HOL4: (∀x y z. R1 x y ∧ R1 y z ⇒ R1 x z) ∧ (∀x y z. R2 x y ∧ R2 y z ⇒ R2 x z) ⇒ (∀x y z. result_rel R1 R2 x y ∧ result_rel R1 R2 y z ⇒ result_rel R1 R2 x z) -/
theorem result_rel_trans (R1 : α → α → Prop) (R2 : β → β → Prop) :
    (∀ x y z, R1 x y ∧ R1 y z → R1 x z) ∧ (∀ x y z, R2 x y ∧ R2 y z → R2 x z) →
    ∀ x y z, result_rel R1 R2 x y ∧ result_rel R1 R2 y z → result_rel R1 R2 x z := by sorry

/- HOL4: ∀R x. (∀x. R x x) ⇒ sv_rel R x x -/
theorem sv_rel_refl (R : α → α → Prop) (x : store_v α) :
    (∀ y, R y y) → sv_rel R x x := by sorry

/- HOL4: ∀R. (∀x y z. R x y ∧ R y z ⇒ R x z) ⇒ ∀x y z. sv_rel R x y ∧ sv_rel R y z ⇒ sv_rel R x z -/
theorem sv_rel_trans (R : α → α → Prop) :
    (∀ x y z, R x y ∧ R y z → R x z) →
    ∀ x y z, sv_rel R x y ∧ sv_rel R y z → sv_rel R x z := by sorry

/- HOL4: ∀x y.
    sv_rel R x y ⇔
    (∃v1 v2. x = Refv v1 ∧ y = Refv v2 ∧ R v1 v2) ∨
    (∃w. x = W8array w ∧ y = W8array w) ∨
    (∃m v1 v2. x = Thunk m v1 ∧ y = Thunk m v2 ∧ R v1 v2) ∨
    (?vs1 vs2. x = Varray vs1 ∧ y = Varray vs2 ∧ LIST_REL R vs1 vs2) -/
theorem sv_rel_cases (R : α → β → Prop) (x : store_v α) (y : store_v β) :
    sv_rel R x y ↔
    (∃ v1 v2, x = .Refv v1 ∧ y = .Refv v2 ∧ R v1 v2) ∨
    (∃ w, x = .W8array w ∧ y = .W8array w) ∨
    (∃ m v1 v2, x = .Thunk m v1 ∧ y = .Thunk m v2 ∧ R v1 v2) ∨
    (∃ vs1 vs2, x = .Varray vs1 ∧ y = .Varray vs2 ∧ list.LIST_REL R vs1 vs2) := by sorry

/- HOL4: ∀R1 R2. sv_rel (R1 O R2) = sv_rel R1 O sv_rel R2 -/
theorem sv_rel_O (R1 : β → γ → Prop) (R2 : α → β → Prop) :
    sv_rel (fun x z => ∃ y, R2 x y ∧ R1 y z) =
    (fun x z => ∃ y, sv_rel R2 x y ∧ sv_rel R1 y z) := by sorry

/- HOL4: (∀x y. P x y ⇒ Q x y) ⇒ sv_rel P x y ⇒ sv_rel Q x y -/
theorem sv_rel_mono (P Q : α → β → Prop) :
    (∀ x y, P x y → Q x y) → sv_rel P x y → sv_rel Q x y := by sorry

/- HOL4: ∀P f ls. EVERY P (MAP f (store_vs ls)) ⇒ EVERY (sv_every P) (MAP (map_sv f) ls) -/
theorem EVERY_sv_every_MAP_map_sv (P : β → Prop) (f : α → β) (ls : store α) :
    list.EVERY P ((store_vs ls).map f) → list.EVERY (sv_every P) (ls.map (map_sv f)) := by sorry

/- HOL4: ∀P l1 l2. LIST_REL (sv_rel P) l1 l2 ⇒ LIST_REL P (store_vs l1) (store_vs l2) -/
theorem LIST_REL_store_vs_intro (P : α → β → Prop) (l1 : store α) (l2 : store β) :
    list.LIST_REL (sv_rel P) l1 l2 → list.LIST_REL P (store_vs l1) (store_vs l2) := by sorry

/- HOL4: ∀P ls. EVERY (sv_every P ) ls ⇔ EVERY P (store_vs ls) -/
theorem EVERY_sv_every_EVERY_store_vs (P : α → Prop) (ls : store α) :
    list.EVERY (sv_every P) ls ↔ list.EVERY P (store_vs ls) := by sorry

/- HOL4: ∀P ls. EVERY (sv_every P) ls ⇒ EVERY P (store_vs ls) -/
theorem EVERY_store_vs_intro (P : α → Prop) (ls : store α) :
    list.EVERY (sv_every P) ls → list.EVERY P (store_vs ls) := by sorry

/- HOL4: map_sv f (map_sv g x) = map_sv (f o g) x -/
theorem map_sv_compose (f : β → γ) (g : α → β) (x : store_v α) :
    map_sv f (map_sv g x) = map_sv (f ∘ g) x := by sorry

/- HOL4: ∀funs n. find_recfun n funs = ALOOKUP funs n -/
theorem find_recfun_ALOOKUP (funs : List (varN × α × β)) (n : varN) :
    find_recfun n funs = alist.ALOOKUP funs n := by sorry

/- HOL4: !f funs x e n.
    ALL_DISTINCT (MAP (\ (f,x,e). f) funs) ∧
    n < LENGTH funs ∧
    EL n funs = (f,x,e)
    ⇒
    find_recfun f funs = SOME (x,e) -/
theorem find_recfun_el [Nonempty α] [Nonempty β] (f : varN) (funs : List (varN × α × β)) (x : α) (e : β) (n : Nat) :
    (funs.map Prod.fst).Nodup ∧ n < funs.length ∧ list.EL n funs = (f, x, e) →
    find_recfun f funs = some (x, e) := by sorry

/- HOL4: FV_pes pes = BIGUNION (IMAGE (λ(p,e). FV e DIFF (IMAGE Short (set (pat_bindings p)))) (set pes)) -/
theorem FV_pes_MAP (pes : List (pat × exp)) :
    FV_pes pes = BIGUNION (IMAGE (fun (p, e) => DIFF (FV e) (IMAGE id.Short (list.set (pat_bindings p)))) (list.set pes)) := by sorry

/- HOL4: ∀ls. FV_defs ls = BIGUNION (IMAGE (λ(f,x,e). FV e DIFF {Short x}) (set ls)) -/
theorem FV_defs_MAP (ls : List (varN × varN × exp)) :
    FV_defs ls = BIGUNION (IMAGE (fun (_, x, e) => DIFF (FV e) (INSERT (id.Short x) ∅)) (list.set ls)) := by sorry

/- HOL4: !i j. nat_to_v i = nat_to_v j <=> i = j -/
theorem nat_to_v_11 (i j : Nat) : nat_to_v i = nat_to_v j ↔ i = j := by sorry

/- HOL4: ∀ty.
    ty = BoolT ∨
    ty = IntT ∨
    ty = CharT ∨
    ty = StrT ∨
    ty = WordT W8 ∨
    ty = WordT W64 ∨
    ty = Float64T -/
theorem prim_type_cases (ty : prim_type) :
    ty = .BoolT ∨ ty = .IntT ∨ ty = .CharT ∨ ty = .StrT ∨ ty = .WordT .W8 ∨
    ty = .WordT .W64 ∨ ty = .Float64T := by sorry

/- HOL4: do_conversion v ty1 ty2 = SOME (INR res) ⇒
  check_type ty2 res -/
theorem do_conversion_check_type :
    do_conversion x ty1 ty2 = some (.inr res) → check_type ty2 res := by sorry

/- HOL4: do_arith a ty vs = SOME (INR res) ⇒
  check_type ty res -/
theorem do_arith_check_type :
    do_arith a ty vs = some (.inr res) → check_type ty res := by sorry

/- HOL4: is_clos x ⇔
  (∃a b c. x = Closure a b c) ∨
  (∃a b c. x = Recclosure a b c) -/
theorem is_clos_iff (x : v) :
    is_clos x ↔ (∃ a b c, x = .Closure a b c) ∨ (∃ a b c, x = .Recclosure a b c) := by sorry

/- HOL4: simple_val_rel vr ∧
  vr x y ⇒
  case y of
    Conv stmp ys =>
    ∃xs. x = Conv stmp xs ∧ LIST_REL vr xs ys
  | Vectorv ys =>
    ∃xs. x = Vectorv xs ∧ LIST_REL vr xs ys
  | Closure _ _ _ => is_clos x
  | Recclosure _ _ _ => is_clos x
  | Env envy id => ∃envx. x = Env envx id
  | gv => x = y -/
theorem simple_val_rel_vr (vr : v → v → Prop) (x y : v) :
    simple_val_rel vr ∧ vr x y →
    match y with
    | .Conv stmp ys => ∃ xs, x = .Conv stmp xs ∧ list.LIST_REL vr xs ys
    | .Vectorv ys => ∃ xs, x = .Vectorv xs ∧ list.LIST_REL vr xs ys
    | .Closure _ _ _ | .Recclosure _ _ _ => is_clos x
    | .Env _ n => ∃ envx, x = .Env envx n
    | gv => x = gv := by sorry

/- HOL4: ctor_same_type x x -/
theorem ctor_same_type_refl (x : Option stamp) : ctor_same_type x x := by sorry

/- HOL4: (∀x y.
  do_eq x y = Eq_val T ⇒
  do_eq y x = Eq_val T) ∧
  (∀xs ys.
  do_eq_list xs ys = Eq_val T ⇒
  do_eq_list ys xs = Eq_val T) -/
theorem do_eq_sym :
    (∀ x y, do_eq x y = .Eq_val true → do_eq y x = .Eq_val true) ∧
    (∀ xs ys, do_eq_list xs ys = .Eq_val true → do_eq_list ys xs = .Eq_val true) := by sorry

/- HOL4: (∀x y z.
  do_eq x y = Eq_val T ∧
  do_eq y z = Eq_val T ⇒
  do_eq x z = Eq_val T) ∧
  (∀xs ys zs.
  do_eq_list xs ys = Eq_val T ∧
  do_eq_list ys zs = Eq_val T ⇒
  do_eq_list xs zs = Eq_val T) -/
theorem do_eq_trans :
    (∀ x y z, do_eq x y = .Eq_val true ∧ do_eq y z = .Eq_val true → do_eq x z = .Eq_val true) ∧
    (∀ xs ys zs, do_eq_list xs ys = .Eq_val true ∧ do_eq_list ys zs = .Eq_val true →
      do_eq_list xs zs = .Eq_val true) := by sorry

/- HOL4: simple_val_rel vr ⇒
  (∀x y.
    vr x y ⇒
    do_eq x y = do_eq y y) ∧
  (∀xs ys.
    LIST_REL vr xs ys ⇒
    do_eq_list xs ys = do_eq_list ys ys) -/
theorem simple_val_rel_do_eq (vr : v → v → Prop) :
    simple_val_rel vr →
    (∀ x y, vr x y → do_eq x y = do_eq y y) ∧
    (∀ xs ys, list.LIST_REL vr xs ys → do_eq_list xs ys = do_eq_list ys ys) := by sorry

/- HOL4: simple_val_rel vr ⇒
  (∀x y a b.
    vr x y ∧
    vr a b ⇒
    do_eq y b = do_eq x a) ∧
  (∀xs ys as bs.
    LIST_REL vr xs ys ∧
    LIST_REL vr as bs ⇒
    do_eq_list ys bs = do_eq_list xs as) -/
theorem simple_val_rel_do_eq_2 (vr : v → v → Prop) :
    simple_val_rel vr →
    (∀ x y a b, vr x y ∧ vr a b → do_eq y b = do_eq x a) ∧
    (∀ xs ys as' bs, list.LIST_REL vr xs ys ∧ list.LIST_REL vr as' bs →
      do_eq_list ys bs = do_eq_list xs as') := by sorry

/- HOL4: simple_val_rel vr ⇒
  ∀y x.
  vr x y ⇒
  v_to_char_list x = v_to_char_list y -/
theorem vr_v_to_char_list (vr : v → v → Prop) :
    simple_val_rel vr → ∀ y x, vr x y → v_to_char_list x = v_to_char_list y := by sorry

/- HOL4: simple_val_rel vr ⇒
  ∀ys xs.
  LIST_REL vr xs ys ⇒
  vs_to_string xs = vs_to_string ys -/
theorem LIST_REL_vr_vs_to_string (vr : v → v → Prop) :
    simple_val_rel vr → ∀ ys xs, list.LIST_REL vr xs ys → vs_to_string xs = vs_to_string ys := by sorry

/- HOL4: simple_val_rel vr ⇒
  ∀y x.
  vr x y ⇒
  OPTREL (LIST_REL vr) (v_to_list x) (v_to_list y) -/
theorem vr_v_to_list (vr : v → v → Prop) :
    simple_val_rel vr → ∀ y x, vr x y → option.OPTREL (list.LIST_REL vr) (v_to_list x) (v_to_list y) := by sorry

/- HOL4: LIST_REL R s t ⇒
  OPTREL R
  (store_lookup n s)
  (store_lookup n t) -/
theorem LIST_REL_OPTREL_store_lookup (R : store_v α → store_v β → Prop) :
    list.LIST_REL R s t → option.OPTREL R (store_lookup n s) (store_lookup n t) := by sorry

/- HOL4: LIST_REL R s t ⇒
  (store_lookup n t = NONE ⇒ store_lookup n s = NONE) ∧
  (store_lookup n t = SOME y ⇒
  ∃x. store_lookup n s = SOME x ∧ R x y) -/
theorem LIST_REL_store_lookup (R : store_v α → store_v β → Prop) :
    list.LIST_REL R s t →
    (store_lookup n t = none → store_lookup n s = none) ∧
    (store_lookup n t = some y → ∃ x, store_lookup n s = some x ∧ R x y) := by sorry

/- HOL4: (sv_rel R) x y ∧
  (sv_rel R) w z ⇒
  (store_v_same_type x w ⇔ store_v_same_type y z) -/
theorem sv_rel_store_v_same_type (R : α → β → Prop) :
    sv_rel R x y ∧ sv_rel R w z →
    (store_v_same_type x w ↔ store_v_same_type y z) := by sorry

/- HOL4: LIST_REL (sv_rel R) s t ∧
  sv_rel R z w ∧
  store_assign n w t = NONE ⇒
  store_assign n z s = NONE -/
theorem LIST_REL_store_assign_NONE (R : α → β → Prop) :
    list.LIST_REL (sv_rel R) s t ∧ sv_rel R z w ∧ store_assign n w t = none →
    store_assign n z s = none := by sorry

/- HOL4: LIST_REL (sv_rel R) s t ∧
  sv_rel R z w ∧
  store_assign n w t = SOME y ⇒
  ∃x. store_assign n z s = SOME x ∧ LIST_REL (sv_rel R) x y -/
theorem LIST_REL_store_assign_SOME (R : α → β → Prop) :
    list.LIST_REL (sv_rel R) s t ∧ sv_rel R z w ∧ store_assign n w t = some y →
    ∃ x, store_assign n z s = some x ∧ list.LIST_REL (sv_rel R) x y := by sorry

/- HOL4: LIST_REL (sv_rel R) sa sb ∧ sv_rel R z w ⇒
  (store_assign n z sa = NONE ⇔ store_assign n w sb = NONE) ∧
  (∀sb2. store_assign n w sb = SOME sb2 ⇒
     ∃sa2. store_assign n z sa = SOME sa2 ∧ LIST_REL (sv_rel R) sa2 sb2) -/
theorem store_assign_sv_rel (R : α → β → Prop) :
    list.LIST_REL (sv_rel R) sa sb ∧ sv_rel R z w →
    (store_assign n z sa = none ↔ store_assign n w sb = none) ∧
    (∀ sb2, store_assign n w sb = some sb2 →
      ∃ sa2, store_assign n z sa = some sa2 ∧ list.LIST_REL (sv_rel R) sa2 sb2) := by sorry

/- HOL4: LIST_REL (sv_rel R) sa sb ∧ R x y ∧ store_assign n (Refv y) sb = NONE ⇒
  store_assign n (Refv x) sa = NONE -/
theorem store_assign_NONE_Refv (R : α → β → Prop) :
    list.LIST_REL (sv_rel R) sa sb ∧ R x y ∧ store_assign n (.Refv y) sb = none →
    store_assign n (.Refv x) sa = none := by sorry

/- HOL4: LIST_REL (sv_rel R) sa sb ∧ store_assign n (W8array w) sb = NONE ⇒
  store_assign n (W8array w) sa = NONE -/
theorem store_assign_NONE_W8 (R : α → β → Prop) :
    list.LIST_REL (sv_rel R) sa sb ∧ store_assign n (.W8array w) sb = none →
    store_assign n (.W8array w) sa = none := by sorry

/- HOL4: LIST_REL (sv_rel R) sa sb ∧ LIST_REL R xs ys ∧
  store_assign n (Varray ys) sb = NONE ⇒
  store_assign n (Varray xs) sa = NONE -/
theorem store_assign_NONE_Varray (R : α → β → Prop) :
    list.LIST_REL (sv_rel R) sa sb ∧ list.LIST_REL R xs ys ∧ store_assign n (.Varray ys) sb = none →
    store_assign n (.Varray xs) sa = none := by sorry

/- HOL4: LIST_REL (sv_rel R) sa sb ∧ R v w ⇒
  (store_assign n (Thunk m v) sa = NONE ⇔ store_assign n (Thunk m w) sb = NONE) -/
theorem store_assign_Thunk_NONE (R : α → β → Prop) (x : α) (w : β) :
    list.LIST_REL (sv_rel R) sa sb ∧ R x w →
    (store_assign n (.Thunk m x) sa = none ↔ store_assign n (.Thunk m w) sb = none) := by sorry

/- HOL4: LIST_REL (sv_rel R) sa sb ∧ R v w ∧ store_assign n (Thunk m w) sb = SOME sb2 ⇒
  ∃sa2. store_assign n (Thunk m v) sa = SOME sa2 ∧ LIST_REL (sv_rel R) sa2 sb2 -/
theorem store_assign_Thunk_SOME (R : α → β → Prop) (x : α) (w : β) :
    list.LIST_REL (sv_rel R) sa sb ∧ R x w ∧ store_assign n (.Thunk m w) sb = some sb2 →
    ∃ sa2, store_assign n (.Thunk m x) sa = some sa2 ∧ list.LIST_REL (sv_rel R) sa2 sb2 := by sorry

/- HOL4: simple_val_rel vr ⇒
  (∀x l. vr x (Litv l) ⇔ x = Litv l) ∧
  (∀x b n. vr x (Loc b n) ⇔ x = Loc b n) ∧
  (∀x stmp ys. vr x (Conv stmp ys) ⇔ ∃xs. x = Conv stmp xs ∧ LIST_REL vr xs ys) ∧
  (∀x ys. vr x (Vectorv ys) ⇔ ∃xs. x = Vectorv xs ∧ LIST_REL vr xs ys) ∧
  (∀x e n b. vr x (Closure e n b) ⇔ is_clos x) ∧
  (∀x e f n. vr x (Recclosure e f n) ⇔ is_clos x) ∧
  (∀x e id. vr x (Env e id) ⇔ ∃envx. x = Env envx id) -/
theorem simple_val_rel_cases (vr : v → v → Prop) :
    simple_val_rel vr →
    (∀ x l, vr x (.Litv l) ↔ x = .Litv l) ∧
    (∀ x b n, vr x (.Loc b n) ↔ x = .Loc b n) ∧
    (∀ x stmp ys, vr x (.Conv stmp ys) ↔ ∃ xs, x = .Conv stmp xs ∧ list.LIST_REL vr xs ys) ∧
    (∀ x ys, vr x (.Vectorv ys) ↔ ∃ xs, x = .Vectorv xs ∧ list.LIST_REL vr xs ys) ∧
    (∀ x e n b, vr x (.Closure e n b) ↔ is_clos x) ∧
    (∀ x e f n, vr x (.Recclosure e f n) ↔ is_clos x) ∧
    (∀ x e n, vr x (.Env e n) ↔ ∃ envx, x = .Env envx n) := by sorry

/- HOL4: simple_val_rel vr ∧ vr x y ∧ check_type ty y ⇒ x = y -/
theorem simple_val_rel_check_type (vr : v → v → Prop) :
    simple_val_rel vr ∧ vr x y ∧ check_type ty y → x = y := by sorry

/- HOL4: simple_val_rel vr ∧ vr x y ⇒ (check_type ty x ⇔ check_type ty y) -/
theorem simple_val_rel_check_type_iff (vr : v → v → Prop) :
    simple_val_rel vr ∧ vr x y → (check_type ty x ↔ check_type ty y) := by sorry

/- HOL4: simple_val_rel vr ∧ vr x y ⇒ (x = Boolv b ⇔ y = Boolv b) -/
theorem simple_val_rel_Boolv (vr : v → v → Prop) :
    simple_val_rel vr ∧ vr x y → (x = Boolv b ↔ y = Boolv b) := by sorry

/- HOL4: simple_val_rel vr ∧ vr x y ⇒ x = y ∨ (¬check_type ty x ∧ ¬check_type ty y) -/
theorem simple_val_rel_check_type_split (vr : v → v → Prop) :
    simple_val_rel vr ∧ vr x y → x = y ∨ (¬ check_type ty x ∧ ¬ check_type ty y) := by sorry

/- HOL4: simple_val_rel vr ⇒
  ∀xs ys. LIST_REL vr xs ys ∧ EVERY (check_type ty) ys ⇒ xs = ys -/
theorem LIST_REL_check_type (vr : v → v → Prop) :
    simple_val_rel vr → ∀ xs ys, list.LIST_REL vr xs ys ∧ list.EVERY (check_type ty) ys → xs = ys := by sorry

/- HOL4: simple_val_rel vr ⇒
  ∀xs ys. LIST_REL vr xs ys ⇒
    (EVERY (check_type ty) xs ⇔ EVERY (check_type ty) ys) -/
theorem LIST_REL_EVERY_check_type (vr : v → v → Prop) :
    simple_val_rel vr → ∀ xs ys, list.LIST_REL vr xs ys →
    (list.EVERY (check_type ty) xs ↔ list.EVERY (check_type ty) ys) := by sorry

/- HOL4: simple_val_rel vr ∧ vr x y ⇒ dest_Litv x = dest_Litv y -/
theorem simple_val_rel_dest_Litv (vr : v → v → Prop) :
    simple_val_rel vr ∧ vr x y → dest_Litv x = dest_Litv y := by sorry

/- HOL4: simple_val_rel vr ∧ vr x y ∧ vr a b ⇒
  do_test tst ty y b = do_test tst ty x a -/
theorem simple_val_rel_do_test (vr : v → v → Prop) :
    simple_val_rel vr ∧ vr x y ∧ vr a b → do_test tst ty y b = do_test tst ty x a := by sorry

/- HOL4: simple_val_rel vr ∧ vr x y ∧ v_to_list y = NONE ⇒ v_to_list x = NONE -/
theorem vr_v_to_list_NONE (vr : v → v → Prop) :
    simple_val_rel vr ∧ vr x y ∧ v_to_list y = none → v_to_list x = none := by sorry

/- HOL4: simple_val_rel vr ∧ vr x y ∧ v_to_list y = SOME l ⇒
  ∃xl. v_to_list x = SOME xl ∧ LIST_REL vr xl l -/
theorem vr_v_to_list_SOME (vr : v → v → Prop) :
    simple_val_rel vr ∧ vr x y ∧ v_to_list y = some l →
    ∃ xl, v_to_list x = some xl ∧ list.LIST_REL vr xl l := by sorry

/- HOL4: simple_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ vr v w ⇒
  (bad_thunk_update m v s ⇔ bad_thunk_update m w t) -/
theorem simple_val_rel_bad_thunk_update (vr : v → v → Prop) (x w : v) :
    simple_val_rel vr ∧ list.LIST_REL (sv_rel vr) s t ∧ vr x w →
    (bad_thunk_update m x s ↔ bad_thunk_update m w t) := by sorry

/- HOL4: simple_val_rel vr ∧ LIST_REL (sv_rel vr) sa sb ∧ LIST_REL vr xs ys ⇒
  (thunk_op (sb,ffi) th_op ys =
     (NONE:((v store_v list # 'ffi ffi_state) # (v,v) result) option) ⇒
   thunk_op (sa,ffi) th_op xs = NONE) ∧
  (∀sb2 ffi2 rb. thunk_op (sb,ffi) th_op ys = SOME ((sb2,ffi2),rb) ⇒
     ∃sa2 ra. thunk_op (sa,ffi) th_op xs = SOME ((sa2,ffi2),ra) ∧
              LIST_REL (sv_rel vr) sa2 sb2 ∧ result_rel vr vr ra rb) -/
theorem simple_val_rel_thunk_op [Nonempty ε] (vr : v → v → Prop) (f : ffi.ffi_state σ) :
    let liftError (r : store_ffi v σ × result v v) : store_ffi v σ × result v ε :=
      (r.1, map_result _root_.id (fun _ => bool.ARB) r.2)
    simple_val_rel vr ∧ list.LIST_REL (sv_rel vr) sa sb ∧ list.LIST_REL vr xs ys →
    ((thunk_op (sb, f) th_op ys).map liftError = none →
      (thunk_op (sa, f) th_op xs).map liftError = none) ∧
    (∀ sb2 ffi2 rb, thunk_op (sb, f) th_op ys = some ((sb2, ffi2), rb) →
      ∃ sa2 ra, thunk_op (sa, f) th_op xs = some ((sa2, ffi2), ra) ∧
      list.LIST_REL (sv_rel vr) sa2 sb2 ∧ result_rel vr vr ra rb) := by sorry

/- HOL4: simple_val_rel vr ∧ LIST_REL (sv_rel vr) sa sb ∧ LIST_REL vr xs ys ⇒
  thunk_op (sb,ffi) th_op ys = NONE ⇒
  thunk_op (sa,ffi) th_op xs = NONE -/
theorem simple_val_rel_thunk_op_NONE [Nonempty ε] (vr : v → v → Prop) (f : ffi.ffi_state σ) :
    let liftError (r : store_ffi v σ × result v v) : store_ffi v σ × result v ε :=
      (r.1, map_result _root_.id (fun _ => bool.ARB) r.2)
    simple_val_rel vr ∧ list.LIST_REL (sv_rel vr) sa sb ∧ list.LIST_REL vr xs ys →
    (thunk_op (sb, f) th_op ys).map liftError = none →
    (thunk_op (sa, f) th_op xs).map liftError = none := by sorry

/- HOL4: simple_val_rel vr ∧ LIST_REL (sv_rel vr) sa sb ∧ LIST_REL vr xs ys ⇒
  ∀sb2 ffi2 rb.
    thunk_op (sb,ffi) th_op ys = SOME ((sb2,ffi2),rb) ⇒
    ∃sa2 ra. thunk_op (sa,ffi) th_op xs = SOME ((sa2,ffi2),ra) ∧ LIST_REL (sv_rel vr) sa2 sb2 ∧ result_rel vr vr ra rb -/
theorem simple_val_rel_thunk_op_SOME (vr : v → v → Prop) (f : ffi.ffi_state σ) :
    simple_val_rel vr ∧ list.LIST_REL (sv_rel vr) sa sb ∧ list.LIST_REL vr xs ys →
    ∀ sb2 ffi2 rb, thunk_op (sb, f) th_op ys = some ((sb2, ffi2), rb) →
    ∃ sa2 ra, thunk_op (sa, f) th_op xs = some ((sa2, ffi2), ra) ∧
    list.LIST_REL (sv_rel vr) sa2 sb2 ∧ result_rel vr vr ra rb := by sorry

/- HOL4: simple_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ vr v w ⇒
  index_witness_length s v = index_witness_length t w -/
theorem simple_val_rel_index_witness_length (vr : v → v → Prop) (x w : v) :
    simple_val_rel vr ∧ list.LIST_REL (sv_rel vr) s t ∧ vr x w →
    index_witness_length s x = index_witness_length t w := by sorry

/- HOL4: simple_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ LIST_REL vr xs ys ⇒
  unsafe_index_bound s xs = unsafe_index_bound t ys -/
theorem simple_val_rel_unsafe_index_bound (vr : v → v → Prop) :
    simple_val_rel vr ∧ list.LIST_REL (sv_rel vr) s t ∧ list.LIST_REL vr xs ys →
    unsafe_index_bound s xs = unsafe_index_bound t ys := by sorry

/- HOL4: simple_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ LIST_REL vr xs ys ⇒
  do_unsafe_index_arith s arith xs = do_unsafe_index_arith t arith ys ∧
  do_unsafe_index_test s test xs = do_unsafe_index_test t test ys -/
theorem simple_val_rel_unsafe_index_ops (vr : v → v → Prop) (arith : ast.arith) (test : ast.test) :
    simple_val_rel vr ∧ list.LIST_REL (sv_rel vr) s t ∧ list.LIST_REL vr xs ys →
    do_unsafe_index_arith s arith xs = do_unsafe_index_arith t arith ys ∧
    do_unsafe_index_test s test xs = do_unsafe_index_test t test ys := by sorry

/- HOL4: simple_val_rel vr ⇒
  (∀v w v' w'. vr v' v ∧ vr w' w ⇒ do_compare v w = do_compare v' w') ∧
  (∀vs ws vs' ws'. LIST_REL vr vs' vs ∧ LIST_REL vr ws' ws ⇒
    do_compare_list vs ws = do_compare_list vs' ws') -/
theorem simple_val_rel_do_compare (vr : v → v → Prop) :
    simple_val_rel vr →
    (∀ x w x' w', vr x' x ∧ vr w' w → do_compare x w = do_compare x' w') ∧
    (∀ vs ws vs' ws', list.LIST_REL vr vs' vs ∧ list.LIST_REL vr ws' ws →
      do_compare_list vs ws = do_compare_list vs' ws') := by sorry

/- HOL4: simple_val_rel vr ∧
  LIST_REL (sv_rel vr) s t ∧
  LIST_REL vr xs ys ∧
  do_app (t,ffi) op ys = NONE ⇒
  do_app (s,ffi) op xs = NONE -/
theorem simple_val_rel_do_app_rev_NONE (vr : v → v → Prop) (f : ffi.ffi_state σ) (op : ast.op) :
    simple_val_rel vr ∧ list.LIST_REL (sv_rel vr) s t ∧ list.LIST_REL vr xs ys ∧
    do_app (t, f) op ys = none → do_app (s, f) op xs = none := by sorry

/- HOL4: simple_val_rel vr ⇒
  (∀x y.
    vr (Litv x) (Litv y) ⇔ x = y) ∧
  (∀b1 x b2 y.
    vr (Loc b1 x) (Loc b2 y) ⇔ b1 = b2 ∧ x = y) ∧
  (∀a b x y.
    vr (Conv a b) (Conv x y) ⇔ a = x ∧ LIST_REL vr b y) ∧
  (∀x y.
    vr (Boolv x) (Boolv y) ⇔ x = y) ∧
  (∀x y.
    vr (Vectorv x) (Vectorv y) ⇔ LIST_REL vr x y) -/
theorem simple_val_rel_rewrites (vr : v → v → Prop) :
    simple_val_rel vr →
    (∀ x y, vr (.Litv x) (.Litv y) ↔ x = y) ∧
    (∀ b1 x b2 y, vr (.Loc b1 x) (.Loc b2 y) ↔ b1 = b2 ∧ x = y) ∧
    (∀ a b x y, vr (.Conv a b) (.Conv x y) ↔ a = x ∧ list.LIST_REL vr b y) ∧
    (∀ x y, vr (Boolv x) (Boolv y) ↔ x = y) ∧
    (∀ x y, vr (.Vectorv x) (.Vectorv y) ↔ list.LIST_REL vr x y) := by sorry

/- HOL4: simple_val_rel vr ⇒
  ∀x y.
  vr (list_to_v x) (list_to_v y) ⇔ LIST_REL vr x y -/
theorem simple_val_rel_list_to_v (vr : v → v → Prop) :
    simple_val_rel vr → ∀ x y, vr (list_to_v x) (list_to_v y) ↔ list.LIST_REL vr x y := by sorry

/- HOL4: result_rel R1 R2 r (Rval v) = ∃v'. (r = Rval v') ∧ R1 v' v -/
theorem result_rel_Rval2 (R1 : α → γ → Prop) (R2 : β → δ → Prop) (r : result α β) (x : γ) :
    result_rel R1 R2 r (.Rval x) ↔ ∃ x', r = .Rval x' ∧ R1 x' x := by sorry

/- HOL4: LIST_REL (sv_rel R) sa sb ∧ R x y ∧ store_assign n (Refv y) sb = SOME sb2 ⇒
  ∃sa2. store_assign n (Refv x) sa = SOME sa2 ∧ LIST_REL (sv_rel R) sa2 sb2 -/
theorem store_assign_SOME_Refv (R : α → β → Prop) :
    list.LIST_REL (sv_rel R) sa sb ∧ R x y ∧ store_assign n (.Refv y) sb = some sb2 →
    ∃ sa2, store_assign n (.Refv x) sa = some sa2 ∧ list.LIST_REL (sv_rel R) sa2 sb2 := by sorry

/- HOL4: LIST_REL (sv_rel R) sa sb ∧ store_assign n (W8array w) sb = SOME sb2 ⇒
  ∃sa2. store_assign n (W8array w) sa = SOME sa2 ∧ LIST_REL (sv_rel R) sa2 sb2 -/
theorem store_assign_SOME_W8 (R : α → β → Prop) :
    list.LIST_REL (sv_rel R) sa sb ∧ store_assign n (.W8array w) sb = some sb2 →
    ∃ sa2, store_assign n (.W8array w) sa = some sa2 ∧ list.LIST_REL (sv_rel R) sa2 sb2 := by sorry

/- HOL4: LIST_REL (sv_rel R) sa sb ∧ LIST_REL R xs ys ∧
  store_assign n (Varray ys) sb = SOME sb2 ⇒
  ∃sa2. store_assign n (Varray xs) sa = SOME sa2 ∧ LIST_REL (sv_rel R) sa2 sb2 -/
theorem store_assign_SOME_Varray (R : α → β → Prop) :
    list.LIST_REL (sv_rel R) sa sb ∧ list.LIST_REL R xs ys ∧ store_assign n (.Varray ys) sb = some sb2 →
    ∃ sa2, store_assign n (.Varray xs) sa = some sa2 ∧ list.LIST_REL (sv_rel R) sa2 sb2 := by sorry

/- HOL4: LIST_REL (sv_rel R) sa sb ∧ LIST_REL R xs ys ∧ R x y ∧
  store_assign n (Varray (LUPDATE y k ys)) sb = SOME sb2 ⇒
  ∃sa2. store_assign n (Varray (LUPDATE x k xs)) sa = SOME sa2 ∧
        LIST_REL (sv_rel R) sa2 sb2 -/
theorem store_assign_SOME_Varray_LUPDATE (R : α → β → Prop) :
    list.LIST_REL (sv_rel R) sa sb ∧ list.LIST_REL R xs ys ∧ R x y ∧
    store_assign n (.Varray (list.LUPDATE y k ys)) sb = some sb2 →
    ∃ sa2, store_assign n (.Varray (list.LUPDATE x k xs)) sa = some sa2 ∧
      list.LIST_REL (sv_rel R) sa2 sb2 := by sorry

/- HOL4: simple_val_rel vr ∧ check_type ty v ⇒ vr v v -/
theorem simple_val_rel_check_type_refl (vr : v → v → Prop) (x : v) :
    simple_val_rel vr ∧ check_type ty x → vr x x := by sorry

/- HOL4: do_arith a ty vs = SOME (INL exn) ⇒ exn = div_exn_v ∨ exn = chr_exn_v -/
theorem do_arith_INL :
    do_arith a ty vs = some (.inl exn) → exn = div_exn_v ∨ exn = chr_exn_v := by sorry

/- HOL4: do_conversion v ty1 ty2 = SOME (INL exn) ⇒ exn = div_exn_v ∨ exn = chr_exn_v -/
theorem do_conversion_INL :
    do_conversion x ty1 ty2 = some (.inl exn) → exn = div_exn_v ∨ exn = chr_exn_v := by sorry

/- HOL4: simple_val_rel vr ∧
  LIST_REL (sv_rel vr) s t ∧
  LIST_REL vr xs ys ∧
  do_app (t,ffi) op ys = SOME((t',ffi'),tres) ⇒
  ∃s' sres.
    do_app (s,ffi) op xs = SOME((s',ffi'),sres) ∧
    LIST_REL (sv_rel vr) s' t' ∧
    result_rel vr vr sres tres -/
theorem simple_val_rel_do_app_rev_SOME (vr : v → v → Prop) (f f' : ffi.ffi_state σ) (op : ast.op) :
    simple_val_rel vr ∧ list.LIST_REL (sv_rel vr) s t ∧ list.LIST_REL vr xs ys ∧
    do_app (t, f) op ys = some ((t', f'), tres) →
    ∃ s' sres, do_app (s, f) op xs = some ((s', f'), sres) ∧
      list.LIST_REL (sv_rel vr) s' t' ∧ result_rel vr vr sres tres := by sorry

/- HOL4: LIST_REL (sv_rel R) s t ∧ store_lookup n s = SOME x ⇒
  ∃y. store_lookup n t = SOME y ∧ sv_rel R x y -/
theorem LIST_REL_sv_rel_store_lookup (R : α → β → Prop) :
    list.LIST_REL (sv_rel R) s t ∧ store_lookup n s = some x →
    ∃ y, store_lookup n t = some y ∧ sv_rel R x y := by sorry

/- HOL4: LIST_REL (sv_rel R) s t ∧ sv_rel R x y ∧ store_assign n x s = SOME s1 ⇒
  ∃t1. store_assign n y t = SOME t1 ∧ LIST_REL (sv_rel R) s1 t1 -/
theorem LIST_REL_sv_rel_store_assign (R : α → β → Prop) :
    list.LIST_REL (sv_rel R) s t ∧ sv_rel R x y ∧ store_assign n x s = some s1 →
    ∃ t1, store_assign n y t = some t1 ∧ list.LIST_REL (sv_rel R) s1 t1 := by sorry

/- HOL4: shape_val_rel vr ∧ vr x y ⇒
  case x of
  | Closure _ _ _ => is_clos y
  | Recclosure _ _ _ => is_clos y
  | Env _ id => ∃env. y = Env env id
  | Conv stmp xs => ∃ys. y = Conv stmp ys ∧ LIST_REL vr xs ys
  | Vectorv xs => ∃ys. y = Vectorv ys ∧ LIST_REL vr xs ys
  | _ => y = x -/
theorem shape_val_rel_cases (vr : v → v → Prop) (x y : v) :
    shape_val_rel vr ∧ vr x y →
    match x with
    | .Closure _ _ _ | .Recclosure _ _ _ => is_clos y
    | .Env _ n => ∃ env, y = .Env env n
    | .Conv stmp xs => ∃ ys, y = .Conv stmp ys ∧ list.LIST_REL vr xs ys
    | .Vectorv xs => ∃ ys, y = .Vectorv ys ∧ list.LIST_REL vr xs ys
    | _ => y = x := by sorry

/- HOL4: shape_val_rel vr ∧ vr v v' ∧ check_type ty v ⇒ v' = v -/
theorem shape_val_rel_check_type (vr : v → v → Prop) (x x' : v) :
    shape_val_rel vr ∧ vr x x' ∧ check_type ty x → x' = x := by sorry

/- HOL4: shape_val_rel vr ∧ check_type ty v ⇒ vr v v -/
theorem shape_val_rel_check_type_refl (vr : v → v → Prop) (x : v) :
    shape_val_rel vr ∧ check_type ty x → vr x x := by sorry

/- HOL4: shape_val_rel vr ⇒
  ∀vs vs'. LIST_REL vr vs vs' ∧ EVERY (check_type ty) vs ⇒ vs' = vs -/
theorem shape_val_rel_EVERY_check_type (vr : v → v → Prop) :
    shape_val_rel vr → ∀ vs vs', list.LIST_REL vr vs vs' ∧ list.EVERY (check_type ty) vs → vs' = vs := by sorry

/- HOL4: shape_val_rel vr ⇒
  (∀v w v' w'. vr v v' ∧ vr w w' ⇒ do_eq v' w' = do_eq v w) ∧
  (∀vs ws vs' ws'. LIST_REL vr vs vs' ∧ LIST_REL vr ws ws' ⇒
     do_eq_list vs' ws' = do_eq_list vs ws) -/
theorem shape_val_rel_do_eq (vr : v → v → Prop) :
    shape_val_rel vr →
    (∀ x w x' w', vr x x' ∧ vr w w' → do_eq x' w' = do_eq x w) ∧
    (∀ vs ws vs' ws', list.LIST_REL vr vs vs' ∧ list.LIST_REL vr ws ws' →
      do_eq_list vs' ws' = do_eq_list vs ws) := by sorry

/- HOL4: shape_val_rel vr ∧ vr v v' ∧ vr w w' ⇒ do_eq v' w' = do_eq v w -/
theorem shape_val_rel_do_eq_eq (vr : v → v → Prop) (x w x' w' : v) :
    shape_val_rel vr ∧ vr x x' ∧ vr w w' → do_eq x' w' = do_eq x w := by sorry

/- HOL4: shape_val_rel vr ⇒
  (∀v w v' w'. vr v v' ∧ vr w w' ⇒ do_compare v' w' = do_compare v w) ∧
  (∀vs ws vs' ws'. LIST_REL vr vs vs' ∧ LIST_REL vr ws ws' ⇒
    do_compare_list vs' ws' = do_compare_list vs ws) -/
theorem shape_val_rel_do_compare (vr : v → v → Prop) :
    shape_val_rel vr →
    (∀ x w x' w', vr x x' ∧ vr w w' → do_compare x' w' = do_compare x w) ∧
    (∀ vs ws vs' ws', list.LIST_REL vr vs vs' ∧ list.LIST_REL vr ws ws' →
      do_compare_list vs' ws' = do_compare_list vs ws) := by sorry

/- HOL4: shape_val_rel vr ∧ vr v v' ∧ vr w w' ∧ do_test t ty v w = Eq_val b ⇒
  do_test t ty v' w' = Eq_val b -/
theorem shape_val_rel_do_test (vr : v → v → Prop) (x w x' w' : v) :
    shape_val_rel vr ∧ vr x x' ∧ vr w w' ∧ do_test t ty x w = .Eq_val b →
    do_test t ty x' w' = .Eq_val b := by sorry

/- HOL4: shape_val_rel vr ⇒
  ∀v vs v'. v_to_list v = SOME vs ∧ vr v v' ⇒
    ∃vs'. v_to_list v' = SOME vs' ∧ LIST_REL vr vs vs' -/
theorem shape_val_rel_v_to_list (vr : v → v → Prop) :
    shape_val_rel vr → ∀ x vs x', v_to_list x = some vs ∧ vr x x' →
    ∃ vs', v_to_list x' = some vs' ∧ list.LIST_REL vr vs vs' := by sorry

/- HOL4: shape_val_rel vr ⇒
  ∀v cs v'. v_to_char_list v = SOME cs ∧ vr v v' ⇒ v_to_char_list v' = SOME cs -/
theorem shape_val_rel_v_to_char_list (vr : v → v → Prop) :
    shape_val_rel vr → ∀ x cs x', v_to_char_list x = some cs ∧ vr x x' →
    v_to_char_list x' = some cs := by sorry

/- HOL4: shape_val_rel vr ⇒
  ∀vs str vs'. vs_to_string vs = SOME str ∧ LIST_REL vr vs vs' ⇒
    vs_to_string vs' = SOME str -/
theorem shape_val_rel_vs_to_string (vr : v → v → Prop) :
    shape_val_rel vr → ∀ vs str vs', vs_to_string vs = some str ∧ list.LIST_REL vr vs vs' →
    vs_to_string vs' = some str := by sorry

/- HOL4: shape_val_rel vr ⇒
  ∀xs ys. LIST_REL vr xs ys ⇒ vr (list_to_v xs) (list_to_v ys) -/
theorem shape_val_rel_list_to_v (vr : v → v → Prop) :
    shape_val_rel vr → ∀ xs ys, list.LIST_REL vr xs ys → vr (list_to_v xs) (list_to_v ys) := by sorry

/- HOL4: shape_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ vr v v' ⇒
  (bad_thunk_update m v' t ⇔ bad_thunk_update m v s) -/
theorem shape_val_rel_bad_thunk_update (vr : v → v → Prop) (x x' : v) :
    shape_val_rel vr ∧ list.LIST_REL (sv_rel vr) s t ∧ vr x x' →
    (bad_thunk_update m x' t ↔ bad_thunk_update m x s) := by sorry

/- HOL4: shape_val_rel vr ∧ LIST_REL (sv_rel vr) refs refs' ∧ LIST_REL vr vs vs' ∧
  thunk_op (refs,ffi) th_op vs = SOME ((refs1,ffi1),r) ⇒
  ∃refs1' r'.
    thunk_op (refs',ffi) th_op vs' = SOME ((refs1',ffi1),r') ∧
    LIST_REL (sv_rel vr) refs1 refs1' ∧ result_rel vr vr r r' -/
theorem shape_val_rel_thunk_op (vr : v → v → Prop) (f f1 : ffi.ffi_state σ) :
    shape_val_rel vr ∧ list.LIST_REL (sv_rel vr) refs refs' ∧ list.LIST_REL vr vs vs' ∧
    thunk_op (refs, f) th_op vs = some ((refs1, f1), r) →
    ∃ refs1' r', thunk_op (refs', f) th_op vs' = some ((refs1', f1), r') ∧
    list.LIST_REL (sv_rel vr) refs1 refs1' ∧ result_rel vr vr r r' := by sorry

/- HOL4: shape_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ vr v w ⇒
  index_witness_length s v = index_witness_length t w -/
theorem shape_val_rel_index_witness_length (vr : v → v → Prop) (x w : v) :
    shape_val_rel vr ∧ list.LIST_REL (sv_rel vr) s t ∧ vr x w →
    index_witness_length s x = index_witness_length t w := by sorry

/- HOL4: shape_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ LIST_REL vr xs ys ⇒
  unsafe_index_bound s xs = unsafe_index_bound t ys -/
theorem shape_val_rel_unsafe_index_bound (vr : v → v → Prop) :
    shape_val_rel vr ∧ list.LIST_REL (sv_rel vr) s t ∧ list.LIST_REL vr xs ys →
    unsafe_index_bound s xs = unsafe_index_bound t ys := by sorry

/- HOL4: shape_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ LIST_REL vr xs ys ⇒
  do_unsafe_index_arith s arith xs = do_unsafe_index_arith t arith ys ∧
  do_unsafe_index_test s test xs = do_unsafe_index_test t test ys -/
theorem shape_val_rel_unsafe_index_ops (vr : v → v → Prop) (arith : ast.arith) (test : ast.test) :
    shape_val_rel vr ∧ list.LIST_REL (sv_rel vr) s t ∧ list.LIST_REL vr xs ys →
    do_unsafe_index_arith s arith xs = do_unsafe_index_arith t arith ys ∧
    do_unsafe_index_test s test xs = do_unsafe_index_test t test ys := by sorry

/- HOL4: shape_val_rel vr ∧
  LIST_REL (sv_rel vr) refs refs' ∧ LIST_REL vr vs vs' ∧
  do_app (refs,ffi) op vs = SOME ((refs1,ffi1),r) ⇒
  ∃refs1' r'.
    do_app (refs',ffi) op vs' = SOME ((refs1',ffi1),r') ∧
    LIST_REL (sv_rel vr) refs1 refs1' ∧ result_rel vr vr r r' -/
theorem shape_val_rel_do_app (vr : v → v → Prop) (f f1 : ffi.ffi_state σ) (op : ast.op) :
    shape_val_rel vr ∧ list.LIST_REL (sv_rel vr) refs refs' ∧ list.LIST_REL vr vs vs' ∧
    do_app (refs, f) op vs = some ((refs1, f1), r) →
    ∃ refs1' r', do_app (refs', f) op vs' = some ((refs1', f1), r') ∧
    list.LIST_REL (sv_rel vr) refs1 refs1' ∧ result_rel vr vr r r' := by sorry

/- HOL4: ∀funs name arg body.
    ALL_DISTINCT (MAP FST funs) ⇒
    (find_recfun name funs = SOME (arg,body) ⇔ MEM (name,arg,body) funs) -/
theorem find_recfun_mem (funs : List (varN × α × β)) (name : varN) (arg : α) (body : β) :
    (funs.map Prod.fst).Nodup →
    (find_recfun name funs = some (arg, body) ↔ (name, arg, body) ∈ funs) := by sorry

/- HOL4: ∀funs name. IS_SOME (find_recfun name funs) ⇔ MEM name (MAP FST funs) -/
theorem find_recfun_defined (funs : List (varN × α × β)) (name : varN) :
    (find_recfun name funs).isSome = true ↔ name ∈ funs.map Prod.fst := by sorry

/- HOL4: ∀bindings group env base id.
    nsLookup
      (FOLDR (λ(f,x,e) vs. nsBind f (Recclosure env group f) vs)
        base bindings) id =
    case id of
    | Short x => if MEM x (MAP FST bindings) then
                   SOME (Recclosure env group x)
                 else nsLookup base id
    | Long m x => nsLookup base id -/
theorem recursive_bindings_lookup (bindings : List (varN × α × β))
    (group : List (varN × varN × exp)) (env : sem_env v)
    (base : env_val) (n : id modN varN) :
    «namespace».nsLookup
      (bindings.foldr (fun (f, _, _) vs => «namespace».nsBind f (.Recclosure env group f) vs) base) n =
    match n with
    | .Short x => @ite _ (x ∈ bindings.map Prod.fst) (Classical.propDecidable _)
        (some (.Recclosure env group x)) («namespace».nsLookup base n)
    | .Long _ _ => «namespace».nsLookup base n := by sorry

/- HOL4: nsLookup (build_rec_env funs env base) id =
    case id of
    | Short x => if MEM x (MAP FST funs) then
                   SOME (Recclosure env funs x)
                 else nsLookup base id
    | Long m x => nsLookup base id -/
theorem nsLookup_build_rec_env (funs : List (varN × varN × exp)) (env : sem_env v)
    (base : env_val) (n : id modN varN) :
    «namespace».nsLookup (build_rec_env funs env base) n =
    match n with
    | .Short x => @ite _ (x ∈ funs.map Prod.fst) (Classical.propDecidable _)
        (some (.Recclosure env funs x)) («namespace».nsLookup base n)
    | .Long _ _ => «namespace».nsLookup base n := by sorry

/- HOL4: extend_dec_env
    <|v := build_rec_env funs env nsEmpty; c := nsEmpty|> env =
  env with v := build_rec_env funs env env.v -/
theorem extend_dec_env_build_rec_env (funs : List (varN × varN × exp)) (env : sem_env v) :
    extend_dec_env ⟨build_rec_env funs env «namespace».nsEmpty, «namespace».nsEmpty⟩ env =
    {env with v := build_rec_env funs env env.v} := by sorry

/- HOL4: extend_dec_env <|v := alist_to_ns [(x,v)]; c := nsEmpty|> env =
    env with v := nsBind x v env.v -/
theorem extend_dec_env_sing (x : varN) (u : v) (env : sem_env v) :
    extend_dec_env ⟨«namespace».alist_to_ns [(x, u)], «namespace».nsEmpty⟩ env =
    {env with v := «namespace».nsBind x u env.v} := by sorry

/- HOL4: build_rec_env funs env base =
  nsBindList (MAP (λ(f,x,e). (f,Recclosure env funs f)) funs) base -/
theorem build_rec_env_nsBindList (funs : List (varN × varN × exp)) (env : sem_env v) (base : env_val) :
    build_rec_env funs env base =
      «namespace».nsBindList (funs.map fun (f, _, _) => (f, .Recclosure env funs f)) base := by sorry

/- HOL4: build_rec_env funs env base =
  nsBindList (MAP (λname. (name,Recclosure env funs name)) (MAP FST funs)) base -/
theorem build_rec_env_nsBindList_names (funs : List (varN × varN × exp)) (env : sem_env v) (base : env_val) :
    build_rec_env funs env base =
      «namespace».nsBindList ((funs.map Prod.fst).map fun n => (n, .Recclosure env funs n)) base := by sorry

/- HOL4: LIST_REL (sv_rel R) refs refs' ∧
  sv_rel R v v' ⇒
  OPTREL (LIST_REL (sv_rel R))
    (store_assign loc v refs) (store_assign loc v' refs') -/
theorem store_assign_OPTREL_sv_rel (R : α → β → Prop) (x : store_v α) (x' : store_v β) :
    list.LIST_REL (sv_rel R) refs refs' ∧ sv_rel R x x' →
    option.OPTREL (list.LIST_REL (sv_rel R))
      (store_assign loc x refs) (store_assign loc x' refs') := by sorry

/- HOL4: index_in_bounds NONE (-(2 ** 30)) ∧
  index_in_bounds NONE (2 ** 30 - 1) ∧
  ¬index_in_bounds NONE (2 ** 30) ∧
  ¬index_in_bounds NONE (-(2 ** 30) - 1) -/
theorem default_index_bounds :
    index_in_bounds none (-(2 ^ 30)) ∧ index_in_bounds none (2 ^ 30 - 1) ∧
    ¬index_in_bounds none (2 ^ 30) ∧ ¬index_in_bounds none (-(2 ^ 30) - 1) := by sorry

/- HOL4: do_unsafe_index_arith [] Add
    [Litv (IntLit 256); Litv (IntLit 256);
     Vectorv [Litv (IntLit 0); Litv (IntLit 0)]] =
    SOME (INR (Litv (IntLit 512))) ∧
  do_unsafe_index_arith [] Add
    [Litv (IntLit 256); Litv (IntLit 257);
     Vectorv [Litv (IntLit 0); Litv (IntLit 0)]] = NONE ∧
  do_unsafe_index_arith [] Add
    [Litv (IntLit (2 ** 30 - 1)); Litv (IntLit 1)] = NONE -/
theorem witnessed_index_arith {α β γ : Type} :
    let run {δ : Type} (s : store δ) :=
      do_unsafe_index_arith (s.map (map_sv (fun _ => v.Conv none [])))
    run ([] : store α) .Add
      [.Litv (.IntLit 256), .Litv (.IntLit 256), .Vectorv [.Litv (.IntLit 0), .Litv (.IntLit 0)]] =
      some (.inr (.Litv (.IntLit 512))) ∧
    run ([] : store β) .Add
      [.Litv (.IntLit 256), .Litv (.IntLit 257), .Vectorv [.Litv (.IntLit 0), .Litv (.IntLit 0)]] = none ∧
    run ([] : store γ) .Add [.Litv (.IntLit (2 ^ 30 - 1)), .Litv (.IntLit 1)] = none := by sorry

/- HOL4: index_witness_length [Varray [Litv (IntLit 0)]] (Loc T 0) = SOME 256 ∧
  index_witness_length [W8array [0w:word8; 0w]] (Loc T 0) = SOME 64 -/
theorem index_witness_shapes {α : Type} :
    index_witness_length [.Varray [.Litv (.IntLit 0)]] (.Loc true 0) = some 256 ∧
    index_witness_length (([.W8array [0, 0]] : store α).map (map_sv (fun _ => v.Conv none [])))
      (.Loc true 0) = some 64 := by sorry

/- HOL4: do_unsafe_index_test [] (Compare Lt)
    [Litv (IntLit 1); Litv (IntLit 2)] = SOME T ∧
  do_unsafe_index_test [] Equal
    [Litv (IntLit 1); Litv (IntLit 2);
     Vectorv [Litv (IntLit 0)]] = SOME F -/
theorem witnessed_index_comparison {α β : Type} :
    let run {δ : Type} (s : store δ) :=
      do_unsafe_index_test (s.map (map_sv (fun _ => v.Conv none [])))
    run ([] : store α) (.Compare .Lt) [.Litv (.IntLit 1), .Litv (.IntLit 2)] = some true ∧
    run ([] : store β) .Equal [.Litv (.IntLit 1), .Litv (.IntLit 2), .Vectorv [.Litv (.IntLit 0)]] =
      some false := by sorry

/- HOL4: index_witness_length [] (Litv (StrLit (strlit "ab"))) = SOME 64 ∧
  do_unsafe_index_arith [] Add
    [Litv (IntLit 32); Litv (IntLit 32); Litv (StrLit (strlit "ab"))] =
    SOME (INR (Litv (IntLit 64))) ∧
  do_unsafe_index_arith [] Add
    [Litv (IntLit 32); Litv (IntLit 33); Litv (StrLit (strlit "ab"))] = NONE ∧
  do_unsafe_index_test [] (Compare Lt)
    [Litv (IntLit (-64)); Litv (IntLit 64); Litv (StrLit (strlit "ab"))] = SOME T ∧
  do_unsafe_index_test [] Equal
    [Litv (IntLit 0); Litv (IntLit 0); Litv (StrLit (strlit ""))] = SOME T -/
theorem string_index_witnesses {α β γ δ ε : Type} :
    let liftStore {ζ : Type} (s : store ζ) : store v :=
      s.map (map_sv (fun _ => v.Conv none []))
    index_witness_length (liftStore ([] : store α)) (.Litv (.StrLit (mlstring.ofString "ab"))) = some 64 ∧
    do_unsafe_index_arith (liftStore ([] : store β)) .Add
      [.Litv (.IntLit 32), .Litv (.IntLit 32), .Litv (.StrLit (mlstring.ofString "ab"))] =
      some (.inr (.Litv (.IntLit 64))) ∧
    do_unsafe_index_arith (liftStore ([] : store γ)) .Add
      [.Litv (.IntLit 32), .Litv (.IntLit 33), .Litv (.StrLit (mlstring.ofString "ab"))] = none ∧
    do_unsafe_index_test (liftStore ([] : store δ)) (.Compare .Lt)
      [.Litv (.IntLit (-64)), .Litv (.IntLit 64), .Litv (.StrLit (mlstring.ofString "ab"))] = some true ∧
    do_unsafe_index_test (liftStore ([] : store ε)) .Equal
      [.Litv (.IntLit 0), .Litv (.IntLit 0), .Litv (.StrLit (mlstring.ofString ""))] = some true := by sorry

/- HOL4: pmatch envC st (Pcon (SOME cn) ps) v ws ≠ Match_type_error ⇒
  con_arity envC cn = LENGTH ps -/
theorem pmatch_Pcon_con_arity :
    pmatch envC st (.Pcon (some cn) ps) x ws ≠ .Match_type_error → con_arity envC cn = ps.length := by sorry

end semanticPrimitivesProps
