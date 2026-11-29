import CakeML.Semantics.Proofs.TypeSound
open Classical
noncomputable section
namespace typeSound
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate namespaceProps semanticPrimitivesProps
  weakening typeSystem typeSysProps typeSoundInvariants
section
variable {φ : Type}

def _root_.Aux.EvalFrame (cm : ctMap) (S : tenv_store) (st : state φ) (env : sem_env v)
    (tenv : type_env) (E : tenv_val_exp) : Prop :=
  tenv_ok tenv ∧ tenv_val_exp_ok E ∧ good_ctMap cm ∧ num_tvs E = 0 ∧
  type_all_env cm S env {tenv with v := add_tenvE E tenv.v} ∧ type_s cm st.refs S

def _root_.Aux.EvalStep (cm : ctMap) (S S' : tenv_store) (st st' : state φ) : Prop :=
  type_s cm st'.refs S' ∧ store_type_extension S S' ∧
  st'.next_type_stamp = st.next_type_stamp ∧ st'.next_exn_stamp = st.next_exn_stamp

def _root_.Aux.EvalError (cm : ctMap) (S : tenv_store) : error_result v → Prop
  | Rraise x => type_v 0 cm S x Texn
  | Rabort Rtype_error => False
  | Rabort _ => True

def _root_.Aux.EvalValues (cm : ctMap) (S : tenv_store) (n : Nat) (ts : List t) : result (List v) v → Prop
  | Rval xs => LIST_REL (type_v n cm S) xs ts
  | Rerr er => Aux.EvalError cm S er

def _root_.Aux.EvalOutcome (cm : ctMap) (S : tenv_store) (st : state φ) (n : Nat) (ts : List t)
    (out : state φ × result (List v) v) : Prop :=
  ∃ S', Aux.EvalStep cm S S' st out.1 ∧ Aux.EvalValues cm S' n ts out.2

def _root_.Aux.ExpressionsSound (cm : ctMap) (st : state φ) (env : sem_env v) (es : List exp) : Prop :=
  ∀ {S tenv E n ts}, Aux.EvalFrame cm S st env tenv E →
    (n ≠ 0 → EVERY is_value es) → type_es tenv (bind_tvar n E) es ts →
    Aux.EvalOutcome cm S st n ts (evaluate st env es)

def _root_.Aux.MatchesSound (cm : ctMap) (st : state φ) (env : sem_env v) (x : v) (pes : List (pat × exp))
    (err : v) : Prop :=
  ∀ {S tenv E n a b}, Aux.EvalFrame cm S st env tenv E → type_v n cm S x a → type_v 0 cm S err Texn →
    type_pes n n tenv E pes a b → Aux.EvalOutcome cm S st n [b] (evaluate_match st env x pes err)

theorem _root_.Aux.stepRefl {cm S st env tenv E} (f : Aux.EvalFrame (φ := φ) cm S st env tenv E) :
    Aux.EvalStep cm S S st st := ⟨f.2.2.2.2.2, store_type_extension_refl _, rfl, rfl⟩

theorem _root_.Aux.nextFrame {cm S S' st st' env tenv E} (f : Aux.EvalFrame (φ := φ) cm S st env tenv E)
    (h : Aux.EvalStep cm S S' st st') : Aux.EvalFrame cm S' st' env tenv E :=
  ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, type_all_env_weakening _ _ _ _ _ _
    ⟨weakCT_refl _, store_type_extension_weakS _ _ h.2.1, f.2.2.2.2.1⟩, h.1⟩

theorem _root_.Aux.joinEval {cm S S' st st' n ts out}
    (a : Aux.EvalStep (φ := φ) cm S S' st st') (h : Aux.EvalOutcome cm S' st' n ts out) :
    Aux.EvalOutcome cm S st n ts out := by
  obtain ⟨S2, b, hv⟩ := h
  exact ⟨S2, ⟨b.1, store_type_extension_trans _ _ _ ⟨a.2.1,b.2.1⟩, b.2.2.1.trans a.2.2.1,
    b.2.2.2.trans a.2.2.2⟩, hv⟩

theorem _root_.Aux.expSingle {tenv E e ts} (h : type_es tenv E [e] ts) :
    ∃ ty, ts = [ty] ∧ type_e tenv E e ty := by cases h with | cons hx hs => cases hs; exact ⟨_,rfl,hx⟩

theorem _root_.Aux.valSingle {cm S n xs ty} (h : LIST_REL (type_v n cm S) xs [ty]) :
    ∃ x, xs = [x] ∧ type_v n cm S x ty := by
  obtain ⟨x, ys, rfl, hx, hr⟩ := Aux.consRelated (Aux.LIST_REL_flip _ _ h)
  obtain rfl := Aux.nilRelated hr
  exact ⟨_,rfl,hx⟩

theorem _root_.Aux.evalMono {cm S st env tenv E e ty} (ih : Aux.ExpressionsSound (φ := φ) cm st env [e])
    (f : Aux.EvalFrame cm S st env tenv E) (h : type_e tenv E e ty) :
    Aux.EvalOutcome cm S st 0 [ty] (evaluate st env [e]) :=
  ih f (by simp) (.cons (by simpa only [bind_tvar0] using h) .nil)

theorem _root_.Aux.evalRevTypes {tenv E es ts} (h : type_es tenv E es ts) :
    type_es tenv E (REVERSE es) (REVERSE ts) :=
  (type_es_list_rel _ _ _ _).2 (Aux.reverseTypedArgs ((type_es_list_rel _ _ _ _).1 h))

theorem _root_.Aux.boundCount {E} (h : num_tvs E = 0) (n) : num_tvs (bind_tvar n E) = n := by
  by_cases hn : n = 0 <;> simp [bind_tvar, num_tvs, hn, h]

theorem _root_.Aux.canMatchTyped {cm S tenv c s n a b E x pes}
    (good : ctMap_ok cm) (hc : nsAll2 (type_ctor cm) c tenv.c) (hs : type_s cm s S)
    (hx : type_v n cm S x a) (ht : type_pes n n tenv E pes a b) :
    can_pmatch_all c s (MAP Prod.fst pes) x := by
  induction pes with
  | nil => trivial
  | cons pe pes ih =>
    rcases pe with ⟨p,e⟩
    obtain ⟨hd, ⟨bs,hp,_⟩, htl⟩ := (type_pes_cons _ _ _ _ _ _ _ _ _).1 ht
    have hm := pat_type_sound.1 c s p x [] tenv cm [] a bs S n ⟨good, hc, hx, hp, hs, trivial⟩
    have hn : pmatch c s p x [] ≠ Match_type_error := by rcases hm with h | ⟨bs, h, _⟩ <;> rw [h] <;> simp
    simpa only [MAP, List.map_cons, can_pmatch_all, if_neg hn] using ih htl

theorem _root_.Aux.matchBindingsOK {n tenv p a bs E} (hp : type_p n tenv p a bs)
    (he : tenv_val_exp_ok E) (hz : num_tvs E = 0) : tenv_val_exp_ok (bind_var_list n bs E) := by
  have hf := (type_p_freevars.1 _ _ _ _ _ hp).2
  clear hp
  induction bs with
  | nil => exact he
  | cons p bs ih =>
    obtain ⟨x, ty⟩ := p
    exact ⟨by simpa [num_tvs_bind_var_list, hz] using hf.1, ih hf.2⟩

theorem _root_.Aux.typedConstructor {cm S st env tenv E n cn es ty}
    (f : Aux.EvalFrame (φ := φ) cm S st env tenv E) (he : type_e tenv (bind_tvar n E) (Con cn es) ty) :
    ∃ ts, type_es tenv (bind_tvar n E) es ts ∧ do_con_check env.c cn (LENGTH es) ∧
      ∀ S' xs, LIST_REL (type_v n cm S') xs (REVERSE ts) →
      ∃ x, build_conv env.c cn (REVERSE xs) = some x ∧ type_v n cm S' x ty := by
  cases he with
  | @con_some _ _ cname _ _ _ _ _ hf hl hargs hlook =>
    obtain ⟨⟨arity,stamp⟩, hc, _, ha⟩ := f.2.2.2.2.1.1.2.1 _ _ hlook
    have hlen := type_es_length _ _ _ _ hargs
    have check : do_con_check env.c (some cname) (LENGTH es) := by simp [do_con_check, hc, ← ha, hlen]
    exact ⟨_,hargs,check,fun S' xs hr => build_conv_type_sound _ _ _ _ _ _ _ _ _ _ _ _ _
      ⟨f.2.2.2.2.1.1, check, f.2.2.2.1, hf, hl, hr, hlook⟩⟩
  | con_none hargs =>
    refine ⟨_,hargs,trivial,?_⟩
    intro S' xs hr
    have hh := Aux.reverseTypedArgs hr
    simp only [REVERSE,List.reverse_reverse] at hh
    obtain ⟨hl, ha⟩ := (Aux.PartB_LIST_REL_iff _ _ _).1 hh
    refine ⟨_,rfl,type_v.conv_none hl ?_⟩
    intro i hi
    change i < xs.reverse.length at hi
    have hi' := hl ▸ hi
    rw [Aux.PartB_EL_eq _ _ hi, Aux.PartB_EL_eq _ _ hi']
    exact ha i hi hi'

theorem _root_.Aux.evalNil {cm : ctMap} :
    ∀ (st : state φ) env, Aux.ExpressionsSound cm st env [] := by
  intro st env S tenv E n ts f hv ht
  cases ht
  rw [evaluate_def.1]
  exact ⟨S, Aux.stepRefl f, trivial⟩

theorem _root_.Aux.evalLit {cm : ctMap} :
    ∀ (st : state φ) env l, Aux.ExpressionsSound cm st env [Lit l] := by
  intro st env l S tenv E n ts f hv ht
  obtain ⟨ty, rfl, hx⟩ := Aux.expSingle ht
  rw [evaluate_def.2.2.1]
  cases hx <;> exact ⟨S, Aux.stepRefl f, by constructor <;> constructor⟩

theorem _root_.Aux.evalVar {cm : ctMap} :
    ∀ (st : state φ) env n, Aux.ExpressionsSound cm st env [Ident n] := by
  intro st env name S tenv E n ts f hv ht
  obtain ⟨ty, rfl, hx⟩ := Aux.expSingle ht
  cases hx with
  | var he hf hl =>
    obtain ⟨x, hx, hty⟩ := lookup_var_sound name n E _ _ cm S env tenv
      ⟨he ▸ hl, f.2.2.1.1, f.2.1, f.2.2.2.1, by simpa only [Aux.boundCount f.2.2.2.1] using hf, f.2.2.2.2.1⟩
    rw [evaluate_def.2.2.2.2.2.2.1, hx]
    exact ⟨S, Aux.stepRefl f, hty, trivial⟩

theorem _root_.Aux.evalFun {cm : ctMap} :
    ∀ (st : state φ) env x e, Aux.ExpressionsSound cm st env [Fun x e] := by
  intro st env x e S tenv E n ts f hv ht
  obtain ⟨ty, rfl, hx⟩ := Aux.expSingle ht
  cases hx with
  | fn hfv hb =>
    rw [evaluate_def.2.2.2.2.2.2.2.1]
    have hall := f.2.2.2.2.1
    have dom := Aux.type_all_env_v hall
    exact ⟨S, Aux.stepRefl f, type_v.closure f.1 f.2.1 f.2.2.2.1 hall.1 dom.1 dom.2
      (by simpa only [Aux.boundCount f.2.2.2.1] using hfv) hb, trivial⟩

theorem _root_.Aux.evalTannot {cm : ctMap} :
    ∀ (st : state φ) env e t, Aux.ExpressionsSound cm st env [e] → Aux.ExpressionsSound cm st env [Tannot e t] := by
  intro st env e ann ih S tenv E n ts f hv ht
  obtain ⟨ty, rfl, hx⟩ := Aux.expSingle ht
  cases hx with
  | tannot _ _ he =>
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact ih f (fun hn => ⟨by simpa only [is_value] using (hv hn).1, trivial⟩) (.cons he .nil)

theorem _root_.Aux.evalLannot {cm : ctMap} :
    ∀ (st : state φ) env e l, Aux.ExpressionsSound cm st env [e] → Aux.ExpressionsSound cm st env [Lannot e l] := by
  intro st env e ann ih S tenv E n ts f hv ht
  obtain ⟨ty, rfl, hx⟩ := Aux.expSingle ht
  cases hx with
  | lannot he =>
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact ih f (fun hn => ⟨by simpa only [is_value] using (hv hn).1, trivial⟩) (.cons he .nil)

theorem _root_.Aux.evalOpen {cm : ctMap} :
    ∀ (st : state φ) env path e,
       (∀ opened, open_dec_env path env = some opened → Aux.ExpressionsSound cm st (extend_dec_env opened env) [e]) →
       Aux.ExpressionsSound cm st env [Open path e] := by
  intro st env path e ih S tenv E n ts f hv ht
  obtain ⟨ty, rfl, hx⟩ := Aux.expSingle ht
  cases hx with
  | «open» ho hb =>
    obtain ⟨opened, he, hall⟩ := type_all_env_open_mask _ _ _ _ _ _ _ ⟨f.2.2.2.2.1, ho⟩
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, he]
    have maskBind (hidden : varN → Prop) : tveMask hidden (bind_tvar n E) = bind_tvar n (tveMask hidden E) := by
      by_cases hn : n = 0 <;> simp [bind_tvar, tveMask, hn]
    rw [maskBind] at hb
    exact ih _ he ⟨extend_dec_tenv_ok _ _ ⟨tenv_ok_open_tenv _ _ _ ⟨f.1, ho⟩, f.1⟩,
      tenv_val_exp_ok_tveMask _ _ f.2.1, f.2.2.1, by simpa only [num_tvs_tveMask] using f.2.2.2.1,
      hall, f.2.2.2.2.2⟩ (fun hn => ⟨by simpa only [is_value] using (hv hn).1, trivial⟩) (.cons hb .nil)

theorem _root_.Aux.evalMatchNil {cm : ctMap} :
    ∀ (st : state φ) env x err_v, Aux.MatchesSound cm st env x [] err_v := by
  intro st env x err S tenv E n a b f hx he ht
  rw [evaluate_match_def.1]
  exact ⟨S, Aux.stepRefl f, he⟩

theorem _root_.Aux.evalRaise {cm : ctMap} :
    ∀ (st : state φ) env e, Aux.ExpressionsSound cm st env [e] → Aux.ExpressionsSound cm st env [Raise e] := by
  intro st env e ih S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.expSingle ht
  cases hx with
  | raise _ h =>
    rw [evaluate_def.2.2.2.1]
    cases he : evaluate st env [e] with
    | mk s1 r =>
      have sub := Aux.evalMono ih f h
      rw [he] at sub
      obtain ⟨S1, step, post⟩ := sub
      cases r with
      | Rerr er => exact ⟨S1,step,post⟩
      | Rval xs =>
        obtain ⟨x, rfl, hty⟩ := Aux.valSingle post
        exact ⟨S1,step,hty⟩

theorem _root_.Aux.evalAssert {cm : ctMap} :
    ∀ (st : state φ) env e sa, Aux.ExpressionsSound cm st env [e] → Aux.ExpressionsSound cm st env [Assert e sa] := by
  intro st env e sa ih S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.expSingle ht
  cases hx with
  | assert h hsa =>
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    cases he : evaluate st env [e] with
    | mk s1 r =>
      have sub := Aux.evalMono ih f h
      rw [he] at sub
      obtain ⟨S1, step, post⟩ := sub
      cases r with
      | Rerr er => exact ⟨S1,step,post⟩
      | Rval xs =>
        obtain ⟨x, rfl, hty⟩ := Aux.valSingle post
        have hz := f.2.2.2.1
        rw [hz] at hsa
        have check := shape_type_sound.1 0 tenv sa _ hsa env.c cm S1 s1.refs x
          ⟨f.2.2.1.1, f.2.2.1.2.1, f.2.2.1.2.2.2, f.2.2.2.2.1.1, step.1, hty⟩
        simp only [HD, if_pos check]
        exact ⟨S1,step,post⟩

theorem _root_.Aux.evalIf {cm : ctMap} :
    ∀ (st : state φ) env e1 e2 e3,
       (∀ st' x e, evaluate st env [e1] = (st', Rval x) ∧ do_if (HD x) e2 e3 = some e → Aux.ExpressionsSound cm st' env [e]) ∧
       Aux.ExpressionsSound cm st env [e1] →
       Aux.ExpressionsSound cm st env [If e1 e2 e3] := by
  rintro st env e yes no ⟨next, ih⟩ S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.expSingle ht
  cases hx with
  | «if» h hy hn =>
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.1]
    cases he : evaluate st env [e] with
    | mk s1 r =>
      have sub := Aux.evalMono ih f h
      rw [he] at sub
      obtain ⟨S1, step, post⟩ := sub
      cases r with
      | Rerr er => exact ⟨S1,step,post⟩
      | Rval xs =>
        obtain ⟨x, rfl, hty⟩ := Aux.valSingle post
        obtain htrue | hfalse := Aux.Boolv_cases 0 cm S1 x hty f.2.2.1.1 f.2.2.1.2.1
        · subst x
          have hd : do_if (Boolv True) yes no = some yes := by simp [do_if]
          simp only [HD, hd]
          exact Aux.joinEval step (Aux.evalMono (next _ _ yes ⟨he,hd⟩) (Aux.nextFrame f step) hy)
        · subst x
          have hd : do_if (Boolv False) yes no = some no := by simp [do_if, Boolv_11]
          simp only [HD, hd]
          exact Aux.joinEval step (Aux.evalMono (next _ _ no ⟨he,hd⟩) (Aux.nextFrame f step) hn)

theorem _root_.Aux.evalLog {cm : ctMap} :
    ∀ (st : state φ) env lop e1 e2,
       (∀ st' v1 e,
          evaluate st env [e1] = (st', Rval v1) ∧ do_log lop (HD v1) e2 = some (Exp e) → Aux.ExpressionsSound cm st' env [e]) ∧
       Aux.ExpressionsSound cm st env [e1] →
       Aux.ExpressionsSound cm st env [Log lop e1 e2] := by
  rintro st env lop e e2 ⟨next, ih⟩ S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.expSingle ht
  cases hx with
  | log h h2 =>
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.1]
    cases he : evaluate st env [e] with
    | mk s1 r =>
      have sub := Aux.evalMono ih f h
      rw [he] at sub
      obtain ⟨S1, step, post⟩ := sub
      cases r with
      | Rerr er => exact ⟨S1,step,post⟩
      | Rval xs =>
        obtain ⟨x, rfl, hty⟩ := Aux.valSingle post
        rcases Aux.Boolv_cases 0 cm S1 x hty f.2.2.1.1 f.2.2.1.2.1 with rfl | rfl <;> cases lop
        all_goals simp only [HD, do_log, Boolv_11, reduceCtorEq, true_and, false_and, false_or, or_false,
          iff_self, true_iff, false_iff, not_true_eq_false, if_false, if_true]
        all_goals first
          | exact ⟨S1,step,post⟩
          | exact Aux.joinEval step (Aux.evalMono (next _ _ e2 ⟨he, by simp [HD,do_log,Boolv_11]⟩)
              (Aux.nextFrame f step) h2)

theorem _root_.Aux.evalLet {cm : ctMap} :
    ∀ (st : state φ) env xo e1 e2,
       (∀ st' x, evaluate st env [e1] = (st', Rval x) → Aux.ExpressionsSound cm st' { env with v := nsOptBind xo (HD x) env.v } [e2]) ∧
       Aux.ExpressionsSound cm st env [e1] →
       Aux.ExpressionsSound cm st env [Let xo e1 e2] := by
  rintro st env xo e body ⟨next, ih⟩ S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.expSingle ht
  cases hx with
  | «let» h hb =>
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1]
    cases he : evaluate st env [e] with
    | mk s1 r =>
      have sub := Aux.evalMono ih f h
      rw [he] at sub
      obtain ⟨S1, step, post⟩ := sub
      cases r with
      | Rerr er => exact ⟨S1,step,post⟩
      | Rval xs =>
        obtain ⟨x, rfl, hty⟩ := Aux.valSingle post
        apply Aux.joinEval step
        have f1 := Aux.nextFrame f step
        apply Aux.evalMono (next s1 [x] he) _ hb
        cases xo with
        | none => exact f1
        | some k =>
          refine ⟨f1.1, ⟨?_,f1.2.1⟩, f1.2.2.1, f1.2.2.2.1, ⟨f1.2.2.2.2.1.1, ?_⟩, step.1⟩
          · simpa [f1.2.2.2.1] using (type_v_freevars _ _ _ _ _ hty)
          · exact Aux.nsAll2_nsBind _ _ x _ _ _ hty f1.2.2.2.2.1.2

theorem _root_.Aux.evalLetrec {cm : ctMap} :
    ∀ (st : state φ) env funs e,
       (ALL_DISTINCT (MAP (fun (x, _y, _z) => x) funs) →
          Aux.ExpressionsSound cm st { env with v := build_rec_env funs env env.v } [e]) →
       Aux.ExpressionsSound cm st env [Letrec funs e] := by
  intro st env fs e next S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.expSingle ht
  cases hx with
  | letrec hf hb =>
    have dis := type_funs_distinct _ _ _ _ hf
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.1, if_pos dis]
    apply Aux.evalMono (next dis) _ hb
    refine ⟨f.1, tenv_val_exp_ok_bvl_funs (α := Unit) _ _ _ _ () E ⟨hf,f.2.1⟩, f.2.2.1, ?_, ⟨f.2.2.2.2.1.1, ?_⟩, f.2.2.2.2.2⟩
    · simpa only [Aux.num_tvs_bind_var_list] using f.2.2.2.1
    · have binds := type_recfun_env fs cm S 0 tenv E env _ ⟨f.1, f.2.2.2.2.1, f.2.1, f.2.2.2.1,
        by simpa only [bind_tvar0] using hf, dis⟩
      change nsAll2 _ (build_rec_env fs env env.v) (add_tenvE (bind_var_list 0 _ E) tenv.v)
      rw [Aux.add_tenvE_bind_var_list]
      unfold build_rec_env
      rw [Aux.build_rec_env_bindAll]
      exact Aux.nsAll2_bindAll _ _ _ _ binds f.2.2.2.2.1.2

theorem _root_.Aux.evalCons {cm : ctMap} :
    ∀ (st : state φ) env e1 e2 es,
       (∀ st' v1, evaluate st env [e1] = (st', Rval v1) → Aux.ExpressionsSound cm st' env (e2 :: es)) ∧ Aux.ExpressionsSound cm st env [e1] →
       Aux.ExpressionsSound cm st env (e1 :: e2 :: es) := by
  rintro st env e1 e2 es ⟨tail, ih⟩ S tenv E n ts f hv ht
  cases ht with
  | cons head rest =>
    have first := ih f (fun hn => ⟨(hv hn).1,trivial⟩) (.cons head .nil)
    rw [evaluate_def.2.1]
    cases he : evaluate st env [e1] with
    | mk s1 r =>
      rw [he] at first
      obtain ⟨S1, step, post⟩ := first
      cases r with
      | Rerr er => exact ⟨S1,step,post⟩
      | Rval xs =>
        obtain ⟨x,rfl,hx⟩ := Aux.valSingle post
        have second := tail s1 [x] he (Aux.nextFrame f step) (fun hn => (hv hn).2) rest
        apply Aux.joinEval step
        cases he2 : evaluate s1 env (e2::es) with
        | mk s2 r2 =>
          rw [he2] at second
          simp only [he2]
          obtain ⟨S2,step2,post2⟩ := second
          cases r2 with
          | Rerr er => exact ⟨S2,step2,post2⟩
          | Rval ys =>
            exact ⟨S2,step2,Aux.type_v_weakS hx S2 (store_type_extension_weakS _ _ step2.2.1),post2⟩

theorem _root_.Aux.evalMatchCons {cm : ctMap} :
    ∀ (st : state φ) env x p e pes err_v,
       (∀ env_v',
          ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p x [] = Match env_v' →
          Aux.ExpressionsSound cm st { env with v := nsAppend (alist_to_ns env_v') env.v } [e]) ∧
       (ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p x [] = No_match → Aux.MatchesSound cm st env x pes err_v) →
       Aux.MatchesSound cm st env x ((p, e) :: pes) err_v := by
  rintro st env x p e pes err ⟨body, rest⟩ S tenv E n a b f hx herr ht
  obtain ⟨hd, ⟨bs,hp,hb⟩, htl⟩ := (type_pes_cons _ _ _ _ _ _ _ _ _).1 ht
  rw [evaluate_match_def.2, if_pos hd]
  rcases pat_type_sound.1 env.c st.refs p x [] tenv cm [] a bs S n
    ⟨f.2.2.1.1, f.2.2.2.2.1.1, hx, hp, f.2.2.2.2.2, trivial⟩ with hn | ⟨ls, he, hr⟩
  · rw [hn]
    exact rest ⟨hd,hn⟩ f hx herr htl
  · rw [he]
    simp only [List.append_nil] at hr
    have fr : Aux.EvalFrame cm S st {env with v := nsAppend (alist_to_ns ls) env.v}
        tenv (bind_var_list n bs E) := by
      refine ⟨f.1, Aux.matchBindingsOK hp f.2.1 f.2.2.2.1, f.2.2.1, ?_, ⟨f.2.2.2.2.1.1, ?_⟩, f.2.2.2.2.2⟩
      · simpa only [num_tvs_bind_var_list] using f.2.2.2.1
      · change nsAll2 _ (nsAppend (alist_to_ns ls) env.v) (add_tenvE (bind_var_list n bs E) tenv.v)
        rw [add_tenvE_bvl, ← nsAppend_to_nsBindList]
        apply Aux.nsAll2_nsAppend _ _ _ _ _ _ f.2.2.2.2.1.2
        exact nsAll2_alist_to_ns _ _ _ (Aux.bindingSchemes hr)
    have out := Aux.evalMono (body ls ⟨hd,he⟩) fr hb
    obtain ⟨S',step,post⟩ := out
    refine ⟨S',step,?_⟩
    cases er : (evaluate st {env with v := nsAppend (alist_to_ns ls) env.v} [e]).2 with
    | Rerr er => rw [er] at post; exact post
    | Rval vs =>
      rw [er] at post
      obtain ⟨x,rfl,hx⟩ := Aux.valSingle post
      exact ⟨type_v_weakening _ _ _ _ _ hx _ _ _ ⟨.inl rfl, weakCT_refl _, weakS_refl _⟩,trivial⟩

theorem _root_.Aux.evalMat {cm : ctMap} :
    ∀ (st : state φ) env e pes,
       (∀ st' x,
          evaluate st env [e] = (st', Rval x) ∧ can_pmatch_all env.c st'.refs (MAP Prod.fst pes) (HD x) →
          Aux.MatchesSound cm st' env (HD x) pes bind_exn_v) ∧ Aux.ExpressionsSound cm st env [e] →
       Aux.ExpressionsSound cm st env [Mat e pes] := by
  rintro st env e pes ⟨next, ih⟩ S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.expSingle ht
  cases hx with
  | @mat _ _ _ _ a _ bs h _ pats bodies =>
    have hpes : type_pes 0 0 tenv E pes a ty := by
      intro p e hm
      obtain ⟨hd,hp⟩ := pats (p,e) hm
      exact ⟨_, hd, by simpa only [f.2.2.2.1] using hp, bodies (p,e) hm⟩
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1]
    cases he : evaluate st env [e] with
    | mk s1 r =>
      have sub := Aux.evalMono ih f h
      rw [he] at sub
      obtain ⟨S1, step, post⟩ := sub
      cases r with
      | Rerr er => exact ⟨S1,step,post⟩
      | Rval xs =>
        obtain ⟨x, rfl, hty⟩ := Aux.valSingle post
        have hc := Aux.canMatchTyped (tenv := tenv) f.2.2.1.1 f.2.2.2.2.1.1 step.1 hty hpes
        simp only [HD, if_pos hc]
        exact Aux.joinEval step (next s1 [x] ⟨he,hc⟩ (Aux.nextFrame f step) hty
          (Aux.exceptionTyped f.2.2.1.2.2.1.1) hpes)

theorem _root_.Aux.evalHandle {cm : ctMap} :
    ∀ (st : state φ) env e pes,
       (∀ st' x,
          evaluate st env [e] = (st', Rerr (Rraise x)) ∧ can_pmatch_all env.c st'.refs (MAP Prod.fst pes) x →
          Aux.MatchesSound cm st' env x pes x) ∧ Aux.ExpressionsSound cm st env [e] →
       Aux.ExpressionsSound cm st env [Handle e pes] := by
  rintro st env e pes ⟨next, ih⟩ S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.expSingle ht
  cases hx with
  | handle bs h _ pats bodies =>
    have hpes : type_pes 0 0 tenv E pes Texn ty := by
      intro p e hm
      obtain ⟨hd,hp⟩ := pats (p,e) hm
      exact ⟨_, hd, by simpa only [f.2.2.2.1] using hp, bodies (p,e) hm⟩
    rw [evaluate_def.2.2.2.2.1]
    cases he : evaluate st env [e] with
    | mk s1 r =>
      have out := Aux.evalMono ih f h
      rw [he] at out
      obtain ⟨S1,step,post⟩ := out
      cases r with
      | Rval xs => exact ⟨S1,step,post⟩
      | Rerr er =>
        cases er with
        | Rabort a => exact ⟨S1,step,post⟩
        | Rraise x =>
          have hty : type_v 0 cm S1 x Texn := post
          have hc := Aux.canMatchTyped (tenv := tenv) f.2.2.1.1 f.2.2.2.2.1.1 step.1 hty hpes
          simp only [if_pos hc]
          exact Aux.joinEval step (next s1 x ⟨he,hc⟩ (Aux.nextFrame f step) hty hty hpes)

theorem _root_.Aux.evalCon {cm : ctMap} :
    ∀ (st : state φ) env cn es, (do_con_check env.c cn (LENGTH es) → Aux.ExpressionsSound cm st env (REVERSE es)) → Aux.ExpressionsSound cm st env [Con cn es] := by
  intro st env cn es ih S tenv E n ts f hv ht
  obtain ⟨ty,rfl,hx⟩ := Aux.expSingle ht
  obtain ⟨args,ha,hc,build⟩ := Aux.typedConstructor f hx
  rw [evaluate_def.2.2.2.2.2.1, if_pos hc]
  have vals (hn : n ≠ 0) : EVERY is_value (REVERSE es) := by
    have hv' : EVERY is_value es := by simpa only [is_value] using (hv hn).1
    exact (Aux.PartB_EVERY_iff _ _).2 (fun x hm => (Aux.PartB_EVERY_iff _ _).1 hv' x (List.mem_reverse.mp hm))
  have out := ih hc f vals (Aux.evalRevTypes ha)
  cases he : evaluate st env (REVERSE es) with
  | mk s1 r =>
    rw [he] at out
    obtain ⟨S1,step,post⟩ := out
    cases r with
    | Rerr er => exact ⟨S1,step,post⟩
    | Rval xs =>
      obtain ⟨x,he,hx⟩ := build S1 xs post
      simp only [he]
      exact ⟨S1,step,hx,trivial⟩

theorem _root_.Aux.evalApp {cm : ctMap} :
    ∀ (st : state φ) env o es,
       (∀ st' vs env' e,
          evaluate st env (REVERSE es) = (st', Rval vs) ∧ o = Opapp ∧
            do_opapp (REVERSE vs) = some (env', e) ∧ st'.clock ≠ 0 →
          Aux.ExpressionsSound cm (dec_clock st') env' [e]) ∧
       (∀ st' vs x env' e,
          evaluate st env (REVERSE es) = (st', Rval vs) ∧ o ≠ Opapp ∧ o = ThunkOp ForceThunk ∧
            dest_thunk (REVERSE vs) st'.refs = IsThunk NotEvaluated x ∧
            do_opapp [x, Conv none []] = some (env', e) ∧ st'.clock ≠ 0 →
          Aux.ExpressionsSound cm (dec_clock st') env' [e]) ∧ Aux.ExpressionsSound cm st env (REVERSE es) →
       Aux.ExpressionsSound cm st env [App o es] := by
  rintro st env o es ⟨body, _, args⟩ S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.expSingle ht
  cases hx with
  | @app _ _ _ _ tys _ ha hop hf =>
    have ha' := Aux.evalRevTypes ha
    rw [evaluate_def.2.2.2.2.2.2.2.2.1]
    have out := args f (n := 0) (by simp) (by simpa only [bind_tvar0] using ha')
    cases he : evaluate st env (REVERSE es) with
    | mk s1 r =>
      rw [he] at out
      obtain ⟨S1,step,post⟩ := out
      cases r with
      | Rerr er => exact ⟨S1,step,post⟩
      | Rval xs =>
        apply Aux.joinEval step
        have hr := Aux.reverseTypedArgs (show LIST_REL _ xs (REVERSE _) from post)
        simp only [REVERSE,List.reverse_reverse] at hr
        by_cases hApp : o = Opapp
        · subst o
          obtain ⟨env',e',T',E', hT,hE,hz,hAll,hx,hcall⟩ := opapp_type_sound cm S1 (REVERSE xs) _ _
            ⟨f.2.2.1.1,hop,hr⟩
          simp only [if_true,hcall]
          split
          · exact ⟨S1,⟨step.1,store_type_extension_refl _,rfl,rfl⟩,trivial⟩
          · rename_i hn
            have fr : Aux.EvalFrame cm S1 (dec_clock s1) env' T' E' := ⟨hT,hE,f.2.2.1,hz,hAll,step.1⟩
            exact Aux.evalMono (body s1 xs env' e' ⟨he,rfl,hcall,hn⟩) fr hx
        · have nth : o ≠ ThunkOp ForceThunk := by rintro rfl; contradiction
          have nev : o ≠ Eval := by rintro rfl; contradiction
          simp only [if_neg hApp,if_neg nth,if_neg nev]
          by_cases ptr : o = PtrEq
          · subst o
            have hptr : ∃ a, tys = [a,a] ∧ ty = Tbool := by
              unfold type_op at hop
              split at hop <;> try contradiction
              obtain ⟨rfl,rfl⟩ := hop
              exact ⟨_,rfl,rfl⟩
            obtain ⟨a,heq,rfl⟩ := hptr
            rw [heq] at hr
            obtain ⟨x,y,eqs,hx,hy⟩ := Aux.typedArguments2 hr
            have hEq := (eq_same_type (β := Unit)).1 x y 0 cm () S1 a ⟨f.2.2.1.1,hx,hy⟩
            change REVERSE xs = [x,y] at eqs
            simp only [if_true,eqs]
            split
            · exact ⟨S1,⟨step.1,store_type_extension_refl _,rfl,rfl⟩,type_v_Boolv _ _ _ _ f.2.2.1.2.1,trivial⟩
            · contradiction
          · have hfv : check_freevars 0 [] ty := by simpa only [f.2.2.2.1] using hf
            obtain ⟨S2,s',f',res,ext,hs',run,hres⟩ := op_type_sound cm S1 xs o _ ty s1.refs s1.ffi
              ⟨f.2.2.1,hApp,ptr,step.1,hop,hfv,post⟩
            simp only [if_neg ptr,run]
            refine ⟨S2,⟨hs',ext,rfl,rfl⟩,?_⟩
            cases res with
            | Rval x => exact ⟨hres,trivial⟩
            | Rerr er => cases er with
              | Rraise _ => exact hres
              | Rabort a => cases a <;> first | trivial | exact hres
end
end typeSound
