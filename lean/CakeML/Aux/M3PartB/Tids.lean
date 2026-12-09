import CakeML.Compiler.Inference.InferProps
noncomputable section
open Classical HOL infer infer_t inferProps typeSoundInvariants typeSystem unify «namespace»
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
example :
    ∀ tids, (∀ l cenv p st t st', infer.infer_e l cenv p st = (ml_monadBase.M_success t, st')
    → inferProps.prim_tids True tids ∧ inferProps.inf_set_tids_ienv tids cenv
    ∧ inferProps.inf_set_tids_subst tids st.subst ∧ unify.t_wfs st.subst → inferProps.inf_set_tids_subset tids t
    ∧ inferProps.inf_set_tids_subst tids st'.subst)
    ∧ (∀ l cenv ps st ts st', infer.infer_es l cenv ps st = (ml_monadBase.M_success ts, st')
    → inferProps.prim_tids True tids ∧ inferProps.inf_set_tids_ienv tids cenv
    ∧ inferProps.inf_set_tids_subst tids st.subst ∧ unify.t_wfs st.subst
    → HOL.EVERY (inferProps.inf_set_tids_subset tids) ts ∧ inferProps.inf_set_tids_subst tids st'.subst)
    ∧ (∀ l cenv ps t1 t2 st st', infer.infer_pes l cenv ps t1 t2 st = (ml_monadBase.M_success (), st')
    → inferProps.prim_tids True tids ∧ inferProps.inf_set_tids_ienv tids cenv
    ∧ inferProps.inf_set_tids_subst tids st.subst ∧ inferProps.inf_set_tids_subset tids t1
    ∧ inferProps.inf_set_tids_subset tids t2 ∧ unify.t_wfs st.subst → inferProps.inf_set_tids_subst tids st'.subst)
    ∧ (∀ l cenv funs st ts st', infer.infer_funs l cenv funs st = (ml_monadBase.M_success ts, st')
    → inferProps.prim_tids True tids ∧ inferProps.inf_set_tids_ienv tids cenv
    ∧ inferProps.inf_set_tids_subst tids st.subst ∧ unify.t_wfs st.subst
    → HOL.EVERY (inferProps.inf_set_tids_subset tids) ts ∧ inferProps.inf_set_tids_subst tids st'.subst) := by
  intro tids
  let P := inf_set_tids_subset tids
  have uv n : P (Infer_Tuvar n) := by simp [P,inf_set_tids_subset,inf_set_tids,SUBSET,EMPTY]
  have app (xs tc) : P (Infer_Tapp xs tc) ↔ tids tc ∧ ∀ x ∈ xs, P x := by
    simp [P,inf_set_tids_subset,inf_set_tids,SUBSET,INSERT,BIGUNION,LIST_TO_SET]; grind
  have subst (ls t) (ht : set_tids_subset tids t) (hls : ∀ a ∈ ls, P a.2) : P (infer_type_subst ls t) := by
    intro x hx
    rcases inf_set_tids_infer_type_subst_SUBSET ls t x hx with h | ⟨_,⟨v,rfl,hm⟩,hv⟩
    · exact ht x h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact hls a ha x hv
  let E {α : Type} (ie : inf_env) (pre : Prop) (post : α → Prop)
      (act : infer_st → ml_monadBase.exc α (Option ast.locs × mlstring.mlstring) × infer_st) :=
    ∀ st t u, act st = (.M_success t,u) → inf_set_tids_ienv tids ie → t_wfs st.subst →
      inf_set_tids_subst tids st.subst → pre → post t ∧ inf_set_tids_subst tids u.subst
  have H (hp : prim_tids True tids) :
      (∀ l ie e, E ie True P (infer_e l ie e)) ∧
      (∀ l ie fs, E ie True (EVERY P) (infer_funs l ie fs)) ∧
      (∀ l ie es, E ie True (EVERY P) (infer_es l ie es)) ∧
      (∀ l ie ps a b, E ie (P a ∧ P b) (fun _ => True) (infer_pes l ie ps a b)) := by
    have prim (tc) (h : tc ∈ Tlist_num :: Tbool_num :: prim_type_nums) : tids tc := ((Aux.EVERY_iff ..).mp hp tc h).mpr trivial
    have db (vs t) (ht : P t) (hvs : ∀ v ∈ vs, P v) : P (infer_deBruijn_subst vs t) := by
      intro x hx
      rcases inf_set_tids_infer_deBruijn_subst_SUBSET vs t x hx with h | ⟨_,⟨v,rfl,hm⟩,hv⟩
      · exact ht _ h
      · exact hvs _ hm _ hv
    have bindok (ie : inf_env) (x t) (ht : P t) (hi : inf_set_tids_ienv tids ie) :
        inf_set_tids_ienv tids {ie with inf_v := nsBind x (0,t) ie.inf_v} :=
      ⟨hi.1,hi.2.1,namespaceProps.nsAll_nsBind _ _ _ _ ⟨ht,hi.2.2⟩⟩
    have add (s a b z) (hu : t_unify s a b = some z) (hw : t_wfs s) (hs : inf_set_tids_subst tids s) (ha : P a) (hb : P b) :=
      (t_unify_set_tids tids).1 _ _ _ hw _ ⟨hs,ha,hb,hu⟩
    have addList (s xs ys z) (hu : pure_add_constraints s (ZIP (xs,ys)) z) (hw : t_wfs s)
        (hs : inf_set_tids_subst tids s) (ha : EVERY P xs) (hb : EVERY P ys) : inf_set_tids_subst tids z := by
      refine pure_add_constraints_set_tids tids s (ZIP (xs,ys)) z ⟨hw,?_,?_,hs,hu⟩
      all_goals apply (Aux.EVERY_iff ..).mpr
      all_goals rintro t ht
      all_goals obtain ⟨a,hm,rfl⟩ := List.mem_map.mp ht
      all_goals rw [Aux.ZIP_eq] at hm
      · exact (Aux.EVERY_iff ..).mp ha _ (List.of_mem_zip hm).1
      · exact (Aux.EVERY_iff ..).mp hb _ (List.of_mem_zip hm).2
    have wf := infer_e_wfs.1
    have wfs := infer_e_wfs.2.1
    have wff := infer_e_wfs.2.2.2
    have prims : tids Texn_num ∧ tids Tbool_num ∧ tids Tint_num ∧ tids Tchar_num ∧ tids Tstring_num ∧ tids Tword8_num ∧ tids Tword64_num ∧ tids Tdouble_num ∧ tids Tfn_num ∧ tids Ttup_num := by
      repeat' apply And.intro
      all_goals apply prim <;> simp [prim_type_nums]
    have simple (tc) (ht : tids tc) : P (Tem tc) := (app ..).mpr ⟨ht,by simp⟩
    have func (a b) (ha : P a) (hb : P b) : P (Infer_Tapp [a,b] Tfn_num) :=
      (app ..).mpr ⟨prim _ (by simp [prim_type_nums]),by simp [ha,hb]⟩
    have tuple (xs) (h : EVERY P xs) : P (Infer_Tapp xs Ttup_num) :=
      (app ..).mpr ⟨prim _ (by simp [prim_type_nums]),(Aux.EVERY_iff ..).mp h⟩
    have nil : EVERY P [] := trivial
    have cons (t ts) (h : P t) (ht : EVERY P ts) : EVERY P (t :: ts) := ⟨h,ht⟩
    apply infer_e.mutual_induct
    all_goals intros
    all_goals simp only [E] at *
    all_goals intro st t u h ok hw hs hpre
    all_goals first | rw [infer_e] at h | rw [infer_es] at h | rw [infer_funs] at h | rw [infer_pes] at h
    all_goals try simp only [*,Bool.false_eq_true,if_true,if_false,infer.instMonadAction,bind,pure,
      st_ex_bind_success,st_ex_return_success,lookup_st_ex_success,fresh_uvar_success,n_fresh_uvar_success,
      add_constraint_success,add_constraints_success,check_dups_success,guard_success,type_name_check_subst_success.1,
      failwith_success,Prod.exists] at h
    case case10 =>
      obtain ⟨k,v,_,⟨hl,rfl⟩,_,_,⟨rfl,rfl⟩,rfl,rfl⟩ := h
      exact ⟨db _ _ (ok.2.2 _ _ hl) (by simp [MAP,uv]),hs⟩
    case case12 =>
      rename_i ih
      obtain ⟨vs,tys,tc,_,⟨hl,rfl⟩,args,m,hr,_,_,⟨rfl,rfl⟩,_,_,⟨_,_,rfl⟩,_,z,⟨_,_,hn,_,hcs⟩,rfl,rfl⟩ := h
      obtain ⟨pa,sm⟩ := ih _ _ _ hr ok hw hs trivial
      obtain ⟨ptys,ptc⟩ := ok.2.1 _ _ hl
      have wm := wfs _ _ _ _ _ _ ⟨hr,hw⟩
      refine ⟨(app ..).mpr ⟨ptc,by simp [MAP,uv]⟩, addList _ _ _ _ hcs wm sm pa ?_⟩
      apply (Aux.EVERY_iff ..).mpr
      rintro v hv
      obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hv
      apply subst _ _ _ _
      · simpa [set_tids_subset,inf_set_tids_subset,inf_set_tids_unconvert] using (Aux.EVERY_iff ..).mp ptys w hm
      · intro a ha
        rw [Aux.ZIP_eq] at ha
        obtain ⟨x,_,hx⟩ := List.mem_map.mp (List.of_mem_zip ha).2
        rw [← hx]
        exact uv _
    case case14 =>
      rename_i ih
      obtain ⟨ts,m,hr,hop⟩ := h
      obtain ⟨ht,sm⟩ := ih _ _ _ hr ok hw hs trivial
      exact constrain_op_set_tids _ _ _ _ _ _ _ ⟨hop,ht,sm,wfs _ _ _ _ _ _ ⟨hr,hw⟩,hp⟩
    case case19 =>
      rename_i l ie name a b i1 i2
      obtain ⟨v,m,ha,hb⟩ := h
      obtain ⟨pv,sm⟩ := i1 _ _ _ ha ok hw hs trivial
      apply i2 _ _ _ _ hb _ (wf _ _ _ _ _ _ ⟨ha,hw⟩) sm trivial
      cases name <;> simp [nsOptBind] <;> first | exact ok | exact bindok _ _ _ pv ok
    case case20 =>
      rename_i l ie fs b ihf ihe
      obtain ⟨_,st₀,⟨rfl,_⟩,_,_,⟨rfl,rfl⟩,ts,m,hf,_,z,⟨_,_,hn,_,hc⟩,hb⟩ := h
      let vars := MAP (fun i => Infer_Tuvar (st₀.next_uvar + i)) (COUNT_LIST fs.length)
      have newok : inf_set_tids_ienv tids {ie with inf_v := nsAppend (alist_to_ns (MAP2 (fun (f,x,e) v => (f,0,v)) fs vars)) ie.inf_v} := by
        refine ⟨ok.1,ok.2.1,namespaceProps.nsAll_nsAppend _ _ _ ⟨namespaceProps.nsAll_alist_to_ns _ _ ?_,ok.2.2⟩⟩
        apply Aux.M3PartB.map2Every
        rintro ⟨f,x,e⟩ _ v hv
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
        exact uv _
      obtain ⟨ht,sm⟩ := ihf _ _ _ _ hf newok hw hs trivial
      have wm := wff _ _ _ _ _ _ ⟨hf,hw⟩
      apply ihe _ _ _ _ hb newok (pure_add_constraints_wfs _ _ _ ⟨hc,wm⟩)
        (addList _ _ _ _ hc wm sm _ ht) trivial
      apply (Aux.EVERY_iff ..).mpr
      simp [MAP,uv]
    case case21 =>
      rename_i ih
      obtain ⟨v,m,hr,ty,_,⟨rfl,rfl,hfv,hn⟩,_,_,⟨_,z,hz,rfl⟩,rfl,rfl⟩ := h
      obtain ⟨pv,sm⟩ := ih _ _ _ hr ok hw hs trivial
      refine ⟨pv,add _ _ _ _ hz (wf _ _ _ _ _ _ ⟨hr,hw⟩) sm pv ?_⟩
      apply subst _ _ (set_tids_subset_type_name_subst _ _ _ ⟨hp,?_⟩) (by simp)
      intro x ⟨vs,t⟩ hl
      simpa [inf_set_tids_subset,inf_set_tids_unconvert,set_tids_subset] using ok.1 x (vs,t) hl
    case case23 =>
      rename_i l ie path e ih
      obtain ⟨op,m,ho,he⟩ := h
      cases hopt : open_ienv path ie <;> simp [infer_open,hopt,failwith_success,st_ex_return_success] at ho
      obtain ⟨rfl,rfl⟩ := ho
      exact ih _ _ _ _ he (inf_set_tids_ienv_extend_dec_ienv _ _ _ ⟨inf_set_tids_ienv_open_ienv _ _ _ _ ⟨ok,hopt⟩,ok⟩) hw hs trivial
    case case24 =>
      rename_i ih
      obtain ⟨v,m,hr,_,z,hshape,rfl,rfl⟩ := h
      obtain ⟨pv,sm⟩ := ih _ _ _ hr ok hw hs trivial
      exact ⟨pv,(infer_shape_inf_set_tids tids).1 _ _ _ _ _ _ hshape ⟨hp,ok,sm,wf _ _ _ _ _ _ ⟨hr,hw⟩,pv⟩⟩
    case case26 =>
      rename_i l ie p e ps a b ihe ihp
      obtain ⟨v,bs,_,hp',_,m,⟨rfl,_⟩,_,_,⟨_,s₁,h₁,rfl⟩,v',z,he,_,_,⟨_,s₂,h₂,rfl⟩,hr⟩ := h
      obtain ⟨cv,cbs,sm⟩ := (infer_p_inf_set_tids tids).1 _ _ _ _ _ _ _ hp' ⟨hp,ok,hs,hw⟩
      have wm := infer_p_wfs.1 _ _ _ _ _ _ _ ⟨hw,hp'⟩
      have oe : inf_set_tids_ienv tids {ie with inf_v := nsAppend (alist_to_ns (bs.map (fun x => (x.1,0,x.2)))) ie.inf_v} := by
        refine ⟨ok.1,ok.2.1,namespaceProps.nsAll_nsAppend _ _ _ ⟨namespaceProps.nsAll_alist_to_ns _ _ ?_,ok.2.2⟩⟩
        apply (Aux.EVERY_iff ..).mpr
        intro q hq
        obtain ⟨⟨x,t⟩,hm,rfl⟩ := List.mem_map.mp hq
        exact (Aux.EVERY_iff ..).mp cbs (x,t) hm
      have w₁ := t_unify_wfs _ _ _ _ ⟨wm,h₁⟩
      obtain ⟨cv',sz⟩ := ihe _ _ _ _ he oe w₁ (add _ _ _ _ h₁ wm sm hpre.1 cv) trivial
      have wz := wf _ _ _ _ _ _ ⟨he,w₁⟩
      exact ihp _ _ _ hr ok (t_unify_wfs _ _ _ _ ⟨wz,h₂⟩) (add _ _ _ _ h₂ wz sz hpre.2 cv') hpre
    case case1 =>
      rename_i ih
      obtain ⟨a,m,ha,_,_,⟨_,s,hu,rfl⟩,rfl,rfl⟩ := h
      obtain ⟨pa,sm⟩ := ih _ _ _ ha ok hw hs trivial
      exact ⟨uv _,add _ _ _ _ hu (wf _ _ _ _ _ _ ⟨ha,hw⟩) sm pa (simple _ prims.1)⟩
    case case3 =>
      rename_i i1 i2
      obtain ⟨a,m,ha,_,z,hp',rfl,rfl⟩ := h
      obtain ⟨pa,sm⟩ := i1 _ _ _ ha ok hw hs trivial
      exact ⟨pa,(i2 _ _ _ _ hp' ok (wf _ _ _ _ _ _ ⟨ha,hw⟩) sm ⟨simple _ prims.1,pa⟩).2⟩
    case case11 =>
      rename_i ih
      obtain ⟨ts,m,hr,rfl,rfl⟩ := h
      obtain ⟨pts,sm⟩ := ih _ _ _ hr ok hw hs trivial
      exact ⟨tuple _ pts,sm⟩
    case case13 =>
      rename_i ih
      obtain ⟨_,_,⟨rfl,rfl⟩,v,m,hv,rfl,rfl⟩ := h
      obtain ⟨pv,sm⟩ := ih _ _ _ _ hv (bindok _ _ _ (uv _) ok) hw hs trivial
      exact ⟨func _ _ (uv _) pv,sm⟩
    case case15 =>
      rename_i i1 i2
      obtain ⟨a,m,ha,b,n,hb,_,_,⟨_,s₁,h₁,rfl⟩,_,_,⟨_,s₂,h₂,rfl⟩,rfl,rfl⟩ := h
      obtain ⟨pa,sm⟩ := i1 _ _ _ ha ok hw hs trivial
      have wm := wf _ _ _ _ _ _ ⟨ha,hw⟩
      obtain ⟨pb,sn⟩ := i2 _ _ _ hb ok wm sm trivial
      have wn := wf _ _ _ _ _ _ ⟨hb,wm⟩
      have pbool := simple _ prims.2.1
      exact ⟨pbool,add _ _ _ _ h₂ (t_unify_wfs _ _ _ _ ⟨wn,h₁⟩) (add _ _ _ _ h₁ wn sn pa pbool) pb pbool⟩
    case case16 =>
      rename_i i1 i2 i3
      obtain ⟨a,m,ha,_,_,⟨_,s₁,h₁,rfl⟩,b,n,hb,c,z,hc,_,_,⟨_,s₂,h₂,rfl⟩,rfl,rfl⟩ := h
      obtain ⟨pa,sm⟩ := i1 _ _ _ ha ok hw hs trivial
      have wm := wf _ _ _ _ _ _ ⟨ha,hw⟩
      have w₁ := t_unify_wfs _ _ _ _ ⟨wm,h₁⟩
      obtain ⟨pb,sn⟩ := i2 _ _ _ hb ok w₁ (add _ _ _ _ h₁ wm sm pa (simple _ prims.2.1)) trivial
      have wn := wf _ _ _ _ _ _ ⟨hb,w₁⟩
      obtain ⟨pc,sz⟩ := i3 _ _ _ hc ok wn sn trivial
      exact ⟨pb,add _ _ _ _ h₂ (wf _ _ _ _ _ _ ⟨hc,wn⟩) sz pb pc⟩
    case case18 =>
      rename_i i1 i2
      obtain ⟨a,m,ha,_,_,⟨rfl,rfl⟩,_,z,hp',rfl,rfl⟩ := h
      obtain ⟨pa,sm⟩ := i1 _ _ _ ha ok hw hs trivial
      have wm := wf _ _ _ _ _ _ ⟨ha,hw⟩
      exact ⟨uv _,(i2 _ _ _ _ _ hp' ok wm sm ⟨pa,uv _⟩).2⟩
    case case28 =>
      rename_i i1 i2
      obtain ⟨v,m,hv,vs,z,hvs,rfl,rfl⟩ := h
      obtain ⟨pv,sm⟩ := i1 _ _ _ hv ok hw hs trivial
      obtain ⟨pvs,sz⟩ := i2 _ _ _ hvs ok (wf _ _ _ _ _ _ ⟨hv,hw⟩) sm trivial
      exact ⟨cons _ _ pv pvs,sz⟩
    case case30 =>
      rename_i i1 i2
      obtain ⟨_,_,⟨rfl,rfl⟩,v,m,hv,vs,z,hvs,rfl,rfl⟩ := h
      obtain ⟨pv,sm⟩ := i1 _ _ _ _ hv (bindok _ _ _ (uv _) ok) hw hs trivial
      obtain ⟨pvs,sz⟩ := i2 _ _ _ hvs ok (wf _ _ _ _ _ _ ⟨hv,hw⟩) sm trivial
      exact ⟨cons _ _ (func _ _ (uv _) pv) pvs,sz⟩
    all_goals try solve | grind (gen := 7) [t_unify_wfs]
  refine ⟨?_,?_,?_,?_⟩
  · rintro l ie e st t u h ⟨hp,hi,hs,hw⟩
    exact (H hp).1 _ _ _ _ _ _ h hi hw hs trivial
  · rintro l ie es st ts u h ⟨hp,hi,hs,hw⟩
    exact (H hp).2.2.1 _ _ _ _ _ _ h hi hw hs trivial
  · rintro l ie ps a b st u h ⟨hp,hi,hs,ha,hb,hw⟩
    exact ((H hp).2.2.2 _ _ _ _ _ _ _ _ h hi hw hs ⟨ha,hb⟩).2
  · rintro l ie fs st ts u h ⟨hp,hi,hs,hw⟩
    exact (H hp).2.1 _ _ _ _ _ _ h hi hw hs trivial
