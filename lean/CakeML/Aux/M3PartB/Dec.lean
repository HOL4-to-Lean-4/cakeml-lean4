import CakeML.Compiler.Inference.InferProps
noncomputable section
open Classical HOL infer infer_t inferProps typeSoundInvariants typeSystem unify «namespace»
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
example :
    (∀ ienv d st1 st2 ienv', infer.infer_d ienv d st1 = (ml_monadBase.M_success ienv', st2)
    ∧ inferProps.ienv_ok HOL.EMPTY ienv → inferProps.ienv_ok HOL.EMPTY ienv')
    ∧ (∀ ienv ds st1 st2 ienv', infer.infer_ds ienv ds st1 = (ml_monadBase.M_success ienv', st2)
    ∧ inferProps.ienv_ok HOL.EMPTY ienv → inferProps.ienv_ok HOL.EMPTY ienv') := by
  have generalized {s ts n out b N}
      (h : generalise_list 0 0 FEMPTY (MAP (t_walkstar s) ts) = (n,b,out)) (hw : t_wfs s)
      (hs : check_s 0 (count N) s) (hts : EVERY (check_t 0 (count N)) ts) : EVERY (check_t n EMPTY) out := by
    obtain ⟨ec,z,rfl,wz,comp,_⟩ := generalise_complete (fun _ => True) Ttup_num _ _ _ _ _ _ _ ⟨h,hw,hs,hts⟩
    have complete (t) (ht : check_t 0 (count N) t) : check_t n EMPTY (t_walkstar z t) := by
      induction t using Aux.M3PartB.inferTypeInd with
      | uv j => exact comp.2.2 _ (comp.2.1 _ (by simpa [check_t] using ht))
      | db j => simp [check_t] at ht
      | app ts tc ih =>
        rw [(t_walkstar_eqn1 z 0 ts tc wz).2]
        simp only [check_t] at ht
        simpa [check_t,MAP] using fun t h => ih t h (ht t h)
    apply (Aux.EVERY_iff ..).mpr
    rintro v hv
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hv
    exact complete _ ((Aux.EVERY_iff ..).mp hts t hm)
  have empty {m : Type} : ienv_val_ok EMPTY (nsEmpty (m := m) (n := ast.varN)) := namespaceProps.nsAll_nsEmpty _
  have zero : count 0 = EMPTY := by funext x; apply propext; simp [count,EMPTY]
  have clean (n) : check_s 0 (count n) (FEMPTY : fmap Nat infer_t) := by simp [check_s,FDOM,FEMPTY]
  apply infer.infer_d.mutual_induct
    (fun ie d => ∀ st u v, infer_d ie d st = (.M_success v,u) ∧ ienv_ok EMPTY ie → ienv_ok EMPTY v)
    (fun ie ds => ∀ st u v, infer_ds ie ds st = (.M_success v,u) ∧ ienv_ok EMPTY ie → ienv_ok EMPTY v)
  all_goals intros
  all_goals rename_i hh
  all_goals obtain ⟨h,ok⟩ := hh
  all_goals first | rw [infer_d] at h | rw [infer_ds] at h
  all_goals try simp only [infer.instMonadAction,bind,pure,st_ex_bind_success,st_ex_return_success,
    init_state,get_next_uvar_success,check_dups_success,add_constraint_success,add_constraints_success,
    apply_subst_list,guard_success,n_fresh_uvar_success,n_fresh_id,check_type_definition_success,
    type_name_check_subst_success.1,type_name_check_subst_success.2,failwith_success,Prod.exists,
    Prod.mk.injEq,ml_monadBase.exc.M_success.injEq,true_and] at h
  case case1 =>
    rename_i ie loc p e st u v
    obtain ⟨_,_,rfl,_,_,⟨rfl,rfl⟩,a,m,he,b,bs,_,hp,_,n,⟨rfl,_⟩,_,_,⟨s,hu,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨_,rfl⟩,rfl,rfl⟩ := h
    have wi := (init_infer_state_wfs st).1
    have oi : ienv_ok (count (init_infer_state st).next_uvar) ie := by
      simpa only [init_infer_state_next_uvar,zero] using ok
    have sm := infer_e_check_s.1 _ _ _ _ _ _ 0 ⟨he,wi,oi,clean _⟩
    have ca := infer_e_check_t.1 _ _ _ _ _ _ ⟨he,oi.1⟩
    have wm := infer_e_wfs.1 _ _ _ _ _ _ ⟨he,wi⟩
    have sn := infer_p_check_s.1 _ _ _ _ _ _ _ 0 ⟨hp,wm,ok.2.1,ok.2.2,sm⟩
    have wn := infer_p_wfs.1 _ _ _ _ _ _ _ ⟨wm,hp⟩
    obtain ⟨cbs,cb⟩ := infer_p_check_t.1 _ _ _ _ _ _ _ hp
    have le := infer_p_next_uvar_mono.1 _ _ _ _ _ _ _ hp
    have cs := t_unify_check_s _ _ _ _ _ _ ⟨hu,wn,sn,check_t_more4.1 _ _ _ ca _ le,cb⟩
    let ts := bs.map Prod.snd
    let g := generalise_list 0 0 FEMPTY (ts.map (t_walkstar s))
    have hg : generalise_list 0 0 FEMPTY (MAP (t_walkstar s) ts) = (g.1,g.2.1,g.2.2) := rfl
    have cts : EVERY (check_t 0 (count n.next_uvar)) ts := by
      apply (Aux.EVERY_iff ..).mpr
      rintro t ht
      obtain ⟨⟨x,t⟩,hm,rfl⟩ := List.mem_map.mp ht
      exact (Aux.EVERY_iff ..).mp cbs (x,t) hm
    have cg := generalized hg (t_unify_wfs _ _ _ _ ⟨wn,hu⟩) cs cts
    refine ⟨namespaceProps.nsAll_alist_to_ns _ _ ?_,typeSysProps.tenv_ctor_ok_nsEmpty,typeSysProps.tenv_abbrev_ok_nsEmpty⟩
    apply (Aux.EVERY_iff ..).mpr
    rintro ⟨x,k,t⟩ ht
    rw [Aux.ZIP_eq] at ht
    obtain ⟨v,hv,heq⟩ := List.mem_map.mp (List.of_mem_zip ht).2
    cases heq
    exact (Aux.EVERY_iff ..).mp cg _ hv
  case case2 =>
    rename_i ie loc fs st u v
    obtain ⟨_,_,⟨rfl,_⟩,_,_,rfl,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,ts,m,hf,_,z,⟨_,hn,_,hc⟩,_,_,⟨rfl,rfl⟩,rfl,rfl⟩ := h
    let vars := MAP (fun i => Infer_Tuvar (0 + i)) (COUNT_LIST fs.length)
    have oi : ienv_ok (count fs.length) ie := ienv_ok_more 0 _ _ ⟨by rwa [zero],Nat.zero_le _⟩
    have okf : ienv_ok (count fs.length) {ie with inf_v := nsAppend (alist_to_ns (MAP2 (fun (f,x,e) t => (f,0,t)) fs vars)) ie.inf_v} := by
      refine ⟨namespaceProps.nsAll_nsAppend _ _ _ ⟨?_,oi.1⟩,oi.2⟩
      simpa [vars] using check_env_letrec_lem2 (δ := ast.modN) fs
    simp only [init_infer_state, Nat.zero_add] at hf hn hc ⊢
    simp only [vars,Nat.zero_add] at okf
    have cts := infer_e_check_t.2.2.2 _ _ _ _ _ _ ⟨hf,okf.1⟩
    have wm := infer_e_wfs.2.2.2 _ _ _ _ _ _ ⟨hf,Aux.M3PartB.emptyWfs⟩
    have sm := infer_e_check_s.2.2.2 _ _ _ _ _ _ 0 ⟨hf,Aux.M3PartB.emptyWfs,okf,clean _⟩
    have le : fs.length ≤ m.next_uvar := infer_e_next_uvar_mono.2.2.2 _ _ _ _ _ _ hf
    have cvs : EVERY (check_t 0 (count m.next_uvar)) (MAP Infer_Tuvar (COUNT_LIST fs.length)) := by
      apply (Aux.EVERY_iff ..).mpr
      simp only [MAP,Aux.COUNT_LIST_eq,List.forall_mem_map,List.mem_range,check_t,count]
      omega
    have sz := pure_add_constraints_check_s _ _ _ _ _ ⟨hc,wm,by
      apply (Aux.EVERY_iff ..).mpr
      rintro ⟨a,b⟩ hab
      rw [Aux.ZIP_eq] at hab
      exact ⟨(Aux.EVERY_iff ..).mp cvs _ (List.of_mem_zip hab).1,(Aux.EVERY_iff ..).mp cts _ (List.of_mem_zip hab).2⟩,sm⟩
    let xs := MAP Infer_Tuvar (COUNT_LIST fs.length)
    let g := generalise_list 0 0 FEMPTY (MAP (t_walkstar z.subst) xs)
    have hg : generalise_list 0 0 FEMPTY (MAP (t_walkstar z.subst) xs) = (g.1,g.2.1,g.2.2) := rfl
    have cg := generalized hg (pure_add_constraints_wfs _ _ _ ⟨hc,wm⟩) sz cvs
    refine ⟨namespaceProps.nsAll_alist_to_ns _ _ ?_,typeSysProps.tenv_ctor_ok_nsEmpty,typeSysProps.tenv_abbrev_ok_nsEmpty⟩
    apply Aux.M3PartB.map2Every
    rintro ⟨f,x,e⟩ _ t ht
    exact (Aux.EVERY_iff ..).mp cg t ht
  case case3 =>
    rename_i ie loc ds st u v
    obtain ⟨ids,_,⟨rfl,rfl⟩,_,_,⟨rfl,hc⟩,rfl,rfl⟩ := h
    let ids := GENLIST (fun x => st.next_id + x) ds.length
    let newT := alist_to_ns (m := ast.modN) (MAP2 (fun (vs,tn,_) i => (tn,vs,Tapp (vs.map Tvar) i)) ds ids)
    have ht : tenv_abbrev_ok newT := by
      apply namespaceProps.nsAll_alist_to_ns
      apply Aux.M3PartB.map2Every
      rintro ⟨vs,tn,cs⟩ _ i _
      simp [check_freevars,Aux.EVERY_iff,MEM]
    exact ⟨empty,typeSysProps.check_ctor_tenv_ok _ _ _ ⟨by simp [LENGTH,Aux.GENLIST_eq],hc,
      namespaceProps.nsAll_nsAppend _ _ _ ⟨ht,ok.2.2⟩⟩,ht⟩
  case case4 =>
    obtain ⟨_,_,_,_,_,⟨_,rfl,hfv,hn⟩,rfl,_⟩ := h
    exact ⟨empty,typeSysProps.tenv_ctor_ok_nsEmpty,(namespaceProps.nsAll_nsSing ..).mpr
      (typeSysProps.check_freevars_type_name_subst _ _ _ _ ⟨ok.2.2,hn,hfv⟩)⟩
  case case5 =>
    obtain ⟨_,_,⟨_,rfl,hfv,hn⟩,rfl,_⟩ := h
    refine ⟨empty,(namespaceProps.nsAll_nsSing ..).mpr ?_,typeSysProps.tenv_abbrev_ok_nsEmpty⟩
    apply (Aux.EVERY_iff ..).mpr
    rintro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact typeSysProps.check_freevars_type_name_subst _ _ _ _ ⟨ok.2.2,(Aux.EVERY_iff ..).mp hn _ hx,(Aux.EVERY_iff ..).mp hfv _ hx⟩
  case case6 =>
    rename_i ie loc path st u v
    cases ho : open_ienv path ie <;> simp [infer_open,ho,st_ex_return_success,failwith_success] at h
    exact h.1 ▸ ienv_ok_open_ienv _ _ _ _ ⟨ok,ho⟩
  case case8 =>
    rename_i ih st u out
    obtain ⟨v,m,hr,rfl,_⟩ := h
    obtain ⟨cv,cc,ct⟩ := ih _ _ _ ⟨hr,ok⟩
    exact ⟨(namespaceProps.nsAll_nsLift _ _ _).mpr cv,(namespaceProps.nsAll_nsLift _ _ _).mpr cc,(namespaceProps.nsAll_nsLift _ _ _).mpr ct⟩
  case case10 =>
    obtain ⟨rfl,_⟩ := h
    exact ⟨empty,typeSysProps.tenv_ctor_ok_nsEmpty,typeSysProps.tenv_abbrev_ok_nsEmpty⟩
  all_goals try solve | grind [ienv_ok_extend_dec_ienv]
