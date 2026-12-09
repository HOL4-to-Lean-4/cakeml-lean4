import CakeML.Compiler.Inference.InferProps
noncomputable section
open Classical HOL infer infer_t inferProps typeSoundInvariants typeSystem unify «namespace»
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
example :
    (∀ ienv d st ienv' st', infer.infer_d ienv d st = (ml_monadBase.M_success ienv', st')
    ∧ infer.start_type_id ≤ st.next_id ∧ inferProps.inf_set_tids_ienv (HOL.count st.next_id) ienv
    → inferProps.inf_set_tids_ienv (HOL.count st'.next_id) ienv')
    ∧ (∀ ienv ds st ienv' st', infer.infer_ds ienv ds st = (ml_monadBase.M_success ienv', st')
    ∧ infer.start_type_id ≤ st.next_id ∧ inferProps.inf_set_tids_ienv (HOL.count st.next_id) ienv
    → inferProps.inf_set_tids_ienv (HOL.count st'.next_id) ienv') := by
  let P := fun n => inf_set_tids_subset (count n)
  let Env := fun n => inf_set_tids_ienv (count n)
  have more {n m e} (le : n ≤ m) (ok : Env n e) : Env m e := by
    have grow (t) (h : P n t) : P m t := fun _ hx => Nat.lt_of_lt_of_le (h _ hx) le
    refine ⟨fun x ⟨vs,t⟩ hl => grow _ (ok.1 _ _ hl),?_,fun x ⟨k,v⟩ hl => grow _ (ok.2.2 _ _ hl)⟩
    rintro x ⟨vs,ts,id⟩ hl
    obtain ⟨ht,hi⟩ := ok.2.1 _ _ hl
    exact ⟨(Aux.EVERY_iff ..).mpr (fun t hm => grow _ ((Aux.EVERY_iff ..).mp ht _ hm)),Nat.lt_of_lt_of_le hi le⟩
  have uv n i : P n (Infer_Tuvar i) := by simp [P,inf_set_tids_subset,inf_set_tids,SUBSET,EMPTY]
  have general {s xs n k out b} (h : generalise_list 0 0 FEMPTY (MAP (t_walkstar s) xs) = (k,b,out))
      (ws : t_wfs s) (hs : inf_set_tids_subst (count n) s) (hx : EVERY (P n) xs) : EVERY (P n) out := by
    have hr := generalise_inf_set_tids.2 _ _ _ _ _ _ _ h
    have trans (xs ys) (h : LIST_REL (inv_image Eq inf_set_tids) xs ys) (hx : EVERY (P n) xs) : EVERY (P n) ys := by
      induction xs generalizing ys with
      | nil => cases ys <;> simp_all [LIST_REL,EVERY]
      | cons t ts ih =>
        cases ys with
        | nil => trivial
        | cons v vs =>
          have eq : inf_set_tids t = inf_set_tids v := h.1
          refine ⟨?_,ih vs h.2 hx.2⟩
          simpa only [P,inf_set_tids_subset,← eq] using hx.1
    apply trans _ _ hr
    apply (Aux.EVERY_iff ..).mpr
    rintro t ht
    obtain ⟨x,hm,rfl⟩ := List.mem_map.mp ht
    exact t_walkstar_set_tids _ _ _ _ ⟨ws,hs,(Aux.EVERY_iff ..).mp hx x hm,rfl⟩
  have tname {n env} (hn : start_type_id ≤ n)
      (ok : nsAll (fun _ (p : List ast.tvarN × typeSystem.t) => P n (unconvert_t p.2)) env) (at' : ast.ast_t) :
      P n (unconvert_t (type_name_subst env at')) := by
    simp only [P,inf_set_tids_subset,inf_set_tids_unconvert] at *
    exact set_tids_subset_type_name_subst _ _ _ ⟨start_type_id_prim_tids_count _ hn,ok⟩
  have ctors (n env ds ids) (hn : start_type_id ≤ n)
      (ok : nsAll (fun _ (p : List ast.tvarN × typeSystem.t) => P n (unconvert_t p.2)) env)
      (hi : ∀ i ∈ ids, i < n) :
      nsAll (fun (_ : «namespace».id ast.modN ast.conN) (p : List ast.tvarN × List typeSystem.t × Nat) =>
        EVERY (fun t => P n (unconvert_t t)) p.2.1 ∧ count n p.2.2)
        (build_ctor_tenv env (ds : ast.type_def) ids) := by
    induction ds generalizing ids with
    | nil => cases ids <;> exact namespaceProps.nsAll_alist_to_ns _ _ trivial
    | cons d ds ih =>
      rcases d with ⟨vs,tn,cs⟩
      cases ids with
      | nil => exact namespaceProps.nsAll_alist_to_ns _ _ trivial
      | cons i ids =>
        apply namespaceProps.nsAll_nsAppend
        refine ⟨ih _ (fun _ h => hi _ (List.mem_cons_of_mem _ h)),namespaceProps.nsAll_alist_to_ns _ _ ?_⟩
        apply (Aux.EVERY_iff ..).mpr
        intro q hq
        simp only [REVERSE,MAP,List.mem_reverse,List.mem_map] at hq
        obtain ⟨⟨c,ats⟩,_,rfl⟩ := hq
        refine ⟨(Aux.EVERY_iff ..).mpr ?_,hi i (by simp)⟩
        intro t ht
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
        exact tname hn ok _
  apply infer.infer_d.mutual_induct
    (fun ie d => ∀ st v u, infer_d ie d st = (.M_success v,u) ∧ start_type_id ≤ st.next_id ∧ Env st.next_id ie → Env u.next_id v)
    (fun ie ds => ∀ st v u, infer_ds ie ds st = (.M_success v,u) ∧ start_type_id ≤ st.next_id ∧ Env st.next_id ie → Env u.next_id v)
  all_goals intros
  all_goals rename_i hh
  all_goals obtain ⟨h,hn,ok⟩ := hh
  all_goals first | rw [infer_d] at h | rw [infer_ds] at h
  all_goals try simp only [infer.instMonadAction,bind,pure,st_ex_bind_success,st_ex_return_success,
    init_state,get_next_uvar_success,check_dups_success,add_constraint_success,add_constraints_success,
    apply_subst_list,guard_success,n_fresh_uvar_success,n_fresh_id,check_type_definition_success,
    type_name_check_subst_success.1,type_name_check_subst_success.2,failwith_success,Prod.exists,
    Prod.mk.injEq,ml_monadBase.exc.M_success.injEq,true_and] at h
  case case1 =>
    rename_i ie loc p e st v u
    obtain ⟨_,_,rfl,_,_,⟨rfl,rfl⟩,a,m,he,b,bs,_,hp,_,n,⟨rfl,_⟩,_,_,⟨s,hu,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨_,rfl⟩,rfl,rfl⟩ := h
    let I := count st.next_id
    have pi := start_type_id_prim_tids_count _ hn
    have wi := (init_infer_state_wfs st).1
    obtain ⟨ca,sm⟩ := (infer_e_inf_set_tids I).1 _ _ _ _ _ _ he ⟨pi,ok,inf_set_tids_subst_FEMPTY _,wi⟩
    have wm := infer_e_wfs.1 _ _ _ _ _ _ ⟨he,wi⟩
    obtain ⟨cb,cbs,sn⟩ := (infer_p_inf_set_tids I).1 _ _ _ _ _ _ _ hp ⟨pi,ok,sm,wm⟩
    have wn := infer_p_wfs.1 _ _ _ _ _ _ _ ⟨wm,hp⟩
    have hs := (t_unify_set_tids I).1 _ _ _ wn _ ⟨sn,ca,cb,hu⟩
    have id₁ := infer_e_next_id_const.1 _ _ _ _ _ _ he
    change st.next_id = m.next_id at id₁
    have id₂ := infer_p_next_id_const.1 _ _ _ _ _ _ _ hp
    change Env n.next_id _
    rw [← id₂,← id₁]
    let ts := bs.map Prod.snd
    let g := generalise_list 0 0 FEMPTY (ts.map (t_walkstar s))
    have hg : generalise_list 0 0 FEMPTY (MAP (t_walkstar s) ts) = (g.1,g.2.1,g.2.2) := rfl
    have cts : EVERY (P st.next_id) ts := by
      apply (Aux.EVERY_iff ..).mpr
      rintro t ht
      obtain ⟨⟨x,t⟩,hm,rfl⟩ := List.mem_map.mp ht
      exact (Aux.EVERY_iff ..).mp cbs (x,t) hm
    have cg := general hg (t_unify_wfs _ _ _ _ ⟨wn,hu⟩) hs cts
    refine ⟨namespaceProps.nsAll_nsEmpty _,namespaceProps.nsAll_nsEmpty _,namespaceProps.nsAll_alist_to_ns _ _ ?_⟩
    apply (Aux.EVERY_iff ..).mpr
    rintro ⟨x,k,t⟩ ht
    rw [Aux.ZIP_eq] at ht
    obtain ⟨v,hv,heq⟩ := List.mem_map.mp (List.of_mem_zip ht).2
    cases heq
    exact (Aux.EVERY_iff ..).mp cg _ hv
  case case2 =>
    rename_i ie loc fs st v u
    obtain ⟨_,st,⟨rfl,_⟩,_,_,rfl,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,ts,m,hf,_,z,⟨_,_,hid,hc⟩,_,_,⟨rfl,rfl⟩,rfl,rfl⟩ := h
    simp only [init_infer_state,Nat.zero_add] at hf hc ⊢
    let xs := MAP Infer_Tuvar (COUNT_LIST fs.length)
    have cvs : EVERY (P st.next_id) xs := (Aux.EVERY_iff ..).mpr (by simp [xs,MAP,uv])
    have okf : Env st.next_id {ie with inf_v := nsAppend (alist_to_ns (MAP2 (fun (f,x,e) t => (f,0,t)) fs xs)) ie.inf_v} := by
      refine ⟨ok.1,ok.2.1,namespaceProps.nsAll_nsAppend _ _ _ ⟨namespaceProps.nsAll_alist_to_ns _ _ ?_,ok.2.2⟩⟩
      apply Aux.M3PartB.map2Every
      rintro ⟨f,x,e⟩ _ t ht
      exact (Aux.EVERY_iff ..).mp cvs t ht
    have hp := start_type_id_prim_tids_count _ hn
    obtain ⟨ct,sm⟩ := (infer_e_inf_set_tids (count st.next_id)).2.2.2 _ _ _ _ _ _ hf ⟨hp,okf,inf_set_tids_subst_FEMPTY _,Aux.M3PartB.emptyWfs⟩
    have wm := infer_e_wfs.2.2.2 _ _ _ _ _ _ ⟨hf,Aux.M3PartB.emptyWfs⟩
    have sz := pure_add_constraints_set_tids _ _ _ _ ⟨wm,by
      apply (Aux.EVERY_iff ..).mpr
      rintro t ht
      obtain ⟨p,hm,rfl⟩ := List.mem_map.mp ht
      rw [Aux.ZIP_eq] at hm
      exact (Aux.EVERY_iff ..).mp cvs _ (List.of_mem_zip hm).1,by
      apply (Aux.EVERY_iff ..).mpr
      rintro t ht
      obtain ⟨p,hm,rfl⟩ := List.mem_map.mp ht
      rw [Aux.ZIP_eq] at hm
      exact (Aux.EVERY_iff ..).mp ct _ (List.of_mem_zip hm).2,sm,hc⟩
    have id₁ := infer_e_next_id_const.2.2.2 _ _ _ _ _ _ hf
    change st.next_id = m.next_id at id₁
    rw [← hid,← id₁]
    let g := generalise_list 0 0 FEMPTY (MAP (t_walkstar z.subst) xs)
    have hg : generalise_list 0 0 FEMPTY (MAP (t_walkstar z.subst) xs) = (g.1,g.2.1,g.2.2) := rfl
    have cg := general hg (pure_add_constraints_wfs _ _ _ ⟨hc,wm⟩) sz cvs
    refine ⟨namespaceProps.nsAll_nsEmpty _,namespaceProps.nsAll_nsEmpty _,namespaceProps.nsAll_alist_to_ns _ _ ?_⟩
    apply Aux.M3PartB.map2Every
    rintro ⟨f,x,e⟩ _ t ht
    exact (Aux.EVERY_iff ..).mp cg t ht
  case case3 =>
    rename_i ie loc ds st v u
    obtain ⟨ids,_,⟨rfl,rfl⟩,_,_,⟨rfl,_⟩,rfl,rfl⟩ := h
    let ids := GENLIST (fun x => st.next_id + x) ds.length
    let n := st.next_id + ds.length
    have le : st.next_id ≤ n := Nat.le_add_right .. 
    have hi (i) (h : i ∈ ids) : i < n := by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (by simpa only [ids,Aux.GENLIST_eq] using h)
      exact Nat.add_lt_add_left (List.mem_range.mp hj) _
    let newT := alist_to_ns (m := ast.modN) (MAP2 (fun (vs,tn,_) i => (tn,vs,Tapp (vs.map Tvar) i)) ds ids)
    have ht : nsAll (fun _ (p : List ast.tvarN × typeSystem.t) => P n (unconvert_t p.2)) newT := by
      apply namespaceProps.nsAll_alist_to_ns
      apply Aux.M3PartB.map2Every
      rintro ⟨vs,tn,cs⟩ _ i hm
      have := hi i hm
      simp [P,inf_set_tids_subset,inf_set_tids_unconvert,set_tids,SUBSET,EMPTY,INSERT,BIGUNION,LIST_TO_SET,count,Function.comp_def, *]
    exact ⟨ht,ctors _ _ _ _ (Nat.le_trans hn le) (namespaceProps.nsAll_nsAppend _ _ _ ⟨ht,(more le ok).1⟩) hi,namespaceProps.nsAll_nsEmpty _⟩
  case case4 =>
    obtain ⟨_,_,⟨rfl,_⟩,_,_,⟨rfl,rfl,_,_⟩,rfl,rfl⟩ := h
    exact ⟨(namespaceProps.nsAll_nsSing ..).mpr (tname hn ok.1 _),namespaceProps.nsAll_nsEmpty _,namespaceProps.nsAll_nsEmpty _⟩
  case case5 =>
    obtain ⟨_,_,⟨rfl,rfl,_,_⟩,rfl,rfl⟩ := h
    refine ⟨namespaceProps.nsAll_nsEmpty _,(namespaceProps.nsAll_nsSing ..).mpr ⟨?_,?_⟩,namespaceProps.nsAll_nsEmpty _⟩
    · apply (Aux.EVERY_iff ..).mpr
      rintro t ht
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
      exact tname hn ok.1 _
    · have hp := start_type_id_prim_tids_count _ hn
      exact ((Aux.EVERY_iff ..).mp hp Texn_num (by simp [prim_type_nums])).2 trivial
  case case6 =>
    rename_i ie loc path st v u
    cases ho : open_ienv path ie <;> simp [infer_open,ho,st_ex_return_success,failwith_success] at h
    obtain ⟨rfl,rfl⟩ := h
    exact inf_set_tids_ienv_open_ienv _ _ _ _ ⟨ok,ho⟩
  case case8 =>
    rename_i ih st out u
    obtain ⟨v,m,hr,rfl,rfl⟩ := h
    obtain ⟨ct,cc,cv⟩ := ih _ _ _ ⟨hr,hn,ok⟩
    exact ⟨(namespaceProps.nsAll_nsLift _ _ _).mpr ct,(namespaceProps.nsAll_nsLift _ _ _).mpr cc,(namespaceProps.nsAll_nsLift _ _ _).mpr cv⟩
  case case10 =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨namespaceProps.nsAll_nsEmpty _,namespaceProps.nsAll_nsEmpty _,namespaceProps.nsAll_nsEmpty _⟩
  all_goals have md := infer_d_next_id_mono.1
  all_goals have ms := infer_d_next_id_mono.2
  all_goals grind [inf_set_tids_ienv_extend_dec_ienv]
