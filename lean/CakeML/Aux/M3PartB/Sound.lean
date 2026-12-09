import CakeML.Compiler.Inference.Proofs.InferSound
import CakeML.Aux.M3PartB.Schemes
noncomputable section
open Classical HOL infer infer_t inferProps typeSoundInvariants typeSystem unify «namespace» envRel infer_eComplete infer_eSound inferSound
set_option maxHeartbeats 2000000
example :
    (∀ ienv d tenv st1 st2 ienv', infer.infer_d ienv d st1 = (ml_monadBase.M_success ienv', st2)
    ∧ envRel.env_rel tenv ienv ∧ infer.start_type_id ≤ st1.next_id ∧ ast.dopen_free_dec d
    → typeSystem.type_d True tenv d (inferSound.set_ids st1.next_id st2.next_id) (envRel.ienv_to_tenv ienv'))
    ∧ (∀ ienv ds tenv st1 st2 ienv', infer.infer_ds ienv ds st1 = (ml_monadBase.M_success ienv', st2)
    ∧ envRel.env_rel tenv ienv ∧ infer.start_type_id ≤ st1.next_id ∧ HOL.EVERY ast.dopen_free_dec ds
    → typeSystem.type_ds True tenv ds (inferSound.set_ids st1.next_id st2.next_id) (envRel.ienv_to_tenv ienv')) := by
  have zero : count 0 = EMPTY := by funext x; simp [count,EMPTY]
  have clean (n) : check_s 0 (count n) (FEMPTY : fmap Nat infer_t) := by simp [check_s,FDOM,FEMPTY]
  have dis (a b c) : DISJOINT (set_ids a b) (set_ids b c) :=
    (Aux.DISJOINT_iff ..).mpr (fun x h => (Nat.not_lt_of_ge h.2.1) h.1.2)
  have mapValues {α β γ : Type} (f : α → β → γ) {δ : Type} (g : δ → β) (as : List α) (ds : List δ) :
      MAP2 (fun a d => f a (g d)) as ds = MAP2 f as (MAP g ds) := by
    induction as generalizing ds with
    | nil => cases ds <;> rfl
    | cons a as ih => cases ds <;> simp [MAP2,MAP,ih]
  apply infer_d.mutual_induct
  all_goals intros
  all_goals rename_i te st u out hh
  all_goals obtain ⟨h,rel,hl,hopen⟩ := hh
  all_goals have ok := rel.1
  all_goals have sound := rel.2.2.2.1
  all_goals have complete := rel.2.2.2.2
  all_goals first | rw [infer_d] at h | rw [infer_ds] at h
  all_goals try simp only [infer.instMonadAction,bind,pure,st_ex_bind_success,st_ex_return_success,
    init_state,get_next_uvar_success,check_dups_success,add_constraint_success,add_constraints_success,
    apply_subst_list,guard_success,n_fresh_uvar_success,n_fresh_id,check_type_definition_success,
    type_name_check_subst_success.1,type_name_check_subst_success.2,failwith_success,Prod.exists,
    Prod.mk.injEq,ml_monadBase.exc.M_success.injEq,true_and] at h
  case case1 =>
    rename_i ie loc p e
    obtain ⟨_,_,rfl,_,_,⟨rfl,rfl⟩,a,m,he,b,bs,_,hp,_,n,⟨rfl,hd⟩,_,_,⟨s,hu,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨guard,rfl⟩,rfl,rfl⟩ := h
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
    have ws := t_unify_wfs _ _ _ _ ⟨wn,hu⟩
    obtain ⟨ec,z,hout,wz,comp,cg⟩ := Aux.M3PartB.principalCompletion hg ws cs cts
    have ic := sub_completion_unify2 _ _ _ _ _ _ _ _ ⟨hu,comp⟩
    obtain ⟨pec,ce⟩ := sub_completion_infer_p.1 _ _ _ _ _ _ _ _ _ _ ⟨hp,ic⟩
    have rs := env_rel_e_sound_empty_to _ _ _ _ ⟨wz,ok,sound⟩
    have rs' := env_rel_sound_extend_tvs _ _ _ () g.1 ⟨wz,rs⟩
    have nz : num_tvs (bind_tvar g.1 Empty) = g.1 := by cases g.1 <;> simp [bind_tvar,num_tvs]
    have et := infer_e_sound.1 _ _ _ _ _ _ _ _ _ _ ⟨he,oi,rs',wi,by simpa only [nz] using ce⟩
    have pt := infer_p_sound.1 _ _ _ _ _ _ _ _ _ _ _ ⟨hp,wm,rel.2.1.2.1,sound.2.1,sound.1,rel.2.1.2.2,ic⟩
    have eqv : t_walkstar z a = t_walkstar z b :=
      (t_compat_pure_add_constraints_2 _ _ _ ⟨wn,ic.1⟩).1
    rw [eqv] at et
    have hd' : ALL_DISTINCT (ast.pat_bindings p) := infer_p_bindings.1 _ _ _ _ _ _ _ hp ▸ hd
    have ei := infer_e_next_id_const.1 _ _ _ _ _ _ he
    have pi := infer_p_next_id_const.1 _ _ _ _ _ _ _ hp
    change st.next_id = m.next_id at ei
    change type_d True te _ (set_ids st.next_id n.next_id) (ienv_to_tenv ⟨alist_to_ns (ZIP (bs.map Prod.fst,g.2.2.map (fun t => (g.1,t)))),nsEmpty,nsEmpty⟩)
    rw [← pi,← ei,set_ids_same,hout,Aux.M3PartB.mappedSchemes]
    by_cases hv : is_value e
    · refine .dlet_poly hv hd' pt et ?_
      rintro _ k' bs' t' ⟨hp',he'⟩
      obtain ⟨a',b',ps',m',n',s',ec',z',ei',pi',ui',cc,fd,_,_,_,_,henv⟩ :=
        type_eDeterm.infer_pe_complete _ _ _ _ _ _ _ _ _ ⟨ok,env_rel_complete_bind _ _ _ complete,hd',hp',he'⟩
      rw [he] at ei'; cases ei'
      rw [hp] at pi'; cases pi'
      rw [hu] at ui'; cases ui'
      rw [← henv]
      have princ := Aux.M3PartB.generalisedSchemes hg ws cs cts cc fd cg
      rw [hout] at princ
      simpa [ts,convert_env,tenv_add_tvs,MAP,List.map_map,Function.comp_def] using princ
    · have gzero : g.1 = 0 := guard.resolve_right hv
      rw [gzero] at et pt ⊢
      simp only [typeSysProps.bind_tvar0] at et
      refine .dlet_mono (fun _ => ⟨hv,?_⟩) hd' pt et
      apply type_eDeterm.infer_e_type_pe_determ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hd,ok,complete,he,hp,hu,?_⟩
      have gr := hg
      rw [gzero] at gr
      have cv : EVERY (check_t 0 (count n.next_uvar)) (MAP (t_walkstar s) ts) := by
        apply (Aux.EVERY_iff ..).mpr
        rintro v hm
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
        apply t_walkstar_check _ _ _ _ ⟨ws,check_s_more5 _ _ _ _ ⟨cs,fun _ h => Or.inl h⟩,?_⟩
        exact Aux.M3PartB.checkMono (Nat.le_refl _) (fun _ h => Or.inl h) _ ((Aux.EVERY_iff ..).mp cts t ht)
      have closed := (generalise_none.2 _ _ _ _ ⟨cv,gr⟩).2
      apply (Aux.EVERY_iff ..).mpr
      rintro ⟨x,t⟩ hx
      exact (Aux.EVERY_iff ..).mp closed _ (List.mem_map.mpr ⟨t,List.mem_map.mpr ⟨(x,t),hx,rfl⟩,rfl⟩)
  case case2 =>
    rename_i ie loc fs
    obtain ⟨_,st,⟨rfl,hd⟩,_,_,rfl,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,ts,m,hf,_,z,⟨hlen,hn,hid,hc⟩,_,_,⟨rfl,rfl⟩,rfl,rfl⟩ := h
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
    have wz := pure_add_constraints_wfs _ _ _ ⟨hc,wm⟩
    obtain ⟨ec,s,hout,ws,comp,cg⟩ := Aux.M3PartB.principalCompletion hg wz sz cvs
    have cf := sub_completion_add_constraints _ _ _ _ _ _ _ ⟨hc,comp⟩
    have lxs : xs.length = fs.length := by simp [xs,MAP,Aux.COUNT_LIST_eq]
    have lt : fs.length = ts.length := infer_funs_length _ _ _ _ _ _ hf
    have wl : xs.map (t_walkstar z.subst) = ts.map (t_walkstar z.subst) := by
      have relw := t_compat_pure_add_constraints_2 _ _ _ ⟨wm,hc⟩
      have aux (vs us : List infer_t) (h : vs.length = us.length)
          (hr : EVERY (fun (a,b) => t_walkstar z.subst a = t_walkstar z.subst b) (ZIP (vs,us))) :
          vs.map (t_walkstar z.subst) = us.map (t_walkstar z.subst) := by
        induction vs generalizing us with
        | nil =>
          cases us with
          | nil => rfl
          | cons a as => cases h
        | cons v vs ih =>
          cases us with
          | nil => simp at h
          | cons u us =>
            rw [Aux.ZIP_eq,List.zip_cons_cons] at hr
            simp [hr.1,ih _ (by simpa using h) (Aux.ZIP_eq .. ▸ hr.2)]
      exact aux _ _ (lxs.trans lt) relw
    have wl' := sub_completion_apply_list _ _ _ _ _ _ _ ⟨wz,wl,comp⟩
    let binds := MAP2 (fun (f,x,e) t => (f,convert_t t)) fs g.2.2
    have eqbind : binds = MAP2 (fun (f,x,e) t => (f,convert_t (t_walkstar s t))) fs ts := by
      change MAP2 _ _ g.2.2 = _
      rw [hout]
      change MAP2 _ _ (MAP (t_walkstar s) xs) = _
      rw [wl']
      exact (mapValues (fun f t => (f.1,convert_t t)) (t_walkstar s) fs ts).symm
    have rs := env_rel_e_sound_empty_to _ _ _ _ ⟨ws,ok,sound⟩
    have rs' := env_rel_sound_extend_tvs _ _ _ () g.1 ⟨ws,rs⟩
    have nz : num_tvs (bind_tvar g.1 Empty) = g.1 := by cases g.1 <;> simp [bind_tvar,num_tvs]
    have rsf := env_rel_e_sound_letrec_merge0 fs ie te (bind_tvar g.1 Empty) s 0 ⟨ws,by rw [nz]; exact comp.2.2,by
      simp only [Nat.zero_add,LENGTH]
      intro i hi
      apply comp.2.1
      exact Nat.lt_of_lt_of_le hi le,rs'⟩
    have bindmap (vs : List infer_t) : MAP2 (fun (f,x,e) t => (f,convert_t t)) fs vs =
        MAP2 (fun (f,x,e) t => (f,t)) fs (MAP convert_t vs) := by
      exact mapValues (fun f t => (f.1,t)) convert_t fs vs
    have eb : MAP2 (fun (f,x,e) t => (f,t)) fs (MAP (fun i => convert_t (t_walkstar s (Infer_Tuvar (0+i)))) (COUNT_LIST (LENGTH fs))) = binds := by
      change _ = MAP2 _ _ g.2.2
      rw [hout,bindmap]; simp [xs,MAP,List.map_map,Function.comp_def]
    rw [eb] at rsf
    simp only [Nat.zero_add] at rsf
    have typed := infer_e_sound.2.2.2 _ _ _ _ _ _ _ _ _ _ ⟨hf,okf,rsf,Aux.M3PartB.emptyWfs,by simpa only [typeSysProps.num_tvs_bind_var_list,nz] using cf,hd⟩
    change type_funs te _ fs (MAP2 (fun (f,x,e) t => (f,convert_t (t_walkstar s t))) fs ts) at typed
    rw [← eqbind] at typed
    have id₁ := infer_e_next_id_const.2.2.2 _ _ _ _ _ _ hf
    change st.next_id = m.next_id at id₁
    rw [← hid,← id₁,set_ids_same]
    change type_d True te _ EMPTY (ienv_to_tenv ⟨alist_to_ns (MAP2 (fun (f,x,e) t => (f,g.1,t)) fs g.2.2),nsEmpty,nsEmpty⟩)
    rw [Aux.M3PartB.funSchemes]
    apply type_d.dletrec (bindings := binds) (tvs := g.1) typed
    rintro _ k' bs' ht'
    obtain ⟨ts',m',z',cs',s',hf',hn',hid',hc',_,cc,fd,eqbs⟩ := type_eDeterm.infer_funs_complete _ _ _ _ _ ⟨some loc,ie.inf_t⟩ st ⟨ok,rel.2.1,complete,ht'⟩
    simp only [init_infer_state,Nat.zero_add] at hf' hc'
    have hrEq := hf.symm.trans hf'
    cases hrEq
    have heq := pure_add_constraints_functional _ _ _ _ ⟨wm,hc',hc⟩
    rw [heq,← hn'] at cc
    rw [← hn'] at fd
    have princ := Aux.M3PartB.generalisedSchemes hg wz sz cvs cc fd cg
    have wl'' := sub_completion_apply_list _ _ _ _ _ _ _ ⟨wz,wl,cc⟩
    have fstmap : MAP Prod.snd binds = g.2.2.map convert_t := by
      rw [show binds = _ from bindmap g.2.2]
      apply Aux.M3PartB.fstMap2
      rw [hout]; simp [MAP,lxs]
    have bsmap (k0 : Nat) (ls : List (ast.varN × typeSystem.t)) :
        MAP Prod.snd (tenv_add_tvs k0 ls) = (ls.map Prod.snd).map (fun t => (k0,t)) := by simp [MAP,tenv_add_tvs,List.map_map,Function.comp_def]
    rw [bsmap,bsmap]
    change EVERY2 _ ((MAP Prod.snd bs').map _) ((MAP Prod.snd binds).map _)
    rw [eqbs,fstmap]
    have mapped : MAP (convert_t ∘ t_walkstar s') ts = (MAP (t_walkstar s') ts).map convert_t := by
      simp [MAP,List.map_map]
    rw [mapped,← wl'']
    simpa only [MAP,List.map_map,Function.comp_def] using princ
  case case3 =>
    rename_i ie loc ds
    obtain ⟨ids,_,⟨rfl,rfl⟩,_,_,⟨rfl,hc⟩,rfl,rfl⟩ := h
    let ids := GENLIST (fun x => st.next_id + x) ds.length
    have idsEq : set_ids st.next_id (st.next_id + ds.length) = LIST_TO_SET ids := by
      rw [set_ids_eq]; simp [ids,Nat.add_comm]
    have hd : ALL_DISTINCT ids := by
      rw [Aux.ALL_DISTINCT_iff]
      simp only [ids,Aux.GENLIST_eq]
      exact Aux.nodup_map_inj _ (fun _ _ h => Nat.add_left_cancel h) List.nodup_range
    have hi : DISJOINT (LIST_TO_SET ids) (LIST_TO_SET (Tlist_num :: Tbool_num :: prim_type_nums)) := by
      apply (Aux.DISJOINT_iff ..).mpr
      rintro x ⟨hx,hp⟩
      have h₁ : st.next_id ≤ x := ((congrFun idsEq x).mpr hx).1
      have h₂ := ((Aux.EVERY_iff ..).mp (start_type_id_prim_tids_count _ hl) x hp).mpr trivial
      exact Nat.not_lt_of_ge h₁ h₂
    simp only [ienv_to_tenv,namespaceProps.nsMap_nsEmpty]
    change type_d True te _ (set_ids st.next_id (st.next_id + ds.length)) _
    rw [idsEq]
    rw [sound.1] at hc ⊢
    exact .dtype hd hi hc (by simp [ids,LENGTH,Aux.GENLIST_eq]) rfl
  case case4 =>
    obtain ⟨_,_,⟨rfl,hd⟩,_,_,⟨rfl,rfl,hfv,hn⟩,rfl,rfl⟩ := h
    simp only [ienv_to_tenv,namespaceProps.nsMap_nsEmpty,set_ids_same,sound.1] at *
    exact .dtabbrev hfv hn hd
  case case5 =>
    obtain ⟨_,_,⟨rfl,rfl,hfv,hn⟩,rfl,rfl⟩ := h
    simp only [ienv_to_tenv,namespaceProps.nsMap_nsEmpty,set_ids_same,sound.1] at *
    exact .dexn hfv hn
  case case6 => simp [ast.dopen_free_dec] at hopen
  case case8 =>
    rename_i ih
    obtain ⟨v,m,hr,rfl,rfl⟩ := h
    rw [ienv_to_tenv_lift]
    exact .dmod (ih _ _ _ _ ⟨hr,rel,hl,by simpa [ast.dopen_free_dec] using hopen⟩)
  case case9 =>
    rename_i i1 i2
    obtain ⟨v,m,hv,hw⟩ := h
    simp only [ast.dopen_free_dec] at hopen
    have ht := i1 _ _ _ _ ⟨hv,rel,hl,hopen.1⟩
    have rt := env_rel_ienv_to_tenv _ (infer_d_check.2 _ _ _ _ _ ⟨hv,ok⟩)
    have hm := infer_d_next_id_mono.2 _ _ _ _ _ hv
    have hu := infer_d_next_id_mono.2 _ _ _ _ _ hw
    have hz := i2 v _ _ _ _ ⟨hw,env_rel_extend _ _ _ _ ⟨rt,rel⟩,Nat.le_trans hl hm,hopen.2⟩
    rw [set_ids_eq_union _ _ _ ⟨hm,hu⟩]
    exact .dlocal ht hz (dis ..)
  case case10 =>
    obtain ⟨rfl,rfl⟩ := h
    simp only [ienv_to_tenv,namespaceProps.nsMap_nsEmpty,set_ids_same]
    exact .nil
  case case11 =>
    rename_i i1 i2
    obtain ⟨v,m,hv,w,_,hw,rfl,rfl⟩ := h
    have ht := i1 _ _ _ _ ⟨hv,rel,hl,hopen.1⟩
    have rt := env_rel_ienv_to_tenv _ (infer_d_check.1 _ _ _ _ _ ⟨hv,ok⟩)
    have hm := infer_d_next_id_mono.1 _ _ _ _ _ hv
    have hu := infer_d_next_id_mono.2 _ _ _ _ _ hw
    have hz := i2 v _ _ _ _ ⟨hw,env_rel_extend _ _ _ _ ⟨rt,rel⟩,Nat.le_trans hl hm,hopen.2⟩
    rw [set_ids_eq_union _ _ _ ⟨hm,hu⟩,ienv_to_tenv_extend]
    exact .cons ht hz (dis ..)
