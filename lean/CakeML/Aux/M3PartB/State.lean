import CakeML.Compiler.Inference.InferProps
noncomputable section
open Classical HOL infer infer_t inferProps typeSoundInvariants typeSystem unify «namespace»
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
example :
    (∀ l ienv e st st' t tvs, infer.infer_e l ienv e st = (ml_monadBase.M_success t, st') ∧ unify.t_wfs st.subst
    ∧ inferProps.ienv_ok (HOL.count st.next_uvar) ienv ∧ infer.check_s tvs (HOL.count st.next_uvar) st.subst
    → infer.check_s tvs (HOL.count st'.next_uvar) st'.subst)
    ∧ (∀ l ienv es st st' ts tvs, infer.infer_es l ienv es st = (ml_monadBase.M_success ts, st')
    ∧ unify.t_wfs st.subst ∧ inferProps.ienv_ok (HOL.count st.next_uvar) ienv
    ∧ infer.check_s tvs (HOL.count st.next_uvar) st.subst → infer.check_s tvs (HOL.count st'.next_uvar) st'.subst)
    ∧ (∀ l ienv pes t1 t2 st st' tvs, infer.infer_pes l ienv pes t1 t2 st = (ml_monadBase.M_success (), st')
    ∧ unify.t_wfs st.subst ∧ inferProps.ienv_ok (HOL.count st.next_uvar) ienv
    ∧ infer.check_t 0 (HOL.count st.next_uvar) t1 ∧ infer.check_t 0 (HOL.count st.next_uvar) t2
    ∧ infer.check_s tvs (HOL.count st.next_uvar) st.subst → infer.check_s tvs (HOL.count st'.next_uvar) st'.subst)
    ∧ (∀ l ienv funs st st' ts' tvs, infer.infer_funs l ienv funs st = (ml_monadBase.M_success ts', st')
    ∧ unify.t_wfs st.subst ∧ inferProps.ienv_ok (HOL.count st.next_uvar) ienv
    ∧ infer.check_s tvs (HOL.count st.next_uvar) st.subst → infer.check_s tvs (HOL.count st'.next_uvar) st'.subst) := by
  let T := fun n => check_t 0 (count n)
  let E {α : Type} (k : Nat) (ie : inf_env) (P : Nat → Prop)
      (act : infer_st → ml_monadBase.exc α (Option ast.locs × mlstring.mlstring) × infer_st) :=
    ∀ st t u, act st = (.M_success t,u) → ienv_ok (count st.next_uvar) ie →
    t_wfs st.subst → check_s k (count st.next_uvar) st.subst → P st.next_uvar →
    check_s k (count u.next_uvar) u.subst
  have H (k) : (∀ l ie e, E k ie (fun _ => True) (infer_e l ie e)) ∧
      (∀ l ie fs, E k ie (fun _ => True) (infer_funs l ie fs)) ∧
      (∀ l ie es, E k ie (fun _ => True) (infer_es l ie es)) ∧
      (∀ l ie ps a b, E k ie (fun n => T n a ∧ T n b) (infer_pes l ie ps a b)) := by
    have more (n m : Nat) ie (h : ienv_ok (count n) ie) (le : n ≤ m) := ienv_ok_more _ _ _ ⟨h,le⟩
    have grow (n m : Nat) t (h : T n t) (le : n ≤ m) : T m t := check_t_more4.1 _ _ _ h _ le
    have add (n s a b z) (hu : t_unify s a b = some z) (hw : t_wfs s)
        (hc : check_s k (count n) s) (ha : T n a) (hb : T n b) : check_s k (count n) z :=
      t_unify_check_s _ _ _ _ _ _ ⟨hu,hw,hc,Aux.M3PartB.checkMono (Nat.zero_le _) (fun _ h => h) _ ha,
        Aux.M3PartB.checkMono (Nat.zero_le _) (fun _ h => h) _ hb⟩
    have ex (l ie e st t u) (h : infer_e l ie e st = (.M_success t,u)) (ok : ienv_ok (count st.next_uvar) ie)
        (hw : t_wfs st.subst) : st.next_uvar ≤ u.next_uvar ∧ T u.next_uvar t ∧ t_wfs u.subst ∧ ienv_ok (count u.next_uvar) ie :=
      ⟨infer_e_next_uvar_mono.1 _ _ _ _ _ _ h,infer_e_check_t.1 _ _ _ _ _ _ ⟨h,ok.1⟩,
       infer_e_wfs.1 _ _ _ _ _ _ ⟨h,hw⟩,more _ _ ie ok (infer_e_next_uvar_mono.1 _ _ _ _ _ _ h)⟩
    have es (l ie e st ts u) (h : infer_es l ie e st = (.M_success ts,u)) (ok : ienv_ok (count st.next_uvar) ie)
        (hw : t_wfs st.subst) : st.next_uvar ≤ u.next_uvar ∧ EVERY (T u.next_uvar) ts ∧ t_wfs u.subst ∧ ienv_ok (count u.next_uvar) ie :=
      ⟨infer_e_next_uvar_mono.2.1 _ _ _ _ _ _ h,infer_e_check_t.2.1 _ _ _ _ _ _ ⟨h,ok.1⟩,
       infer_e_wfs.2.1 _ _ _ _ _ _ ⟨h,hw⟩,more _ _ ie ok (infer_e_next_uvar_mono.2.1 _ _ _ _ _ _ h)⟩
    have bindok (n ie x v) (ht : T n v) (ok : ienv_ok (count n) ie) :
        ienv_ok (count n) {ie with inf_v := nsBind x (0,v) ie.inf_v} :=
      ⟨namespaceProps.nsAll_nsBind _ _ _ _ ⟨ht,ok.1⟩,ok.2⟩
    have prim (n tc) : T n (Infer_Tapp [] tc) := by simp [T,check_t]
    have uv (n m) (h : m < n) : T n (Infer_Tuvar m) := by simpa [T,check_t,count]
    apply infer_e.mutual_induct
    all_goals intros
    all_goals simp only [E] at *
    all_goals intro st t u h ok hw hs hpre
    all_goals first | rw [infer_e] at h | rw [infer_es] at h | rw [infer_funs] at h | rw [infer_pes] at h
    all_goals try simp only [*,Bool.false_eq_true,if_true,if_false,infer.instMonadAction,bind,pure,st_ex_ignore_bind_success,
      st_ex_bind_success,st_ex_return_success,lookup_st_ex_success,fresh_uvar_success,n_fresh_uvar_success,
      add_constraint_success,add_constraints_success,check_dups_success,guard_success,type_name_check_subst_success.1,
      failwith_success,Prod.exists,Prod.mk.injEq] at h
    case case12 =>
      rename_i l ie cn terms ih
      obtain ⟨vs,tys,tc,_,⟨hl,rfl⟩,args,m,hr,_,_,⟨rfl,rfl⟩,_,_,⟨_,_,rfl⟩,_,z,⟨_,_,hn,_,hcs⟩,rfl,rfl⟩ := h
      change m.next_uvar + vs.length = _ at hn
      obtain ⟨_,hargs,wm,_⟩ := es _ _ _ _ _ _ hr ok hw
      have hsm := ih _ _ _ hr ok hw hs trivial
      have htys : EVERY (check_freevars 0 vs) tys := ok.2.1 _ _ hl
      have le : m.next_uvar ≤ z.next_uvar := by omega
      apply pure_add_constraints_check_s _ _ _ _ _ ⟨hcs,wm,?_,check_s_more2 _ _ _ hsm _ le⟩
      apply (Aux.EVERY_iff ..).mpr
      rintro ⟨a,b⟩ hp
      rw [Aux.ZIP_eq] at hp
      have h₁ := (List.of_mem_zip hp).1
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.of_mem_zip hp).2
      refine ⟨Aux.M3PartB.checkMono (Nat.zero_le _) (fun x hx => Nat.lt_of_lt_of_le hx le) _ ((Aux.EVERY_iff ..).mp hargs a h₁),?_⟩
      have cv := check_infer_type_subst.1 v vs m.next_uvar ((Aux.EVERY_iff ..).mp htys v hv)
      apply Aux.M3PartB.checkMono (Nat.zero_le k) _ _ cv
      intro x hx
      change x < vs.length + m.next_uvar at hx
      change x < z.next_uvar
      omega
    case case14 =>
      rename_i ih
      obtain ⟨ts,m,hr,hop⟩ := h
      obtain ⟨_,ht,wm,_⟩ := es _ _ _ _ _ _ hr ok hw
      exact constrain_op_check_s _ _ _ _ _ _ _ ⟨hop,wm,ht,ih _ _ _ hr ok hw hs trivial⟩
    case case19 =>
      rename_i l ie name a b i1 i2
      obtain ⟨v,m,ha,hb⟩ := h
      obtain ⟨_,ht,wm,om⟩ := ex _ _ _ _ _ _ ha ok hw
      apply i2 _ _ _ _ hb _ wm (i1 _ _ _ ha ok hw hs trivial) trivial
      cases name <;> simp [nsOptBind] <;> first | exact om | exact bindok _ _ _ _ ht om
    case case20 =>
      rename_i l ie fs b ihf ihe
      obtain ⟨_,st₀,⟨rfl,_⟩,_,_,⟨rfl,rfl⟩,ts,m,hf,_,z,⟨_,_,hn,_,hc⟩,hb⟩ := h
      let vars := MAP (fun i => Infer_Tuvar (st₀.next_uvar + i)) (COUNT_LIST fs.length)
      have ok₀ := more _ _ ie ok (Nat.le_add_right st₀.next_uvar fs.length)
      have newok : ienv_ok (count (st₀.next_uvar + fs.length)) {ie with inf_v := nsAppend (alist_to_ns (MAP2 (fun (f,x,e) v => (f,0,v)) fs vars)) ie.inf_v} := by
        refine ⟨namespaceProps.nsAll_nsAppend _ _ _ ⟨?_,ok₀.1⟩,ok.2⟩
        simpa only [vars,Nat.add_comm] using check_env_letrec_lem (st₀.next_uvar + fs.length) fs st₀.next_uvar (Or.inr (Nat.le_refl _))
      have hsm := ihf _ _ _ _ hf newok hw (check_s_more2 _ _ _ hs _ (Nat.le_add_right ..)) trivial
      have wm := infer_e_wfs.2.2.2 _ _ _ _ _ _ ⟨hf,hw⟩
      have ht := infer_e_check_t.2.2.2 _ _ _ _ _ _ ⟨hf,newok.1⟩
      have le : st₀.next_uvar + fs.length ≤ m.next_uvar := infer_e_next_uvar_mono.2.2.2 _ _ _ _ _ _ hf
      apply ihe _ _ _ _ hb (more _ _ _ newok (Nat.le_trans le (Nat.le_of_eq hn)))
        (pure_add_constraints_wfs _ _ _ ⟨hc,wm⟩) _ trivial
      rw [← hn]
      apply pure_add_constraints_check_s _ _ _ _ _ ⟨hc,wm,?_,hsm⟩
      apply (Aux.EVERY_iff ..).mpr
      rintro ⟨a,b⟩ hp
      rw [Aux.ZIP_eq] at hp
      have h₁ := (List.of_mem_zip hp).1
      have h₂ := (Aux.EVERY_iff ..).mp ht _ (List.of_mem_zip hp).2
      refine ⟨?_,Aux.M3PartB.checkMono (Nat.zero_le _) (fun _ h => h) _ h₂⟩
      simp only [MAP,Aux.COUNT_LIST_eq,List.mem_map,List.mem_range] at h₁
      obtain ⟨i,hi,rfl⟩ := h₁
      simp only [check_t,count]
      omega
    case case21 =>
      rename_i ih
      obtain ⟨v,m,hr,ty,_,⟨rfl,rfl,hfv,hn⟩,_,_,⟨_,z,hz,rfl⟩,rfl,rfl⟩ := h
      obtain ⟨_,ht,wm,_⟩ := ex _ _ _ _ _ _ hr ok hw
      exact add _ _ _ _ _ hz wm (ih _ _ _ hr ok hw hs trivial) ht
        (Aux.M3PartB.checkMono (Nat.le_refl _) (fun _ h => False.elim h) _
          (infer_type_subst_empty_check.1 _ (typeSysProps.check_freevars_type_name_subst _ _ _ _ ⟨ok.2.2,hn,hfv⟩)))
    case case23 =>
      rename_i l ie path e ih
      obtain ⟨op,m,ho,he⟩ := h
      cases hopt : open_ienv path ie <;> simp [infer_open,hopt,failwith_success,st_ex_return_success] at ho
      obtain ⟨rfl,rfl⟩ := ho
      exact ih _ _ _ _ he (ienv_ok_extend_dec_ienv _ _ _ ⟨ienv_ok_open_ienv _ _ _ _ ⟨ok,hopt⟩,ok⟩) hw hs trivial
    case case24 =>
      rename_i ih
      obtain ⟨v,m,hr,_,z,hshape,rfl,rfl⟩ := h
      obtain ⟨_,ht,wm,_⟩ := ex _ _ _ _ _ _ hr ok hw
      exact infer_shape_check_s.1 _ _ _ _ _ _ _ ⟨hshape,wm,ok.2.1,ok.2.2,
        Aux.M3PartB.checkMono (Nat.zero_le k) (fun _ h => h) _ ht,ih _ _ _ hr ok hw hs trivial⟩
    case case16 =>
      rename_i i1 i2 i3
      obtain ⟨a,m,ha,_,_,⟨_,s₁,h₁,rfl⟩,b,n,hb,c,z,hc,_,_,⟨_,s₂,h₂,rfl⟩,rfl,rfl⟩ := h
      obtain ⟨_,ca,wm,om⟩ := ex _ _ _ _ _ _ ha ok hw
      have w₁ := t_unify_wfs _ _ _ _ ⟨wm,h₁⟩
      have cs₁ := add _ _ _ _ _ h₁ wm (i1 _ _ _ ha ok hw hs trivial) ca (prim ..)
      obtain ⟨_,cb,wn,on⟩ := ex _ _ _ _ _ _ hb om w₁
      have csn := i2 _ _ _ hb om w₁ cs₁ trivial
      obtain ⟨le,cc,wz,_⟩ := ex _ _ _ _ _ _ hc on wn
      exact add _ _ _ _ _ h₂ wz (i3 _ _ _ hc on wn csn trivial) (grow _ _ _ cb le) cc
    case case26 =>
      rename_i l ie p e ps a b ihe ihp
      obtain ⟨v,bs,_,hp,_,m,⟨rfl,_⟩,_,_,⟨_,s₁,h₁,rfl⟩,v',z,he,_,_,⟨_,s₂,h₂,rfl⟩,hr⟩ := h
      obtain ⟨cbs,cv⟩ := infer_p_check_t.1 _ _ _ _ _ _ _ hp
      have sm := infer_p_check_s.1 _ _ _ _ _ _ _ _ ⟨hp,hw,ok.2.1,ok.2.2,hs⟩
      have wm := infer_p_wfs.1 _ _ _ _ _ _ _ ⟨hw,hp⟩
      have lm := infer_p_next_uvar_mono.1 _ _ _ _ _ _ _ hp
      have om := more _ _ _ ok lm
      have oe : ienv_ok (count m.next_uvar) {ie with inf_v := nsAppend (alist_to_ns (bs.map (fun x => (x.1,0,x.2)))) ie.inf_v} := by
        refine ⟨namespaceProps.nsAll_nsAppend _ _ _ ⟨namespaceProps.nsAll_alist_to_ns _ _ ?_,om.1⟩,om.2⟩
        apply (Aux.EVERY_iff ..).mpr
        intro q hq
        obtain ⟨⟨x,t⟩,hm,rfl⟩ := List.mem_map.mp hq
        exact (Aux.EVERY_iff ..).mp cbs (x,t) hm
      have w₁ := t_unify_wfs _ _ _ _ ⟨wm,h₁⟩
      have cs₁ := add _ _ _ _ _ h₁ wm sm (grow _ _ _ hpre.1 lm) cv
      obtain ⟨lz,cv',wz,_⟩ := ex _ _ _ _ _ _ he oe w₁
      change m.next_uvar ≤ z.next_uvar at lz
      have le := Nat.le_trans lm lz
      have cs₂ := add _ _ _ _ _ h₂ wz (ihe _ _ _ _ he oe w₁ cs₁ trivial) (grow _ _ _ hpre.2 le) cv'
      exact ihp _ _ _ hr (more _ _ _ ok le) (t_unify_wfs _ _ _ _ ⟨wz,h₂⟩) cs₂
        ⟨grow _ _ _ hpre.1 le,grow _ _ _ hpre.2 le⟩
    all_goals try solve | grind (gen := 5) [check_s_more2, t_unify_wfs]
  exact ⟨fun l ie e st u t k ⟨h,hw,ok,hs⟩ => (H k).1 l ie e st t u h ok hw hs trivial,
    fun l ie es st u t k ⟨h,hw,ok,hs⟩ => (H k).2.2.1 l ie es st t u h ok hw hs trivial,
    fun l ie ps a b st u k ⟨h,hw,ok,ha,hb,hs⟩ => (H k).2.2.2 l ie ps a b st () u h ok hw hs ⟨ha,hb⟩,
    fun l ie fs st u t k ⟨h,hw,ok,hs⟩ => (H k).2.1 l ie fs st t u h ok hw hs trivial⟩
