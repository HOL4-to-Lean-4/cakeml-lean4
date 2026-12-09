import CakeML.Compiler.Inference.InferProps
noncomputable section
open Classical
set_option linter.unusedSimpArgs false
open infer inferProps HOL typeSystem infer_t
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
example :
    ∀ l op ts st v st', infer.constrain_op l op ts st = (ml_monadBase.M_success v, st') ↔ (∃ a p, op = ast.Arith a p
    ∧ (fun (simple, op_arg_ts, op_ret_t) => if simple then if HOL.LENGTH ts ≠ HOL.LENGTH op_arg_ts then infer.failwith l (infer.op_n_args_msg (ast.Arith a p) (HOL.LENGTH ts)) st else ml_monadBase.st_ex_bind (infer.add_constraints l ts op_arg_ts) (fun () => ml_monadBase.st_ex_return op_ret_t) st else infer.failwith l (mlstring.mlit "Type mismatch") st) (match typeSystem.supported_arith a p with | Option.none => (False, [], infer_t.Infer_Tapp [] typeSystem.Tbool_num) | Option.some arity => (True, HOL.REPLICATE arity (infer_t.Infer_Tapp [] (infer.t_num_of p)), infer_t.Infer_Tapp [] (infer.t_num_of p))) = (ml_monadBase.M_success v, st'))
    ∨ (∃ p p0 t1 s, op = ast.FromTo p p0 ∧ typeSystem.supported_conversion p p0 ∧ ts = [t1]
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] (infer.t_num_of p)) = Option.some s
    ∧ st' = { st with subst := s } ∧ infer_t.Infer_Tapp [] (infer.t_num_of p0) = v) ∨ (∃ t1 t2 s, op = ast.Equality
    ∧ ts = [t1, t2] ∧ unify.t_unify st.subst t1 t2 = Option.some s ∧ st' = { st with subst := s }
    ∧ infer_t.Infer_Tapp [] typeSystem.Tbool_num = v) ∨ (∃ t1' t2' s, op = ast.PolyCompare ∧ ts = [t1', t2']
    ∧ unify.t_unify st.subst t1' t2' = Option.some s ∧ st' = { st with subst := s }
    ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v) ∨ (∃ t1'' t2'' s, op = ast.PtrEq ∧ ts = [t1'', t2'']
    ∧ unify.t_unify st.subst t1'' t2'' = Option.some s ∧ st' = { st with subst := s }
    ∧ infer_t.Infer_Tapp [] typeSystem.Tbool_num = v) ∨ (∃ t p t1 s t1' s', op = ast.Test t p
    ∧ typeSystem.supported_test t p ∧ ts = [t1, t1']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] (infer.t_num_of p)) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] (infer.t_num_of p)) = Option.some s' ∧ st' = { st with subst := s' }
    ∧ infer_t.Infer_Tapp [] typeSystem.Tbool_num = v) ∨ (∃ t1_p3 t2_p3 st'' s, op = ast.Opapp ∧ ts = [t1_p3, t2_p3]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success v, st'')
    ∧ unify.t_unify st''.subst t1_p3 (infer_t.Infer_Tapp [t2_p3, v] typeSystem.Tfn_num) = Option.some s
    ∧ st' = { st'' with subst := s }) ∨ (∃ t1_p4 t2_p4 s, op = ast.Opassign ∧ ts = [t1_p4, t2_p4]
    ∧ unify.t_unify st.subst t1_p4 (infer_t.Infer_Tapp [t2_p4] typeSystem.Tref_num) = Option.some s
    ∧ st' = { st with subst := s } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v) ∨ (∃ t, op = ast.Opref ∧ ts = [t]
    ∧ infer_t.Infer_Tapp [t] typeSystem.Tref_num = v ∧ st = st') ∨ (∃ t' st'' s, op = ast.Opderef ∧ ts = [t']
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success v, st'')
    ∧ unify.t_unify st''.subst t' (infer_t.Infer_Tapp [v] typeSystem.Tref_num) = Option.some s
    ∧ st' = { st'' with subst := s }) ∨ (∃ t1 s t1' s', op = ast.Aw8alloc ∧ ts = [t1, t1']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tword8_num) = Option.some s'
    ∧ st' = { st with subst := s' } ∧ infer_t.Infer_Tapp [] typeSystem.Tword8array_num = v)
    ∨ (∃ t1 s t1' s', op = ast.Aw8sub ∧ ts = [t1, t1']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ st' = { st with subst := s' } ∧ infer_t.Infer_Tapp [] typeSystem.Tword8_num = v) ∨ (∃ t1 s, op = ast.Aw8length
    ∧ ts = [t1] ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s
    ∧ st' = { st with subst := s } ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'' t1_p3 s_p3, op = ast.Aw8ScanEq ∧ ts = [t1, t1', t1'', t1_p3]
    ∧ unify.t_unify st.subst t1 v = Option.some s ∧ unify.t_unify s t1' v = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tword8_num) = Option.some s''
    ∧ unify.t_unify s'' t1_p3 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s_p3
    ∧ st' = { st with subst := s_p3 } ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'' t1_p3 s_p3, op = ast.Aw8ScanNeq ∧ ts = [t1, t1', t1'', t1_p3]
    ∧ unify.t_unify st.subst t1 v = Option.some s ∧ unify.t_unify s t1' v = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tword8_num) = Option.some s''
    ∧ unify.t_unify s'' t1_p3 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s_p3
    ∧ st' = { st with subst := s_p3 } ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'', op = ast.Aw8update ∧ ts = [t1, t1', t1'']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tword8_num) = Option.some s''
    ∧ st' = { st with subst := s'' } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v)
    ∨ (∃ t1 s t1' s', op = ast.Aw8subBit ∧ ts = [t1, t1']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ st' = { st with subst := s' } ∧ infer_t.Infer_Tapp [] typeSystem.Tbool_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'', op = ast.Aw8updateBit ∧ ts = [t1, t1', t1'']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tbool_num) = Option.some s''
    ∧ st' = { st with subst := s'' } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'', op = ast.CopyStrStr ∧ ts = [t1, t1', t1'']
    ∧ unify.t_unify st.subst t1 v = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s''
    ∧ st' = { st with subst := s'' } ∧ infer_t.Infer_Tapp [] typeSystem.Tstring_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'' t1_p3 s_p3 t1_p4 s_p4, op = ast.CopyStrAw8 ∧ ts = [t1, t1', t1'', t1_p3, t1_p4]
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tstring_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s''
    ∧ unify.t_unify s'' t1_p3 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s_p3
    ∧ unify.t_unify s_p3 t1_p4 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s_p4
    ∧ st' = { st with subst := s_p4 } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'', op = ast.CopyAw8Str ∧ ts = [t1, t1', t1'']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s''
    ∧ st' = { st with subst := s'' } ∧ infer_t.Infer_Tapp [] typeSystem.Tstring_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'' t1_p3 s_p3 t1_p4 s_p4, op = ast.CopyAw8Aw8 ∧ ts = [t1, t1', t1'', t1_p3, t1_p4]
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s''
    ∧ unify.t_unify s'' t1_p3 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s_p3
    ∧ unify.t_unify s_p3 t1_p4 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s_p4
    ∧ st' = { st with subst := s_p4 } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v)
    ∨ (∃ t1_p5 t2_p5 t3 uvar st'' s s' s'', op = ast.CopyVecVec ∧ ts = [t1_p5, t2_p5, t3]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t1_p5 v = Option.some s
    ∧ unify.t_unify s t2_p5 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t3 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s''
    ∧ st' = { st'' with subst := s'' } ∧ infer_t.Infer_Tapp [uvar] typeSystem.Tvector_num = v)
    ∨ (∃ t1_p6 t2_p6 t3' t4 t5 uvar st'' s s' s'' s_p3 s_p4, op = ast.CopyVecArr ∧ ts = [t1_p6, t2_p6, t3', t4, t5]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t1_p6 (infer_t.Infer_Tapp [uvar] typeSystem.Tvector_num) = Option.some s
    ∧ unify.t_unify s t2_p6 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t3' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s''
    ∧ unify.t_unify s'' t4 (infer_t.Infer_Tapp [uvar] typeSystem.Tarray_num) = Option.some s_p3
    ∧ unify.t_unify s_p3 t5 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s_p4
    ∧ st' = { st'' with subst := s_p4 } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v)
    ∨ (∃ t1_p7 t2_p7 t3'' uvar st'' s s' s'', op = ast.CopyArrVec ∧ ts = [t1_p7, t2_p7, t3'']
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t1_p7 (infer_t.Infer_Tapp [uvar] typeSystem.Tarray_num) = Option.some s
    ∧ unify.t_unify s t2_p7 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t3'' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s''
    ∧ st' = { st'' with subst := s'' } ∧ infer_t.Infer_Tapp [uvar] typeSystem.Tvector_num = v)
    ∨ (∃ t1_p8 t2_p8 t3_p3 t4' t5' uvar st'' s s' s'' s_p3 s_p4, op = ast.CopyArrArr
    ∧ ts = [t1_p8, t2_p8, t3_p3, t4', t5']
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t1_p8 (infer_t.Infer_Tapp [uvar] typeSystem.Tarray_num) = Option.some s
    ∧ unify.t_unify s t2_p8 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t3_p3 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s''
    ∧ unify.t_unify s'' t4' (infer_t.Infer_Tapp [uvar] typeSystem.Tarray_num) = Option.some s_p3
    ∧ unify.t_unify s_p3 t5' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s_p4
    ∧ st' = { st'' with subst := s_p4 } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v) ∨ (∃ t1 s, op = ast.Implode
    ∧ ts = [t1]
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [infer_t.Infer_Tapp [] typeSystem.Tchar_num] typeSystem.Tlist_num) = Option.some s
    ∧ st' = { st with subst := s } ∧ infer_t.Infer_Tapp [] typeSystem.Tstring_num = v) ∨ (∃ t1 s, op = ast.Explode
    ∧ ts = [t1] ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tstring_num) = Option.some s
    ∧ st' = { st with subst := s }
    ∧ infer_t.Infer_Tapp [infer_t.Infer_Tapp [] typeSystem.Tchar_num] typeSystem.Tlist_num = v)
    ∨ (∃ t1 s t1' s', op = ast.Strsub ∧ ts = [t1, t1']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tstring_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ st' = { st with subst := s' } ∧ infer_t.Infer_Tapp [] typeSystem.Tchar_num = v) ∨ (∃ t1 s, op = ast.Strlen
    ∧ ts = [t1] ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tstring_num) = Option.some s
    ∧ st' = { st with subst := s } ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'' t1_p3 s_p3, op = ast.StrScanEq ∧ ts = [t1, t1', t1'', t1_p3]
    ∧ unify.t_unify st.subst t1 v = Option.some s ∧ unify.t_unify s t1' v = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tchar_num) = Option.some s''
    ∧ unify.t_unify s'' t1_p3 (infer_t.Infer_Tapp [] typeSystem.Tstring_num) = Option.some s_p3
    ∧ st' = { st with subst := s_p3 } ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'' t1_p3 s_p3, op = ast.StrScanNeq ∧ ts = [t1, t1', t1'', t1_p3]
    ∧ unify.t_unify st.subst t1 v = Option.some s ∧ unify.t_unify s t1' v = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tchar_num) = Option.some s''
    ∧ unify.t_unify s'' t1_p3 (infer_t.Infer_Tapp [] typeSystem.Tstring_num) = Option.some s_p3
    ∧ st' = { st with subst := s_p3 } ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v) ∨ (∃ t1 s, op = ast.Strcat
    ∧ ts = [t1] ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [v] typeSystem.Tlist_num) = Option.some s
    ∧ st' = { st with subst := s } ∧ infer_t.Infer_Tapp [] typeSystem.Tstring_num = v)
    ∨ (∃ t'' uvar st'' s, op = ast.VfromList ∧ ts = [t'']
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t'' (infer_t.Infer_Tapp [uvar] typeSystem.Tlist_num) = Option.some s
    ∧ st' = { st'' with subst := s } ∧ infer_t.Infer_Tapp [uvar] typeSystem.Tvector_num = v)
    ∨ (∃ t1_p9 t2_p9 st'' s s', op = ast.Vsub ∧ ts = [t1_p9, t2_p9]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success v, st'')
    ∧ unify.t_unify st''.subst t1_p9 (infer_t.Infer_Tapp [v] typeSystem.Tvector_num) = Option.some s
    ∧ unify.t_unify s t2_p9 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ st' = { st'' with subst := s' }) ∨ (∃ t_p3 uvar st'' s, op = ast.Vlength ∧ ts = [t_p3]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t_p3 (infer_t.Infer_Tapp [uvar] typeSystem.Tvector_num) = Option.some s
    ∧ st' = { st'' with subst := s } ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v)
    ∨ (∃ t1_p10 t2_p10 s, op = ast.Aalloc ∧ ts = [t1_p10, t2_p10]
    ∧ unify.t_unify st.subst t1_p10 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s
    ∧ st' = { st with subst := s } ∧ infer_t.Infer_Tapp [t2_p10] typeSystem.Tarray_num = v)
    ∨ (∃ t1_p11 uvar st'' s, op = ast.AallocEmpty ∧ ts = [t1_p11]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t1_p11 (infer_t.Infer_Tapp [] typeSystem.Ttup_num) = Option.some s
    ∧ st' = { st'' with subst := s } ∧ infer_t.Infer_Tapp [uvar] typeSystem.Tarray_num = v)
    ∨ (∃ t1_p12 t2_p11 st'' s s', op = ast.Asub ∧ ts = [t1_p12, t2_p11]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success v, st'')
    ∧ unify.t_unify st''.subst t1_p12 (infer_t.Infer_Tapp [v] typeSystem.Tarray_num) = Option.some s
    ∧ unify.t_unify s t2_p11 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ st' = { st'' with subst := s' }) ∨ (∃ t_p4 uvar st'' s, op = ast.Alength ∧ ts = [t_p4]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t_p4 (infer_t.Infer_Tapp [uvar] typeSystem.Tarray_num) = Option.some s
    ∧ st' = { st'' with subst := s } ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v)
    ∨ (∃ t1_p13 t2_p12 t3_p4 s s', op = ast.Aupdate ∧ ts = [t1_p13, t2_p12, t3_p4]
    ∧ unify.t_unify st.subst t1_p13 (infer_t.Infer_Tapp [t3_p4] typeSystem.Tarray_num) = Option.some s
    ∧ unify.t_unify s t2_p12 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ st' = { st with subst := s' } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v)
    ∨ (∃ t1_p14 t2_p13 uvar st'' s s', op = ast.ListAppend ∧ ts = [t1_p14, t2_p13]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t1_p14 v = Option.some s ∧ unify.t_unify s t2_p13 v = Option.some s'
    ∧ st' = { st'' with subst := s' } ∧ infer_t.Infer_Tapp [uvar] typeSystem.Tlist_num = v)
    ∨ (∃ t1 s t1' s', op = ast.ConfigGC ∧ ts = [t1, t1']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ st' = { st with subst := s' } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v)
    ∨ (∃ m t1 s t1' s', op = ast.FFI m ∧ ts = [t1, t1']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tstring_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s'
    ∧ st' = { st with subst := s' } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v) := by
  intro l op ts st v u
  have bindEq {α β : Type} (P : α → Prop) (f : α → β) (Q : β → Prop) :
      (∃ b, (∃ a, P a ∧ b = f a) ∧ Q b) ↔ ∃ a, P a ∧ Q (f a) := by
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,hb⟩; exact ⟨a,ha,hb⟩
    · rintro ⟨a,ha,hb⟩; exact ⟨_,⟨a,ha,rfl⟩,hb⟩
  cases op <;> simp only [reduceCtorEq,false_and,true_and,exists_false,or_false,false_or,
    ast.op.Arith.injEq, ast.op.FromTo.injEq, ast.op.Test.injEq, ast.op.FFI.injEq, and_assoc,
    exists_eq_left', exists_and_left] 
  case Arith a p =>
    cases h : supported_arith a p <;> simp [constrain_op, op_simple_constraints, h, Tem, LENGTH,
      ml_monadBase.st_ex_ignore_bind] <;> split <;> simp_all
  case' FromTo p q => by_cases h : supported_conversion p q <;> simp [h, constrain_op, op_simple_constraints, Tem,failwith_success]
  case' Test t p => by_cases h : supported_test t p <;> simp [h, constrain_op, op_simple_constraints, Tem,failwith_success]
  all_goals rcases ts with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,ts⟩⟩⟩⟩⟩⟩
  all_goals simp [constrain_op,op_simple_constraints,Tem,infer.instMonadAction,bind,pure,st_ex_bind_success,
    st_ex_ignore_bind_success,st_ex_return_success,add_constraints,add_constraint_success,failwith_success,fresh_uvar_success,and_assoc]
  all_goals try simp only [bindEq]
  all_goals try simp only [← exists_and_right,and_assoc]
  all_goals constructor <;> intro hyp
  all_goals repeat' obtain ⟨w, hyp⟩ := hyp
  all_goals subst_vars
  all_goals solve_by_elim (config := {maxDepth := 20}) [Exists.intro, And.intro, rfl]
