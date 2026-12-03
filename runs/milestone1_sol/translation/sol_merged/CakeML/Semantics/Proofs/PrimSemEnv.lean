import CakeML.Semantics.Semantics
import CakeML.Semantics.Proofs.TypeSysProps

namespace primSemEnv

open Classical

/- HOL4:
prim_sem_env ffi =
  SOME
    (<|clock := 0; refs := []; ffi := ffi; next_type_stamp := 2; next_exn_stamp := 4; eval_state := NONE;
       ptr_eq_oracle := K (K F); eval_oracle := K (F,K (K (K 0)))|>,
     <|v := Bind [] [];
       c :=
         Bind
           [(«::»,2,TypeStamp «::» 1 1); («[]»,0,TypeStamp «[]» 1 0); («True»,0,TypeStamp «True» 0 1);
            («False»,0,TypeStamp «False» 0 0); («Subscript»,0,ExnStamp 3); («Div»,0,ExnStamp 2); («Chr»,0,ExnStamp 1);
            («Bind»,0,ExnStamp 0)] []|>)
-/
theorem prim_sem_env_eq {ffi : ffi.ffi_state σ} :
  primTypes.prim_sem_env ffi =
    some ({ clock := 0
            refs := []
            ffi := ffi
            next_type_stamp := 2
            next_exn_stamp := 4
            eval_state := none
            ptr_eq_oracle := fun _ _ => false
            eval_oracle := fun _ => (false, fun _ _ _ => 0) },
          { v := .Bind [] []
            c := .Bind
              [(mlstring.ofString "::", 2, .TypeStamp (mlstring.ofString "::") 1 1),
               (mlstring.ofString "[]", 0, .TypeStamp (mlstring.ofString "[]") 1 0),
               (mlstring.ofString "True", 0, .TypeStamp (mlstring.ofString "True") 0 1),
               (mlstring.ofString "False", 0, .TypeStamp (mlstring.ofString "False") 0 0),
               (mlstring.ofString "Subscript", 0, .ExnStamp 3),
               (mlstring.ofString "Div", 0, .ExnStamp 2),
               (mlstring.ofString "Chr", 0, .ExnStamp 1),
               (mlstring.ofString "Bind", 0, .ExnStamp 0)] [] }) := by sorry

/- HOL4:
  ∀type_ids sem_st prim_env.
    (sem_st,prim_env) = THE (prim_sem_env ffi) ∧
    DISJOINT type_ids {Tlist_num; Tbool_num; Texn_num}
    ⇒
    ?ctMap.
      type_sound_invariant sem_st prim_env ctMap FEMPTY type_ids prim_tenv ∧
      FRANGE ((SND o SND) o_f ctMap) ⊆ prim_type_ids
-/
theorem prim_type_sound_invariants {ffi : ffi.ffi_state σ} :
  letI : Nonempty (semanticPrimitives.state σ × semanticPrimitives.sem_env semanticPrimitives.v) :=
    ⟨(⟨0, [], ffi, 0, 0, none, fun _ _ => false, fun _ => (false, fun _ _ _ => 0)⟩, default)⟩
  ∀ type_ids sem_st prim_env,
    (sem_st, prim_env) = option.THE (primTypes.prim_sem_env ffi) ∧
    pred_set.DISJOINT type_ids
      (pred_set.INSERT typeSystem.Tlist_num
        (pred_set.INSERT typeSystem.Tbool_num (pred_set.INSERT typeSystem.Texn_num ∅))) →
    ∃ ctMap,
      typeSoundInvariants.type_sound_invariant sem_st prim_env ctMap finite_map.FEMPTY
        type_ids primTypes.prim_tenv ∧
      pred_set.SUBSET (finite_map.FRANGE (finite_map.o_f (Prod.snd ∘ Prod.snd) ctMap))
        primTypes.prim_type_ids := by sorry

end primSemEnv

-- The HOL4 theory contains theorem declarations only.
