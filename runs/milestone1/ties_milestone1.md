# Findings for the author to settle (milestone 1)

Astra reported these. Neon did not sample them, and neither the HOL4/Lean check script nor the type-variable scan could confirm them (a failed check is not a refutation). Mark each accept or reject. The Opus items decide whether repair round 3 runs; the Sonnet items only change the Opus-against-Sonnet counts.

## opus translation (2)

1. **CakeML.Semantics.Proofs.TypeSound / `typeSound.type_env_conv_thm`** (V-P, theorem, Astra confidence 1): HOL4 permits a map from any key type to triples A × list B × C. Its type_ctor relation checks the map lookup and the length of the middle list. Lean fixes the key to stamp and the triple to List tvarN × List t × type_ident. For example, the HOL4 lookup theorem applies to a Boolean-keyed map with Boolean triples of the form (b, bs, c), where bs is a Boolean list. The Lean theorem cannot be instantiated at that type.
   - Lean `lean/CakeML/Semantics/Proofs/TypeSound.lean:99`, HOL4 `hol4/cakeml/semantics/proofs/typeSoundScript.sml:316`
   - Proposed repair: `theorem type_env_conv_thm {α β m n K A B C : Type} [Nonempty α] :
    ∀ (cm : fmap K (A × List B × C)) (envC : «namespace» m n (Nat × K))
      (tenvC : «namespace» m n (A × List B × C)),
      nsAll2 (fun _ p q => FLOOKUP cm p.2 = some q ∧ LENGTH q.2.1 = p.1) envC tenvC →
      ∀ (cn : «namespace».`

2. **CakeML.Semantics.Proofs.TypeSound / `typeSound.type_ctor_nsAll2_before_open`** (V-P, theorem, Astra confidence 1): HOL4 preserves the type_ctor relation across nsOpen for arbitrary map keys and entries of type A × list B × C. Lean retains polymorphism in the namespace names but fixes the map to ctMap. For example, HOL4 allows the opened value namespace to contain arity/Boolean pairs and the opened type namespace to contain Boolean/list-of-Boolean/Boolean triples. Lean requires arity/stamp pairs and CakeML type entries.
   - Lean `lean/CakeML/Semantics/Proofs/TypeSound.lean:312`, HOL4 `hol4/cakeml/semantics/proofs/typeSoundScript.sml:1483`
   - Proposed repair: `theorem type_ctor_nsAll2_before_open {m n K A B C : Type} (cm : fmap K (A × List B × C))
    (envC : «namespace» m n (Nat × K)) (tenvC : «namespace» m n (A × List B × C))
    (path : List m) (openedT : «namespace» m n (A × List B × C)) :
    let relates := fun (_ : «namespace».id m n) (p : Nat × K) `

## sonnet translation (12)

1. **CakeML.Semantics.Proofs.SemanticPrimitivesProps / `semanticPrimitivesProps.build_rec_env_help_lem`** (V-P, theorem, Astra confidence 0.99): In this HOL4 local lemma, `nsBind` fixes the short-name and value types of the accumulator. Its module-name type remains independent of the environment captured by `Recclosure`. Lean annotates the accumulator and base as `env_val`, fixing their module names to `modN`. The HOL4 lemma also applies to a base namespace with numeric module names.
   - Lean `lean/CakeML/Semantics/Proofs/SemanticPrimitivesProps.lean:683`, HOL4 `hol4/cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml:380`
   - Proposed repair: `theorem build_rec_env_help_lem {M α β : Type} (env' : «namespace».«namespace» M varN v) :
    ∀ (funs : List (varN × α × β)) (env : sem_env v) (funs' : List (varN × varN × exp)),
      FOLDR (fun (p : varN × α × β) acc => nsBind p.1 (v.Recclosure env funs' p.1) acc) env' funs =
      nsAppend (alist`

2. **CakeML.Semantics.Proofs.SemanticPrimitivesProps / `semanticPrimitivesProps.recursive_bindings_lookup`** (V-P, theorem, Astra confidence 0.99): In the HOL4 local lemma, `base` and the lookup identifier share an arbitrary module-name type. `Recclosure` constrains the bound short name but places no constraint on the module components of the lookup identifier. Lean fixes both `base` and `i` to `modN`, losing instances such as a `Long` identifier with a numeric module component.
   - Lean `lean/CakeML/Semantics/Proofs/SemanticPrimitivesProps.lean:1182`, HOL4 `hol4/cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml:1988`
   - Proposed repair: `theorem recursive_bindings_lookup {M α β : Type} :
    ∀ (bindings : List (varN × α × β)) (group : List (varN × varN × exp)) (env : sem_env v)
      (base : «namespace».«namespace» M varN v) (i : «namespace».id M varN),
      nsLookup (FOLDR (fun (p : varN × α × β) vs => nsBind p.1 (v.Recclosure env`

3. **CakeML.Semantics.Proofs.TypeSound / `typeSound.nsOpen_add_tenvE`** (V-P, theorem, Astra confidence 0.99): HOL4 add_tenvE binds variable names at the root of a namespace, leaving the module-name type polymorphic. Thus the equality holds, for example, for a numeric module path [0]. Lean fixes the path to List modN and the namespace to tenv_val, whose module names are mlstring.
   - Lean `lean/CakeML/Semantics/Proofs/TypeSound.lean:284`, HOL4 `hol4/cakeml/semantics/proofs/typeSoundScript.sml:1549`
   - Proposed repair: `private def add_tenvE_poly {M : Type} : tenv_val_exp → «namespace».«namespace» M varN (Nat × t) → «namespace».«namespace» M varN (Nat × t)
  | .Empty, env => env
  | .Bind_tvar _ rest, env => add_tenvE_poly rest env
  | .Bind_name x tvs ty rest, env => nsBind x (tvs, ty) (add_tenvE_poly rest env)

t`

4. **CakeML.Semantics.Proofs.TypeSound / `typeSound.nsLookup_add_tenvE_mask_append`** (V-P, theorem, Astra confidence 0.99): In HOL4 the mask inspects short variable names, so it leaves the module-name type of the namespaces and lookup identifier unconstrained. The equality covers a qualified identifier with a numeric module component. Lean requires both namespaces to be tenv_val and the identifier to have module components of type modN.
   - Lean `lean/CakeML/Semantics/Proofs/TypeSound.lean:293`, HOL4 `hol4/cakeml/semantics/proofs/typeSoundScript.sml:1573`
   - Proposed repair: `theorem nsLookup_add_tenvE_mask_append {M : Type} (tenvE : tenv_val_exp)
    (base opened : «namespace».«namespace» M varN (Nat × t)) (i : «namespace».id M varN) :
    nsLookup (add_tenvE_poly (tveMask (fun n => IS_SOME (nsLookup opened (.Short n))) tenvE) (nsAppend opened base)) i =
    nsLookup (n`

5. **CakeML.Semantics.Proofs.TypeSound / `typeSound.nsLookupMod_add_tenvE_none`** (V-P, theorem, Astra confidence 0.99): HOL4 states the module-lookup failure equivalence for a path over any module-name type. Both add_tenvE and nsLookupMod admit a namespace with numeric module names, for example. Lean's base : tenv_val and path : List modN exclude that instance.
   - Lean `lean/CakeML/Semantics/Proofs/TypeSound.lean:298`, HOL4 `hol4/cakeml/semantics/proofs/typeSoundScript.sml:1586`
   - Proposed repair: `theorem nsLookupMod_add_tenvE_none {M : Type} (tenvE : tenv_val_exp)
    (base : «namespace».«namespace» M varN (Nat × t)) (path : List M) :
    nsLookupMod (add_tenvE_poly tenvE base) path = none ↔ nsLookupMod base path = none := by sorry`

6. **CakeML.Semantics.Proofs.TypeSound / `typeSound.nsAll2_add_tenvE_mask_append`** (V-P, theorem, Astra confidence 0.99): HOL4 allows the relation R to inspect identifiers over any module-name type shared by the namespaces. For example, R can inspect a numeric component of a qualified identifier. Lean generalizes the value type V but fixes the module-name type to modN throughout R, env, opened, and base.
   - Lean `lean/CakeML/Semantics/Proofs/TypeSound.lean:301`, HOL4 `hol4/cakeml/semantics/proofs/typeSoundScript.sml:1595`
   - Proposed repair: `theorem nsAll2_add_tenvE_mask_append {M V : Type} (R : «namespace».id M varN → V → Nat × t → Prop)
    (env : «namespace».«namespace» M varN V) (opened base : «namespace».«namespace» M varN (Nat × t))
    (tenvE : tenv_val_exp) :
    nsAll2 R env (add_tenvE_poly (tveMask (fun n => IS_SOME (nsLookup `

7. **CakeML.Semantics.CmlPtreeConversion / `ptree_Plist_thm`** (V-P, theorem, Astra confidence 1): The saved pattern-list theorem retains the annotation type variable in both its node and leaf equations. Lean specializes nm, args and the leaf payload to location.locs, so neither conjunct can be instantiated for unit-annotated trees.
   - Lean `lean/CakeML/Semantics/CmlPtreeConversion.lean:1479`, HOL4 `hol4/export/cmlPtreeConversion.txt:576`
   - Proposed repair: `theorem ptree_Plist_thm {γ : Type} :
    (∀ (nm : NT × γ) (args : List (parsetree token MMLnonT γ)),
      ptree_Plist (.Nd nm args) =
        if FST nm ≠ mkNT nPatternList then none
        else match args with
          | [p] => OPTION_MAP (fun x => [x]) (ptree_Pattern nPattern p)
          | [p, `

8. **CakeML.Semantics.CmlPtreeConversion / `ptree_ModPath_StructName`** (V-P, theorem, Astra confidence 1): HOL4's implication applies to a structure-name tree and a parent annotation at any common annotation type. Lean restricts both to source locations, excluding the unit instance.
   - Lean `lean/CakeML/Semantics/CmlPtreeConversion.lean:2305`, HOL4 `hol4/export/cmlPtreeConversion.txt:975`
   - Proposed repair: `theorem ptree_ModPath_StructName {γ : Type} (pt : parsetree token MMLnonT γ) (mn : mlstring) (loc : γ) :
    ptree_StructName pt = some mn →
    ptree_ModPath (.Nd (mkNT nModPath, loc) [pt]) = some [mn] := by sorry`

9. **CakeML.Semantics.CmlPtreeConversion / `ptree_ModPath_LongidT`** (V-P, theorem, Astra confidence 1): HOL4 allows loc and locs to be values of any common type. Its equation applies, for example, when the parent carries 3 and the LongidT leaf carries 5. Lean requires both values to have type location.locs.
   - Lean `lean/CakeML/Semantics/CmlPtreeConversion.lean:2309`, HOL4 `hol4/export/cmlPtreeConversion.txt:981`
   - Proposed repair: `theorem ptree_ModPath_LongidT {γ : Type} (loc locs : γ) (p : path) (n : mlstring) :
    ptree_ModPath (.Nd (mkNT nModPath, loc) [.Lf (symbol.TOK (LongidT p n), locs)]) =
      some (path_to_mods p ++ [n]) := by sorry`

10. **CakeML.Semantics.LexerFun / `lexer_fun.toplevel_semi_dex_non0`** (V-P, theorem, Astra confidence 1): The HOL4 theorem establishes positivity for every annotation type accepted by `toplevel_semi_dex`, including lists of token–number pairs. The Lean quantifier restricts `toks` to lists of token–location pairs, so the theorem states only one type instance.
   - Lean `lean/CakeML/Semantics/LexerFun.lean:678`, HOL4 `hol4/cakeml/semantics/lexer_funScript.sml:553`
   - Proposed repair: `theorem toplevel_semi_dex_non0 {α : Type} : ∀ (i d : Nat) (toks : List (token × α)) (j : Nat),
    toplevel_semi_dex i d toks = some j → 0 < j := by
  intro i d toks j h
  exact Nat.lt_of_le_of_lt (Nat.zero_le i) (toplevel_semi_dex_bounds toks i d j h).1`

11. **CakeML.Basis.Pure.Mlstring / `mlstring.translate_aux_thm`** (V-P, theorem, Astra confidence 1): The HOL4 theorem relates translate_aux to MAP for every function from char to an arbitrary result type. The Lean statement explicitly quantifies only over char → char. Even after generalizing the definition, this theorem would still omit instances such as MAP ORD.
   - Lean `lean/CakeML/Basis/Pure/Mlstring.lean:371`, HOL4 `hol4/cakeml/basis/pure/mlstringScript.sml:312`
   - Proposed repair: `theorem translate_aux_thm {α : Type} : ∀ (f : char → α) (s : mlstring) (n len : Nat),
    n + len = strlen s → translate_aux f s n len = MAP f (DROP n (explode s)) := by sorry`

12. **CakeML.Semantics.Evaluate / `evaluate.fix_clock_IMP`** (V-P, theorem, Astra confidence 1): The local HOL4 theorem bounds the output clock even when the bounding state and the output state have different FFI types. Lean quantifies a single `F` for `s`, the state in `x`, and `s1`. Even after generalizing `fix_clock`, this theorem statement would still omit the mixed-type instances.
   - Lean `lean/CakeML/Semantics/Evaluate.lean:341`, HOL4 `hol4/cakeml/semantics/evaluateScript.sml:63`
   - Proposed repair: `theorem fix_clock_IMP {F G α : Type} :
    ∀ (s : state F) (x : state G × α) (s1 : state G) (res : α),
      fix_clock s x = (s1, res) → s1.clock ≤ s.clock := by
  rintro s ⟨t, a⟩ s1 res h
  have hc := congrArg (fun p : state G × α => p.1.clock) h
  change (if t.clock ≤ s.clock then t.clock else s.c`


## Decisions (author, 29 November 2026)
Numbered 1 to 14 in file order (the two Opus items first): 1-8 rejected, 9-13 accepted, 14 rejected.
Opus: both rejected (no third repair round). Sonnet: `ptree_Plist_thm`, `ptree_ModPath_StructName`,
`ptree_ModPath_LongidT`, `lexer_fun.toplevel_semi_dex_non0`, `mlstring.translate_aux_thm` accepted; the other 7 rejected.
