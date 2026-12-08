{"module": "CakeML.Candle.Standard.Semantics.HolSemantics", "checked": 16, "findings": [
  {
    "id": "F1",
    "declaration": "holSemantics.instance",
    "kind": "definition",
    "lean": "lean/CakeML/Candle/Standard/Semantics/HolSemantics.lean:78",
    "hol4": "hol4/export/holSemantics.txt:85",
    "class": "V-C",
    "explanation": "In HOL4 (`instance_def`), `instance` is introduced by `new_specification` and only constrained when `FLOOKUP tmsig name = SOME ty0` and `ty = TYPE_SUBST tyin ty0`. Outside that guard (for example when `tmsig = FEMPTY`, where `FLOOKUP FEMPTY name = NONE`), HOL4's saved theorems leave `instance` completely unconstrained and do not equate it with Hilbert choice (`@`). In Lean, `holSemantics.instance` is defined directly as `HOL.SELECT P`, so Lean proves `holSemantics.instance = HOL.SELECT P` by `rfl`, fixing its unspecified values to `HOL.SELECT`—an equation in the mapped vocabulary that HOL4's saved theorems leave open.",
    "repair": "private opaque instance_unspec {U : Type} [Nonempty U] :\n    tmsig → interpretation U → mlstring → type → tyval U → U\n\ndef «instance» : tmsig → interpretation U → mlstring → type → tyval U → U :=\n  fun s i name ty =>\n    match FLOOKUP s name with\n    | some ty₀ =>\n      if h : is_instance ty₀ ty then\n        let tyin := Classical.choose h\n        fun τ => tmaof i name (MAP (typesem (tyaof i) τ ∘ TYPE_SUBST tyin ∘ Tyvar)\n          (MAP implode (STRING_SORT (MAP explode (tyvars ty₀)))))\n      else instance_unspec s i name ty\n    | none => instance_unspec s i name ty",
    "confidence": 0.95,
    "lean_check": "import CakeML.Candle.Standard.Semantics.HolSemantics\n\nopen HOL holSyntax holSyntaxLib mlstring holSemantics\n\ntheorem instance_eq_select {U : Type} [Nonempty U] :\n    (@holSemantics.«instance» U _) =\n      HOL.SELECT (fun f => ∀ s i name ty ty₀ tyin,\n        FLOOKUP s name = some ty₀ ∧ ty = TYPE_SUBST tyin ty₀ →\n        f s i name ty = fun τ =>\n          tmaof i name (MAP (typesem (tyaof i) τ ∘ TYPE_SUBST tyin ∘ Tyvar)\n            (MAP implode (STRING_SORT (MAP explode (tyvars ty₀)))))) :=\n  rfl\n",
    "hol4_check": "∃f : tmsig -> bool interpretation -> mlstring -> type -> bool tyval -> bool. (∀tmsig i name ty ty0 tyin. FLOOKUP tmsig name = SOME ty0 ∧ ty = TYPE_SUBST tyin ty0 ⇒ f tmsig i name ty = (λτ. tmaof i name (MAP (typesem (tyaof i) τ o TYPE_SUBST tyin o Tyvar) (MAP implode (STRING_SORT (MAP explode (tyvars ty0))))))) ∧ f ≠ (@g. ∀tmsig i name ty ty0 tyin. FLOOKUP tmsig name = SOME ty0 ∧ ty = TYPE_SUBST tyin ty0 ⇒ g tmsig i name ty = (λτ. tmaof i name (MAP (typesem (tyaof i) τ o TYPE_SUBST tyin o Tyvar) (MAP implode (STRING_SORT (MAP explode (tyvars ty0)))))))"
  }
]}
