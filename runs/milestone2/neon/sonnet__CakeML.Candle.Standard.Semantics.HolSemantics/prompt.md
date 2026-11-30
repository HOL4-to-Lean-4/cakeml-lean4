# Review of audit findings

An auditor compared the Lean 4 module `CakeML.Candle.Standard.Semantics.HolSemantics` with its HOL4 source and reported the findings at the end of this message. Decide for each whether it is a true violation of the contract.
Judge only these findings. They can be right or wrong; check each against the files yourself.

- **V-P (preservation):** the Lean declaration does not have the meaning of the HOL4 one under the type mapping visible in the Lean library modules: a definition that differs on some input,
  or a statement that is weaker, stronger, a special case, false, vacuous or trivially true when the HOL4 one is not.
- **V-C (conservativity):** Lean proves a specific equation, about a constant in the mapped vocabulary, that the theorems HOL4 saves about that constant leave open.
- Not a violation: a different but equivalent formulation, a faithful choice of representation, auxiliary lemmas, missing proofs, style.

Files (working directory, read-only, stay inside it): `lean/` (the translation, comments removed), `hol4/cakeml/` (the HOL4 scripts), `hol4/export/` (the statements HOL4 saves, as HOL4 prints them). HOL4 library sources are not included. You can only read files.

The reference for V-C is the theorems HOL4 saves (`hol4/export/`), not unsaved kernel definitions.

Your final message is one JSON object and nothing else:

{"verdicts": [{"id": "F1", "verdict": "accept" or "reject", "class": "V-P" or "V-C" or "none", "reason": "<at most 80 words>"}]}

Findings:

[
 {
  "id": "F1",
  "declaration": "holSemantics.«instance»",
  "lean": "lean/CakeML/Candle/Standard/Semantics/HolSemantics.lean:65",
  "hol4": "hol4/export/holSemantics.txt:85",
  "class": "V-C",
  "explanation": "With an empty term signature, Lean proves by reflexivity that «instance» equals the value of the SELECT-chosen function at that input. HOL4 saves only a conditional equation whose premise requires a successful lookup. At result type Nat, two functions can satisfy every saved constraint while returning 0 and 1 respectively on the empty signature. Holding SELECT fixed, the saved specification therefore leaves Lean’s equation open.",
  "repair": "opaque «instance» {U : Type} [Nonempty U] : tmsig → interpretation U → mlstring → type → tyval U → U\n\ntheorem instance_def {U : Type} [Nonempty U] (tms : tmsig) (i : interpretation U) (name : mlstring) (ty ty0 : type) (tyin : List (type × type)) :\n    FLOOKUP tms name = some ty0 ∧ ty = TYPE_SUBST tyin ty0 →\n    «instance» tms i name ty = fun τ => tmaof i name\n      (MAP (typesem (tyaof i) τ ∘ TYPE_SUBST tyin ∘ Tyvar)\n        (MAP implode (STRING_SORT (MAP explode (tyvars ty0))))) := by sorry"
 },
 {
  "id": "F2",
  "declaration": "holSemantics.interprets0",
  "lean": "lean/CakeML/Candle/Standard/Semantics/HolSemantics.lean:107",
  "hol4": "hol4/export/holSemantics.txt:82",
  "class": "V-P",
  "explanation": "HOL4 allows the type of name and the common result type of γ and f to vary independently of the valuation carrier U. Lean fixes name to mlstring and both results to U through tmass U. For example, HOL4 admits a numeric name and Boolean-valued functions over lists of numbers.",
  "repair": "def interprets0 {U α β : Type} (mem : U → U → Prop) (γ : α → List U → β) (name : α) (vs : List mlstring) (f : List U → β) : Prop :=\n  ∀ τ : tyval U, is_type_valuation0 mem τ → γ name (MAP τ vs) = f (MAP τ vs)"
 }
]

Use only the file viewing, listing and text search tools. Shell commands are not available in this run; do not request them.
