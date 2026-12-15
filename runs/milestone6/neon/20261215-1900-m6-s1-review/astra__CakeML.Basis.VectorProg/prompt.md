# Review of audit findings

An auditor compared the Lean 4 module `CakeML.Basis.VectorProg` with its HOL4 source and reported the findings at the end of this message. Decide for each whether it is a true violation of the contract.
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
  "id": "S1-VEC-F1",
  "declaration": "VectorProg.foldri_aux_side",
  "lean": "lean/CakeML/Basis/VectorProg.lean:24",
  "hol4": "hol4/export/VectorProg.txt:544 (hol4/cakeml/basis/VectorProgScript.sml:85-86,93-94)",
  "class": "V-P",
  "explanation": "HOL4 foldri_aux_side has four arguments (f, e, vec, n), mirroring foldri_aux f e vec n which counts down from n; it is equivalent to n <= length vec. The Lean definition takes a spurious fifth argument (an index i, copied from the foldli pattern) and is n = 0 \\/ i+n <= length x. The constant has a different type than the HOL4 one, and for i > 0 it differs from the HOL4 meaning (e.g. i=1, n=length x gives False where HOL4 gives True). Only the instance i = 0 used in foldri_1_side coincides.",
  "repair": "def foldri_aux_side (_ : Nat → α → β → β) (_ : β) (x : vector α) (n : Nat) := n ≤ length x\ndef foldri_1_side (f : Nat → α → β → β) (a : β) (x : vector α) := foldri_aux_side f a x (length x)"
 },
 {
  "id": "S1-VEC-F2",
  "declaration": "VectorProg.foldr_aux_side",
  "lean": "lean/CakeML/Basis/VectorProg.lean:22",
  "hol4": "hol4/export/VectorProg.txt:609 (hol4/cakeml/basis/VectorProgScript.sml:104-105,112-113)",
  "class": "V-P",
  "explanation": "HOL4 foldr_aux_side has four arguments (f, e, vec, n), mirroring foldr_aux f e vec n; it is equivalent to n <= length vec. The Lean definition adds a fifth argument i and is n = 0 \\/ i+n <= length x, so its type differs from the HOL4 constant and it differs in meaning whenever i > 0 (e.g. i=1, n=length x > 0 gives False, HOL4 True). Only the i = 0 instance used by foldr_1_side agrees.",
  "repair": "def foldr_aux_side (_ : α → β → β) (_ : β) (x : vector α) (n : Nat) := n ≤ length x\ndef foldr_1_side (f : α → β → β) (a : β) (x : vector α) := foldr_aux_side f a x (length x)"
 }
]

Use only the file viewing, listing and text search tools. Shell commands are not available in this run; do not request them.
