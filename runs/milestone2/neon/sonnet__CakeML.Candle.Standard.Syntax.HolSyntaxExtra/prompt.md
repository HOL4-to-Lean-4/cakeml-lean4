# Review of audit findings

An auditor compared the Lean 4 module `CakeML.Candle.Standard.Syntax.HolSyntaxExtra` with its HOL4 source and reported the findings at the end of this message. Decide for each whether it is a true violation of the contract.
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
  "declaration": "holSyntaxExtra.fresh",
  "lean": "lean/CakeML/Candle/Standard/Syntax/HolSyntaxExtra.lean:143",
  "hol4": "hol4/export/holSyntaxExtra.txt:826",
  "class": "V-C",
  "explanation": "At the set of all strings, unfolding `fresh` equates its result to the value of a particular Hilbert-selected function. `HOL.SELECT` maps to HOL4's choice operator, so both sides of this equation are in the mapped vocabulary. HOL4 specifies freshness only on finite sets. Changing a witness at the infinite set `UNIV` to return any other string preserves the saved specification while falsifying the equation with the selected function held fixed.",
  "repair": "opaque fresh : set string → string\naxiom fresh_def (s : set string) : FINITE s → ¬ IN (fresh s) s"
 },
 {
  "id": "F2",
  "declaration": "holSyntaxExtra.fresh_term",
  "lean": "lean/CakeML/Candle/Standard/Syntax/HolSyntaxExtra.lean:146",
  "hol4": "hol4/export/holSyntaxExtra.txt:816",
  "class": "V-C",
  "explanation": "For every `tm`, Lean proves by unfolding that `fresh_term UNIV tm` equals the result of applying the Hilbert-selected witness to `UNIV` and `tm`. HOL4's saved specification requires a finite avoidance set. Since the set of all ML strings is infinite, a witness may return any term at this input and still satisfy every saved requirement. The equation identifies a particular witness where HOL4 leaves the result open.",
  "repair": "opaque fresh_term : set mlstring → term → term\naxiom fresh_term_def (s : set mlstring) (tm : term) : FINITE s → welltyped tm → welltyped (fresh_term s tm) ∧ ACONV tm (fresh_term s tm) ∧ ALL_DISTINCT (bv_names (fresh_term s tm)) ∧ DISJOINT (LIST_TO_SET (bv_names (fresh_term s tm))) s"
 }
]

Use only the file viewing, listing and text search tools. Shell commands are not available in this run; do not request them.
