# Review of audit findings

An auditor compared the Lean 4 module `CakeML.Basis.SetProg` with its HOL4 source and reported the findings at the end of this message. Decide for each whether it is a true violation of the contract.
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
  "id": "S1-SET-F1",
  "declaration": "SetProg.empty_1_v",
  "lean": "lean/CakeML/Basis/SetProg.lean:32",
  "hol4": "hol4/cakeml/basis/SetProgScript.sml:97",
  "class": "V-C",
  "explanation": "In HOL4, empty_1_v (from `translate empty_def`) is a val constant introduced by new_specification with the spec binding deleted. Its only characterising theorem, empty_1_v_thm (BALANCED_MAP_TYPE a b empty empty_1_v), was overwritten via allowing_rebind when mlset$empty was translated (export SetProg.txt:1968 now states empty_1_v_thm about empty_1_v_0). No saved SetProg theorem fixes the value of empty_1_v; it occurs only in SetProg_env_31 and lookup lemmas. Lean defines it concretely as Conv (some (TypeStamp \"Tip\" 9 0)) [], which proves an equation the saved theorems leave open. Compare delta_v and ratio_v, which saved NUM theorems pin down, and the *_po constants, which are kept opaque.",
  "repair": "private structure empty_1Value where\n  val : v\n  deriving Nonempty\ndef empty_1_v : v := (Classical.choice (inferInstance : Nonempty empty_1Value)).val"
 }
]

Use only the file viewing, listing and text search tools. Shell commands are not available in this run; do not request them.
