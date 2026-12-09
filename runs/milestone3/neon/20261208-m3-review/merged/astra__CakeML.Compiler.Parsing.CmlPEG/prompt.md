# Review of audit findings

An auditor compared the Lean 4 module `CakeML.Compiler.Parsing.CmlPEG` with its HOL4 source and reported the findings at the end of this message. Decide for each whether it is a true violation of the contract.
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
  "id": "CmlPEG-F1",
  "declaration": "cmlPEG.PEG_exprs",
  "lean": "lean/CakeML/Compiler/Parsing/CmlPEG.lean:1252",
  "hol4": "hol4/export/cmlPEG.txt:1627",
  "class": "V-P",
  "explanation": "In HOL, the nMultOps part of the set reads `seq (choice (tokSymP Mult) C sumID) (empty []) f INSERT choice (tokSymP (validMultSym ∘ explode)) C sumID INSERT subexprs (tokSymP …) ∪ {…}`, where C = choice (tok ($= StarT)) (… mod … div …). The Lean statement goes straight from the `seq …` element to `UNION (subexprs (tokSymP Mult)) …`. It drops the element `choice (tokSymP Mult) C sumID`, and that element appears nowhere else in the Lean right-hand side. That choice is a subexpression of the nMultOps rule, so it belongs to `Gexprs cmlPEG`. The Lean equation is therefore false, while the HOL theorem is true.",
  "repair": "(INSERT (peg.pegsym.seq (peg.pegsym.choice (tokSymP (gram.validMultSym ∘ mlstring.explode)) C sumID) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nMultOps l1)) (INSERT (peg.pegsym.choice (tokSymP (gram.validMultSym ∘ mlstring.explode)) C sumID) (UNION (UNION (UNION (peg.subexprs (tokSymP (gram.validMultSym ∘ mlstring.explode))) (LIST_TO_SET [...])) (LIST_TO_SET [peg.pegsym.empty []])) (...)))) -- where C is the existing `peg.pegsym.choice (peg.tok (Eq tokens.StarT) mktokLf) (... mod ... div ...) sumID` term"
 }
]

Use only the file viewing, listing and text search tools. Shell commands are not available in this run; do not request them.
