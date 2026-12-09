# Review of audit findings

An auditor compared the Lean 4 module `CakeML.Semantics.Proofs.GramProps` with its HOL4 source and reported the findings at the end of this message. Decide for each whether it is a true violation of the contract.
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
  "id": "GramProps-F1",
  "declaration": "gramProps.cmlG_applied",
  "lean": "lean/CakeML/Semantics/Proofs/GramProps.lean:94",
  "hol4": "hol4/export/gramProps.txt:296",
  "class": "V-P",
  "explanation": "Three conjuncts each drop the inner element of a nested INSERT chain. nTypeName (l.94) lacks [TK LparT; NN nTyVarList; TK RparT; NN nUQTyOp]. nPbase (l.157) lacks [NN nConstructorName]. nMultOps (l.218) lacks [TK (AlphaT «mod»)] and [TK StarT]. HOL4 saves all of these (export lines 297, 323, 345), and the Lean cmlG in Gram.lean (lines 153, 182, 225) contains these productions too. So the Lean right-hand sides are strict subsets of the true rule sets, and the Lean statement is false where the HOL4 one is true.",
  "repair": "FAPPLY cmlG.rules (gram.mkNT gram.nTypeName) =\n      INSERT [gram.NN gram.nUQTyOp] (INSERT [gram.TK tokens.LparT, gram.NN gram.nTyVarList, gram.TK tokens.RparT, gram.NN gram.nUQTyOp]\n        (fun elt => ∃ m, elt = [gram.TK (tokens.TyvarT m), gram.NN gram.nUQTyOp] ∧ True)) ∧ ...\n    FAPPLY cmlG.rules (gram.mkNT gram.nPbase) =\n      INSERT [gram.NN gram.nV] (INSERT [gram.NN gram.nConstructorName] (UNION ... )) ∧ ...\n    FAPPLY cmlG.rules (gram.mkNT gram.nMultOps) =\n      INSERT [gram.TK (tokens.AlphaT (mlstring.mlit \"div\"))] (INSERT [gram.TK (tokens.AlphaT (mlstring.mlit \"mod\"))] (INSERT [gram.TK tokens.StarT]\n        (fun elt => ∃ s, elt = [gram.TK (tokens.SymbolT s)] ∧ gram.validMultSym (mlstring.explode s)))) ∧ ..."
 }
]

Use only the file viewing, listing and text search tools. Shell commands are not available in this run; do not request them.
