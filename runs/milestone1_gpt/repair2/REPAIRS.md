# Round 2 repairs

| Finding | Lean file and declaration | Repair |
| --- | --- | --- |
| F1 | `lean/CakeML/Semantics/Proofs/SemanticPrimitivesProps.lean`, `semanticPrimitivesProps.Boolv_11` | Grouped `(b1 ↔ b2)` as the right side of the equivalence. Both occurrences of each Boolean now refer to the same quantified variable, as in the HOL4 export at `hol4/export/semanticPrimitivesProps.txt:1061`. |
| F2 | `lean/CakeML/Semantics/Proofs/SemanticPrimitivesProps.lean`, `semanticPrimitivesProps.simple_val_rel_rewrites` | Grouped `(x ↔ y)` in the `Boolv` clause so it compares the two quantified inputs, as in `hol4/export/semanticPrimitivesProps.txt:183`. |
| F3 | `lean/CakeML/Semantics/CmlPtreeConversion.lean`, `cmlPtreeConversion.ptree_Expr_def'` | Fixed the underlying `ptree_Expr` definition. Each branch now produces a local `Option exp`, so its `return` cannot skip the final `bind_loc`. HOL4 applies that step to every successful node at `hol4/cakeml/semantics/cmlPtreeConversionScript.sml:1106`, and derives the theorem at line 1320. |
| F4 | `lean/CakeML/Semantics/CmlPtreeConversion.lean`, `cmlPtreeConversion.ptree_Expr_pevaled` | The same definition change fixes the specialized equations. In particular, a two-child `nEapp` node passes the result of `mkAst_App` to `bind_loc`, as specified at `hol4/export/cmlPtreeConversion.txt:1096–1097`. |

Lean checked both Boolean clauses at arbitrary propositions and the two-child application equation at an arbitrary parent location for any two successful child parses. The full `lake build` passed (40 jobs).
