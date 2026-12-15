# Review of audit findings

An auditor compared the Lean 4 module `CakeML.Translator.MlTranslatorTest` with its HOL4 source and reported the findings at the end of this message. Decide for each whether it is a true violation of the contract.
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
  "id": "S1-TT-F1",
  "declaration": "ml_translator_test.ML_TRANSLATOR_TEST_BAR2_v",
  "lean": "lean/CakeML/Translator/MlTranslatorTest.lean:2905",
  "hol4": "hol4/export/ml_translator_test.txt:4823",
  "class": "V-P",
  "explanation": "The constructor images are swapped. HOL saves ML_TRANSLATOR_TEST_BAR2_v TI = Conv (SOME (TypeStamp «Ti_1» 18 1)) [] and ML_TRANSLATOR_TEST_BAR2_v Ta = Conv (SOME (TypeStamp «Ta_1» 18 0)) []. Lean maps .Ta to the «Ti_1» 18 1 stamp and .TI to the «Ta_1» 18 0 stamp, so the definition differs on both inputs. It is also inconsistent with ML_TRANSLATOR_TEST_BAR2_TYPE, which Lean defines correctly.",
  "repair": "def ML_TRANSLATOR_TEST_BAR2_v : bar2 → v\n  | .Ta => Conv (some (TypeStamp (mlit \"Ta_1\") 18 0)) []\n  | .TI => Conv (some (TypeStamp (mlit \"Ti_1\") 18 1)) []"
 },
 {
  "id": "S1-TT-F2",
  "declaration": "ml_translator_test.AST_WORD_SIZE_v",
  "lean": "lean/CakeML/Translator/MlTranslatorTest.lean:3135",
  "hol4": "hol4/export/ml_translator_test.txt:7263",
  "class": "V-P",
  "explanation": "The constructor images are swapped. HOL saves AST_WORD_SIZE_v W64 = Conv (SOME (TypeStamp «W64» 31 1)) [] and AST_WORD_SIZE_v W8 = Conv (SOME (TypeStamp «W8» 31 0)) []. Lean maps .W8 to the «W64» 31 1 stamp and .W64 to the «W8» 31 0 stamp. This also changes AST_PRIM_v_v (WordT w) and AST_SHAPE_ASSERT_v, which use it. It is inconsistent with AST_WORD_SIZE_TYPE.",
  "repair": "def AST_WORD_SIZE_v : word_size → v\n  | .W8 => Conv (some (TypeStamp (mlit \"W8\") 31 0)) []\n  | .W64 => Conv (some (TypeStamp (mlit \"W64\") 31 1)) []"
 }
]

Use only the file viewing, listing and text search tools. Shell commands are not available in this run; do not request them.
