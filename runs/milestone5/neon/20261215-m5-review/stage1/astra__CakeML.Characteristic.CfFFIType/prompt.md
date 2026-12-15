# Review of audit findings

An auditor compared the Lean 4 module `CakeML.Characteristic.CfFFIType` with its HOL4 source and reported the findings at the end of this message. Decide for each whether it is a true violation of the contract.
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
  "id": "S1-FFI-F1",
  "declaration": "cfFFIType.Num",
  "lean": "lean/CakeML/Characteristic/CfFFIType.lean:60",
  "hol4": "hol4/cakeml/characteristic/cfFFITypeScript.sml:52",
  "class": "V-C",
  "explanation": "The HOL4 script deletes the binding Num_def (delete_binding, line 324) and the constant ffi_app, so the saved theory only constrains Num through Num_11, ffi_distinct and the dest*_def specifications. Lean defines Num concretely, so `Num i = FFI_TYPE (fun n => if n = iNum 0 then iNum 0 else iNum i)` holds by rfl, and so do consequences such as destNum (FFI_TYPE (fun _ => iNum 0)) = some 0. The saved HOL4 theorems leave these equations open.",
  "repair": "Introduce the seven encoders as fields of a structure carrying injectivity and pairwise distinctness, take that structure with Classical.choice (the current concrete definitions witness Nonempty), and define Num as the corresponding field, e.g. `def Num := Aux.enc.num`"
 },
 {
  "id": "S1-FFI-F2",
  "declaration": "cfFFIType.Str",
  "lean": "lean/CakeML/Characteristic/CfFFIType.lean:61",
  "hol4": "hol4/cakeml/characteristic/cfFFITypeScript.sml:57",
  "class": "V-C",
  "explanation": "The HOL4 script deletes the binding Str_def (delete_binding, line 324) and the constant ffi_app, so the saved theory only constrains Str through Str_11, ffi_distinct and the dest*_def specifications. Lean defines Str concretely, so `Str i = FFI_TYPE (fun n => if n = iNum 0 then iNum 1 else iStr i)` holds by rfl, and so do consequences such as destNum (FFI_TYPE (fun _ => iNum 0)) = some 0. The saved HOL4 theorems leave these equations open.",
  "repair": "Introduce the seven encoders as fields of a structure carrying injectivity and pairwise distinctness, take that structure with Classical.choice (the current concrete definitions witness Nonempty), and define Str as the corresponding field, e.g. `def Str := Aux.enc.str`"
 },
 {
  "id": "S1-FFI-F3",
  "declaration": "cfFFIType.Cons",
  "lean": "lean/CakeML/Characteristic/CfFFIType.lean:62",
  "hol4": "hol4/cakeml/characteristic/cfFFITypeScript.sml:62",
  "class": "V-C",
  "explanation": "The HOL4 script deletes the binding Cons_def (delete_binding, line 324) and the constant ffi_app, so the saved theory only constrains Cons through Cons_11, ffi_distinct and the dest*_def specifications. Lean defines Cons concretely, so `Cons x y = FFI_TYPE (...)` holds by rfl, and so do consequences such as destNum (FFI_TYPE (fun _ => iNum 0)) = some 0. The saved HOL4 theorems leave these equations open.",
  "repair": "Introduce the seven encoders as fields of a structure carrying injectivity and pairwise distinctness, take that structure with Classical.choice (the current concrete definitions witness Nonempty), and define Cons as the corresponding field, e.g. `def Cons := Aux.enc.cons`"
 },
 {
  "id": "S1-FFI-F4",
  "declaration": "cfFFIType.List",
  "lean": "lean/CakeML/Characteristic/CfFFIType.lean:69",
  "hol4": "hol4/cakeml/characteristic/cfFFITypeScript.sml:71",
  "class": "V-C",
  "explanation": "The HOL4 script deletes the binding List_def (delete_binding, line 324) and the constant ffi_app, so the saved theory only constrains List through List_11, ffi_distinct and the dest*_def specifications. Lean defines List concretely, so `List xs = FFI_TYPE (...)` holds by rfl, and so do consequences such as destNum (FFI_TYPE (fun _ => iNum 0)) = some 0. The saved HOL4 theorems leave these equations open.",
  "repair": "Introduce the seven encoders as fields of a structure carrying injectivity and pairwise distinctness, take that structure with Classical.choice (the current concrete definitions witness Nonempty), and define List as the corresponding field, e.g. `def List := Aux.enc.list`"
 },
 {
  "id": "S1-FFI-F5",
  "declaration": "cfFFIType.Stream",
  "lean": "lean/CakeML/Characteristic/CfFFIType.lean:75",
  "hol4": "hol4/cakeml/characteristic/cfFFITypeScript.sml:80",
  "class": "V-C",
  "explanation": "The HOL4 script deletes the binding Stream_def (delete_binding, line 324) and the constant ffi_app, so the saved theory only constrains Stream through Stream_11, ffi_distinct and the dest*_def specifications. Lean defines Stream concretely, so `Stream i = FFI_TYPE (fun n => if n = iNum 0 then iNum 4 else iStream i)` holds by rfl, and so do consequences such as destNum (FFI_TYPE (fun _ => iNum 0)) = some 0. The saved HOL4 theorems leave these equations open.",
  "repair": "Introduce the seven encoders as fields of a structure carrying injectivity and pairwise distinctness, take that structure with Classical.choice (the current concrete definitions witness Nonempty), and define Stream as the corresponding field, e.g. `def Stream := Aux.enc.stream`"
 },
 {
  "id": "S1-FFI-F6",
  "declaration": "cfFFIType.Fun",
  "lean": "lean/CakeML/Characteristic/CfFFIType.lean:76",
  "hol4": "hol4/cakeml/characteristic/cfFFITypeScript.sml:85",
  "class": "V-C",
  "explanation": "The HOL4 script deletes the binding Fun_def (delete_binding, line 324) and the constant ffi_app, so the saved theory only constrains Fun through Fun_11, ffi_distinct and the dest*_def specifications. Lean defines Fun concretely, so `Fun f = FFI_TYPE (...)` holds by rfl, and so do consequences such as destNum (FFI_TYPE (fun _ => iNum 0)) = some 0. The saved HOL4 theorems leave these equations open.",
  "repair": "Introduce the seven encoders as fields of a structure carrying injectivity and pairwise distinctness, take that structure with Classical.choice (the current concrete definitions witness Nonempty), and define Fun as the corresponding field, e.g. `def Fun := Aux.enc.fun`"
 },
 {
  "id": "S1-FFI-F7",
  "declaration": "cfFFIType.Inner",
  "lean": "lean/CakeML/Characteristic/CfFFIType.lean:82",
  "hol4": "hol4/cakeml/characteristic/cfFFITypeScript.sml:93",
  "class": "V-C",
  "explanation": "The HOL4 script deletes the binding Inner_def (delete_binding, line 324) and the constant ffi_app, so the saved theory only constrains Inner through Inner_11, ffi_distinct and the dest*_def specifications. Lean defines Inner concretely, so `Inner i = FFI_TYPE (fun n => if n = iNum 0 then iNum 6 else i)` holds by rfl, and so do consequences such as destNum (FFI_TYPE (fun _ => iNum 0)) = some 0. The saved HOL4 theorems leave these equations open.",
  "repair": "Introduce the seven encoders as fields of a structure carrying injectivity and pairwise distinctness, take that structure with Classical.choice (the current concrete definitions witness Nonempty), and define Inner as the corresponding field, e.g. `def Inner := Aux.enc.inner`"
 }
]

Use only the file viewing, listing and text search tools. Shell commands are not available in this run; do not request them.
