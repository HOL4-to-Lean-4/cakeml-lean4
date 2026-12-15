# Review of audit findings

An auditor compared the Lean 4 module `CakeML.Characteristic.Cf` with its HOL4 source and reported the findings at the end of this message. Decide for each whether it is a true violation of the contract.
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
  "id": "S1-CF-F1",
  "declaration": "letrec_pull_params",
  "lean": "lean/CakeML/Characteristic/Cf.lean:24",
  "hol4": "hol4/cakeml/characteristic/cfScript.sml:113",
  "class": "V-P",
  "explanation": "HOL4 saves letrec_pull_params_def with type_vars 'a: the function-name component f is unconstrained, so the type is ('a # mlstring # exp) list -> ('a # mlstring list # exp) list. The Lean definition fixes that component to varN (input List (varN × varN × exp), output List Group), so it covers only the instance 'a := mlstring. This is lost polymorphism.",
  "repair": "def letrec_pull_params (fs : List (α × varN × exp)) : List (α × List varN × exp) :=\n  fs.map fun (f,n,b) => match Fun_body b with\n    | none => (f,[n],b)\n    | some t => (f,n :: Fun_params b,t)"
 },
 {
  "id": "S1-CF-F2",
  "declaration": "fun_rec_aux",
  "lean": "lean/CakeML/Characteristic/Cf.lean:218",
  "hol4": "hol4/cakeml/characteristic/cfScript.sml:1578",
  "class": "V-P",
  "explanation": "HOL4 saves fun_rec_aux_def with type_vars 'a 'b 'ffi. The final continuation F2 and the H and Q arguments have arbitrary types 'a and 'b (F2 : v sem_env -> 'a -> 'b -> bool), because only the per-function bodies are constrained by app. The Lean version types G as Formula and takes H : hprop and Q : res → hprop, so it covers only one instance. This is lost polymorphism.",
  "repair": "def fun_rec_aux (p : ffi_proj φ) (fs : List varN) (vs : List v) :\n    List (List varN) → List v → List Formula → (sem_env v → α → β → Prop) → sem_env v → α → β → Prop\n  | [], [], [], G, e, H, Q => G (extend_env_rec fs vs [] [] e) H Q\n  | ns::nss, f::gs, F::Fs, G, e, H, Q =>\n    curried p ns.length f ∧\n      (∀ (xs : List v) J R, xs.length = ns.length → F (extend_env_rec fs vs ns xs e) J R → app p f xs J R) →\n    fun_rec_aux p fs vs nss gs Fs G e H Q\n  | _, _, _, _, _, _, _ => False"
 }
]

Use only the file viewing, listing and text search tools. Shell commands are not available in this run; do not request them.
