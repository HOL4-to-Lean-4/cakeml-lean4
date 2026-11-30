<!-- DECISIONS 17 (author, 29 November 2026): for findings that Neon did not sample and the fixed check script
(ground.py) could not settle, Astra writes a HOL4 or Lean check; a script runs it; only findings still unsettled go to
the author. Written 30 November 2026 for milestone 2. The model does not see this comment. -->
# Witness check for one audit finding of a HOL4-to-Lean 4 translation

A HOL4 development (part of CakeML) was translated to Lean 4.28.0 (core and Batteries, no Mathlib). An audit reported the
finding in `FINDING.json` about one declaration of the translation. Nobody has confirmed or rejected it yet, and a fixed
script (evaluation, `simp`, `metis` in HOL4; compiling the auditor's optional Lean check) could not settle it.
**Your task: write one machine check that settles the finding, in Lean, in HOL4, or both.** You decide whether the
finding is right or wrong; the check must prove your verdict.

## The contract the finding refers to
- **V-P (preservation):** the Lean declaration does not have the meaning of the HOL4 one: a definition that differs on some
  input, or a statement that is weaker, stronger, a special case, false, vacuous or trivially true when the HOL4 one is not,
  or a type more specific than HOL4's (lost polymorphism).
- **V-C (conservativity):** Lean proves a specific equation about a mapped constant that the theorems HOL4 saves
  (`hol4/export/`) leave open.

## Files (your working directory)
- `FINDING.json`: the finding (declaration, class, explanation, proposed repair, the auditor's own checks if any, and the
  fixed script's result).
- `lean/`: the translation, built (`cd lean && lake env lean <file>` checks one file). Theorems may still have proof `sorry`.
- `hol4/cakeml/`: the HOL4 scripts (with proofs); `hol4/export/`: the statements HOL4 saves; `hol4/HOL4-src/`: library sources.
  HOL4 itself is not available to you; the script runs your HOL4 check after you finish.

## What to write
1. `verdict.json`: `{"verdict": "finding-right" | "finding-wrong", "reason": "<at most 80 words>"}`.
2. At least one of:
   - `lean/Witness/Check.lean`: a Lean file that imports modules of the project and **compiles without `sorry`, `admit`,
     `axiom`, `native_decide` or `decide +kernel` only if your verdict is right**. For `finding-right` on a definition it
     typically evaluates or proves the Lean side on the input where HOL4 differs; for `finding-wrong` it proves the
     property the finding says is missing. A proof may use theorems of the project only if they are already proved
     (no `sorry` in their proofs); check this.
   - `hol4_check.sml`: one HOL4 theorem in the form
     `Theorem witness: <term> Proof <tactic> QED`, which HOL4 (all theories of the scripts loaded and opened) must prove,
     and which shows the HOL4 side of your verdict (for example the value HOL4 computes on the input in question, or that
     HOL4's saved theorems imply the equation in question).
   Say in `verdict.json` (key `"checks"`) what each check shows and why it implies the verdict. Compile the Lean check
   yourself (`cd lean && lake env lean Witness/Check.lean`) before you finish.
3. Do not edit any other file. Do not change the translation.

## Rules
- A check that passes for a reason unrelated to the finding settles nothing; the author reads the check.
- If you cannot write a check that settles it, say so in `verdict.json` (`"verdict": "unsettled"`) with the reason.
- Stay inside your working directory. No network, no other agents.

Your final message: the verdict and one sentence per check.
