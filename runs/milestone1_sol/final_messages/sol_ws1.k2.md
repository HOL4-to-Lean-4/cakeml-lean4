`lake build` passed all 39 jobs with three existing unused-variable warnings. All 1,403 exported stage-one declarations and 380 library mappings resolve in Lean. The definition scan found zero `sorry`s, and all 41 opaque declarations match the allow-list. [NAMES.tsv](/run/sol_job/ws/lean/NAMES.tsv) · [ALLOW_OPAQUE.txt](/run/sol_job/ws/lean/ALLOW_OPAQUE.txt)

I corrected `ASCIInumbers.s2n` to reduce each decoded digit modulo its base, as HOL4 does. I added 53 mappings for library terms and overloads used in saved statements, including sorting, relations, pattern matching, and finite-map key remapping. Lean checks passed for the numeral and bit-vector edge cases. [AsciiNumbers.lean](/run/sol_job/ws/lean/CakeML/Prelude/AsciiNumbers.lean) · [PROGRESS.tsv](/run/sol_job/ws/lean/PROGRESS.tsv:47)

**Definition blocks by theory module**

| Module | Blocks | Module | Blocks |
|---|---:|---|---:|
| Misc | 50 | Evaluate | 7 |
| Namespace | 22 | TypeSystem | 69 |
| Mllist | 25 | PrimTypes | 5 |
| Mlstring | 56 | TypeSoundInvariants | 21 |
| Tokens | 2 | CmlPtreeConversion | 66 |
| Ast | 24 | Semantics | 9 |
| Ffi | 13 | SemanticPrimitivesProps | 23 |
| FpSem | 11 | TypeSysProps | 4 |
| LexerFun | 26 | Weakening | 5 |
| TokenUtils | 22 | PrimSemEnv | 0 |
| NamespaceProps | 3 | EvaluateProps | 6 |
| Gram | 10 | TypeSound | 1 |
| SemanticPrimitives | 124 | **Total** | **604** |

Prelude definition and datatype counts, including helpers, are Hol 128, Maps 34, MachineIeee 32, Grammar 26, Location 18, Words 15, AsciiNumbers 13, Ordering 13, Integer 9, Mergesort 8, and LprefixLub 1.

**Modeling choices.** Sets are predicates, finite maps are option-valued functions with finite support, and lazy lists are indexed option-valued sequences. Characters are bytes, strings are byte lists, and words are positive-width bit vectors. Logical predicates use `Prop`, while stored Boolean values use `Bool`. Natural division and modulus use Lean’s matching zero-divisor equations. Integer division and remainder preserve HOL4’s rounding modes and unspecified zero-divisor results. Hilbert choice uses `Classical`, and `ARB` and other unspecified results use the documented opaque values. Binary64 arithmetic uses exact rational intermediates and preserves HOL4’s quiet-NaN choice. Recursive definitions use structural recursion or proved measures. Runtime value typing uses a strictly positive encoding and puts the constructor map and store environment first. [CONVENTIONS.md](/run/sol_job/ws/lean/CONVENTIONS.md)

The two historical `problem` rows, `semantics.parse` and `semantics.semantics_def`, both have later resolution entries. There are no unresolved exported stage-one mappings. The workspace lacks `workflow/scans/scan.py`, so the workflow scan and full preservation and conservativity audit remain unverified. [PROGRESS.tsv](/run/sol_job/ws/lean/PROGRESS.tsv)

The initial state check attempted Git and listed the workspace’s parent directory before I read the brief. Git returned no repository. After that check I used only the supplied files and Lean tooling. I wrote no HOL4 proof text.