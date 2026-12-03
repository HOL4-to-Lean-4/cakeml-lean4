**Stage 1 is complete.** All 25 theory modules build. Lean resolved all 1,873 mapped entries in the registry, comprising 1,449 theory entries and 424 library mappings. Every non-theorem entry in the export template has a mapping. The 1,131 theorem statements remain assigned to stage 2. [Name registry](/run/sol_job/ws/lean/NAMES.tsv)

**Verification.** The final `lake build` passed all 40 jobs with linter warnings. The separate Lean check passed for constructor kinds, all 34 allowlisted opaque declarations, integer division and remainder, decimal parsing, the high bit of a byte, the singleton floating-point enumeration, and empty evaluator and lexer inputs. The source scan found zero `sorry` occurrences in definitions and no HOL4 proof text in the deliverables. Preservation and conservativity have not been independently audited. The workflow scanner named in the brief was absent from the workspace. [Verification file](/run/sol_job/ws/lean/scratch/Stage1Check.lean)

**Findings.** All 11 historical `problem` rows have resolutions in the ledger. Eight covered 31 datatype representation entries across `misc`, `namespace`, `mlstring`, `tokens`, `ast`, `ffi`, `semanticPrimitives` and `typeSystem`. Two covered evaluator and lexer termination. Both now have checked decrease proofs. The last covered library dependencies and type indices. The statement review identified additional mappings, and Lean resolved every one. No known stage 1 declaration remains untranslated. [Progress ledger](/run/sol_job/ws/lean/PROGRESS.tsv)

**Mapped theory declarations per module**

| Theory | Count | Theory | Count |
|---|---:|---|---:|
| misc | 63 | semanticPrimitives | 287 |
| namespace | 41 | evaluate | 9 |
| mllist | 25 | typeSystem | 102 |
| mlstring | 80 | primTypes | 5 |
| tokens | 80 | typeSoundInvariants | 31 |
| ast | 256 | cmlPtreeConversion | 105 |
| ffi | 91 | semantics | 31 |
| fpSem | 40 | semanticPrimitivesProps | 27 |
| lexer_fun | 39 | typeSysProps | 4 |
| tokenUtils | 22 | weakening | 5 |
| namespaceProps | 3 | primSemEnv | 0 |
| gram | 96 | evaluateProps | 6 |
| typeSound | 1 | **Total** | **1,449** |

The eight Prelude modules account for 309 library mappings. Collections has 81, Relations 73, Hol 45, MachineIEEE 31, Sptree 28, Location 22, Grammar 21 and Mergesort 8. The other 115 resolve directly to Lean core or Batteries.

**Modelling choices for stage 2**

- HOL4 booleans use `Prop`, and polymorphic HOL4 carriers are inhabited. Sets are predicates, bags are multiplicity functions, and finite maps use an extensional lookup function with a finite-support proof. Association lists preserve duplicates and first-match lookup. Lazy lists use indexed optional elements with a no-gaps proof.
- Characters use `Fin 256`. Strings are character lists, and `mlstring` is a separate wrapper. Words use positive-width `BitVec`. A HOL4 index type determines the width, and out-of-range indexing selects a shared unspecified coordinate for that index type.
- Natural division by zero yields zero, and natural modulus by zero returns the dividend. Integer floor and truncating operations use their respective quotient and remainder rules. Each of the four integer operations has an independently unspecified zero-divisor case.
- Hilbert selection, `ARB` and underspecified destructors retain distinct meanings. Datatype abstraction and representation use chosen bijections. Where HOL4 saves map and set laws, the chosen permutations must preserve them. [Opaque allowlist](/run/sol_job/ws/lean/ALLOW_OPAQUE.txt)
- Expression and value typing use closure under the HOL4 rules. Evaluation recurses on clock and syntax size. Lexer recursion uses remainder lengths and consumed token counts. Parsing uses choice over valid parse trees. Binary64 arithmetic uses exact integer comparisons for rounding and an operation-indexed quiet-NaN selector before CakeML normalization. [Full conventions and mapping tables](/run/sol_job/ws/lean/CONVENTIONS.md)

**Clean-room disclosure.** The earlier interrupted run invoked Git and `find ..` before reading the brief. Those invocations breached the clean-room command restrictions. Git returned no history. Rule 8 was followed. No HOL4 proof text was copied into the deliverables.