Stage 1 builds successfully. I added five missing library mappings covering the restricted quantifier in `type_pes`, the `TYPE_DEFINITION` predicate in saved datatype definitions, HOL4’s indexed singleton type and its witness, and the typed universal-set overload. The new Lean checks exercise both requirements of `TYPE_DEFINITION` independently: injectivity and exact image. [Definitions](/run/sol_job/ws/lean/CakeML/Prelude/Hol.lean:16) · [Universal-set overload](/run/sol_job/ws/lean/CakeML/Prelude/Collections.lean:12) · [Checks](/run/sol_job/ws/lean/scratch/Stage1Check.lean:15)

All 25 theory modules built individually. The final `lake build` passed all 40 jobs with warnings. `Stage1Check.lean` passed for **1,449 theory mappings, 440 library mappings, and 34 allow-listed opaque declarations**. Every non-theorem export entry has a mapping. There are **zero `sorry` occurrences in the translated definitions**. The 1,131 script theorem statements remain assigned to stage 2. [Name registry](/run/sol_job/ws/lean/NAMES.tsv) · [Progress ledger](/run/sol_job/ws/lean/PROGRESS.tsv)

| Theory | Mapped declarations | Theory | Mapped declarations | Theory | Mapped declarations |
|---|---:|---|---:|---|---:|
| misc | 63 | namespace | 41 | mllist | 25 |
| mlstring | 80 | tokens | 80 | ast | 256 |
| ffi | 91 | fpSem | 40 | lexer_fun | 39 |
| tokenUtils | 22 | namespaceProps | 3 | gram | 96 |
| semanticPrimitives | 287 | evaluate | 9 | typeSystem | 102 |
| primTypes | 5 | typeSoundInvariants | 31 | cmlPtreeConversion | 105 |
| semantics | 31 | semanticPrimitivesProps | 27 | typeSysProps | 4 |
| weakening | 5 | primSemEnv | 0 | evaluateProps | 6 |
| typeSound | 1 | | | | |

The 440 library mappings comprise `Hol` 50, `Collections` 87, `Relations` 76, `Location` 22, `Grammar` 21, `MachineIEEE` 31, `Sptree` 28, `Mergesort` 8, and 117 mappings to existing Lean or Batteries declarations.

The translation uses `Prop` for HOL booleans, predicates for sets, finite-support lookup functions for finite maps, `Fin 256` lists for strings, and positive-width bit vectors for words. Natural division and modulus follow HOL4 at zero. Integer division preserves the separate floor and truncating operations and their unspecified zero-divisor cases. Hilbert selection and `ARB` remain distinct. The conventions record the datatype representation choices, lazy-list and floating-point models, evaluator and lexer termination measures, and each opaque case. [Conventions](/run/sol_job/ws/lean/CONVENTIONS.md) · [Opaque declarations](/run/sol_job/ws/lean/ALLOW_OPAQUE.txt)

All 11 historical `problem` entries have subsequent resolutions. Eight concerned datatype representations in `misc`, `namespace`, `mlstring`, `tokens`, `ast`, `ffi`, `semanticPrimitives`, and `typeSystem`. The other three concerned evaluator termination, lexer termination, and library coverage. The build and registry checks do not independently prove the full preservation and conservativity contract.

I followed rule 8 and copied no HOL4 proof text. I used no network or subagents. I deviated from the clean-room command rules during the initial inspection by invoking `git status`, which failed and returned no repository data, and `which lake`.