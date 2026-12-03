Stage 1 covers all **604 source definition blocks across 25 CakeML theory modules**. I added four library definitions used by saved statements: `relation.antisymmetric`, `set_sep.fun2set`, `sptree.delete`, and `sptree.subspt`. I also registered 14 overload mappings and checked the sparse-tree deletion cases in Lean. [PROGRESS.tsv](/run/sol_job/ws/lean/PROGRESS.tsv)

**Verification.** `lake build` passed all 39 jobs with three unused-variable warnings. The imported environment resolved all 1,403 theory declaration mappings and 412 library mappings, and all 41 opaque entries resolved to opaque declarations. There are no `sorry` declarations or open `problem` entries. The two historical entries for `semantics.parse` and `semantics.semantics_def` are marked resolved. All 1,158 exported theorem rows remain deferred to stage 2. The external workflow scanner was absent from the workspace. [NAMES.tsv](/run/sol_job/ws/lean/NAMES.tsv) · [ALLOW_OPAQUE.txt](/run/sol_job/ws/lean/ALLOW_OPAQUE.txt)

| Theory module | Source blocks | Theory module | Source blocks |
|---|---:|---|---:|
| `misc` | 50 | `semanticPrimitives` | 124 |
| `namespace` | 22 | `evaluate` | 7 |
| `mllist` | 25 | `typeSystem` | 69 |
| `mlstring` | 56 | `primTypes` | 5 |
| `tokens` | 2 | `typeSoundInvariants` | 21 |
| `ast` | 24 | `cmlPtreeConversion` | 66 |
| `ffi` | 13 | `semantics` | 9 |
| `fpSem` | 11 | `semanticPrimitivesProps` | 23 |
| `lexer_fun` | 26 | `typeSysProps` | 4 |
| `tokenUtils` | 22 | `weakening` | 5 |
| `namespaceProps` | 3 | `primSemEnv` | 0 |
| `gram` | 10 | `evaluateProps` | 6 |
| | | `typeSound` | 1 |

The Prelude library mapping counts are `AsciiNumbers` 14, `Grammar` 33, `Hol` 126, `Integer` 5, `Location` 18, `LprefixLub` 1, `MachineIeee` 19, `Maps` 41, `Mergesort` 8, `Ordering` 18, and `Words` 14. The other 115 mappings resolve to Lean core or CakeML theory modules.

**Modelling choices.** Sets are predicates, finite maps are option-valued functions with finite support, and lazy lists are indexed option-valued sequences. Characters are bytes, strings are byte lists, and words are width-indexed `BitVec`s. Predicates use `Prop` and stored booleans use `Bool`. Natural division and modulus use HOL4’s specified zero-divisor results. Integer division and remainder preserve floor and truncation semantics, with opaque zero-divisor cases. Hilbert choice uses classical choice, and the opaque allowlist records `ARB` and underspecified cases. Binary64 operations use rational intermediates and explicit rounding. Datatypes use native Lean inductives or records, and `type_v` reformulates its recursive premises for strict positivity. Recursion uses structural or proved decreasing measures, including the HOL4 clock for evaluation. [CONVENTIONS.md](/run/sol_job/ws/lean/CONVENTIONS.md)

**Clean room.** I attempted Git discovery before reading the brief. The commands failed because the workspace had no usable Git repository. The translation and verification used the supplied sources and Lean tooling, and I copied no HOL4 proof text.