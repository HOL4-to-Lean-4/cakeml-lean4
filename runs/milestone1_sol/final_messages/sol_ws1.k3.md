I continued stage 1 from the existing `lean/` project and filled library gaps used by the saved HOL4 statements. These included cardinal comparison, ordering predicates, list, option and pair case functions, and sparse-tree association-list operations. I added their mappings and verified that all 1,403 theory names, 394 library names, and 41 allowed opaque declarations resolve in Lean. [NAMES.tsv](/run/sol_job/ws/lean/NAMES.tsv)

**`lake build` passed all 39 jobs**, with three unused-variable warnings. Lean checks also passed for sparse-tree traversal order, sorted keys, duplicate-key lookup, and case dispatch. The workflow scanner referenced in the brief was absent from the workspace.

### Theory modules

| Module | HOL4 source blocks | Module | HOL4 source blocks |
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

Prelude mappings by module are `AsciiNumbers` 14, `Grammar` 33, `Hol` 123, `Integer` 5, `Location` 18, `LprefixLub` 1, `MachineIeee` 19, `Maps` 39, `Mergesort` 8, `Ordering` 18, and `Words` 14. The remaining library rows map to Lean core or CakeML theory modules. [MODULES.tsv](/run/sol_job/ws/MODULES.tsv)

### Modeling and open items

Lean uses predicate sets, extensional finite maps, indexed lazy lists, byte strings, and width-indexed `BitVec` words. Logical predicates use `Prop`, and stored Boolean data uses `Bool`. Natural division and modulus preserve HOL4’s zero cases. Integer division distinguishes floor from truncation and retains unspecified zero-divisor results. The conventions also document Hilbert choice and `ARB`, datatype representations, the `type_v` premises, exact rational binary64 intermediates, and the structural and well-founded termination measures. [CONVENTIONS.md](/run/sol_job/ws/lean/CONVENTIONS.md) · [ALLOW_OPAQUE.txt](/run/sol_job/ws/lean/ALLOW_OPAQUE.txt)

There are zero `sorry`s in definitions. The two historical `problem` entries, `semantics.parse` and `semantics.semantics_def`, both have later `done` entries. I found no remaining untranslated stage 1 declaration. The 1,131 source theorem statements remain reserved for stage 2. [PROGRESS.tsv](/run/sol_job/ws/lean/PROGRESS.tsv:16)

I ran two Git status probes before reading the brief’s clean-room restriction. Both failed without returning repository data. I used the permitted local sources for the translation and copied no HOL4 proof text.