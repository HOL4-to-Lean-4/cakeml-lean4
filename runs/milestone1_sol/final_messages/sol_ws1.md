Implemented and built the main definition modules:

- Prelude modules for sets, maps, lazy lists, integers, IEEE operations, grammar, locations, and ASCII utilities.
- CakeML modules for Misc, Namespace, Mllist, Mlstring, Tokens, AST, FFI, floating-point semantics, lexer, grammar, semantic primitives, evaluator, type system, primitive types, and top-level semantics.
- Added `CONVENTIONS.md`, `ALLOW_OPAQUE.txt`, `PROGRESS.tsv`, and an initial `NAMES.tsv`.

`lake build` succeeds with warnings.

Important limitations:

- Parse-tree conversion and top-level semantics remain conservative placeholders and are recorded as `problem`.
- `NAMES.tsv` is only partially populated and does not yet contain every exported declaration.
- Several later proof-support modules remain stubs.
- Opaque constants are listed for HOL4-unspecified behavior.
- No HOL4 proof text was copied into Lean comments or documentation.