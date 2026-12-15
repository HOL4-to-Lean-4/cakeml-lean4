# CakeML translation repairs, round 1

All ten findings in `FINDINGS.json` were verified and fixed. File paths below are relative to `lean/CakeML/`.

## `Basis/SetProg.lean`

- **S1-SET-F1** — `SetProg.empty_1_v` now selects an unrestricted value through a private record. In `hol4/export/SetProg.txt`, lines 513 and 869 only bind and look up this value. The theorem at lines 1968–1969 constrains the later `empty_1_v_0`. The original value therefore remains unspecified.

## `Basis/StringProg.lean`

- **S1-STR-F1** — `StringProg.char_escape_seq_v` tests for a double quote (`CHR 34`) in its fourth branch. The third branch still tests for a backslash (`CHR 92`).
- **S1-STR-F2** — `StringProg.escape_str_v` uses `CHR 34` for both string delimiters.
- **S1-STR-F3** — `StringProg.escape_char_v` retains the leading hash (`CHR 35`) and uses `CHR 34` for both character delimiters.

The three closure bodies follow `hol4/export/StringProg.txt` at lines 1482, 1246 and 1279 respectively.

## `Basis/VectorProg.lean`

- **S1-VEC-F1** — Removed the extra index from `VectorProg.foldri_aux_side` and its call in `VectorProg.foldri_1_side`.
- **S1-VEC-F2** — Removed the extra index from `VectorProg.foldr_aux_side` and its call in `VectorProg.foldr_1_side`.

Both four-argument predicates reduce to `n ≤ length x`. The exported equations in `hol4/export/VectorProg.txt` at lines 544 and 609 hold vacuously at zero. Each successor must fit the vector and satisfy the predicate at its predecessor. Both wrappers pass the full vector length (lines 575 and 642).

## `Translator/Monadic/Examples/ArrayLocalStateProg.lean`

- **S1-ALS-F1** — Changed `array_local_stateProg.farray_init_farray2` to `0 : Nat`. The local script registers `0 : num` at `array_local_stateProgScript.sml:50`, and `mk_farray_init` takes the initializer's type in `ml_monad_translator_interfaceLib.sml:206–211`.

## `Prelude/BalancedMap.lean`

Line numbers refer to `hol4/HOL4-examples/balanced_bst/balanced_mapScript.sml`.

- **S1-BMAP-F1** — `balanced_map.invariant` checks `c x k = GREATER` for each left key `k` with root `x`, matching `key_ordered` and `invariant` even without comparator antisymmetry (lines 847 and 869).
- **S1-BMAP-F2** — `balanced_map.key_set` and `balanced_map.to_fmap` accept `α → κ → ordering`. The resulting sets contain elements of type `κ`, independent of the stored key type `α` (lines 188 and 825).
- **S1-BMAP-F3** — `balanced_map.compare` accepts trees with independent key and value types. It compares ascending lists by key first and compares values only on equal keys (line 761). The pair comparison is local because the shared Lean `pair_compare` requires matching types.

## Verification

Focused Lean checks passed for all five modules. The full `lake build` in `lean/` succeeded (250 jobs). All public names retain their existing `lean/NAMES.tsv` entries. No new opaque declarations or theorem changes were needed.

## Orchestrator note (after Neon's review, DECISIONS 79)
S1-SET-F1 was rejected by Neon's review: the saved `empty_1_v_thm` (about `empty_1_v_0`, whose closure looks up `empty` =
`empty_1_v` in `SetProg_env_59`) with a vacuous comparator relation forces `empty_1_v = Conv (SOME (TypeStamp "Tip" 9 0)) []`.
Astra's repair of it was undone (`SetProg.lean` restored from stage 1; the repair is kept as `../SetProg.astra_repair.lean`).
