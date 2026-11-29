**Final report: stage 2 theorem statements, `miscScript.sml` (milestone 1)**

**Theorems written:** 303 of 303, in `ASSIGNMENT.tsv` order, all in `namespace misc` in `lean/CakeML/Misc/Misc.lean`. Each has a `/- HOL4: … -/` comment and the proof `:= by sorry`. `lean/NAMES.tsv` has a row for each, including the 8 `[local]` ones.

**Not stated:** none. `ALL_DISTINCT_MAP_FST_toSortedAList` is stated, but I marked it `problem` in `PROGRESS.tsv` because of how `toSortedAList` is modelled (see below).

**Definitions added** (each has a `/- HOL4: … -/` comment, a NAMES `lib` row and a `problem` line "added definition" in `PROGRESS.tsv`):
- **Imports:** I added `import CakeML.Prelude.Sort`.
- **Pred-set and relation constants:** `pred_set` (INJ, SURJ, BIJ, PERMUTES, CARD, SUM_SET, LINV_OPT, LINV), `relation` (transitive, reflexive, irreflexive, trichotomous, RC, inv_image) and `list.LRC`.
- **Sorting, bit and number constants:** `sorting` (SORTED, PERM, PART, PARTITION), `While.OLEAST`, `logroot.LOG`, `bit` (MOD_2EXP, DIV_2EXP, BITS, BIT, LOG2), `pair.pair_size`, `indexedLists.findi`, `alist.AFUPDKEY`, `numposrep.n2l`, `ASCIInumbers` (HEX, n2s, num_to_hex_string).
- **Bag, ordering and set constants:** `bag` (bag, BAG_INN, BAG_IN, BAG_UNION, SET_OF_BAG, BAG_DISJOINT, BAG_ALL_DISTINCT), `toto` (comp, TotOrd), `comparison` (num_cmp, pair_cmp), `marker.Abbrev`, `set_sep.fun2set`, `finite_map` (DRESTRICT, FUN_FMAP, MAP_KEYS).
- **Word and byte constants:** `words.word_slice`, `alignment` (align, aligned, byte_align, byte_aligned), `byte` (byte_index, get_byte, word_slice_alt, set_byte).
- **Sptree operations:** `sptree` (isEmpty, union, inter, map, fromAList, lrnext, foldi, toAList, toSortedAList, alist_insert).
- **Helper inductives:** `CARD_REL` and `SUM_SET_REL`. These are not HOL4 constants, so they have no NAMES rows.

**Stage-1 definitions believed wrong:** none. I did not edit any stage-1 declaration.

**Places where a statement may differ from HOL4:**
- **Word-type theorems:** I added the hypothesis `0 < w` wherever a word type variable occurs, because `BitVec 0` has no HOL4 counterpart. I omitted it where the other hypotheses already imply it.
- **Unspecified values:** I added `[Nonempty α]` to the theorems that use `EL`, `HD`, `LAST`, `FAPPLY` or `LINV`, so the unspecified value (ARB) can exist.
- **Modelled constants:** HOL4 defines `CARD`, `SUM_SET`, `LOG`, `FUN_FMAP`, `MAP_KEYS` and `DRESTRICT` by specification or on restricted domains. I modelled them with `Classical.choose` or ARB. Theorems that depend on values outside the specified domain follow that model.
- **`toSortedAList`:** I modelled it as a key-sorted `toAList`, not HOL4's breadth-first traversal. Statements about its order or contents may not match HOL4 exactly. This is why `ALL_DISTINCT_MAP_FST_toSortedAList` is marked `problem`.
- **`splitlines`:** one statement has its equality written in the opposite direction from HOL4's. The two are logically equivalent.
- **Set-builder notation:** `{e | P}` is written as `fun y => ∃ …`.
- **Type variables:** I kept HOL4's independent type variables rather than merging them: `append_thm` (α β γ), `LASTN_ALT` (α β), `FLAT_MAP_NIL` (α β), `fromList2_value` (α β γ, with the unused `t` and `n` binders kept).
- **Other conventions:** `PRE n` is `Nat.pred n` and `SUC n` is `n + 1`. Free variables become explicit binders.

**Final `lake build`:** "Build completed successfully (35 jobs)." The only warnings are the "declaration uses `sorry`" ones for the 303 theorems, plus unused-variable lints in older files. A grep for `^theorem ` in Misc.lean returns 303.

**Compliance:**
- **Clean room:** kept. I used only workspace files, with no web, git, MCP or subagents.
- **Rule 7:** `sorry` appears only as a theorem proof. There is no axiom, partial, unsafe, implemented_by, extern, native_decide or opaque. The temporary `set_option warn.sorry false` is removed. No HOL4 proof text appears in anything I wrote.
- **Tool limits:** bash use stayed within the allowed single commands.

**Extra files I could not delete:**
- **`lean/PROGRESS.tsv`:** a duplicate I wrote while root writes were being denied. The real one is `PROGRESS.tsv` at the workspace root (372 lines).
- **`lean/scratch/Lib.lean`:** a scratch copy of the library block from earlier work. Nothing imports it.

I have no delete tool, so please remove both. Every `PROGRESS.tsv` line carries the same UTC timestamp, `2026-11-28T01:10:29Z`, because I wrote the file in one pass at the end.