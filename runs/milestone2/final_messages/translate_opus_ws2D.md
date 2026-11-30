I wrote Lean statements for all 48 assigned theorems (37 in holSyntaxLib, 11 in holSoundness), each with proof `sorry`, and the final `lake build` succeeded (73 jobs).

**Placement and names**
- Each theorem is in HOL4 source order, right after the definitions it needs, with the HOL4 statement quoted above it.
- All names match HOL4 except one: HOL4's theorem `REV_ASSOCD` is `REV_ASSOCD_thm` in Lean, as `CONVENTIONS.md` M2.4 already says.
- `NAMES.tsv` already had correct rows for all 48, including the three `[local]` ones, so I didn't change it.
- `PROGRESS.tsv` has one `done` line per theorem.

**Not stated:** none. **Definitions added:** none. **Stage 1 definitions I think are wrong:** none.

**Places where the meaning could be questioned** (I believe each matches HOL4):
1. **Free variables.** Variables that are free in the HOL4 statement are explicit arguments of the Lean theorem, which is the same as HOL4's outer universal closure. These are `x` (`PRIMED_INFINITE`, `LENGTH_INORDER_INSERT`), `P` (`REV_ASSOCD_FILTER`), `ty`/`tyvar`/`b` (`tyvar_inst_exists`), `x`/`y` (`RESULT_eq_suff`), `ls` (`set_MAP_implode…`), `ilist` (`INST_correct`), `tyin` (`INST_TYPE_correct`) and `mem` (every holSoundness theorem).
2. **Type variables follow the export file.**
   - `REV_ASSOCD_thm` has four type variables: each conjunct gets its own pair, as in HOL4.
   - In `REV_ASSOCD_FILTER`, the unused variable `d` has its own type variable γ (HOL4's `'c`).
3. **`[Nonempty U]` on the holSoundness theorems.** `entails0` and `termsem0` require it. Every HOL4 type is non-empty, so this extra hypothesis doesn't change what the statements say.
4. **Overloads.** On a theory value, `tmsof thy` became `thy_tmsof thy` and `tysof thy` became `thy_tysof thy`; these are abbreviations of `tmsof (sigof thy)` and `tysof (sigof thy)`. Set-theory `True` became `setSpec.true mem`. In `STRING_SORT_SORTED`, `$<` became `string_lt`, which is what the saved theorem shows.
5. **Equality on booleans.** In `MEM_FOLDR_INORDER_INSERT`, HOL4's `=` between two booleans is written `↔`.
6. **Small notation changes.**
   - `ASSUME_correct` has no `is_set_theory` hypothesis, as in HOL4.
   - `SUC n` is written `n + 1`.
   - Pair patterns `λ(x,y)` use `.1`/`.2`.
   - `case … of` became `match`.
   - `$=` became `fun a b => a = b`.

I checked the elaborated types with `#check` in a scratch file, `lean/scratch/T.lean`. That file is still in the workspace because I can't delete it with the allowed commands.

**Clean room and rule 7:** I followed both. I wrote no HOL4 proof text anywhere, and I didn't use the web, git, subagents or any other outside tool. There is one thing you should know about: the first full `lake build` printed too much output, and the tool saved it to a file outside the workspace (under `/root/.claude/projects/…`). I tried to search that file for errors, but access was denied, so nothing from it was read. I then re-ran the build with `--log-level=error` to get the result.