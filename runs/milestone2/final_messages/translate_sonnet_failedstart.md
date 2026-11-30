I couldn't build or check any Lean here, so I stopped before writing the translation. `lake` isn't on the shell's PATH, and the only fix I can see is outside what Bash allows.

- **What failed:** `lake build CakeML.Misc.Misc` and `lake env lean scratch/T.lean` both returned exit 127, `lake: command not found`.
- **Where it is:** Glob found `lake` at `/root/.elan/bin/lake` and `/root/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lake`. Calling it by full path was refused by the Bash permission layer, as was `ls /root/.elan/bin`. I didn't try to get around either refusal.

Without a working `lake`, I can't do the parts of the brief that depend on Lean. That includes the green `lake build` and the termination proofs for `variant`, `INST_CORE`, `VSUBST` and `type_ok`. It also includes the nested-inductive encodings of `type`, `term`, `update` and the `type_lt`/`term_lt` relations. About 3,000 lines of unchecked Lean would be mostly guesses, and the final report would have no build result to give.

**Scratch file:** the only file I created is `lean/scratch/T.lean`, a throwaway check. It is not part of the deliverable and should be deleted.

**What I've worked out so far:**
- **Scope:** I've read all seven HOL4 scripts and the base (`CONVENTIONS.md`, `NAMES.tsv`, the Prelude).
- **Library constants:** the base already has the Prelude constants these scripts need, so I don't expect new `Prelude/` files. I haven't checked this against every theorem statement yet.
- **Definition conventions:** for the unspecified parts I'd follow the base: `opaque *_unspec` constants that take the actual arguments for the missing clauses of `dest_var`, `RESULT`, `CLASH`, and `termsem0` on `Abs` of a non-`Var`. I'd define `VARIANT_PRIMES` as the least number satisfying its predicate, and `fresh`, `fresh_term` and `instance` by choice.
- **Name clashes:**
  - `|-` becomes `holSyntax.proves`, `===` becomes `holSyntax.equation`, and `extends` becomes `«extends»`.
  - The `dbterm` type and the `dbterm` function clash, so the type would become `dbterm_t`.
  - Constructor rows in NAMES get kind `ctor`.
- **Overloads:** `tysof`, `tmsof`, `sigof` and `axsof` work on signatures, theories and contexts, so I'd use small type classes for them. `Fun`, `Bool`, `Equal`, `is_instance`, `subtype`, `subterm` and `ConstDef` would be abbrevs.
- **Type order:** `type_lt` and `term_lt` use `LEX`/`LLEX` recursively, which Lean rejects, so I'd unfold them into a mutual inductive with a list relation.

**What I need from you:** a shell where `lake` is on PATH, or permission to run `/root/.elan/bin/lake env lean …` and `/root/.elan/bin/lake build …`. With either, I can start from the plan above and check each module as I go.