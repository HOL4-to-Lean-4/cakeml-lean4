I've stopped before writing any translation because I can't compile anything in this session, and the brief needs a green `lake build` after each module.

**What's blocking me:** `lake` isn't on the shell's PATH here. `lake env lean scratch/T.lean`, `lake build CakeML.Candle.SetTheory.SetSpec` and the same with `timeout` all fail with `lake: command not found`. The binary is at `/root/.elan/bin/lake`, but the permission settings refused every way of reaching it: the full path, `$HOME/.elan/bin/lake`, and `PATH="$HOME/.elan/bin:$PATH" lake …`. I didn't try other ways around it.

Without a compiler I can't check that the definitions are accepted, that termination goes through, or that the build stays green. Several definitions here need real termination proofs, notably `INST_CORE`, `variant` and `tymatch`. Writing seven modules blind would very likely break the build and make the run useless for later milestones.

**State of the workspace:** I've read the inputs and changed no existing file. The only file I wrote is the scratch test `lean/scratch/T.lean`, which can be deleted.

**Plan once building works:**
- **New library file:** `lean/CakeML/Prelude/SetList.lean` for `CHOICE`, `REST` and `SET_TO_LIST`, which the base lacks.
- **Unspecified values from HOL4 `new_specification`:** `fresh`, `fresh_term`, `instance` and `CHOICE` each get an `opaque` value, so Lean can't pin down what HOL4 leaves open. `VARIANT_PRIMES` is fully determined by its specification, so it is defined with `LEAST`.
- **Missing pattern cases:** `RESULT`, `CLASH`, `dest_var` and the non-`Var` binder case of `termsem0` get an opaque value that depends on the arguments.
- **Inductives:** `type_lt` and `term_lt` would have the relation inside `LLEX`/`LEX`, which Lean rejects. They get equivalent constructors with the relation pulled out, and this is recorded in `CONVENTIONS.md`.
- **Overloads:** `tysof`, `tmsof`, `sigof` and `axsof` apply to signatures, theories and contexts, so they become small Lean type classes.
- **Names that are Lean keywords or symbols:** `«extends»`, `«instance»`, `proves` for `|-`, and `equation` for `===`.

**What I need from you, either one:**
1. Put `/root/.elan/bin` on PATH for this session, or allow `/root/.elan/bin/lake build …` and `/root/.elan/bin/lake env lean …`. Then I'll do the full stage-1 run as briefed.
2. Tell me to go ahead without compiling. I'll write everything as carefully as I can, but the final report will have to say `lake build` was never run.