# lean

One Lake project: package `cakeml`, Lean 4.28.0, Batteries v4.28.0 (rev `495c008c`, as in `candle-hol4-lean4-study/proving_nohol4/ts/lean`) as the
only dependency. One module per HOL4 theory, mirroring CakeML's directory tree: `CakeML/Semantics/Proofs/TypeSound.lean` is
`semantics/proofs/typeSoundScript.sml` (rule in `workflow/modules.py`). `CakeML.lean` imports every milestone module.

Milestone 1 (semantics and type soundness, 29 November 2026): the repaired Opus 5.5 translation with every theorem proved
(no `sorry`), see `runs/milestone1/RESULTS.md`. `NAMES.tsv` maps HOL4 names to Lean names, `CONVENTIONS.md` records the
translation conventions, `ALLOW_OPAQUE.txt` the opaque constants that have a HOL4 counterpart and `REPAIRS.md` the repairs.
Helper lemmas of the provers are in `CakeML/Aux/Part{A,B,C,D}/` and in `Aux.` namespaces of the module files.

    lake build        # builds the skeleton and Batteries (needs network for Batteries on the first build only)

Regenerate the skeleton after adding a milestone: `python3 workflow/mk_lean_skeleton.py`.
