**Proved all 51 assigned theorems** — 42 in `SetSpec.lean` and 9 in `HolSyntax.lean`. None depends on `sorryAx`. The frozen text matched the originals, and all 51 results are recorded in [PROGRESS.tsv](lean/PROGRESS.tsv).

`SetSpec` built against its original imports. Lean 4.28 checked `HolSyntax` offline using exact dependency declarations. The final `cd lean && lake build` stopped during dependency resolution. Lake had removed the cached Batteries checkout after detecting a URL mismatch, and its clone attempt exited with code 128.

No assigned theorem remains unproved. None was refuted or is suspected to be false.

RUN COMPLETE