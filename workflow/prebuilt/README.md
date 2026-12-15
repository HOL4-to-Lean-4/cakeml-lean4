# Prebuilt HOL4 + CakeML tree

Building HOL4 and the CakeML theories in each fresh cloud container takes an hour or more. The build is fixed by the
pins (HOL4 `5da890e7`, CakeML `080a3bd`, Poly/ML 5.9.2), so it is built once and shipped as release assets of the
private raw repository `HOL4-to-Lean-4/candle-hol4-lean4-raw`.

| File | Use |
|---|---|
| `build_targets.tsv` | every script of `manifest/milestone1..26/theories.tsv` (642 scripts, 182 directory rows) |
| `build_all.sh` | builds Poly/ML, HOL4 and all targets at `/root/upstream`, exports M6-M26 statements, packs |
| `pack.sh` | zstd parts under 1.9 GB (GitHub's limit is 2 GB per file) + `SHA256SUMS` + `PREBUILT.json` |
| `upload.sh` | creates the release and uploads the parts (`GH_TOKEN` needed) |
| `restore_prebuilt.sh` | downloads, checks sums, unpacks to `/root/upstream`, checks poly and the HOL heap |
| `check_nobuild.sh` | runs Holmake on all targets after a restore; prints `rebuilt_files` (expect 0) |

Why `/root/upstream`: HOL heaps and `.uo`/`.dat` files store absolute paths, and a heap only loads in the poly binary
that saved it, so the tree must be built and restored at the same prefix that every cloud driver uses, and the
built Poly/ML ships with it.

Restore in a cloud container (as root, gh logged in or `GH_TOKEN` set):

    bash workflow/prebuilt/restore_prebuilt.sh
    export PATH=/root/upstream/polyml/bin:$PATH LD_LIBRARY_PATH=/root/upstream/polyml/lib \
           HOLDIR=/root/upstream/HOL CAKEMLDIR=/root/upstream/cakeml
    bash workflow/prebuilt/check_nobuild.sh     # optional, confirms nothing rebuilds

The release also holds `exports-m6-m26.tar.zst` (the `statements.jsonl` export of milestones 6-26 from the same
build, as `exports/milestone<N>/`) and `build-logs.tar.zst`.
