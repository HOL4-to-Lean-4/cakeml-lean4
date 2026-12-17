# Prebuilt HOL4 + CakeML tree

Building HOL4 and the CakeML theories in each fresh cloud container takes an hour or more. The build is fixed by the
pins (HOL4 `5da890e7`, CakeML `080a3bd`, Poly/ML 5.9.2), so it is built once and shipped as release assets of the
private raw repository `HOL4-to-Lean-4/candle-hol4-lean4-raw`.

| File | Use |
|---|---|
| `build_targets.tsv` | every script of `manifest/milestone1..26/theories.tsv` (642 scripts, 182 directory rows) |
| `build_all.sh` | builds Poly/ML, HOL4 and all targets at `/root/upstream`, exports M6-M26 statements, packs |
| `snapshot.sh` | incremental snapshot of a running build (148 MB after 29 rows), so a reclaimed VM resumes instead of starting over |
| `ckpt.py` | `push`: snapshot and upload to GitHub; `pull`: restore the snapshots on a new VM |
| `memguard.sh` | started by `build_all.sh`: pauses small jobs when memory is short, so armv86aTheory (over 33 GB, needed by milestone 22) is not killed |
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
build) and `build-logs.tar.zst`. The restore script unpacks the exports to `/root/upstream/exports/` and copies them into
`manifest/milestone<N>/` where the file is missing, so `run_export.sh` need not run. The statements of M16 (127 MB) and
M26 (1.1 GB) are in `.gitignore`, because GitHub refuses files over 100 MB.

Building again: run the bootstrap theories of milestone 26 alone and with a heap cap (`Holmake -j1 --heap-size=30000` for
`x64BootstrapTheory`, `40000` for `x64BootstrapProofTheory`). Without a cap, or next to other jobs, they were killed for lack of
memory on 50 GB.

Parallel build: `build_all.sh` first runs one Holmake over all 104 directories in a single dependency graph. Why: running
the rows one at a time kept only about 1.4 of 8 cores busy on Colab, because most theories of one directory depend on
each other. It must be one process, since two Holmake processes would race on shared dependencies. `PAR_J` sets the jobs
(default one per 8 GB of RAM, at most nproc); `SKIP_PAR=1` skips this pass.

Resume: `GH_TOKEN=... python3 ckpt.py push` every 20 minutes makes an incremental snapshot (`snapshot.sh`) and uploads it
to the prerelease `prebuilt-checkpoint-hol5da890e-cakeml080a3bd` of the private raw repository. On a new VM run
`python3 ckpt.py pull`, then `build_all.sh`; file times are kept, so Holmake skips what is built.
