# Handover for the next milestone

Start each milestone in a fresh session or thread and read only this file, `plan/DECISIONS.md` and
`workflow/README.md` first. Earlier run logs are in `runs/` and `ledger/costs.csv`; read them only when needed.

## Setup in a new cloud session
- Study repo `candle-hol4-lean4-study`: `sh scripts/setup_cloud.sh` (HOL4, Poly/ML, Lean 4.28.0 via elan, codex).
- Upstream CakeML and HOL4 at the pins of `manifest/milestone1/PINS.md` in `~/upstream/` (CakeML built with Holmake).
- Work folders: `~/work/cakeml_m<N>/` (not in git). Raw transcripts go to the private raw repository.
- Astra: `candle-hol4-lean4-study/tools/astra_gateway/codex_astra.sh` uses the GPT_HH gateway first and falls back
  to SSS if GPT_HH is unset or does not answer (author, 29 Nov). Never print the keys.
- Git: clones start on a session branch; push with `git push origin HEAD:main`, commit as the author (see project memory).

## Steps of a milestone (plan v3.4, section "Phase 2", with DECISIONS 9-19)
1. Manifest: `workflow/export/run_export.sh`, then `manifest/milestone<N>/` (theories.tsv, statements.jsonl, PINS.md).
2. Stage 1 (definitions): `mk_translate_ws.py stage1` for Sonnet and Opus, `drive_part.sh` (resumes after usage limits).
3. **Astra audits the stage-1 definitions** (DECISIONS 18, new from milestone 2): `mk_audit_units.py` on the
   stage-1 workspaces with `--batch-small 300`; accepted findings are repaired before stage 2.
4. Stage 2 (statements) in parts A-D, then merge (`mk_translate_ws.py merge`).
5. Scans: `workflow/scans/scan.py` on both translations (TYVARS-LOST is blocking).
6. Astra audit of both translations: `mk_audit_units.py ... --batch-small 300`, `run_audit.sh`.
7. Neon sample: `workflow/audit/neon_sample.py` (DECISIONS 14), hand-off through the shared folder
   `neon_reviews/<folder>/` and a message to the Neon thread.
8. Settle findings: `workflow/ground/ground.py` (fixed HOL4/Lean checks); **Astra writes witness checks** for
   findings still open (DECISIONS 17, new from milestone 2; brief still to write); the author breaks the rest.
9. Repairs (Opus only, at most 3 rounds), each followed by `mk_audit_units.py --changed-since PREV` (delta
   re-audit of the changed declarations only) and the scans.
10. Prove the Opus translation: `mk_prove_parts.py` (4 parts, preflight must pass), `drive_part.sh` per part.
11. Merge proofs, `scan.py --phase proved`, `check_proved.py` (statements and definitions unchanged), transcript scan; ledger (`ledger.py --merge`
    per resumed session: cost is cumulative within a session); records in `runs/milestone<N>/`; push.

## Added 3 December (DECISIONS 23-27)
- Every decision needs a written reason (author, 3 Dec): add a *Why:* line to each new DECISIONS item.
- Stage 2 keeps 4 parts, identical for all arms; report the split and per-part results (DECISIONS 25).
- On the smallest later milestone by stage-2 theorem count, also run Opus stage 2 with 8 parts from the same stage-1
  workspace and audit it with Astra (DECISIONS 26). Measured only.
- The Sol arm (DECISIONS 23-24) is milestone 1 only; records in `runs/milestone1_sol/`.

## Watching long jobs (author, 29 Nov)
No polling turns. Start a background wait that uses no tokens (`while pgrep -f drive_part.sh ...; do sleep 60; done`,
2-hour limit) and let its end wake the session. For usage-limit waits longer than that, schedule a wake-up at the
reset time; `drive_translate.sh` reads the reset time itself. A model is not needed for checks (Haiku 5.5 if one is).

## Milestone 2 practice (30 Nov), to reuse
- Setup in a fresh container: Poly/ML from the study's `vendor/polyml`, HOL4 cloned at the pin and built (`bin/build`,
  about 12 min), CakeML cloned at the pin, `Holmake` in the target directory (Candle: 3 min). Script used:
  raw repository `cakeml-lean4/milestone2-work/setup_m2.sh`.
- Export: `workflow/export/run_export.sh milestone<N>`. Workspaces: `WORK_ROOT=~/work/cakeml_m<N> mk_translate_ws.py stage1
  --milestone milestone<N> --base <repo>/lean` (released lean is the frozen base; `check_frozen.py` after every step).
- Always `export WORK_ROOT=~/work/cakeml_m<N>` before `mk_prove_parts.py`, so prover settings deny the translation folders.
- Merged translations need `MODULES.tsv`, `TARGETS.tsv` and `hol4/` copied from ws1 before `mk_audit_units.py`.
- Neon: `audit/mk_neon_folders.py SAMPLE AUDIT_ROOT /mnt/project-files/neon_reviews/<stamp>-m<N>-sample`, then message
  the thread "Set up Gemini Neon in a cloud session".
- Back up `~/work/cakeml_m<N>` to the raw repository every 20 minutes (`backup_m2.sh` pattern); containers restart
  after idle periods and kill drivers (relaunch `drive_translate.sh ... FIRST_N` with the next resume number).
- Weekly Claude limits stop runs for hours; the drivers sleep until the reset, but a container restart kills them.

## State at the end of milestone 2 (30 Nov)
Milestone 2 is done (`runs/milestone2/RESULTS.md`). Next: milestone 3 (`small_big_decs_equiv`, parser `completeness`,
`infer_prog_sound`, in order of new scripts) in a fresh thread. The three fixes listed after milestone 2 are done (1 December): the scan keeps theorems and
constants with one HOL4 name apart (released `lean/` scans clean); `mk_prove_ws.py` takes the work root from
`WORK_ROOT` or `--out` and denies every other entry of `~/work`; `mk_prove_parts.py` asks for helpers in
`namespace Aux.M<N>Part<X>` (milestone from `--root .../cakeml_m<N>` or `--milestone`).

## State at the end of milestone 1 (29 Nov)
Milestone 1 is done (`runs/milestone1/RESULTS.md`). Before milestone 2: write the Astra witness-check brief
(DECISIONS 17), and decide with the author whether Astra keeps proving (it proved the 52 theorems of the milestone 1
test). Prover briefs must ask for helper names `Aux.Part<X>.*` (part B and A helpers clashed in milestone 1), and
`mk_translate_ws.py` stage 2 must allow writing `PROGRESS.tsv`.
