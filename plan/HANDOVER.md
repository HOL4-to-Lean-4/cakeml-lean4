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

## Before the next milestones (17 Dec)
- **Start from the prebuilt tree:** `bash workflow/prebuilt/restore_prebuilt.sh` (as root) instead of building HOL4 and
  CakeML; see `workflow/prebuilt/README.md` (tested 17 Dec: 45 s on a 2-CPU Colab VM). It also copies the statements of M6-M26 into
  `manifest/`, so step 1 (Manifest) and `allms_build_export.sh` are not needed. The statements of M16 and M26 exceed GitHub's
  100 MB limit and are in `.gitignore`: do not commit them.
- **Work order** (DECISIONS 81): M7-M14, M24, M15-M23, M25, M26.
- **Before M9:** merge the GPT-6.3 Astra M4 translation into `lean/` (DECISIONS 84).
- **M14 on:** Candle overloading theories are labelled `overloading_<theory>` (DECISIONS 82); Lean names need the same
  prefix and `workflow/ground/ground.py` must load them by label.
- **M16, M25, M26:** compiler-output constants are defined by the computation (DECISIONS 83); large statements are stored
  as flat node lists, read them with `workflow/terms.py`.

## State at the end of milestone 6 (16 Dec), GPT-6.3 Astra-led
Milestone 6 is done (`runs/milestone6/RESULTS.md`, DECISIONS 77-80, FINDINGS F8); `lean/` now holds M1-M3, M5 and M6.
Practice from M6, to reuse:
- Drivers: raw repository `cakeml-lean4/milestone6-work/drivers/` (`setup_m6.sh`, `m6_build_export.sh`, `m6_stage1.sh`,
  `m6_s1_prep.sh`, `m6_repair_s1.sh`, `m6_stage2.sh`, `m6_audit_prep.sh`, `m6_prove.sh raw|rep`, `m6_kernel_fix.sh`,
  `m6_check_raw.sh`/`m6_check_rep.sh`, `restart_all.sh`, `backup_m6.sh`). Costs: `workflow/sol/costs_m6.py`.
- Check `hol4_examples` in each drafted `milestone.json` against the theories the export uses before stage 1 (M6 lacked
  `balanced_map`, DECISIONS 78).
- Opus subagents: give each the full output path of its result file (two wrote the same name in M6, DECISIONS 79).
- The container has 4 cores and limited memory: at most 4 provers at once, and full library builds or scans only when
  fewer provers run (one build beside 4 provers was killed).
- The prover brief now forbids `decide +kernel` too (DECISIONS 80).
- A prebuilt HOL4 + CakeML theory release (so new containers download instead of rebuilding) is being made by the thread
  "Prebuild CakeML HOL4 theories on Colab"; use it when it exists.

## State at the end of milestone 5 (15 Dec), GPT-6.3 Astra-led
Milestone 5 is done (`runs/milestone5/RESULTS.md`, DECISIONS 66-71, 76); `lean/` now holds M1-M3 and M5 (M4 stays a sibling
arm, `runs/milestone4*`). Astra = GPT-6.3 in every role (DECISIONS 65); Opus audits as Claude Code subagents while agy's
Claude quota is out (DECISIONS 64; prefer agy again when it is back). Practice from M5, to reuse:
- Drivers: raw repository `cakeml-lean4/milestone5-work/drivers/` (`setup_m5.sh`, `m5_stage1.sh`, `m5_s1_prep.sh`,
  `m5_repair_s1.sh`, `m5_stage2.sh`, `m5_audit_prep.sh`, `m5_prove.sh`, `m5_sorry.py`, `restart_all.sh`, `backup_m5.sh`).
- Audit units: after `mk_audit_units.py`, run `audit/extend_units.py` so companion files and new Prelude files are audited
  (DECISIONS 67).
- Raw translation: undo only the stage-1 repairs that stage 2 does not depend on (DECISIONS 69).
- Prover preflight: released files are exempt from WINDOW matches in code only (DECISIONS 71); `drive_astra_prove.sh`
  runs one driver per part, so a part can be started early by hand on a freed slot.
- Costs: `workflow/sol/costs_m5.py WORK_ROOT NEON_LEDGER OUT`.
- M6-M26 head start (author, 15 Dec): `manifest/milestone6..26/` hold drafted `theories.tsv` and `milestone.json`
  (check base and targets when each milestone starts). The HOL4 build of all their theories was at M16
  (`compiler_commonProg`, 95 of 178 targets built) when M5 ended. Rerun `allms_build_export.sh` (raw repository
  `cakeml-lean4/milestone5-work/drivers/`, with `/root/work/allms/build_targets.tsv`); it skips built targets and then
  exports `statements.jsonl` for every milestone that lacks one. Holmake is incremental, so a container restart loses
  only the theory in progress.

## State at the end of milestone 3 (9 Dec), Astra-led (plan v3.5 P5)
Milestone 3 is done (`runs/milestone3/RESULTS.md`); `lean/` now holds M1-M3 (the repaired Astra translation of M3, all
1,141 theorems proved). Next by P12: level 1 also has M4 (4-way `flat_ticksProof`) and M14; the author plans to move later
milestones to GPT. Practice from M3, to reuse:
- Drivers (copy and adapt): raw repository `cakeml-lean4/milestone3-work/` (`m3_stage1.sh`, `m3_s1_audit.sh`,
  `m3_repair_s1.sh`, `m3_stage2.sh`, `m3_audits.sh`, `m3_repair1.sh`, `m3_prove.sh`, `m3_merge_check.sh`, `setup_m3.sh`).
  Setup in a fresh container took 1 h (HOL4 18 min, CakeML M1 + M3 theories 38 min). Every GPT job sets
  `GATEWAY="GPT_HH SSS"` (DECISIONS 43).
- New milestone: `manifest/milestone<N>/theories.tsv` from `plan/v3.5/milestones/scripts.tsv` (closure of the end
  theories minus done scripts, dependency order), `milestone.json`, then the Neon module sample
  (`audit/neon_module_sample.py`, 20% rounded up) committed before any audit.
- Stage-1 findings are repaired before stage 2; the raw translation for the direct baseline is the merged translation
  with those repairs undone (DECISIONS 45). Neon runs in thread "Log in a second Gemini subscription": blind batch first,
  then the review folder (`audit/mk_neon_folders.py`).
- Prover parts: `mk_prove_parts.py` with `--manifest` for every milestone (base comments stripped too) and the stage-2
  split; the translation dirs need `.lake/packages` copied in before `merge_parts.py`. The preflight no longer flags
  statement or definition text (DECISIONS 47). Run at most 4 provers at once (4 cores, 15 GB).
- Container restarts kill drivers: rerun cut prover sessions with `FIRST_K` after renaming their outputs (`*.cut1.*`,
  also `*.codex` -> `*.cut1.codex`). From M4 their usage is kept per call (DECISIONS 49): no estimates, ever.
- Costs: `workflow/sol/costs_m3.py WORK_ROOT OUT` (adapt role paths per milestone); every run is priced by
  `workflow/usage_cost.py` (GPT from meta.json or the per-call Codex record, Claude from `result` or per-response events).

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

## Milestone order and bases, corrected 17 Dec (DECISIONS 81, 82)
Work order: M7-M14, **M24**, M15-M23, M25, M26. Bases and theory lists in `manifest/` are already updated. After any change to
them run `python3 workflow/export/check_milestones.py` on a built CakeML tree; it must report 0 violations.
