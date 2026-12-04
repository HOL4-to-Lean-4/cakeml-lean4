# Milestone split (proposal, 4 December 2026)

Script counts at the CakeML pin 080a3bdd (`manifest/milestone1/PINS.md`). Run from the repository root:

    python3 plan/v3.5_proposal/milestones/scan.py <cakeml checkout at the pin> scripts.json
    python3 plan/v3.5_proposal/milestones/analyse.py          # writes scripts.tsv, targets.tsv, dirs.tsv
    python3 plan/v3.5_proposal/milestones/recompute.py <answer with an ENDS block>

`analyse.py` and `recompute.py` read `scripts.json` from the working directory and the M1-M2 manifests from `MANIFEST`
(default `manifest`). Counts: `Theorem`/`Triviality` declarations and `store_thm`/`save_thm` calls per script (regex);
dependencies: `Ancestors` lines resolved to CakeML scripts (for Candle's two variants, the nearest directory). HOL4 library
theories are not counted. `milestones_r2.tsv` is the recomputed split of Astra's round 2.
