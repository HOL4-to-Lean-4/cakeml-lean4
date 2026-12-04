#!/usr/bin/env python3
"""Module sample for Neon's independent blind audit (plan v3.5, P11).
Draws N modules of a milestone, stratified by theorem count, with a fixed seed, before any audit of the arms it is used on.
Strata: the modules sorted by theorem count (ties by script path) are cut into N strata of near-equal size; one module is
drawn from each stratum. N = all modules when N >= the module count.
usage: neon_module_sample.py MILESTONE N OUT.json [SEED]      (reads manifest/MILESTONE/theories.tsv)"""
import csv, io, json, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from modules import module_of  # script path -> CakeML.<Dir>.<Name>

m, n, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
seed = int(sys.argv[4]) if len(sys.argv) > 4 else 20261204
here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
rows = list(csv.DictReader(io.open(os.path.join(here, "..", "manifest", m, "theories.tsv"), encoding="utf-8"), delimiter="\t"))
rows.sort(key=lambda r: (int(r["theorems"]), r["script"]))
rng = random.Random(seed)
if n >= len(rows):
    strata = [[r] for r in rows]
else:
    strata = [rows[(i * len(rows)) // n:((i + 1) * len(rows)) // n] for i in range(n)]
pick = [rng.choice(s) for s in strata]
res = {"milestone": m, "seed": seed, "n": len(pick), "of": len(rows),
       "rule": "plan v3.5 P11: strata of near-equal size by theorem count, one module per stratum",
       "strata": [[r["script"] + ":" + r["theorems"] for r in s] for s in strata],
       "modules": [{"script": r["script"], "module": module_of(r["script"]), "theorems": int(r["theorems"])} for r in pick]}
json.dump(res, io.open(out, "w", encoding="utf-8"), indent=1)
for x in res["modules"]: print(x["module"], x["theorems"])
