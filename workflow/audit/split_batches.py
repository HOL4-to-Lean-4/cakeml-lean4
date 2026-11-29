#!/usr/bin/env python3
"""Split the answers of batched audit units (mk_audit_units.py --batch-small) into one OUT/<module>.last per module.
usage: split_batches.py UNITS_ROOT/<name>"""
import io, json, os, re, sys
R = sys.argv[1]
for l in io.open(os.path.join(R, "units.tsv"), encoding="utf-8").read().splitlines()[1:]:
    unit, files, scripts, members = l.split("\t")
    if not unit.startswith("batch"):
        continue
    p = os.path.join(R, "out", unit + ".last")
    if not os.path.exists(p):
        print("missing", p); continue
    t = io.open(p, encoding="utf-8").read()
    arr = json.loads(t[t.index("["): t.rindex("]") + 1])
    got = {o.get("module"): o for o in arr}
    for m in members.split(","):
        o = got.get(m) or {"module": m, "checked": None, "findings": [], "note": "missing from batch answer"}
        io.open(os.path.join(R, "out", m + ".last"), "w", encoding="utf-8").write(json.dumps(o, ensure_ascii=False, indent=1))
        print(unit, "->", m, len(o.get("findings", [])), "finding(s)")
