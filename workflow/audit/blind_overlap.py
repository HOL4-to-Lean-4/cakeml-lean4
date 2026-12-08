#!/usr/bin/env python3
"""P11: compare Neon's independent blind module audit with the other audits of the same modules (GPT arms, M1-M2).
usage: blind_overlap.py NEON_FOLDER OUT_JSON NAME=AUDIT_OUT_DIR [NAME=AUDIT_OUT_DIR ...]
NEON_FOLDER holds <arm>__<module>/response.md (one JSON object, as BRIEF_audit.md asks); AUDIT_OUT_DIR holds <module>.last.
Findings are matched by (module, last component of the declaration name). Datatype-package internals are listed, not
counted (DECISIONS 29). With two auditors, the Chapman estimate of the number of findable declarations is
(n1+1)(n2+1)/(m+1)-1, where m is the number found by both; it assumes independent auditors, so it is a lower bound when
auditors share blind spots."""
import glob, json, os, re, sys
INT = re.compile(r"(_REP|_ABS|_CONS|_TY_DEF|_repfns)$")
def load(t):
    m = re.search(r"\{.*\}", t, re.S)
    try: return json.loads(m.group(0)) if m else None
    except Exception: return None
norm = lambda n: (n or "").strip().strip("`").replace("«", "").replace("»", "").split(".")[-1]
neon_dir, out, others = sys.argv[1], sys.argv[2], [a.split("=", 1) for a in sys.argv[3:]]
found = {}  # (module, decl) -> {auditor: finding}
mods = []
for d in sorted(glob.glob(os.path.join(neon_dir, "*__*"))):
    mod = os.path.basename(d).split("__", 1)[1]; mods.append(mod)
    o = load(open(os.path.join(d, "response.md"), encoding="utf-8", errors="replace").read())
    assert o is not None, d
    for f in o.get("findings", []): found.setdefault((mod, norm(f.get("declaration"))), {})["neon"] = f
for name, od in others:
    for mod in mods:
        p = os.path.join(od, mod + ".last")
        o = load(open(p, encoding="utf-8", errors="replace").read()) if os.path.exists(p) else None
        assert o is not None, p
        for f in o.get("findings", []): found.setdefault((mod, norm(f.get("declaration"))), {})[name] = f
names = ["neon"] + [n for n, _ in others]
rows = [{"module": m, "declaration": k, "found_by": sorted(v), "internal": bool(INT.search(k)),
         "class": {a: v[a].get("class") for a in v}} for (m, k), v in sorted(found.items())]
cnt = [r for r in rows if not r["internal"]]
summ = {"modules": mods, "internal_listed": len(rows) - len(cnt),
        "counted": {n: sum(n in r["found_by"] for r in cnt) for n in names}, "union": len(cnt)}
for i, a in enumerate(names):
    for b in names[i + 1:]:
        n1, n2 = summ["counted"][a], summ["counted"][b]
        m = sum(a in r["found_by"] and b in r["found_by"] for r in cnt)
        summ[f"{a}&{b}"] = {"both": m, "only_" + a: n1 - m, "only_" + b: n2 - m,
                            "chapman_estimate": round((n1 + 1) * (n2 + 1) / (m + 1) - 1, 1)}
json.dump({"summary": summ, "rows": rows}, open(out, "w"), indent=1, ensure_ascii=False)
print(json.dumps(summ, indent=1))
