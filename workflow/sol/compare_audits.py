#!/usr/bin/env python3
"""Sol arm: compare the Astra and Claude audits of the same units (DECISIONS 24).
usage: compare_audits.py ASTRA_OUT CLAUDE_OUT OUT_JSON
Every row carries "internal": true for HOL4 Datatype-package constants (DECISIONS 29: listed, not counted);
the "counted" summary leaves them out.
Reads <unit>.last (one JSON object per unit, as BRIEF_audit.md asks), matches findings of the two auditors by
(module, Lean declaration name), writes all findings and the match table, prints a summary."""
import collections, glob, json, os, re, sys

def load(d):
    res = {}
    for f in sorted(glob.glob(os.path.join(d, "*.last"))):
        mod = os.path.basename(f)[:-5]
        t = open(f, encoding="utf-8", errors="replace").read()
        m = re.search(r"\{.*\}", t, re.S)
        try:
            o = json.loads(m.group(0)) if m else None
        except Exception:
            o = None
        res[mod] = o
    return res

def norm(n):
    n = (n or "").strip().strip("`")
    return n.split(".")[-1] if n else n

a, c = load(sys.argv[1]), load(sys.argv[2])
rows, summ = [], collections.Counter()
for mod in sorted(set(a) | set(c)):
    fa = (a.get(mod) or {}).get("findings", []) if a.get(mod) is not None else None
    fc = (c.get(mod) or {}).get("findings", []) if c.get(mod) is not None else None
    if fa is None: summ["astra_unparsed"] += 1; fa = []
    if fc is None: summ["claude_unparsed"] += 1; fc = []
    da = {norm(x.get("declaration")): x for x in fa}
    dc = {norm(x.get("declaration")): x for x in fc}
    for k in sorted(set(da) | set(dc)):
        xa, xc = da.get(k), dc.get(k)
        who = "both" if xa and xc else ("astra" if xa else "claude")
        summ[who] += 1
        rows.append({"module": mod, "declaration": k, "found_by": who,
                     "astra": xa, "claude": xc,
                     "class_astra": xa and xa.get("class"), "class_claude": xc and xc.get("class"),
                     "kind": (xa or xc).get("kind")})
na = sum(len((a.get(m) or {}).get("findings", [])) for m in a)
nc = sum(len((c.get(m) or {}).get("findings", [])) for m in c)
byk = collections.Counter((r["found_by"], r["kind"]) for r in rows)
bycl = collections.Counter((r["found_by"], r["class_astra"] or r["class_claude"]) for r in rows)
out = {"astra_findings": na, "claude_findings": nc, "declarations": dict(summ),
       "by_kind": {f"{k[0]}|{k[1]}": v for k, v in byk.items()}, "by_class": {f"{k[0]}|{k[1]}": v for k, v in bycl.items()},
       "checked_astra": sum((a.get(m) or {}).get("checked", 0) or 0 for m in a),
       "checked_claude": sum((c.get(m) or {}).get("checked", 0) or 0 for m in c), "rows": rows}
INT = re.compile(r"(_REP|_ABS|_CONS|_TY_DEF|_repfns)$")
for r in rows: r["internal"] = bool(INT.search(r["declaration"] or ""))
cnt = collections.Counter(r["found_by"] for r in rows if not r["internal"])
out["counted"] = {"astra": cnt["astra"] + cnt["both"], "claude": cnt["claude"] + cnt["both"], "both": cnt["both"], "astra_only": cnt["astra"], "claude_only": cnt["claude"],
                  "internal_listed": sum(r["internal"] for r in rows)}
json.dump(out, open(sys.argv[3], "w"), indent=1, ensure_ascii=False)
print(json.dumps({k: v for k, v in out.items() if k != "rows"}, indent=1))
