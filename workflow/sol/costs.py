#!/usr/bin/env python3
"""Sol arm costs at OpenAI standard API prices (pricing page read 3 Dec 2026; short-context tier, so a lower bound:
requests in the long-context tier cost twice as much, and the logs give totals per run, not per request).
usage: costs.py WORK_ROOT  -> prints a TSV of every run (codex meta.json and claude stream-json) and totals."""
import glob, json, os, sys
P = {"gpt-6.2-sol": (2.00, 0.10, 10.00), "gpt-6.2-astra": (8.00, 0.40, 40.00)}
W = sys.argv[1]; rows = []
def codex(f, step):
    m = json.load(open(f)); u = m.get("usage") or {}; pu = (m.get("probe") or {}).get("usage") or {}
    i, c, o = u.get("input_tokens", 0) + pu.get("input_tokens", 0), u.get("cached_input_tokens", 0), u.get("output_tokens", 0) + pu.get("output_tokens", 0)
    pi, pc, po = P[m["requested_model"]]
    rows.append((step, os.path.basename(f)[:-10], m["requested_model"], i, c, o, ((i - c) * pi + c * pc + o * po) / 1e6))
for f in sorted(glob.glob(f"{W}/translate_sol/logs/*.meta.json")): codex(f, "sol-translate")
for f in sorted(glob.glob(f"{W}/translate_astra/logs/*.meta.json")): codex(f, "astra-translate-stage1")
for f in sorted(glob.glob(f"{W}/audit_sol/sol/out/*.meta.json")): codex(f, "astra-audit")
for f in sorted(glob.glob(f"{W}/audit_sol/claude_out/*.jsonl")):
    r = None
    for l in open(f, errors="replace"):
        try: o = json.loads(l)
        except Exception: continue
        if o.get("type") == "result": r = o
    u = r.get("usage", {}); i = u.get("input_tokens", 0) + u.get("cache_read_input_tokens", 0) + u.get("cache_creation_input_tokens", 0)
    rows.append(("claude-audit", os.path.basename(f)[:-6], "claude-opus-5-5", i, u.get("cache_read_input_tokens", 0), u.get("output_tokens", 0), r.get("total_cost_usd", 0)))
print("step\trun\tmodel\tinput\tcached\toutput\tusd")
for r in rows: print("\t".join(str(x) if not isinstance(x, float) else f"{x:.2f}" for x in r))
tot = {}
for r in rows:
    t = tot.setdefault(r[0], [0, 0, 0, 0.0, 0]); t[0] += r[3]; t[1] += r[4]; t[2] += r[5]; t[3] += r[6]; t[4] += 1
for k, t in tot.items(): print(f"TOTAL\t{k}\t{t[4]} runs\t{t[0]}\t{t[1]}\t{t[2]}\t{t[3]:.2f}")
