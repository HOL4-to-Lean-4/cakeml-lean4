#!/usr/bin/env python3
"""GPT-arm costs of milestones 1-2 (plan v3.5), by role, at OpenAI's official standard API prices (pricing page checked
3 Dec and again 8 Dec 2026; short-context tier). All GPT runs are priced this way whatever gateway served them (author,
8 Dec). Claude runs use the total_cost_usd that `claude -p` reports.
usage: costs_gpt_arms.py WORK_ROOT OUT_TSV     (WORK_ROOT = /root/work/cakeml_m1 or cakeml_m2)"""
import glob, json, os, sys
P = {"gpt-6.2-sol": (2.00, 0.10, 10.00), "gpt-6.2-astra": (8.00, 0.40, 40.00)}
W, OUT = sys.argv[1], sys.argv[2]; rows = []
def codex(f, role):
    m = json.load(open(f)); u = m.get("usage") or {}; pu = (m.get("probe") or {}).get("usage") or {}
    i = u.get("input_tokens", 0) + pu.get("input_tokens", 0); c = u.get("cached_input_tokens", 0) + pu.get("cached_input_tokens", 0)
    o = u.get("output_tokens", 0) + pu.get("output_tokens", 0)
    pi, pc, po = P[m["requested_model"]]
    rows.append((role, os.path.relpath(f, W), m["requested_model"], m.get("gateway", "GPT_HH"), i, c, o, ((i - c) * pi + c * pc + o * po) / 1e6))
def claude(f, role):
    r = None
    for l in open(f, errors="replace"):
        try: o = json.loads(l)
        except Exception: continue
        if o.get("type") == "result": r = o
    if not r: return
    u = r.get("usage", {}); i = u.get("input_tokens", 0) + u.get("cache_read_input_tokens", 0) + u.get("cache_creation_input_tokens", 0)
    rows.append((role, os.path.relpath(f, W), "claude-opus-5-5", "anthropic", i, u.get("cache_read_input_tokens", 0), u.get("output_tokens", 0), r.get("total_cost_usd", 0.0)))
G = lambda p: sorted(glob.glob(os.path.join(W, p)))
for arm in ("astra", "sol"):
    for f in G(f"translate_{arm}/logs/*.meta.json"):
        codex(f, f"{arm}-translate-{'stage1' if '/ws1' in f else 'stage2'}")
for f in G("units_s1_b300/sol/out/*.meta.json"): codex(f, "astra-audit-of-sol-stage1")
for f in G("units_b300/sol/out/*.meta.json"): codex(f, "astra-audit-of-sol")
for d, role in (("repair_astra", "astra-repair1"), ("repair2_astra", "astra-repair2")):
    for f in G(f"{d}/logs/*.meta.json"): codex(f, role)
for k in ("raw", "rep", "fix"):
    for f in G(f"prove_{k}_*/*.meta.json"):
        if os.path.basename(f) != "meta.json": codex(f, f"astra-prove-{k}")
for arm in ("astra", "sol"):
    for f in G(f"audit_s1_opus_{arm}/*.jsonl"): claude(f, f"opus-audit-{arm}-stage1")
    for f in G(f"audit_opus_{arm}/*.jsonl"): claude(f, f"opus-audit-{arm}")
for f in G("audit_delta_opus_astra_*/*.jsonl"): claude(f, "opus-delta-audit-astra")
with open(OUT, "w") as o:
    o.write("role\trun\tmodel\tgateway\tinput\tcached\toutput\tusd\n")
    for r in rows: o.write("\t".join(f"{x:.4f}" if isinstance(x, float) else str(x) for x in r) + "\n")
tot = {}
for r in rows:
    t = tot.setdefault(r[0], [0, 0, 0, 0.0, 0]); t[0] += r[4]; t[1] += r[5]; t[2] += r[6]; t[3] += r[7]; t[4] += 1
print("role\truns\tinput\tcached\toutput\tusd")
for k, t in tot.items(): print(f"{k}\t{t[4]}\t{t[0]}\t{t[1]}\t{t[2]}\t{t[3]:.2f}")
print(f"ALL\t{len(rows)}\t\t\t\t{sum(r[7] for r in rows):.2f}")
