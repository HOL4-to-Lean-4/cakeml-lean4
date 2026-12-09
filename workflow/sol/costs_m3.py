#!/usr/bin/env python3
"""Milestone 3 costs by role (plan v3.5 P5), GPT at OpenAI's official standard API prices (as costs_gpt_arms.py),
Claude as `claude -p` reports it. Runs cut by a container restart have no usage record: they are listed with their
duration and no tokens (lower bound), see RESULTS.md.
usage: costs_m3.py WORK_ROOT OUT_TSV"""
import glob, json, os, sys
P = {"gpt-6.2-sol": (2.00, 0.10, 10.00), "gpt-6.2-astra": (8.00, 0.40, 40.00)}
W, OUT = sys.argv[1], sys.argv[2]; rows = []
def codex(f, role):
    m = json.load(open(f)); u = m.get("usage") or {}; pu = (m.get("probe") or {}).get("usage") or {}
    i = u.get("input_tokens", 0) + pu.get("input_tokens", 0); c = u.get("cached_input_tokens", 0) + pu.get("cached_input_tokens", 0)
    o = u.get("output_tokens", 0) + pu.get("output_tokens", 0)
    pi, pc, po = P[m["requested_model"]]
    rows.append((role, os.path.relpath(f, W), m["requested_model"], m.get("gateway", "?"), i, c, o, ((i - c) * pi + c * pc + o * po) / 1e6, m.get("seconds", 0)))
def claude(f, role):
    r = None
    for l in open(f, errors="replace"):
        try: o = json.loads(l)
        except Exception: continue
        if o.get("type") == "result": r = o
    if not r: return
    u = r.get("usage", {}); i = u.get("input_tokens", 0) + u.get("cache_read_input_tokens", 0) + u.get("cache_creation_input_tokens", 0)
    rows.append((role, os.path.relpath(f, W), "claude-opus-5-5", "anthropic", i, u.get("cache_read_input_tokens", 0), u.get("output_tokens", 0), r.get("total_cost_usd", 0.0), r.get("duration_ms", 0) // 1000))
G = lambda p: sorted(glob.glob(os.path.join(W, p)))
for f in G("translate_astra/logs/*.meta.json"): codex(f, "astra-translate-" + ("stage1" if "/ws1" in f else "stage2"))
for f in G("repair_s1_astra/logs/*.meta.json"): codex(f, "astra-repair-stage1")
for f in G("repair_astra/logs/*.meta.json"): codex(f, "astra-repair1")
for k in ("rep", "raw"):
    for f in G(f"prove_{k}_*/*.meta.json"):
        if os.path.basename(f) != "meta.json": codex(f, f"astra-prove-{k}")
for d, role in (("audit_s1_opus_astra", "opus-audit-stage1"), ("audit_s1_delta_opus", "opus-delta-audit-stage1"),
                ("audit_opus_astra", "opus-audit-merged"), ("audit_delta1_opus", "opus-delta-audit-repair1")):
    for f in G(f"{d}/*.jsonl"): claude(f, role)
with open(OUT, "w") as o:
    o.write("role\trun\tmodel\tgateway\tinput\tcached\toutput\tusd\tseconds\n")
    for r in rows: o.write("\t".join(f"{x:.4f}" if isinstance(x, float) else str(x) for x in r) + "\n")
tot = {}
for r in rows:
    t = tot.setdefault(r[0], [0, 0, 0, 0.0, 0, 0]); t[0] += r[4]; t[1] += r[5]; t[2] += r[6]; t[3] += r[7]; t[4] += 1; t[5] += r[8]
print("role\truns\tinput\tcached\toutput\tusd\tminutes")
for k, t in tot.items(): print(f"{k}\t{t[4]}\t{t[0]}\t{t[1]}\t{t[2]}\t{t[3]:.2f}\t{t[5]/60:.0f}")
g = sum(r[7] for r in rows if r[2].startswith("gpt")); c = sum(r[7] for r in rows if r[2].startswith("claude"))
print(f"GPT\t\t\t\t\t{g:.2f}\nCLAUDE\t\t\t\t\t{c:.2f}")
cut = G("prove_*/*cut1.raw")
for f in cut:
    print(f"CUT (no usage record)\t{os.path.relpath(f, W)}\tlast write {os.path.getmtime(f):.0f}")
