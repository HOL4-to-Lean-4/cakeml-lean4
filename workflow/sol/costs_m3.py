#!/usr/bin/env python3
"""Milestone 3 costs by role (plan v3.5 P5), GPT at OpenAI's official standard API prices (as costs_gpt_arms.py),
Claude as `claude -p` reports it; every figure from API-reported usage through workflow/usage_cost.py (DECISIONS 49).
Runs cut by a container restart and made before per-call records existed (M3 provers, --ephemeral) have no usage
record: they are listed as UNMEASURED with no cost, see RESULTS.md.
usage: costs_m3.py WORK_ROOT OUT_TSV"""
import glob, json, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import usage_cost
P = {"gpt-6.2-sol": (2.00, 0.10, 10.00), "gpt-6.2-astra": (8.00, 0.40, 40.00)}
W, OUT = sys.argv[1], sys.argv[2]; rows = []
def codex(f, role):
    r = usage_cost.codex_run(f)
    rows.append((role, os.path.relpath(f, W), r["model"], r["gateway"], r["input"], r["cached"], r["output"], r["usd"] or 0.0, r["seconds"] or 0))
def claude(f, role):
    r = usage_cost.claude_run(f)
    if r["source"] is None: return
    rows.append((role, os.path.relpath(f, W), r["model"], "anthropic", r["input"], r["cached"], r["output"], r["usd"], r["seconds"] or 0))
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
    r = usage_cost.codex_run(f)
    print(f"CUT\t{os.path.relpath(f, W)}\t" + (f"usage from per-call record: ${r['usd']:.2f}" if r["source"] else "UNMEASURED (no usage record)"))
