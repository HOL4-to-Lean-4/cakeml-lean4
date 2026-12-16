#!/usr/bin/env python3
"""Milestone 6 costs by role (GPT-6.3 Astra-led, DECISIONS 65). GPT at OpenAI's official standard API prices, every figure
from the API-reported usage of each run, cut runs included (workflow/usage_cost.py, DECISIONS 49). Opus 5.5 ran as Claude
Code subagents (DECISIONS 64): only a total token count per unit is reported, so it is listed, not priced. Neon (Gemini,
subscription) tokens from the hand-off ledger are listed, not priced.
usage: costs_m6.py WORK_ROOT NEON_LEDGER OUT_TSV"""
import csv, glob, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import usage_cost
W, LEDGER, OUT = sys.argv[1:4]; rows = []; seen = set()
def codex(prefix, role):
    if prefix in seen: return
    seen.add(prefix); r = usage_cost.codex_run(prefix)
    if r["source"] is None: print("NO USAGE RECORD", prefix); return
    rows.append((role, os.path.relpath(prefix, W), r["model"], r["gateway"] or "-", r["input"], r["cached"], r["output"], r["usd"] or 0.0, r["seconds"] or 0))
G = lambda p: sorted(glob.glob(os.path.join(W, p)))
for c in G("translate_astra/logs/*.codex"):
    codex(c[:-6], "astra63-translate-" + ("stage1" if os.path.basename(c).startswith("ws1") else "stage2"))
for c in G("repair_*/logs/*.codex"): codex(c[:-6], "astra63-" + c.split("/")[-3].replace("_astra", ""))
for c in G("prove_*_[A-D]/astra*.codex"): codex(c[:-6], "astra63-prove-" + c.split("/")[-2].split("_")[1])
for f, role in (("audit_s1_opus", "opus-audit-stage1"), ("audit_s1_delta_opus", "opus-delta-audit"), ("audit_merged_opus", "opus-audit-merged")):
    for r in csv.DictReader(open(os.path.join(W, f, "usage.tsv")), delimiter="\t"):
        tok = int(r.get("subagent_tokens") or r.get("subagent_total_tokens")); ms = r.get("duration_ms")
        rows.append((role, f + "/" + r["unit"], "claude-opus-5-5", "claude-code-subagent", tok, 0, 0, 0.0, int(ms) // 1000 if ms else 0))
for r in csv.reader(open(LEDGER), delimiter="\t"):
    if len(r) < 9 or "-m6-" not in r[1] or r[-1] != "SUCCESS": continue
    role = "neon-" + ("blind" if "blind" in r[1] else "review")
    rows.append((role, r[1], r[2], "agy", int(r[4]) + int(r[7]), int(r[7]), int(r[5]), 0.0, int(float(r[8]))))
with open(OUT, "w") as o:
    o.write("role\trun\tmodel\tgateway\tinput\tcached\toutput\tusd\tseconds\n")
    for r in rows: o.write("\t".join(f"{x:.4f}" if isinstance(x, float) else str(x) for x in r) + "\n")
tot = {}
for r in rows:
    t = tot.setdefault(r[0], [0, 0, 0, 0.0, 0, 0]); t[0] += r[4]; t[1] += r[5]; t[2] += r[6]; t[3] += r[7]; t[4] += 1; t[5] += r[8]
print("role\truns\tinput\tcached\toutput\tusd\tminutes")
for k, t in sorted(tot.items()): print(f"{k}\t{t[4]}\t{t[0]}\t{t[1]}\t{t[2]}\t{t[3]:.2f}\t{t[5]/60:.0f}")
print(f"GPT\t{sum(r[7] for r in rows if r[2].startswith('gpt')):.2f}")
