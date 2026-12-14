#!/usr/bin/env python3
"""Milestone 4 GPT-arm costs by role (plan v3.5 P4). GPT at OpenAI's official standard API prices, every figure from the
API-reported usage of each run (workflow/usage_cost.py, DECISIONS 49). Opus runs through agy (DECISIONS 53): usage from agy's
JSON (input without cache, cache reads, output), priced at Anthropic's list prices (cache reads at the cached-input price);
agy reports 0 thinking tokens, so these are lower bounds. Neon (Gemini, subscription) tokens are listed, not priced.
usage: costs_m4.py WORK_ROOT P8_ROOT ABORTED_DIR OUT_TSV [ASTRA_LABEL]"""
import csv, glob, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import usage_cost
W, P8, AB, OUT = sys.argv[1:5]; rows = []
TAG = {"gpt-6.2-astra": "astra", "gpt-6.3-astra": "astra63", "gpt-6.2-sol": "sol"}
def codex(prefix, role, root):
    r = usage_cost.codex_run(prefix)
    if r["source"] is None: print("NO USAGE RECORD", prefix); return
    role = role.replace("{m}", TAG.get(r["model"], r["model"]))
    rows.append((role, os.path.relpath(prefix, root), r["model"], r["gateway"] or "-", r["input"], r["cached"], r["output"], r["usd"] or 0.0, r["seconds"] or 0))
G = lambda root, p: sorted(glob.glob(os.path.join(root, p)))
LBL = sys.argv[5] if len(sys.argv) > 5 else None   # arm label of translate_astra in this root (astra63 for the 6.3 run)
arm_of = lambda d: (LBL if LBL and d == "astra" else d)
for t in G(W, "translate_*"):
    arm = arm_of(os.path.basename(t)[10:])
    for f in G(t, "logs/*.meta.json"): codex(f, "{m}-translate-" + ("stage1" if "/ws1" in f else "stage2") + f"-of-{arm}", W)
KIND = {"units_s1": "audit-stage1", "units_m": "audit-merged", "units_delta1": "delta-audit", "aud62": "audit-stage1",
        "aud63": "audit-stage1", "aud62m": "audit-merged", "aud63m": "audit-merged"}
for d, kind in KIND.items():
    for f in G(W, f"{d}/*/out/*.meta.json") + G(W, f"audit63/{d}/*/out/*.meta.json"):
        codex(f, "{m}-" + f"{kind}-of-" + f.split(f"{d}/")[1].split("/")[0], W)
for f in G(P8, "translate_astra/logs/ws2*.meta.json"): codex(f, "{m}-translate-stage2-8parts-of-astra", P8)
for f in G(W, "repair_astra/logs/*.meta.json"): codex(f, "{m}-repair1", W)
for c in G(W, "prove_*_[A-H]/astra*.codex"):   # finished, cut (*.cut1) and continuation (k*) prover runs
    codex(c[:-6], "{m}-prove-" + os.path.basename(os.path.dirname(c)).split("_")[1], W)
for d in G(AB, "*"):  # stopped starts (DECISIONS 52): per-call records
    arm = "sol" if "sol" in os.path.basename(d) else "astra"
    os.environ["RUN_MODEL"] = "gpt-6.2-" + arm
    for c in G(d, "*.codex"): codex(c[:-6], f"{arm}-setup-fault", AB)
OP = {"in": 4.00, "cache": 0.20, "out": 20.00}
for f in G(W, "agy_*/ledger_*.tsv") + G(W, "audit_s1_opus/ledger_rows.tsv") + G(W, "agy_delta*/ledger_*.tsv"):
    for r in csv.reader(open(f), delimiter="\t"):
        if len(r) < 9 or not r[4].isdigit(): continue
        model, i, o, c, s = r[2], int(r[4]), int(r[5]), int(r[7]), float(r[8])
        b = os.path.basename(f)
        role = ("opus" if model.startswith("claude") else "neon") + "-" + ("audit-stage1" if "s1" in r[1] else "delta-audit" if "delta" in r[1] else "blind" if "neon" in r[1] else "audit-merged")
        role += "-of-" + r[1].rsplit("/", 1)[-1].split("__")[0]
        usd = (i * OP["in"] + c * OP["cache"] + o * OP["out"]) / 1e6 if model.startswith("claude") else 0.0
        rows.append((role, r[1], model, "agy", i + c, c, o, usd, int(s)))
with open(OUT, "w") as o:
    o.write("role\trun\tmodel\tgateway\tinput\tcached\toutput\tusd\tseconds\n")
    for r in rows: o.write("\t".join(f"{x:.4f}" if isinstance(x, float) else str(x) for x in r) + "\n")
tot = {}
for r in rows:
    t = tot.setdefault(r[0], [0, 0, 0, 0.0, 0, 0]); t[0] += r[4]; t[1] += r[5]; t[2] += r[6]; t[3] += r[7]; t[4] += 1; t[5] += r[8]
print("role\truns\tinput\tcached\toutput\tusd\tminutes")
for k, t in sorted(tot.items()): print(f"{k}\t{t[4]}\t{t[0]}\t{t[1]}\t{t[2]}\t{t[3]:.2f}\t{t[5]/60:.0f}")
for fam, pre in (("GPT", "gpt"), ("CLAUDE (agy, lower bound)", "claude")):
    print(f"{fam}\t{sum(r[7] for r in rows if r[2].startswith(pre)):.2f}")
