#!/usr/bin/env python3
"""Make one prover workspace per part with mk_prove_ws.py, then fence each part off from the others.

usage: mk_prove_parts.py --translation LEANDIR --prefix NAME --root DIR [--statements JSONL ...] --manifest TSV
                         --part A=File1,File2 --part B=... [--model claude-opus-5-5] [--baseline]

Each part gets ROOT/NAME_X (ws/, settings.json, meta.json). Its settings deny every sibling part and the
single-workspace folder ROOT/NAME; its BRIEF.md gets a "Your part" section. --baseline drops the word
"repaired" from the brief (for an unrepaired translation)."""
import argparse, json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ap = argparse.ArgumentParser()
for a in ("--translation", "--prefix", "--root"):
    ap.add_argument(a, required=True)
ap.add_argument("--manifest", action="append", required=True, help="theories.tsv; repeat it for several milestones")
ap.add_argument("--statements", nargs="+", default=None, help="statements.jsonl file(s) (default: every manifest/*/statements.jsonl)")
ap.add_argument("--part", action="append", required=True)
ap.add_argument("--model", default="claude-opus-5-5")
ap.add_argument("--baseline", action="store_true")
ap.add_argument("--milestone", help="milestone number for helper namespaces Aux.M<N>Part<X> (default: from --root .../cakeml_m<N>)")
a = ap.parse_args()
parts = dict(p.split("=", 1) for p in a.part)
_m = a.milestone or (re.search(r"cakeml_m(\d+)", os.path.realpath(a.root)) or [None, None])[1]
if not _m:
    sys.exit("give --milestone N (helper namespaces are Aux.M<N>Part<X>)")
TAG = f"M{_m}"
root = os.path.realpath(a.root)
for x in parts:
    out = os.path.join(root, f"{a.prefix}_{x}")
    subprocess.run([sys.executable, os.path.join(HERE, "mk_prove_ws.py"), "--translation", a.translation, "--name", f"{a.prefix}_{x}",
                    "--out", out] + [x for m in a.manifest for x in ("--manifest", m)] + (["--statements"] + a.statements if a.statements else []), check=True)
    sp = os.path.join(out, "settings.json")
    s = json.load(open(sp))
    others = [os.path.join(root, f"{a.prefix}_{y}") for y in parts if y != x] + [os.path.join(root, a.prefix)]
    for o in others:
        for k in ("Read", "Edit"):
            r = f"{k}(/{o}/**)"
            if r not in s["permissions"]["deny"]:
                s["permissions"]["deny"].append(r)
    for r in ("Bash(cd lean && lake build:*)", "Bash(cd lean && lake env lean:*)"):
        if r not in s["permissions"]["allow"]:
            s["permissions"]["allow"].append(r)
    json.dump(s, open(sp, "w"), indent=1)
    json.dump({"model": a.model, "name": f"{a.prefix}_{x}"}, open(os.path.join(out, "meta.json"), "w"))
    bp = os.path.join(out, "ws", "BRIEF.md")
    b = open(bp).read()
    if a.baseline:
        b = b.replace("It is the repaired Lean translation", "It is the Lean translation")
    files = ", ".join(f"`CakeML/{f}.lean`" for f in parts[x].split(","))
    b += (f"\n\n## Your part\nThe theorems are split across {len(parts)} provers. Prove only the `sorry` theorems in these files "
          f"(paths under `lean/`): {files}. Theorems in other files may stay `sorry`; you may use them as lemmas. Do not edit "
          f"other files except new helper files of your own under `lean/CakeML/Aux/{TAG}Part{x}/` (import them where you need them). "
          f"Every helper lemma, definition or instance you add must be declared in `namespace Aux.{TAG}Part{x}` (so its full name is "
          f"`Aux.{TAG}Part{x}.foo`), never in the namespace `Aux` itself, in another `Aux.*` namespace, or in a namespace of a "
          f"translated theory: other provers add helpers in parallel and earlier milestones have their own, and names clashed "
          f"when parts were merged. "
          f"Run the build as `cd lean && lake build` (one command).\n")
    open(bp, "w").write(b)
    print("part", x, "->", out)
