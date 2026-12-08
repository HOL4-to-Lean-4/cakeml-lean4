#!/usr/bin/env python3
"""Merge the proof parts of one prover set into one Lean project (GPT arms of M1-M2, 8 Dec 2026).
Starts from a copy of the translation's lean/ (with .lake), copies each part's assigned files (from its BRIEF.md "Your part")
and every file the part added that the translation does not have (helpers). A new file written by two parts is an error.
usage: merge_parts.py TRANSLATION_LEAN OUT_LEAN PROVE_ROOT_A [PROVE_ROOT_B ...]"""
import os, re, shutil, sys
src, out, roots = sys.argv[1], sys.argv[2], sys.argv[3:]
assert not os.path.exists(out), out
shutil.copytree(src, out, symlinks=True, ignore=shutil.ignore_patterns("build"))
orig = {os.path.relpath(os.path.join(d, f), src) for d, _, fs in os.walk(src) if "/.lake" not in d + "/" for f in fs}
owner = {}
for r in roots:
    b = open(os.path.join(r, "ws", "BRIEF.md"), encoding="utf-8").read()
    m = re.search(r"Prove only the `sorry` theorems in these files \(paths under `lean/`\): (.*?)\. Theorems", b, re.S)
    mine = set(re.findall(r"`([^`]+\.lean)`", m.group(1)))
    L = os.path.join(r, "ws", "lean")
    for d, ds, fs in os.walk(L):
        ds[:] = [x for x in ds if x != ".lake"]
        for f in fs:
            rel = os.path.relpath(os.path.join(d, f), L)
            if rel in mine or (rel not in orig and rel.endswith(".lean")):
                if rel not in mine and rel in owner:
                    sys.exit(f"{rel} added by {owner[rel]} and {r}")
                owner[rel] = r
                os.makedirs(os.path.dirname(os.path.join(out, rel)), exist_ok=True)
                shutil.copy(os.path.join(d, f), os.path.join(out, rel))
for rel, r in sorted(owner.items()):
    print(os.path.basename(r), rel)
