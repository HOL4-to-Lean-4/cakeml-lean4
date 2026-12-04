#!/usr/bin/env python3
"""Folders for Neon's independent blind module audit (plan v3.5, P11): the same audit unit and PROMPT.md as the main
auditor (mk_audit_units.py), in the layout of the Neon hand-off: <out>/<arm>__<module>/{prompt.md, lean/, hol4/cakeml, hol4/export}.
Neon sees no finding of any other auditor. HOL4 library sources (hol4/HOL4-src, 36 MB) are left out, as in every earlier Neon
folder; the prompt says so in one appended line. Each sampled module must be a unit of its own (no --batch-small batching).
usage: mk_neon_audit_folders.py SAMPLE.json OUTDIR ARM=UNITS_ROOT/<name> [ARM=...]"""
import io, json, os, shutil, sys
sample, out, arms = sys.argv[1], sys.argv[2], [a.split("=", 1) for a in sys.argv[3:]]
S = json.load(io.open(sample, encoding="utf-8"))
NOTE = ("\n\nIn this copy `hol4/HOL4-src/` (HOL4 library sources) is not included. Use only the file viewing, listing and text search tools. "
        "Shell commands are not available in this run; do not request them.\n")
idx = []
for arm, root in arms:
    for m in S["modules"]:
        mod = m["module"]; src = os.path.join(root, mod)
        if not os.path.isdir(src):
            sys.exit(f"no unit {src} (sampled modules need their own unit)")
        d = os.path.join(out, f"{arm}__{mod}")
        os.makedirs(d, exist_ok=True)
        shutil.copytree(os.path.join(src, "lean"), os.path.join(d, "lean"), dirs_exist_ok=True)
        for sub in ("cakeml", "export"):
            shutil.copytree(os.path.join(src, "hol4", sub), os.path.join(d, "hol4", sub), dirs_exist_ok=True)
        io.open(os.path.join(d, "prompt.md"), "w", encoding="utf-8").write(io.open(os.path.join(src, "PROMPT.md"), encoding="utf-8").read() + NOTE)
        idx.append(f"{arm}__{mod}")
io.open(os.path.join(out, "INDEX.tsv"), "w", encoding="utf-8").write("folder\n" + "".join(f + "\n" for f in idx))
print(len(idx), "folders ->", out)
