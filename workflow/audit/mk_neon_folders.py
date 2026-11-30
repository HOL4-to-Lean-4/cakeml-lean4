#!/usr/bin/env python3
"""Make one Neon request folder per module from neon_sample.json (DECISIONS 14), in the layout of the
milestone-1 hand-off: <out>/<translation>__<module>/{prompt.md, lean/ (comments removed), hol4/cakeml, hol4/export}.
usage: mk_neon_folders.py SAMPLE.json AUDIT_ROOT OUTDIR      (AUDIT_ROOT holds <translation>/<unit>/ from mk_audit_units.py)"""
import csv, io, json, os, shutil, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sample, aroot, out = sys.argv[1:4]
HEAD = io.open(os.path.join(HERE, "BRIEF_neon.md"), encoding="utf-8").read()
S = json.load(io.open(sample, encoding="utf-8"))
by = {}
for f in S["findings"]:
    by.setdefault((f["translation"], f["module"]), []).append(f)
idx = []
for (t, mod), fs in sorted(by.items()):
    units = list(csv.DictReader(io.open(os.path.join(aroot, t, "units.tsv"), encoding="utf-8"), delimiter="\t"))
    unit = next(u["module"] for u in units if mod in u["members"].split(","))
    src = os.path.join(aroot, t, unit); d = os.path.join(out, f"{t}__{mod}")
    os.makedirs(d, exist_ok=True)
    shutil.copytree(os.path.join(src, "lean"), os.path.join(d, "lean"), dirs_exist_ok=True)
    for sub in ("cakeml", "export"):
        shutil.copytree(os.path.join(src, "hol4", sub), os.path.join(d, "hol4", sub), dirs_exist_ok=True)
    keep = [{k: f.get(k) for k in ("id", "declaration", "lean", "hol4", "class", "explanation", "repair")} for f in fs]
    io.open(os.path.join(d, "prompt.md"), "w", encoding="utf-8").write(HEAD.replace("@MODULE@", mod) + "\nFindings:\n\n" + json.dumps(keep, indent=1, ensure_ascii=False) +
        "\n\nUse only the file viewing, listing and text search tools. Shell commands are not available in this run; do not request them.\n")
    idx.append((f"{t}__{mod}", len(fs)))
io.open(os.path.join(out, "INDEX.tsv"), "w", encoding="utf-8").write("folder\tfindings\n" + "".join(f"{a}\t{b}\n" for a, b in idx))
print(len(idx), "folders,", sum(b for _, b in idx), "findings ->", out)
