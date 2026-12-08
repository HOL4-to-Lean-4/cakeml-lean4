#!/usr/bin/env python3
"""Remove the comment lines that preflight_prover.py (default index) flags in a prover workspace, then rerun it.
Only lines inside a Lean block comment (/- ... -/) are replaced (by `  (HOL4 text removed)`); a flagged line in code stops the
script with exit 1, so a real leak is never hidden. Writes WS/../strip_flagged.tsv (file, line, reason; never the text).
Added 8 Dec 2026: the M2 GPT-arm prover workspaces passed the preflight at build time (index of the milestone manifests),
while the default index of the later check flagged 7 HOL4 comment lines of the frozen M1 base.
usage: strip_flagged.py WS"""
import os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
ws = os.path.abspath(sys.argv[1])
pf = [sys.executable, os.path.join(HERE, "preflight_prover.py"), ws]
out = subprocess.run(pf, capture_output=True, text=True).stdout
hits = []
for l in out.split("\n"):
    m = re.match(r"(\S+)\t(\S+):(\d+)\t", l)
    if m:
        hits.append((m.group(1), m.group(2), int(m.group(3))))
rep = []
byfile = {}
for reason, rel, ln in hits:
    byfile.setdefault(rel, []).append((ln, reason))
for rel, lst in byfile.items():
    p = os.path.join(ws, rel)
    lines = open(p, encoding="utf-8").read().split("\n")
    for ln, reason in lst:
        before = "\n".join(lines[:ln - 1])
        inside = before.count("/-") > before.count("-/")
        if not inside:
            sys.exit(f"flagged line outside a comment: {rel}:{ln} ({reason}); not stripped")
        lines[ln - 1] = "  (HOL4 text removed)"
        rep.append((rel, ln, reason))
    open(p, "w", encoding="utf-8").write("\n".join(lines))
with open(os.path.join(os.path.dirname(ws), "strip_flagged.tsv"), "w") as f:
    f.write("file\tline\treason\n" + "".join(f"{a}\t{b}\t{c}\n" for a, b, c in rep))
r = subprocess.run(pf, capture_output=True, text=True)
print(f"{len(rep)} comment lines stripped; " + r.stdout.strip().split("\n")[-1])
sys.exit(r.returncode)
