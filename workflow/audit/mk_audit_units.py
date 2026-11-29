#!/usr/bin/env python3
"""Build one audit unit per translated module (Astra audits module by module; DECISIONS items 5, 8).

usage: mk_audit_units.py TRANSLATION_ROOT NAME OUTDIR [--changed-since PREV_ROOT] [--batch-small LINES]
  --changed-since PREV_ROOT: re-audit after a repair. Only modules whose Lean file changed get a unit, and the
      prompt limits the scope to the declarations that changed (added or edited) since PREV_ROOT.
  --batch-small LINES: modules whose Lean file has fewer than LINES lines share one unit (at most 4*LINES lines
      per unit); the answer is a JSON array, split per module by split_batches.py. Saves the per-call overhead.
  TRANSLATION_ROOT: a translator workspace (holds lean/ and hol4/), e.g. WORK_ROOT/translate_opus/merged or .../ws2A
  NAME: sonnet | opus.  Writes OUTDIR/<NAME>/<Module>/{lean/,hol4/,PROMPT.md} and OUTDIR/<NAME>/units.tsv.
Lean files are copied with comments removed (as in Phase 1, audit/real/build_units.py), without .lake; hol4/ is copied whole
(scripts with proofs, saved statements, library sources: the auditor may read proofs)."""
import argparse, io, os, re, shutil, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE))
from lean_strip import strip_comments
import modules

ap = argparse.ArgumentParser()
ap.add_argument("src"); ap.add_argument("name"); ap.add_argument("out")
ap.add_argument("--changed-since"); ap.add_argument("--batch-small", type=int, default=0)
a = ap.parse_args()
src, name, out = a.src, a.name, a.out
brief = io.open(os.path.join(HERE, "BRIEF_audit.md"), encoding="utf-8").read()
mods = [l.rstrip("\n").split("\t") for l in io.open(os.path.join(src, "MODULES.tsv"), encoding="utf-8") if l.strip() and not l.startswith("script")]
root = os.path.join(out, name); os.makedirs(root, exist_ok=True)
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |partial |unsafe )*(theorem|lemma|def|abbrev|inductive|structure|class|instance|opaque|axiom)\s+(\S+)", re.M)


def lean_text(root_, f):
    p = os.path.join(root_, f)
    return strip_comments(io.open(p, encoding="utf-8").read()) if os.path.exists(p) else ""


def decls(t):
    ms = list(DECL.finditer(t)); d = {}
    for i, m in enumerate(ms):
        d[m.group(2)] = re.sub(r"\s+", " ", t[m.start():ms[i + 1].start() if i + 1 < len(ms) else len(t)]).strip()
    return d


scope = {}  # module -> list of changed declarations (only with --changed-since)
if a.changed_since:
    keep = []
    for script, mod, f in mods:
        new, old = decls(lean_text(src, f)), decls(lean_text(a.changed_since, f))
        ch = [k for k in new if old.get(k) != new[k]]
        if ch:
            keep.append((script, mod, f)); scope[mod] = ch
    mods = keep

groups = []  # (unit name, [(script, mod, f)])
small = []
for script, mod, f in mods:
    n = lean_text(src, f).count("\n")
    if a.batch_small and n < a.batch_small:
        if not small or sum(x[3] for x in small[-1]) + n > 4 * a.batch_small:
            small.append([])
        small[-1].append((script, mod, f, n))
    else:
        groups.append((mod, [(script, mod, f)]))
for i, g in enumerate(small, 1):
    groups.append((f"batch{i}", [x[:3] for x in g]) if len(g) > 1 else (g[0][1], [g[0][:3]]))


def prompt(unit, members):
    if len(members) == 1:
        script, mod, f = members[0]
        t = brief.replace("@MODULE@", mod).replace("@FILE@", f)
    else:
        lst = ", ".join(f"`{m}` (file `{f}`)" for _, m, f in members)
        t = brief.replace("**Your scope is the single module `@MODULE@` (file `@FILE@`).**", f"**Your scope is the modules {lst}.**")
        t = t.replace("Your final message is one JSON object and nothing else:", "Your final message is a JSON array with one object per module of your scope, and nothing else. Each object:")
        t = t.replace('"module": "@MODULE@"', '"module": "<module>"')
    for _, m, f in members:
        if m in scope:
            t += (f"\n## Re-audit after a repair: `{m}`\nOnly these declarations of `{m}` changed since the last audit: "
                  + ", ".join(f"`{d}`" for d in scope[m]) + ". Check only them (and what they now say about the unchanged ones); "
                  "the rest of the module was audited before and is unchanged.\n")
    return t


rows = []
for unit, members in groups:
    u = os.path.join(root, unit)
    if os.path.exists(u): shutil.rmtree(u)
    for dp, dn, fn in os.walk(os.path.join(src, "lean")):
        dn[:] = [d for d in dn if d not in (".lake", ".git")]
        for x in fn:
            s = os.path.join(dp, x); r = os.path.relpath(s, src); d = os.path.join(u, r)
            os.makedirs(os.path.dirname(d), exist_ok=True)
            if x.endswith(".lean"):
                io.open(d, "w", encoding="utf-8", newline="\n").write(strip_comments(io.open(s, encoding="utf-8").read()))
            elif x in ("NAMES.tsv", "lakefile.lean", "lean-toolchain"):
                shutil.copy(s, d)
    shutil.copytree(os.path.join(src, "hol4"), os.path.join(u, "hol4"), ignore=shutil.ignore_patterns(".git"))
    io.open(os.path.join(u, "PROMPT.md"), "w", encoding="utf-8").write(prompt(unit, members))
    rows.append((unit, ",".join(f for _, _, f in members), ",".join(s_ for s_, _, _ in members), ",".join(m for _, m, _ in members)))
io.open(os.path.join(root, "units.tsv"), "w", encoding="utf-8").write("module\tfile\tscript\tmembers\n" + "".join("\t".join(r) + "\n" for r in rows))
print(f"{len(rows)} units in {root}")
