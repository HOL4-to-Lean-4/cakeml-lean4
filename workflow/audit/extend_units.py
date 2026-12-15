#!/usr/bin/env python3
"""Widen audit units to the companion files a translator added (DECISIONS 67, from M5).

usage: extend_units.py TRANSLATION_ROOT BASE_LEAN UNITS_ROOT/<name>
A translator may put declarations of a theory into extra Lean files (e.g. `MlTranslatorTestCode.lean` beside
`MlTranslatorTest.lean`) and may add new library modules under `CakeML/Prelude/`. mk_audit_units.py makes one unit per
MODULES.tsv entry, so nobody would audit these files. This script
  - attaches each new file whose name starts with a module's file stem to that module's unit (the scope sentence of
    PROMPT.md names the module file and its companions), and
  - makes one more unit `PreludeNew` whose scope is the new Prelude files (library constants, checked against
    hol4/HOL4-src and the saved statements).
Files that exist in BASE_LEAN (the frozen base) are never added. Prints what it attached; writes units.tsv anew."""
import io, os, re, shutil, sys
src, base, root = sys.argv[1], sys.argv[2], sys.argv[3]
units = [l.rstrip("\n").split("\t") for l in io.open(os.path.join(root, "units.tsv"), encoding="utf-8")][1:]
lean = os.path.join(src, "lean")
new = []
for dp, dn, fn in os.walk(lean):
    dn[:] = [d for d in dn if d not in (".lake", ".git")]
    for x in fn:
        if x.endswith(".lean"):
            r = os.path.relpath(os.path.join(dp, x), src)
            if not os.path.exists(os.path.join(base, os.path.relpath(r, "lean"))): new.append(r)
own = {u[1] for u in units}
extra = [r for r in new if r not in own]
SCOPE = re.compile(r"\*\*Your scope is the single module `([^`]+)` \(file `([^`]+)`\)\.\*\*")
attached = set()
stems = {u[1][:-len(".lean")]: u[0] for u in units if "," not in u[1]}
owner = {}  # companion file -> unit of the module with the LONGEST file stem that prefixes it (Cf vs CfFFIType)
for r in extra:
    m = [s_ for s_ in stems if r.startswith(s_)]
    if m: owner[r] = stems[max(m, key=len)]
for u in units:
    unit, f = u[0], u[1]
    comp = sorted(r for r, o in owner.items() if o == unit)
    if not comp: continue
    p = os.path.join(root, unit, "PROMPT.md"); t = io.open(p, encoding="utf-8").read()
    files = ", ".join(f"`{c}`" for c in comp)
    t, k = SCOPE.subn(lambda m: f"**Your scope is the module `{m.group(1)}` (file `{m.group(2)}`) together with its companion files {files}, "
                      "which hold further declarations of the same HOL4 theory.**", t, count=1)
    assert k == 1, p
    io.open(p, "w", encoding="utf-8").write(t); attached |= set(comp)
    print(unit, "+", " ".join(comp))
prel = sorted(r for r in extra if r not in attached and "/Prelude/" in r)
rest = sorted(r for r in extra if r not in attached and r not in prel)
if prel:
    any_unit = os.path.join(root, next(x[0] for x in units if not any(o == x[0] for o in owner.values()))); u = os.path.join(root, "PreludeNew")
    if os.path.exists(u): shutil.rmtree(u)
    shutil.copytree(any_unit, u)
    t = io.open(os.path.join(u, "PROMPT.md"), encoding="utf-8").read()
    files = ", ".join(f"`{c}`" for c in prel)
    t = SCOPE.sub(lambda m: f"**Your scope is the new library files {files}: translations of HOL4 library constants and theorems "
                  "(compare them with `hol4/HOL4-src/` and the saved statements in `hol4/export/`).**", t, count=1)
    t = re.sub(r'"module": "[^"]*"', '"module": "PreludeNew"', t)
    io.open(os.path.join(u, "PROMPT.md"), "w", encoding="utf-8").write(t)
    units.append(["PreludeNew", ",".join(prel), "-", "PreludeNew"]); print("PreludeNew:", " ".join(prel))
if rest: print("NOT ATTACHED (check by hand):", " ".join(rest))
io.open(os.path.join(root, "units.tsv"), "w", encoding="utf-8").write("module\tfile\tscript\tmembers\n" + "".join("\t".join(r) + "\n" for r in units))
