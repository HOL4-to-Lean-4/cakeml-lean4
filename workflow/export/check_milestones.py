"""Check the milestone separation against a built CakeML tree.
usage: check_milestones.py [CAKEMLDIR]      (default $CAKEMLDIR or /root/upstream/cakeml)
Every CakeML theory that a theory loads directly (its built .uo file lists them) must be in the same milestone or in a
transitive base milestone; every script must be in exactly one milestone. Prints violations and, per milestone, bases that no
theory uses directly (harmless). Exit 1 on a violation."""
import collections, os, re, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import modules
C = sys.argv[1] if len(sys.argv) > 1 else os.environ.get("CAKEMLDIR", "/root/upstream/cakeml")
ms = modules.milestones()
home, dup = {}, []
for m in ms:
    for s in modules.theories(m):
        if s in home:
            dup.append((s, home[s], m))
        home[s] = m
VARS = {"CAKEMLDIR": "", "candle_overloading": "candle/overloading/"}
bad, missing, outside, used, edges = [], [], collections.Counter(), collections.defaultdict(set), 0
for s, m in home.items():
    d, f = os.path.split(s)
    uo = os.path.join(C, d, ".hol", "objs", f[:-len("Script.sml")] + "Theory.uo")
    if not os.path.exists(uo):
        missing.append(s)
        continue
    ok = set(modules.bases(m)) | {m}
    for l in open(uo, encoding="utf-8"):
        l = l.strip()
        if not l.endswith("Theory") or l.startswith("$(HOLDIR)"):
            continue
        g = re.match(r"\$\((\w+)\)/(.*)", l)
        p = (VARS[g[1]] + g[2] if g and g[1] in VARS else os.path.relpath(l, C)) if g is None or g[1] in VARS else l
        p = os.path.normpath(p)[: -len("Theory")] + "Script.sml"
        if p == s:
            continue
        edges += 1
        if p not in home:
            outside[p] += 1
        elif home[p] not in ok:
            bad.append((m, s, home[p], p))
        else:
            used[m].add(home[p])
print(f"scripts {len(home)} milestones {len(ms)} direct CakeML dependencies {edges} duplicates {len(dup)} not built {len(missing)} "
      f"in no milestone {len(outside)} violations {len(bad)}")
for x in dup[:20]:
    print("DUPLICATE", *x)
for x in missing[:20]:
    print("NOT BUILT", x)
for x, n in outside.most_common(20):
    print("IN NO MILESTONE", x, "used by", n)
for x in bad[:40]:
    print("VIOLATION", *x)
for m in ms:
    un = [b for b in modules.info(m)["base"] if b not in used[m]]
    if un:
        print("unused direct base:", m, un)
sys.exit(1 if bad or dup or outside else 0)
