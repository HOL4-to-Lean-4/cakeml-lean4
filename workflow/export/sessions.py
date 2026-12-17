"""Plan the HOL4 sessions of one export. usage: sessions.py MILESTONE OUT_DIR
Writes OUT_DIR/<i>.thys (absolute theory paths) and OUT_DIR/<i>.raw.map.json (theory name -> label, where they differ).
Why sessions: HOL4 loads a module once per *name*. Candle has two versions of holSyntax, holKernel and 16 other theories, so
in one session the second version would silently be skipped. A theory joins the first session in which every module it loads
(followed through the built .uo files) has the same path as the modules already there."""
import io, json, os, re, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import modules
C = os.environ.get("CAKEMLDIR", "/root/upstream/cakeml")
VARS = {"CAKEMLDIR": C, "candle_overloading": C + "/candle/overloading"}
ms, out = sys.argv[1:3]
memo = {}


def direct(p):
    d, b = os.path.split(p)
    r = set()
    for q in (f"{d}/.hol/objs/{b}.uo", f"{d}/{b}.uo"):
        if os.path.exists(q):
            for l in open(q, encoding="utf-8"):
                g = re.match(r"\$\((\w+)\)/(.*)", l.strip())
                if g and g[1] in VARS and not g[2].endswith((".sml", ".sig")):
                    r.add(os.path.normpath(VARS[g[1]] + "/" + g[2]))
            return r
    return r


def closure(p):
    seen, todo = set(), [p]
    while todo:
        x = todo.pop()
        if x not in seen:
            seen.add(x)
            if x not in memo:
                memo[x] = direct(x)
            todo += memo[x]
    return seen


sessions = []
for s in modules.theories(ms):
    p = os.path.join(C, s[: -len("Script.sml")])
    if not any(os.path.exists(f"{os.path.dirname(p)}/{x}{os.path.basename(p)}Theory.uo") for x in (".hol/objs/", "")):
        sys.exit("not built: " + s)
    names = {os.path.basename(x): x for x in closure(p + "Theory")}
    for have, thys in sessions:
        if all(have.get(n, x) == x for n, x in names.items()):
            break
    else:
        have, thys = {}, []
        sessions.append((have, thys))
    have.update(names)
    thys.append(p)
for i, (have, thys) in enumerate(sessions):
    lab = {}
    for n, x in have.items():
        if n.endswith("Theory"):
            n = n[: -len("Theory")]
            y = modules.theory_label(os.path.relpath(x[: -len("Theory")] + "Script.sml", C))
            if y != n:
                lab[n] = y
    io.open(f"{out}/{i}.thys", "w", encoding="utf-8", newline="\n").write("\n".join(thys) + "\n")
    json.dump(lab, io.open(f"{out}/{i}.raw.map.json", "w", encoding="utf-8"))
print("sessions", len(sessions), [len(t) for _, t in sessions], file=sys.stderr)
