"""Turn the raw export of export_theories.sml into manifest/<milestone>/statements.jsonl and
export_counts.tsv, check every statement, and compare with theories.tsv.
usage: postprocess.py RAW THEORIES_TSV CAKEMLDIR OUT_DIR
Adapted from candle-hol4-lean4-study/tools/hol4_query/postprocess.py (new term encoding, see
export_theories.sml). Fails (non-zero exit) on a record with a SML error, an ill-typed term or a
statement that is not of type bool.
Very large or deeply nested statements come in the flat form of export_theories.sml ("nodes" present, "hyps"/"concl" are
indices into it); workflow/terms.py reads both forms."""
import collections, csv, hashlib, io, json, os, re, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
sys.setrecursionlimit(200000)
import modules  # noqa: E402

raw, tsv, cakeml, out = sys.argv[1:5]


def relabel(r, m):
    """Rename the theories of one record (m: HOL4 theory name -> label) in its name, types and terms; no recursion."""
    def f(x):
        t, _, n = x.partition("$")
        return m[t] + "$" + n if n and t in m else x
    r["thy"] = m.get(r["thy"], r["thy"])
    for t in r.get("tys", []):
        if isinstance(t, list):
            t[0] = f(t[0])
    todo = list(r.get("nodes") or [x for x in r.get("hyps", []) + [r.get("concl")] if isinstance(x, list)])
    while todo:
        x = todo.pop()
        if x[0] == "c":
            x[1] = f(x[1])
        else:
            todo += [y for y in x[1:] if isinstance(y, list)]
    return r


# RAW may be several files (one per HOL4 session), separated by commas, each with a FILE.map.json of theory labels
rows = []
for p in raw.split(","):
    m = json.load(io.open(p + ".map.json", encoding="utf-8")) if os.path.exists(p + ".map.json") else {}
    for l in io.open(p, encoding="utf-8"):
        if l.strip():
            rows.append(relabel(json.loads(l), m) if m else json.loads(l))
order = {modules.theory_label(l.split("\t")[0]): i for i, l in enumerate(list(io.open(tsv, encoding="utf-8"))[1:])}
rows.sort(key=lambda r: order.get(r["thy"], -1))   # stable: theories in the order of theories.tsv
errs = [r for r in rows if r["kind"] == "error"]
BOOL, FUN = "min$bool", "min$fun"


class Rec:
    def __init__(s, r):
        s.r = r
        s.tys = r.get("tys", [])
        s.tv = set()
        s.consts = set()
        s.tyinfo = {}

    def tyi(s, i):
        if i in s.tyinfo:
            return s.tyinfo[i]
        t = s.tys[i]
        if isinstance(t, str):
            s.tv.add(t)
            res = (t, ())
        else:
            res = (t[0], tuple(t[1:]))
        s.tyinfo[i] = res
        return res


def typeof_struct(rec, t):
    """Canonical type id of term t; checks that every application is well typed."""
    canon = rec.canon = getattr(rec, "canon", {})
    memo = rec.memo = getattr(rec, "memo", {})

    inv = rec.inv = getattr(rec, "inv", {})

    def cid(n, args):
        if (n, args) not in canon:
            inv[len(canon)] = (n, args)
            canon[(n, args)] = len(canon)
        return canon[(n, args)]

    def struct(i):
        if i not in memo:
            n, args = rec.tyi(i)
            memo[i] = cid(n, tuple(struct(a) for a in args))
        return memo[i]
    def go(t):
        k = t[0]
        if k == "v":
            return struct(t[2])
        if k == "c":
            rec.consts.add(t[1])
            return struct(t[2])
        if k == "a":
            f, x = go(t[1]), go(t[2])
            n, args = inv[f]
            assert n == FUN and args[0] == x, "ill-typed application"
            return args[1]
        if k == "l":
            return cid(FUN, (struct(t[2]), go(t[3])))
        raise AssertionError(k)
    if rec.r.get("nodes") is None:
        return go(t), canon.get((BOOL, ()))
    # flat form (see export_theories.sml): types of all nodes bottom-up, no recursion
    if not hasattr(rec, "nty"):
        nty = rec.nty = []
        for x in rec.r["nodes"]:
            k = x[0]
            if k == "v":
                nty.append(struct(x[2]))
            elif k == "c":
                rec.consts.add(x[1])
                nty.append(struct(x[2]))
            elif k == "a":
                n, args = inv[nty[x[1]]]
                assert n == FUN and args[0] == nty[x[2]], "ill-typed application"
                nty.append(args[1])
            else:
                assert k == "l", k
                nty.append(cid(FUN, (struct(x[2]), nty[x[3]])))
    return rec.nty[t], canon.get((BOOL, ()))


# ---- names declared in the scripts (to tell script-level from generated theorems) ----
tsvrows = list(csv.reader(io.open(tsv, encoding="utf-8"), delimiter="\t"))[1:]


from hol4proof import strip_comments  # noqa: E402


decl = {}
KW = re.compile(r"^(Theorem|Triviality|Definition|Inductive|CoInductive|Datatype)\b[ \t]*([A-Za-z_][\w']*)?([^\n:]*)", re.M)
OLD = re.compile(r"(?:store_thm|save_thm|Q\.store_thm)\s*\(\s*\"([\w']+)\"")
for p, *_ in tsvrows:
    t = strip_comments(io.open(os.path.join(cakeml, p), encoding="utf-8", errors="replace").read())
    thy = modules.theory_label(p)
    thms, defs, local = set(), set(), set()
    nblocks = collections.Counter()
    for m in KW.finditer(t):
        k, n, attrs = m.group(1), m.group(2), m.group(3)
        nblocks[k] += 1
        if k in ("Theorem", "Triviality"):
            (local if (k == "Triviality" or "local" in attrs) else thms).add(n)
        elif k == "Definition" and n:
            defs.add(n)
        elif k in ("Inductive", "CoInductive") and n:
            defs.add(n)
    thms |= {m.group(1) for m in OLD.finditer(t)}
    decl[thy] = (thms, defs, local, nblocks)

recs, stat = [], collections.defaultdict(collections.Counter)
bad = []
nflat = 0
seen = set()
for r in rows:
    if r["kind"] == "error":
        continue
    thy, k = r["thy"], r["kind"]
    if k in ("theorem", "definition", "axiom"):
        rec = Rec(r)
        try:
            for t in r["hyps"] + [r["concl"]]:
                ty, b = typeof_struct(rec, t)
                assert ty == b, "statement is not of type bool"
        except AssertionError as e:
            bad.append((thy, r["name"], str(e)))
        thms, defs, local, _ = decl[thy]
        n = r["name"]
        origin = "script" if (n in thms or n in defs or (n.endswith("_def") and n[:-4] in defs)) else "generated"
        key = (thy, r["name"])
        assert key not in seen, key
        seen.add(key)
        stat[thy][k + ":" + origin] += 1
        recs.append({"thy": thy, "name": r["name"], "kind": k, "origin": origin, "private": r["private"], "line": r["line"], "type_vars": sorted(rec.tv),
                     "constants": sorted(rec.consts), "hyps": r["hyps"], "concl": r["concl"], "tys": r["tys"], "pretty": r["pretty"]})
        if "nodes" in r:
            recs[-1]["nodes"] = r["nodes"]
            nflat += 1
    elif k == "constant":
        rec = Rec(r)
        rec.tyi(r["ty"])
        for i in range(len(rec.tys)):
            rec.tyi(i)
        stat[thy]["constant"] += 1
        recs.append({"thy": thy, "name": r["name"], "kind": k, "type_vars": sorted(rec.tv), "ty": r["ty"], "tys": r["tys"]})
    else:
        stat[thy]["type"] += 1
        recs.append({"thy": thy, "name": r["name"], "kind": k, "arity": r["arity"]})

os.makedirs(out, exist_ok=True)
sp = os.path.join(out, "statements.jsonl")
with io.open(sp, "w", encoding="utf-8", newline="\n") as f:
    for x in recs:
        f.write(json.dumps(x, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n")

# ---- counts vs theories.tsv ----
hdr = ["theory", "tsv_theorems", "tsv_definitions", "script_theorems", "script_local", "script_definition_blocks",
       "export_theorems_script", "export_definitions_script", "export_generated", "constants", "types", "unexplained_missing"]
lines = ["\t".join(hdr)]
tot = collections.Counter()
for p, ln, th, df in tsvrows:
    thy = modules.theory_label(p)
    s = stat[thy]
    thms, defs, local, nb = decl[thy]
    exported = {x["name"] for x in recs if x["thy"] == thy and x["kind"] in ("theorem", "definition", "axiom")}
    miss = sorted([n for n in thms if n not in exported] + [n for n in defs if n not in exported and n + "_def" not in exported and n + "_rules" not in exported])
    row = [thy, th, df, len(thms), len(local), nb["Definition"] + nb["Inductive"] + nb["CoInductive"] + nb["Datatype"],
           s["theorem:script"], s["definition:script"], s["theorem:generated"] + s["definition:generated"] + s["axiom:generated"],
           s["constant"], s["type"], ",".join(miss) or "-"]
    lines.append("\t".join(str(x) for x in row))
    for i in range(1, 11):
        tot[hdr[i]] += int(row[i])
lines.append("\t".join(["TOTAL"] + [str(tot[h]) for h in hdr[1:11]] + [""]))
io.open(os.path.join(out, "export_counts.tsv"), "w", encoding="utf-8", newline="\n").write("\n".join(lines) + "\n")
print("\n".join(lines))
sha = hashlib.sha256(open(sp, "rb").read()).hexdigest()
print("records", len(recs), "sml errors", len(errs), "ill-typed", len(bad), "flat", nflat, "size", os.path.getsize(sp), "sha256", sha)
for e in errs[:20]:
    print("ERROR", e)
for b in bad[:20]:
    print("ILLTYPED", b)
sys.exit(1 if errs or bad else 0)
