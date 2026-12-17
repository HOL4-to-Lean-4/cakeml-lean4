"""Read the kernel terms of a statements.jsonl record, in both forms (no recursion, so any size and depth works).

Nested form (normal): "hyps"/"concl" are nested lists ["v",name,ty] ["c","thy$name",ty] ["a",f,x] ["l",name,ty,body].
Flat form (above 100,000 term nodes or 900 levels, e.g. compiled code from milestone 16 on): the record has "nodes", a list
of all distinct subterms, children before parents, in which f, x and body are indices; "hyps"/"concl" are indices too.
"ty" is always an index into "tys".
"""


def flat(rec):
    """(nodes, hyps, concl) of a record in flat form with every distinct subterm once, whatever form the record has."""
    if rec.get("nodes") is not None:
        return rec["nodes"], rec["hyps"], rec["concl"]
    nodes, seen = [], {}

    def add(key):
        if key not in seen:
            seen[key] = len(nodes)
            nodes.append(list(key))
        return seen[key]

    def one(root):
        out, todo = [], [(root, False)]
        while todo:
            t, done = todo.pop()
            k = t[0]
            if k in "vc":
                out.append(add(tuple(t)))
            elif not done:
                todo.append((t, True))
                todo += [(t[2], False), (t[1], False)] if k == "a" else [(t[3], False)]
            elif k == "a":
                x = out.pop()
                f = out.pop()
                out.append(add(("a", f, x)))
            else:
                out.append(add(("l", t[1], t[2], out.pop())))
        return out[0]
    c = one(rec["concl"])
    return nodes, [one(h) for h in rec["hyps"]], c


def canonical(rec):
    """Form-independent value of a record's terms: equal exactly when the terms (with their types) are equal."""
    nodes, hyps, concl = flat(rec)
    tys, tid, ids = rec["tys"], {}, {}

    def ty(i):
        if i not in tid:
            t = tys[i]
            tid[i] = t if isinstance(t, str) else (t[0],) + tuple(ty(j) for j in t[1:])
        return tid[i]
    num, keys = [], []
    for x in nodes:
        k = x[0]
        key = (k, x[1], ty(x[2])) if k in "vc" else ("a", num[x[1]], num[x[2]]) if k == "a" else ("l", x[1], ty(x[2]), num[x[3]])
        if key not in ids:
            ids[key] = len(keys)
            keys.append(key)
        num.append(ids[key])

    # renumber from the roots, so that the order in which nodes were written does not matter
    new, out, todo = {}, [], [(r, False) for r in reversed([num[concl]] + [num[h] for h in hyps])]
    while todo:
        i, done = todo.pop()
        if i in new:
            continue
        key = keys[i]
        kids = [key[1], key[2]] if key[0] == "a" else [key[3]] if key[0] == "l" else []
        if not done and kids:
            todo.append((i, True))
            todo += [(j, False) for j in reversed(kids)]
            continue
        new[i] = len(out)
        out.append(("a", new[key[1]], new[key[2]]) if key[0] == "a" else ("l", key[1], key[2], new[key[3]]) if key[0] == "l" else key)
    return out, new[num[concl]], [new[num[h]] for h in hyps]


def tree_size(rec):
    """Number of nodes of the conclusion written out as a tree."""
    nodes, _, c = flat(rec)
    s = []
    for x in nodes:
        s.append(1 if x[0] in "vc" else 1 + s[x[1]] + s[x[2]] if x[0] == "a" else 1 + s[x[3]])
    return s[c]
