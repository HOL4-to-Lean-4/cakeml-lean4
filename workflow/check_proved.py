#!/usr/bin/env python3
"""Check a proved Lean project against the translation it started from.

usage: check_proved.py ORIG_LEAN PROVED_LEAN [--files F1,F2 ...]   (files relative to lean/, e.g. CakeML/Misc/Misc.lean)
Reports: (1) theorem statements that changed (text before `:=`, comments removed, whitespace normalised);
(2) other declarations (def, inductive, structure, ...) whose text changed; (3) theorems missing;
(4) `sorry` left in the given files (all files if --files is omitted); (5) forbidden tokens in new or changed text;
(6) original files that are not .lean and changed. Exit 1 if (1), (2), (3), (5) or (6) is non-empty."""
import argparse, io, os, re, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "audit"))
from lean_strip import strip_comments

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |partial |unsafe )*(theorem|lemma|def|abbrev|inductive|structure|class|instance|opaque|axiom)\s+(\S+)", re.M)
FORBID = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|partial|opaque)\b")


def decls(t):
    ms = list(DECL.finditer(t)); d = {}
    for i, m in enumerate(ms):
        d[(m.group(1), m.group(2))] = t[m.start():ms[i + 1].start() if i + 1 < len(ms) else len(t)]
    return d


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


TOP = re.compile(r"^(end\b|namespace\b|section\b|open\b|set_option\b|macro\b|syntax\b|macro_rules\b|mutual\b|attribute\b|variable\b|universe\b|#|noncomputable section)")


def body(s):
    """A non-theorem declaration without the top-level commands that follow it (namespace, set_option ... in, macro, ...)."""
    ls = s.split("\n"); out = [ls[0]]
    for l in ls[1:]:
        if TOP.match(l):
            break
        out.append(l)
    return norm("\n".join(out))


def stmt(s):
    """The statement: text up to the first `:=` outside brackets (or up to the first `|` of a match proof)."""
    d = 0
    for i, ch in enumerate(s):
        if ch in "([{⟨":
            d += 1
        elif ch in ")]}⟩":
            d -= 1
        elif d == 0 and s.startswith(":=", i):
            return norm(s[:i])
        elif d == 0 and ch == "|" and i > 0 and s[i - 1] == "\n" or (d == 0 and s.startswith("\n  |", i)):
            return norm(s[:i])
    return norm(s)


ap = argparse.ArgumentParser(); ap.add_argument("orig"); ap.add_argument("proved"); ap.add_argument("--files")
a = ap.parse_args()
files = a.files.split(",") if a.files else None
bad = {"statement": [], "definition": [], "missing": [], "forbidden": [], "other_file": []}
sorry = {}
nthm = 0
for dp, dn, fn in os.walk(a.orig):
    dn[:] = [d for d in dn if d not in (".lake", ".git")]
    for x in fn:
        p = os.path.join(dp, x); r = os.path.relpath(p, a.orig); q = os.path.join(a.proved, r)
        if not x.endswith(".lean"):
            if x in ("PROGRESS.tsv",) or not os.path.exists(q):
                continue
            if open(p, "rb").read() != open(q, "rb").read():
                bad["other_file"].append(r)
            continue
        o = decls(strip_comments(io.open(p, encoding="utf-8").read()))
        n = decls(strip_comments(io.open(q, encoding="utf-8").read())) if os.path.exists(q) else {}
        for k, s in o.items():
            if k not in n:
                bad["missing"].append(f"{r}:{k[1]}"); continue
            if k[0] in ("theorem", "lemma"):
                nthm += 1
                if stmt(s) != stmt(n[k]):
                    bad["statement"].append(f"{r}:{k[1]}")
                elif "sorry" in s and FORBID.search(n[k].replace(stmt(s), "")):
                    hit = FORBID.search(n[k].replace(stmt(s), "")).group(1)
                    if hit == "sorry":
                        if files is None or r.replace("CakeML/", "CakeML/", 1) in files:
                            sorry.setdefault(r, []).append(k[1])
                    else:
                        bad["forbidden"].append(f"{r}:{k[1]}:{hit}")
            elif body(s) != body(n[k]):
                bad["definition"].append(f"{r}:{k[1]}")
        for k, s in n.items():
            if k not in o and FORBID.search(s):
                bad["forbidden"].append(f"{r}:{k[1]}:{FORBID.search(s).group(1)} (new)")
# new files (helpers)
for dp, dn, fn in os.walk(a.proved):
    dn[:] = [d for d in dn if d not in (".lake", ".git")]
    for x in fn:
        q = os.path.join(dp, x); r = os.path.relpath(q, a.proved)
        if x.endswith(".lean") and not os.path.exists(os.path.join(a.orig, r)):
            for k, s in decls(strip_comments(io.open(q, encoding="utf-8").read())).items():
                if FORBID.search(s):
                    bad["forbidden"].append(f"{r}:{k[1]}:{FORBID.search(s).group(1)} (new file)")
print(f"theorems compared: {nthm}")
for k, v in bad.items():
    print(f"{k}: {len(v)}"); [print("  ", x) for x in v[:30]]
print("sorry left:", sum(len(v) for v in sorry.values()), {k: len(v) for k, v in sorry.items()})
sys.exit(1 if any(bad.values()) else 0)
