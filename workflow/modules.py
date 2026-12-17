"""Single source of truth for the milestone-1 module list: HOL4 script path -> Lean module.

Rule (DECISIONS item 13 and README): one Lean module per HOL4 theory, mirroring CakeML's directory
tree under `lean/CakeML/`. Every path segment and the theory name are UpperCamelCased
(`semantics/proofs/typeSoundScript.sml` -> `CakeML.Semantics.Proofs.TypeSound`, file
`lean/CakeML/Semantics/Proofs/TypeSound.lean`; `lexer_fun` -> `LexerFun`; `basis/pure/mllist` ->
`CakeML.Basis.Pure.Mllist`). A later milestone adds its rows to its own theories.tsv and the same rule applies.
"""
import csv, io, os, re

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)


def camel(s):
    return "".join(p[:1].upper() + p[1:] for p in re.split(r"[_-]", s) if p)


def module_of(script_path):
    d, f = os.path.split(script_path)
    assert f.endswith("Script.sml"), script_path
    segs = [camel(x) for x in d.split("/") if x] + [camel(f[: -len("Script.sml")])]
    return "CakeML." + ".".join(segs)


def file_of(script_path):
    return module_of(script_path).replace(".", "/") + ".lean"


def theories(milestone="milestone1"):
    p = os.path.join(REPO, "manifest", milestone, "theories.tsv")
    rows = list(csv.reader(io.open(p, encoding="utf-8"), delimiter="\t"))[1:]
    return [r[0] for r in rows]


_labels = {}


def theory_label(script_path):
    """Name of a theory in the exported statements. It is the HOL4 theory name, except that Candle's overloading copies
    of theories that also exist elsewhere in the plan (holSyntax, holKernel, ...) get the prefix `overloading_`: HOL4
    identifies constants as theory$name, so without it the two versions could not be told apart."""
    if not _labels:
        every = [s for m in milestones() for s in theories(m)]
        name = {s: os.path.basename(s)[: -len("Script.sml")] for s in every}
        other = {name[s] for s in every if not s.startswith("candle/overloading/")}
        _labels.update({s: ("overloading_" if s.startswith("candle/overloading/") and name[s] in other else "") + name[s] for s in every})
    return _labels.get(script_path) or os.path.basename(script_path)[: -len("Script.sml")]


def milestones():
    return sorted((d for d in os.listdir(os.path.join(REPO, "manifest")) if d.startswith("milestone")),
                  key=lambda d: int(d[len("milestone"):] or 0))


def statements_files(milestones_=None):
    """manifest/<m>/statements.jsonl of the given milestones (default: all that have one)."""
    out = []
    for m in (milestones_ or milestones()):
        p = os.path.join(REPO, "manifest", m, "statements.jsonl")
        if os.path.exists(p):
            out.append(p)
    return out


def info(milestone):
    """manifest/<milestone>/milestone.json as a dict ({} if absent); `base` defaults to []."""
    import json
    p = os.path.join(REPO, "manifest", milestone, "milestone.json")
    d = json.load(io.open(p, encoding="utf-8")) if os.path.exists(p) else {}
    d.setdefault("base", [])
    return d


def bases(milestone, transitive=True):
    """Base milestones of `milestone`, earliest first (transitively by default)."""
    out = []
    for b in info(milestone)["base"]:
        for x in (bases(b) if transitive else []) + [b]:
            if x not in out:
                out.append(x)
    return out


def milestone_of_script(script_path):
    """Milestone whose theories.tsv lists the script (the first one, if several do); None if none."""
    for m in milestones():
        if script_path in theories(m):
            return m
    return None


def all_modules():
    out = []
    for m in milestones():
        for s in theories(m):
            if (s, m) not in [(x, y) for x, y, _ in out]:
                out.append((s, m, module_of(s)))
    return out


if __name__ == "__main__":
    for s, m, mod in all_modules():
        print(s, mod, sep="\t")
