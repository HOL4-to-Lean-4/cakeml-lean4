#!/usr/bin/env python3
"""Check that a Lean project still contains the frozen files of its base translation unchanged.

usage: check_frozen.py BASE_SHA256 LEANDIR
BASE_SHA256 (written by `mk_translate_ws.py stage1 --base`): lines `<sha256>  <path relative to the lean project>` for every base
file except `.lake/` and `.git/`. Next to it, `BASE_APPEND/<path>` holds copies of the base versions of the files that may
grow (NAMES.tsv, CONVENTIONS.md, CakeML.lean, PROGRESS.tsv).
Exit 1 (one line per violation) if a base file changed or was deleted. The four appendable files may only be appended to:
the old content must be an exact prefix; for CakeML.lean every old line must still be present (imports may be inserted).
New files are fine."""
import hashlib, io, os, sys

APPENDABLE = ("NAMES.tsv", "CONVENTIONS.md", "CakeML.lean", "PROGRESS.tsv", "ALLOW_OPAQUE.txt")


def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


def check(base_sha, leandir):
    app = os.path.join(os.path.dirname(os.path.abspath(base_sha)), "BASE_APPEND")
    bad = []
    for l in io.open(base_sha, encoding="utf-8").read().split("\n"):
        if not l.strip():
            continue
        h, rel = l.split("  ", 1)
        p = os.path.join(leandir, rel)
        if not os.path.isfile(p):
            bad.append(f"DELETED {rel}")
            continue
        if sha(p) == h:
            continue
        if rel not in APPENDABLE:
            bad.append(f"CHANGED {rel}")
            continue
        oldp = os.path.join(app, rel)
        if not os.path.isfile(oldp):
            bad.append(f"UNVERIFIABLE {rel} (changed, and no copy of the base version at {oldp})")
            continue
        old = open(oldp, "rb").read()
        new = open(p, "rb").read()
        if rel == "CakeML.lean":
            have = set(new.decode("utf-8", "replace").split("\n"))
            miss = [x for x in old.decode("utf-8", "replace").split("\n") if x.strip() and x not in have]
            if miss:
                bad.append(f"CHANGED {rel} (line removed: {miss[0]!r}{' and %d more' % (len(miss) - 1) if len(miss) > 1 else ''})")
        elif not new.startswith(old):
            bad.append(f"CHANGED {rel} (not append-only: the old content is not a prefix)")
    return bad


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    bad = check(sys.argv[1], sys.argv[2])
    for b in bad:
        print(b)
    print(f"check_frozen: {len(bad)} violation(s)")
    sys.exit(1 if bad else 0)
