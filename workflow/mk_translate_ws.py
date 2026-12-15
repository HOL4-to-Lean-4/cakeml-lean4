#!/usr/bin/env python3
"""Create the two isolated TRANSLATOR workspaces (Sonnet 5.5 and Opus 5.5) of a milestone, and later the stage-2 copies.

usage:
  mk_translate_ws.py stage1 [--work-root WORK_ROOT] [--milestone milestone1] [--base RELEASED_LEAN_DIR] [--which sonnet opus] [--force]
  mk_translate_ws.py stage2 NAME [--parts 4] [--milestone M]  # NAME = sonnet|opus; after stage 1: copies ws1 to ws2A.. with assignments
  mk_translate_ws.py merge NAME [--milestone M]               # stage-2 parts -> <WORK_ROOT>/translate_NAME/merged/lean (+ NAMES.tsv rows)

WORK_ROOT defaults to ~/work/cakeml_m<N> for milestone<N> ($WORK_ROOT overrides). A milestone with base milestones
(manifest/<m>/milestone.json "base") needs --base: the released, fully proved Lean project of the bases. ws1/lean then starts
as a copy of it (everything but .git, including built .lake), plus stub modules of the new theories; BASE.sha256 (next to
settings.json) lets workflow/check_frozen.py verify afterwards that no base file changed. Layout:
  WORK_ROOT/translate_<name>/ws1/     the only folder the model reads and writes
       BASE_MODULES.tsv        (milestones with a base) script, module, file of every frozen base module
       hol4/cakeml/            the full HOL4 scripts of the milestone (with proofs: translators see them) + helper .sml
       hol4/HOL4-src/          HOL4 library sources (*.sml, *.sig of src/), hol4/HOL4-examples/ example theories in the closure
       hol4/export/            saved statements per theory as HOL4 prints them (no proofs; base theories too, as context), NAMES_TEMPLATE.tsv (new theories only)
       TARGETS.tsv, MODULES.tsv, BRIEF.md, lean/ (Lake skeleton with built Batteries, one stub module per theory)
  WORK_ROOT/translate_<name>/settings.json   permissions for `claude -p` (copied in approach from Phase 1 mk_ws.py)
Each model has its own folder; the settings deny the other workspaces, the upstream trees, this repository, the Phase 1
study, ~/.claude and ~/.codex. No model is run here; run_translate.sh starts one."""
import argparse, csv, glob, hashlib, io, json, os, re, shutil, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import hol4proof, modules

REPO = os.path.dirname(HERE)
MODELS = {"sonnet": "claude-sonnet-5-5", "opus": "claude-opus-5-5", "sol": "gpt-6.2-sol", "astra": os.environ.get("ASTRA_MODEL", "gpt-6.2-astra")}  # ASTRA_MODEL=gpt-6.3-astra from M5 (DECISIONS 65)
PROGRESS_HEADER = "time\ttheorem\tstatus\tnote\n"
# frozen: the models never read these (all repository clones, the Phase 1 study and the upstream trees live there)
ALWAYS_DENY = ["/home/user", "/root/upstream", "/mnt"]


def work_root(a):
    ms = getattr(a, "milestone", None) or "milestone1"
    dflt = "~/work/cakeml_m" + (ms.replace("milestone", "") or "1")
    return os.path.abspath(os.path.expanduser(getattr(a, "work_root", None) or os.environ.get("WORK_ROOT", dflt))).rstrip("/")


def strip_head_comment(t):
    """Drop the leading `<!-- ... -->` block (a change log for humans) so the model never sees it."""
    return re.sub(r"\A\s*<!--.*?-->[ \t]*\n?", "", t, count=1, flags=re.S)


def tsv_scripts(ms):
    return modules.theories(ms)


def sha_tree(d):
    """{relative path: sha256} of every file under d except .lake/ and .git/."""
    out = {}
    for dp, dn, fn in os.walk(d):
        dn[:] = sorted(x for x in dn if x not in (".lake", ".git"))
        for f in sorted(fn):
            p = os.path.join(dp, f)
            out[os.path.relpath(p, d)] = hashlib.sha256(open(p, "rb").read()).hexdigest()
    return out


def abs_deny(p):
    return "//" + os.path.abspath(p).lstrip("/") + "/**"


def settings(deny_dirs, ws_dirs=()):
    """deny_dirs: Read and Edit denied. ws_dirs: absolute workspace folders of this run, allowed explicitly (also their root files,
    e.g. PROGRESS.tsv, in addition to the relative `./**` rules)."""
    deny_dirs = list(dict.fromkeys(list(deny_dirs) + ALWAYS_DENY))
    deny = [f"{t}({abs_deny(d)})" for d in deny_dirs for t in ("Read", "Edit")]
    deny += ["Read(~/.claude/**)", "Read(~/.codex/**)", "Read(~/.config/**)", "Read(~/.ssh/**)", "WebFetch", "WebSearch", "Task", "Agent",
             "Bash(git:*)", "Bash(curl:*)", "Bash(wget:*)", "Bash(gh:*)", "Bash(ssh:*)"]
    allow = ["Read(./**)", "Edit(./**)", "Write(./**)", "Read(~/.elan/toolchains/leanprover--lean4---v4.28.0/**)", "Glob", "Grep",
             "Bash(lake build:*)", "Bash(lake env lean:*)", "Bash(cd lean)", "Bash(cd lean && lake build:*)", "Bash(cd lean && lake env lean:*)", "Bash(cd lean; lake build:*)", "Bash(date -u:*)", "Bash(ls:*)"]
    allow += ["Read(./PROGRESS.tsv)", "Edit(./PROGRESS.tsv)", "Write(./PROGRESS.tsv)"]
    for w in ws_dirs:
        w = os.path.abspath(w)
        assert not any(w == d or w.startswith(d.rstrip("/") + "/") for d in deny_dirs), f"workspace {w} lies inside a denied folder"
        allow += [f"{t}(//{w.lstrip('/')}/**)" for t in ("Read", "Edit", "Write")]
    return {"permissions": {"allow": allow, "deny": deny}}


def declarations(cakeml, tsv_rows):
    """TARGETS rows: kind, theory, name, script, line, attrs (from the script text, comments removed, line numbers kept)."""
    KW = re.compile(r"^(Theorem|Triviality|Definition|Inductive|CoInductive|Datatype)\b[ \t]*([A-Za-z_][\w']*)?([^\n:]*)", re.M)
    OLD = re.compile(r"(?:store_thm|save_thm|Q\.store_thm)\s*\(\s*\"([\w']+)\"")
    rows = []
    for p in tsv_rows:
        t = hol4proof.strip_comments(io.open(os.path.join(cakeml, p), encoding="utf-8", errors="replace").read())
        thy = os.path.basename(p)[: -len("Script.sml")]
        for m in KW.finditer(t):
            k, n, at = m.group(1), m.group(2) or "-", m.group(3).strip()
            kind = {"Theorem": "theorem", "Triviality": "theorem", "Definition": "definition", "Inductive": "inductive",
                    "CoInductive": "inductive", "Datatype": "datatype"}[k]
            if k == "Triviality" and "local" not in at:
                at = (at + " local").strip()
            rows.append((kind, thy, n, os.path.basename(p), t.count("\n", 0, m.start()) + 1, at or "-", p))
        for m in OLD.finditer(t):
            rows.append(("theorem", thy, m.group(1), os.path.basename(p), t.count("\n", 0, m.start()) + 1, "old-style", p))
    return rows


def copy_hol4(a, ws, scripts, milestone, examples):
    cakeml, holdir = a.cakeml, a.holdir
    for p in scripts:
        dst = os.path.join(ws, "hol4", "cakeml", p)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copy(os.path.join(cakeml, p), dst)
    for d in sorted({os.path.dirname(p) for p in scripts}):                 # helper libraries next to the scripts
        for f in glob.glob(os.path.join(cakeml, d, "*.sml")) + glob.glob(os.path.join(cakeml, d, "*.sig")):
            b = os.path.basename(f)
            if not b.endswith(("Script.sml", "Theory.sml", "Theory.sig")) and "heap" not in b:
                shutil.copy(f, os.path.join(ws, "hol4", "cakeml", d, b))
    ign = shutil.ignore_patterns(".hol", ".git", "*Theory.sml", "*Theory.sig", "*.dat", "*.uo", "*.ui", "*.o", "*.so", "*.a", "*.olean", "*.ML.bak")

    def keep_src(src, names):
        return [n for n in names if os.path.isfile(os.path.join(src, n)) and not n.endswith((".sml", ".sig"))] + list(ign(src, names))
    shutil.copytree(os.path.join(holdir, "src"), os.path.join(ws, "hol4", "HOL4-src"), ignore=keep_src)
    for d in examples:
        shutil.copytree(os.path.join(holdir, d), os.path.join(ws, "hol4", "HOL4-examples", os.path.basename(d)), ignore=keep_src)
    # drop empty directories
    for dp, dn, fn in os.walk(os.path.join(ws, "hol4", "HOL4-src"), topdown=False):
        if not os.listdir(dp):
            os.rmdir(dp)


def fill(t, d):
    """Replace {{KEY}} for the keys of d (a placeholder that a brief does not use is fine); no {{..}} may remain."""
    for k, v in d.items():
        t = t.replace("{{" + k + "}}", str(v))
    assert "{{" not in t, re.findall(r"\{\{\w+\}\}", t)
    return t


def brief_text(name, d):
    return fill(strip_head_comment(io.open(os.path.join(HERE, "briefs", name), encoding="utf-8").read()), d)


def render_all(stm_by_ms, ex):
    for ms_, stm in stm_by_ms:
        for thy, text in hol4proof.render_statements(stm).items():
            io.open(os.path.join(ex, thy + ".txt"), "w", encoding="utf-8", newline="\n").write(text)


def stage1(a):
    ms = a.milestone
    wr = work_root(a)
    info = modules.info(ms)
    bases = modules.bases(ms)
    tsv = os.path.join(REPO, "manifest", ms, "theories.tsv")
    scripts = tsv_scripts(ms)
    base_scripts = [(b, s_) for b in bases for s_ in tsv_scripts(b)]
    stm = os.path.join(REPO, "manifest", ms, "statements.jsonl")
    if not os.path.exists(stm):
        sys.exit("run workflow/export/run_export.sh " + ms + " first (statements.jsonl missing)")
    stms = [(b, os.path.join(REPO, "manifest", b, "statements.jsonl")) for b in bases] + [(ms, stm)]
    for b, p in stms:
        if not os.path.exists(p):
            sys.exit("missing " + p)
    if bases:
        if not a.base:
            sys.exit(f"{ms} has base milestones {bases}: pass --base DIR (the released Lean project of the bases)")
        base = os.path.abspath(a.base)
        pk = os.path.join(base, ".lake", "packages")
        if not os.path.isdir(pk):
            sys.exit("the base project has no .lake/packages (build it first: cd " + base + " && lake build)")
        base_sha = sha_tree(base)
    else:
        base = None
        pk = os.path.join(REPO, "lean", ".lake", "packages")
        if not os.path.isdir(pk):
            sys.exit("build the skeleton first: cd lean && lake build")
    decls = declarations(a.cakeml, scripts)
    nthm = sum(1 for d in decls if d[0] == "theorem")
    nloc = sum(1 for d in decls if d[0] == "theorem" and "local" in d[5])
    ndef = sum(1 for d in decls if d[0] != "theorem")
    examples = info.get("hol4_examples", [])
    for name in a.which:
        root = os.path.join(wr, "translate_" + name)
        ws = os.path.join(root, "ws1")
        if os.path.exists(ws):
            if not a.force:
                sys.exit("exists: " + ws + " (--force)")
            shutil.rmtree(ws)
        os.makedirs(ws)
        copy_hol4(a, ws, scripts, ms, examples)
        ex = os.path.join(ws, "hol4", "export")
        os.makedirs(ex)
        render_all(stms, ex)
        shutil.copy(tsv, os.path.join(ex, "theories.tsv"))
        for b in bases:
            shutil.copy(os.path.join(REPO, "manifest", b, "theories.tsv"), os.path.join(ex, "theories_" + b + ".tsv"))
        with io.open(os.path.join(ex, "NAMES_TEMPLATE.tsv"), "w", encoding="utf-8", newline="\n") as f:
            f.write("hol4\tlean\tkind\n")
            for l in io.open(stm, encoding="utf-8"):
                r = json.loads(l)
                k = {"constant": "const", "type": "type"}.get(r["kind"]) or ("thm" if r["kind"] == "theorem" and r.get("origin") == "script" else None)
                if k:
                    f.write(f"{r['thy']}${r['name']}\t{r['thy']}.{r['name']}\t{k}\n")
        with io.open(os.path.join(ws, "TARGETS.tsv"), "w", encoding="utf-8", newline="\n") as f:
            f.write("kind\ttheory\tname\tscript\tline\tattributes\n")
            for d in decls:
                f.write("\t".join(str(x) for x in d[:6]) + "\n")
        with io.open(os.path.join(ws, "MODULES.tsv"), "w", encoding="utf-8", newline="\n") as f:
            f.write("script\tmodule\tfile\n")
            for p in scripts:
                f.write(f"{p}\t{modules.module_of(p)}\tlean/{modules.file_of(p)}\n")
        if base:
            with io.open(os.path.join(ws, "BASE_MODULES.tsv"), "w", encoding="utf-8", newline="\n") as f:
                f.write("script\tmodule\tfile\n")
                for b, p in base_scripts:
                    f.write(f"{p}\t{modules.module_of(p)}\tlean/{modules.file_of(p)}\n")
            # keep the git metadata of .lake/packages/*: Lake 4.28 treats a dependency folder without it as "URL has changed", deletes it
            # and re-clones, which fails without network (M4, 10 Dec 2026); only the base's own .git is left out
            shutil.copytree(base, os.path.join(ws, "lean"), ignore=lambda d, names: [".git"] if os.path.abspath(d) == base else [], symlinks=True)
            subprocess.check_call([sys.executable, os.path.join(HERE, "mk_lean_skeleton.py"), os.path.join(ws, "lean"), "--add", ms], stdout=subprocess.DEVNULL)
            with io.open(os.path.join(root, "BASE.sha256"), "w", encoding="utf-8", newline="\n") as f:
                for k in sorted(base_sha):
                    f.write(f"{base_sha[k]}  {k}\n")
            # copies of the files that may only grow, so check_frozen.py can test "append-only"
            shutil.rmtree(os.path.join(root, "BASE_APPEND"), ignore_errors=True)
            for k in ("NAMES.tsv", "CONVENTIONS.md", "CakeML.lean", "PROGRESS.tsv", "ALLOW_OPAQUE.txt"):
                if k in base_sha:
                    os.makedirs(os.path.join(root, "BASE_APPEND"), exist_ok=True)
                    shutil.copy(os.path.join(base, k), os.path.join(root, "BASE_APPEND", k))
        else:
            subprocess.check_call([sys.executable, os.path.join(HERE, "mk_lean_skeleton.py"), os.path.join(ws, "lean")], stdout=subprocess.DEVNULL)
            os.makedirs(os.path.join(ws, "lean", ".lake"))
            shutil.copytree(pk, os.path.join(ws, "lean", ".lake", "packages"), ignore=shutil.ignore_patterns("docs"), symlinks=False)
        ph = dict(MILESTONE=ms.replace("milestone", ""), NSCRIPTS=len(scripts), NTHEOREMS=nthm, NLOCAL=nloc, NDEFS=ndef,
                  TARGET_SCRIPT=info.get("target_script", "-"), TARGET_THEOREM=info.get("target_theorem", "-"),
                  DESCRIPTION=info.get("description", "-"), NBASE=len(base_scripts))
        io.open(os.path.join(ws, "BRIEF.md"), "w", encoding="utf-8", newline="\n").write(brief_text("translate_stage1.md", ph))
        others = [os.path.join(wr, "translate_" + o) for o in MODELS if o != name]
        deny = [a.cakeml, a.holdir, REPO, os.path.dirname(REPO), os.path.expanduser("~/astra_ws"), os.path.expanduser("~/upstream")] + others + \
            [os.path.join(wr, d) for d in os.listdir(wr) if d.startswith("prove_")]
        json.dump(settings(deny, [ws]), io.open(os.path.join(root, "settings.json"), "w", encoding="utf-8"), indent=1)
        meta = {"name": name, "model": MODELS[name], "milestone": ms, "base_milestones": bases, "base": base, "nbase": len(base_scripts),
                "target_script": ph["TARGET_SCRIPT"], "target_theorem": ph["TARGET_THEOREM"], "description": ph["DESCRIPTION"],
                "created": __import__("datetime").datetime.now(__import__("datetime").timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}
        json.dump(meta, io.open(os.path.join(root, "meta.json"), "w", encoding="utf-8"))
        print(f"{ws}: {len(scripts)} scripts, {nthm} theorems ({nloc} local), {ndef} definition blocks, {len(base_scripts)} frozen base modules, model {MODELS[name]}")


def stage2(a):
    wr = work_root(a)
    root = os.path.join(wr, "translate_" + a.name)
    ws1 = os.path.join(root, "ws1")
    meta = json.load(io.open(os.path.join(root, "meta.json"), encoding="utf-8"))
    base = list(csv.DictReader(io.open(os.path.join(ws1, "TARGETS.tsv"), encoding="utf-8"), delimiter="\t"))
    mods = {r["script"]: r for r in csv.DictReader(io.open(os.path.join(ws1, "MODULES.tsv"), encoding="utf-8"), delimiter="\t")}
    byscript = {}
    for r in base:
        if r["kind"] == "theorem":
            byscript.setdefault(r["script"], []).append(r)
    scripts_full = {os.path.basename(p): p for p in mods}
    groups = [[] for _ in range(a.parts)]
    load = [0] * a.parts
    for s, rs in sorted(byscript.items(), key=lambda x: -len(x[1])):
        i = load.index(min(load))
        groups[i].append(s)
        load[i] += len(rs)
    nthm = sum(len(v) for v in byscript.values())
    ph = dict(MILESTONE=meta.get("milestone", "milestone1").replace("milestone", ""), NSCRIPTS=len(mods), NTHEOREMS=nthm,
              NLOCAL=sum(1 for v in byscript.values() for r in v if "local" in r["attributes"]),
              NDEFS=sum(1 for r in base if r["kind"] != "theorem"), NPARTS=a.parts,
              TARGET_SCRIPT=meta.get("target_script", "-"), TARGET_THEOREM=meta.get("target_theorem", "-"),
              DESCRIPTION=meta.get("description", "-"), NBASE=meta.get("nbase", 0))
    brief = brief_text("translate_stage2.md", ph)
    io.open(os.path.join(root, "stage2_brief.md"), "w", encoding="utf-8", newline="\n").write(brief)
    sj = json.load(io.open(os.path.join(root, "settings.json"), encoding="utf-8"))
    wsdirs = [os.path.join(root, "ws2" + "ABCDEFGH"[i]) for i in range(a.parts)]
    for i, g in enumerate(groups):
        L = "ABCDEFGH"[i]
        w = wsdirs[i]
        assert not os.path.exists(w), w
        # only the PROGRESS.tsv of the workspace root is dropped (stage 1's lean/PROGRESS.tsv, possibly of a frozen base, stays)
        shutil.copytree(ws1, w, ignore=lambda d, names: [n for n in names if n in ("scratch", "BRIEF.md") or (n == "PROGRESS.tsv" and d == ws1)])
        io.open(os.path.join(w, "BRIEF.md"), "w", encoding="utf-8", newline="\n").write(brief)
        # An existing, empty PROGRESS.tsv with its header: the model appends to it instead of creating a file in the
        # workspace root (creating it there was denied in milestone 1; one translator wrote lean/PROGRESS.tsv instead).
        io.open(os.path.join(w, "PROGRESS.tsv"), "w", encoding="utf-8", newline="\n").write(PROGRESS_HEADER)
        # settings of this part: its own folder explicitly allowed, the sibling parts denied
        deny = [d[7:-4] for d in sj["permissions"]["deny"] if d.startswith("Read(//") and d.endswith("/**)")]
        deny = ["/" + d for d in deny] + [x for x in wsdirs if x != w]
        pj = settings(deny, [w])
        json.dump(pj, io.open(os.path.join(root, f"settings_ws2{L}.json"), "w", encoding="utf-8"), indent=1)
        with io.open(os.path.join(w, "ASSIGNMENT.tsv"), "w", encoding="utf-8", newline="\n") as f:
            f.write("theory\tname\tscript\tline\tlean_file\n")
            for s in sorted(g, key=lambda s: list(scripts_full).index(s)):
                for r in byscript[s]:
                    f.write(f"{r['theory']}\t{r['name']}\t{s}\t{r['line']}\t{mods[scripts_full[s]]['file']}\n")
        print(w, sum(len(byscript[s]) for s in g), "theorems,", len(g), "modules")


def merge(a):
    root = os.path.join(work_root(a), "translate_" + a.name)
    m = os.path.join(root, "merged")
    assert not os.path.exists(m), m
    # the whole ws1/lean, so the base files (frozen) are kept; only scratch is left out
    shutil.copytree(os.path.join(root, "ws1", "lean"), m + "/lean", ignore=shutil.ignore_patterns("scratch"), symlinks=True)
    names = {}
    np_ = os.path.join(m, "lean", "NAMES.tsv")
    if not os.path.exists(np_):
        np_ = os.path.join(root, "ws1", "hol4", "export", "NAMES_TEMPLATE.tsv")
        print("warning: stage 1 wrote no lean/NAMES.tsv; starting from the template")
    # stage 1's rows are kept verbatim (duplicates too), so the frozen base prefix of NAMES.tsv stays a prefix
    # (DECISIONS 62); a part's changed row is appended, and readers take the last row of a key
    base_lines = [l for l in io.open(np_, encoding="utf-8").read().split("\n")[1:] if l.strip()]
    for l in base_lines:
        c = l.split("\t"); k = (c[0], c[2] if len(c) > 2 else "")   # (hol4, kind): a type and a constant may share a hol4 name
        names[k] = l
    added = []
    for L in "ABCDEFGH":
        w = os.path.join(root, "ws2" + L)
        if not os.path.isdir(w):
            continue
        asg = list(csv.DictReader(io.open(os.path.join(w, "ASSIGNMENT.tsv"), encoding="utf-8"), delimiter="\t"))
        for f in sorted({r["lean_file"] for r in asg}):
            shutil.copy(os.path.join(w, f), os.path.join(m, f))
            print(L, f)
        mine = {f"{r['theory']}${r['name']}" for r in asg}
        wn = os.path.join(w, "lean", "NAMES.tsv")
        for l in (io.open(wn, encoding="utf-8").read().split("\n")[1:] if os.path.exists(wn) else []):
            if l.strip():
                c = l.split("\t"); k = (c[0], c[2] if len(c) > 2 else "")
                if (k[0] in mine or k not in names) and names.get(k) != l:
                    names[k] = l
                    added.append(l)
    io.open(os.path.join(m, "lean", "NAMES.tsv"), "w", encoding="utf-8", newline="\n").write("hol4\tlean\tkind\n" + "\n".join(base_lines + added) + "\n")
    print("merged into", m + "/lean")


def main():
    ap = argparse.ArgumentParser()
    sp = ap.add_subparsers(dest="cmd", required=True)
    for n in ("stage1", "stage2", "merge"):
        p = sp.add_parser(n)
        p.add_argument("--work-root")
        p.add_argument("--cakeml", default=os.environ.get("CAKEMLDIR", "/root/upstream/cakeml"))
        p.add_argument("--holdir", default=os.environ.get("HOLDIR", "/root/upstream/HOL"))
        p.add_argument("--milestone", default="milestone1", help="milestone (stage 2 and merge: only to find the default work root)")
        if n == "stage1":
            p.add_argument("--base", help="released Lean project of the base milestones (built, with .lake/)")
            p.add_argument("--which", nargs="+", default=list(MODELS), choices=list(MODELS))
            p.add_argument("--force", action="store_true")
        else:
            p.add_argument("name", choices=list(MODELS))
        if n == "stage2":
            p.add_argument("--parts", type=int, default=4)
    a = ap.parse_args()
    {"stage1": stage1, "stage2": stage2, "merge": merge}[a.cmd](a)


if __name__ == "__main__":
    main()
