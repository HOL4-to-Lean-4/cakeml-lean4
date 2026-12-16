#!/usr/bin/env python3
"""Keep the snapshots of a running build in a GitHub release, so a reclaimed VM resumes instead of starting over.
  GH_TOKEN=... python3 ckpt.py push   make the next snapshot (snapshot.sh) and upload every one not yet on GitHub
  GH_TOKEN=... python3 ckpt.py pull   on a new VM: download all, check sha256, unpack in order, record the baseline
Why a separate release of the private raw repository: partial trees must not mix with the finished release, and the
VM-to-GitHub link is much faster than going through a home PC. GitHub's own sha256 digest of each file is checked.
"""
import hashlib, os, re, subprocess, sys
import requests
REPO, TAG, C = "HOL4-to-Lean-4/candle-hol4-lean4-raw", "prebuilt-checkpoint-hol5da890e-cakeml080a3bd", "/root/ckpt"
HERE = os.path.dirname(os.path.abspath(__file__))
S = requests.Session(); S.headers.update({"Authorization": "Bearer " + os.environ["GH_TOKEN"], "Accept": "application/vnd.github+json"})
API = f"https://api.github.com/repos/{REPO}/releases"
def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""): h.update(b)
    return "sha256:" + h.hexdigest()
def release(create):
    r = S.get(f"{API}/tags/{TAG}", timeout=60)
    if r.status_code == 404 and create:
        r = S.post(API, timeout=60, json={"tag_name": TAG, "name": TAG, "prerelease": True, "make_latest": "false",
            "body": "Incremental snapshots of an unfinished build, only for resuming it (cakeml-lean4 workflow/prebuilt/ckpt.py)."})
    r.raise_for_status(); return r.json()
def assets(rel):
    out, p = {}, 1
    while True:
        r = S.get(f"{API}/{rel['id']}/assets", params={"per_page": 100, "page": p}, timeout=60); r.raise_for_status()
        for a in r.json():
            m = re.fullmatch(r"inc-(\d+)\.tar\.zst", a["name"])
            if m: out[int(m[1])] = a
        if len(r.json()) < 100: return out
        p += 1
def local(): return {int(m[1]) for f in os.listdir(C) if (m := re.fullmatch(r"inc-(\d+)\.sha256", f))}
def push():
    os.makedirs(C, exist_ok=True); rel = release(True); have = assets(rel)
    n = max([-1, *have, *local()]) + 1
    env = {k: v for k, v in os.environ.items() if k != "GH_TOKEN"}
    print(subprocess.run(["bash", f"{HERE}/snapshot.sh", str(n)], check=True, capture_output=True, text=True, env=env).stdout.strip())
    for i in sorted(local()):
        p, a = f"{C}/inc-{i}.tar.zst", have.get(i)
        if a and a["state"] == "uploaded" and a["size"] == os.path.getsize(p): continue
        if a: S.delete(f"{API}/assets/{a['id']}", timeout=60).raise_for_status()   # unfinished upload of this same file
        with open(p, "rb") as f:
            r = S.post(rel["upload_url"].split("{")[0], params={"name": f"inc-{i}.tar.zst"}, data=f,
                       headers={"Content-Type": "application/octet-stream"}, timeout=1800)
        r.raise_for_status(); assert r.json().get("digest") in (None, sha(p)), f"digest mismatch inc-{i}"
        print(f"uploaded inc-{i} {os.path.getsize(p)} bytes")
def pull():
    os.makedirs(C, exist_ok=True); have = assets(release(False))
    assert sorted(have) == list(range(len(have))), f"gap in snapshots: {sorted(have)}"
    for i in sorted(have):
        p = f"{C}/dl.tar.zst"
        with S.get(have[i]["url"], headers={"Accept": "application/octet-stream"}, stream=True, timeout=600) as r:
            r.raise_for_status()
            with open(p, "wb") as f:
                for b in r.iter_content(1 << 20): f.write(b)
        assert os.path.getsize(p) == have[i]["size"] and have[i].get("digest") in (None, sha(p)), f"bad download inc-{i}"
        subprocess.run(["bash", "-c", f"set -o pipefail; zstd -dc {p} | tar -C / -xpf -"], check=True)
        os.remove(p); print(f"restored inc-{i} {have[i]['size']} bytes")
    print(subprocess.run(["bash", f"{HERE}/snapshot.sh", "baseline"], check=True, capture_output=True, text=True).stdout.strip())
{"push": push, "pull": pull}[sys.argv[1]]()
