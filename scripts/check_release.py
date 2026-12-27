"""Verify the frozen public sources without writing to the checkout. Python 3.11+."""
from __future__ import annotations

import argparse
from collections import Counter
import graphlib
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[1]
FREEZE = "aa8ca42d460733074f4ceab0bf00dcb69e9db0526b655a60f8c59b3dee5a642d"
REDACTIONS = "6dfa1f939c953221b103fe0a1f9f2fa201d79d76dc686a3b028aaed2f86d7cb2"
PARTS = {"SEED_v5_0_LeanCore": ("", 1855), "SEED_v5_0_ExternalTests": ("tests/", 60)}
PORTAL = "SEED_v5_0_portal_manifest.json"
EXTRAS = {
    "freeze/SEED_V5_0_FREEZE.sha256", "freeze/NUMERICS_PUBLIC.json",
    "LICENSE", "LICENSE-APACHE", "LICENSE-CC-BY-4.0", "README.md",
    "CITATION.cff", ".zenodo.json", ".gitignore", ".gitattributes",
    "scripts/check_release.py", "scripts/verify_lean.py",
}


def require(ok, label):
    if not ok:
        raise ValueError(label)


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def read_sums(path):
    pins = {}
    for line in path.read_text(encoding="ascii").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  ([a-zA-Z0-9_./-]+)", line)
        require(match, "malformed checksum")
        h, k = match.groups()
        require(not k.startswith("/") and not {"", ".", ".."}.intersection(k.split("/")), "path")
        require(k not in pins, "duplicate checksum for " + k)
        pins[k] = h
    return pins


def inventory(root):
    files = set()
    for base, ds, fs in os.walk(root, onerror=lambda e: sys.exit(str(e))):
        here = Path(base)
        for k in ds + fs:
            require(not (here / k).is_symlink(), "symbolic link " + k)
        if here == root:
            ds[:] = [d for d in ds if d not in (".git", ".lake")]
            fs = [n for n in fs if n != ".git"]
        for n in fs:
            p = here / n
            require(p.is_file(), "not a regular file")
            files.add(p.relative_to(root).as_posix())
    return files


def verify_layout(root):
    files = inventory(root)
    require("SHA256SUMS" in files, "missing root checksums")
    pins = read_sums(root / "SHA256SUMS")
    require(files == set(pins) | {"SHA256SUMS"}, "missing or unlisted files")
    for n, h in pins.items():
        require(sha(root / n) == h, "changed bytes " + n)
    require(pins.get("freeze/SEED_V5_0_FREEZE.sha256") == FREEZE, "freeze index")
    require(pins.get("freeze/NUMERICS_PUBLIC.json") == REDACTIONS, "numerical copy map")
    frozen = read_sums(root / "freeze/SEED_V5_0_FREEZE.sha256")
    require(len(frozen) == 1949, "freeze length")
    tracked = set(EXTRAS)
    for part, (prefix, size) in PARTS.items():
        original = {k: v for k, v in frozen.items() if k.startswith(part + "/")}
        require(len(original) == size, "archive length")
        for path, digest in original.items():
            dest = prefix + path.split("/", 1)[1]
            require(pins.get(dest) == digest and dest not in tracked, "source " + dest)
            tracked.add(dest)
    rows = json.loads((root / "freeze/NUMERICS_PUBLIC.json").read_bytes())
    require(len(rows) == 30, "record count")
    amended, results = [], {}
    for row in rows:
        n, g = row["file"], row["protocol"]
        dest = "numerics-public/" + n
        require(frozen["numerics/" + n] == row["frozen_sha256"], "numerical origin")
        require(pins.get(dest) == row["public_sha256"] and dest not in tracked, "record " + n)
        require((root / dest).stat().st_size == row["public_bytes"], "length " + n)
        tracked.add(dest)
        same = row["public_sha256"] == row["frozen_sha256"]
        require(same == (not row["changes"]), "edit status")
        if not same:
            require(n.endswith(".md") and row["role"] in ("protocol", "report"), "edit scope")
            amended.append(n)
        if row["role"] == "results":
            require(same and n.endswith(".json") and g not in results, "result bytes")
            results[g] = json.loads((root / dest).read_bytes())
    require(set(pins) == tracked, "unexpected distribution layout")
    require(len(amended) == 10 and sum(len(r["changes"]) for r in rows) == 48, "edit totals")
    require(set(results) == {str(j) + "B" for j in range(1, 7)}, "protocols")
    require(results["1B"]["summary"]["B"] == "FAIL", "1B conclusion")
    require(results["6B"]["verdict_6B"] == "PASS" and
            results["6B"]["part2_physics_classification"] == "nierozstrzygniete", "6B conclusion")
    return frozen, len(files)


def modules(root, frozen):
    names = {}
    for part, (prefix, _) in PARTS.items():
        for k in frozen:
            if k.startswith(part + "/") and k.endswith(".lean"):
                path = k.split("/", 1)[1]
                name = path[:-5].replace("/", ".")
                require(name not in names, "module collision")
                names[name] = prefix + path
    graph, counts = {}, Counter()
    for name, path in names.items():
        text = (root / path).read_text(encoding="utf-8")
        kind = "test" if path.startswith("tests/") else "core"
        counts[kind] += 1
        for k in re.findall(r"^(?:@\[simp\] )?(theorem|lemma) ", text, re.M):
            counts[kind, k] += 1
        graph[name] = [m for m in re.findall(r"^import (\S+)", text, re.M) if m in names]
        require(len(graph[name]) == len(set(graph[name])), "duplicate import")
        if kind == "core":
            require(all(not names[d].startswith("tests/") for d in graph[name]), "import of tests")
    require((counts["core"], counts["test"]) == (1850, 60), "module counts")
    require((counts["core", "theorem"], counts["core", "lemma"],
             counts["test", "theorem"], counts["test", "lemma"]) == (17476, 20, 1005, 0), "headers")
    require(len(graph["SeedCoreV2"]) == 1809 and sum(map(len, graph.values())) == 6080, "graph")
    require(sum(len(graph[m]) for m, n in names.items() if not n.startswith("tests/")) == 5344, "production graph")
    order = list(graphlib.TopologicalSorter(graph).static_order())
    seen, todo = set(), ["Wave96Tests.Coverage"]
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo.extend(graph[m])
    require(len(seen) == len(order) == 1910, "coverage")
    return names, order


def extra_files(directory, frozen):
    for part, (_, size) in PARTS.items():
        path = directory / (part + ".tar.gz")
        require(not path.is_symlink() and sha(path) == frozen[path.name], "transport " + path.name)
        seen = set()
        with tarfile.open(path, "r:gz") as a:
            for m in a:
                require(m.isreg() and m.name.startswith(part + "/") and
                        m.name in frozen and m.name not in seen, "member")
                with a.extractfile(m) as f:
                    require(hashlib.sha256(f.read()).hexdigest() == frozen[m.name], "member digest")
                seen.add(m.name)
        require(len(seen) == size, "archive coverage")
    gz = directory / (PORTAL + ".gz")
    require(not gz.is_symlink() and sha(gz) == frozen[gz.name], "catalogue archive")
    with gzip.open(gz, "rb") as f:
        h = hashlib.sha256()
        total = 0
        while data := f.read(1024 * 1024):
            h.update(data)
            total += len(data)
        require(h.hexdigest() == frozen[PORTAL] and total == 217918385, "catalogue data")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archives", type=Path, help="directory with the three companion archives")
    opts = parser.parse_args()
    frozen, total = verify_layout(ROOT)
    modules(ROOT, frozen)
    if opts.archives:
        extra_files(opts.archives.resolve(), frozen)
    print(f"PASS {total} files including root manifest. {1939 if opts.archives else 1935}/1949 original digests reproduced.")
    print("1850 production and 60 test modules. 6080 local imports. 17496 production and 1005 test result headers.")
    print("6 protocols. 20 original files, 10 edited descriptions, 6 unchanged JSON results. 1B FAIL. 6B-II INCONCLUSIVE.")
    print("File and layout checks only. No Lean compilation, kernel replay or simulations in this command.")


if __name__ == "__main__":
    main()
