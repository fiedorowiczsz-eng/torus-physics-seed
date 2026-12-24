#!/usr/bin/env python3
"""Verify the SEED v4.0 distribution on disk. Python 3.9+, standard library.

The default mode is offline and reads no Lean object files. Use --from-lean
after ./verify_seedcore_v2.sh to check the catalogue against the compiled
environment. Neither mode needs or reconstructs private records.
"""

import argparse
import gzip
import hashlib
import io
import json
import os
import re
import runpy
import sys
import tarfile
from collections import Counter
from pathlib import Path
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
TAR = "SEED_v4_0_LeanCore.tar.gz"
PORTAL = "SEED_v4_0_portal_manifest.json.gz"
LIST = "147_SEED_V4_0_FREEZE.sha256"
MAP = "NUMERICS_PUBLIC.json"
EXPORTER = "scripts/export_seed_portal_manifest.py"
PINS = {
    TAR: "602a087ec10fb5c08e0ccbfe60b0629e5210c46f7840c06742d4af845a9339e2",
    PORTAL: "7ce27cae9f405e936bbc2d5a4bf12c97c3280fa43432202d53aaa28a89744999",
    LIST: "6d608260fe14be6f7f64b86969a034ff4cafe0be34daaa7ecba6974c4d4355f5",
    MAP: "6dfa1f939c953221b103fe0a1f9f2fa201d79d76dc686a3b028aaed2f86d7cb2",
}
WRAPPER = "SEED_v4_0_LeanCore/"
EXTRAS = {
    ".gitattributes",
    ".gitignore",
    ".zenodo.json",
    "CITATION.cff",
    "LICENSE",
    "LICENSE-APACHE",
    "LICENSE-CC-BY-4.0",
    "README.md",
    "scripts/check_release.py",
}
ROLES = ("protocol", "frozenCodeManifest", "runManifest", "results", "report")


def check(ok, label):
    if not ok:
        raise ValueError(label)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def sums(raw):
    result = {}
    for line in raw.decode("utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  ([-a-zA-Z0-9_./]+)", line)
        check(match, "Malformed checksum line")
        digest, name = match.groups()
        check(
            name not in result and all(p not in ("", ".", "..") for p in name.split("/")),
            "Unsafe or repeated checksum path",
        )
        result[name] = digest
    return result


def files(root):
    """Report any files outside the inventory, except Git and Lake internals."""

    def onerror(exc):
        raise exc

    result = set()
    for path, dirs, names in os.walk(root, onerror=onerror):
        base = Path(path)
        if base == root:
            dirs[:] = [d for d in dirs if d not in (".git", ".lake")]
        for name in dirs + names:
            f = base / name
            check(not f.is_symlink(), "Unexpected symbolic link")
        for name in names:
            f = base / name
            check(f.is_file(), "Unexpected non-regular file")
            result.add(f.relative_to(root).as_posix())
    return result


def inventory():
    tree = files(ROOT)
    needed = {f"freeze/{k}" for k in PINS}
    check({"SHA256SUMS"} | needed | EXTRAS <= tree, "Missing distribution files")
    listed = sums((ROOT / "SHA256SUMS").read_bytes())
    check(
        set(listed) | {"SHA256SUMS"} == tree and "SHA256SUMS" not in listed,
        "Unexpected or missing file. Use a clean checkout or extract a fresh copy.",
    )
    for name, digest in listed.items():
        check(sha((ROOT / name).read_bytes()) == digest, f"Distribution SHA-256 mismatch in {name}")
    check(all(listed[f"freeze/{k}"] == v for k, v in PINS.items()), "Distribution pins")
    check(os.access(ROOT / "verify_seedcore_v2.sh", os.X_OK), "Verifier is not executable")
    raw = {k: (ROOT / "freeze" / k).read_bytes() for k in PINS}
    frozen = sums(raw[LIST])
    check(len(frozen) == 182, "Freeze inventory size")
    originals = {TAR: sha(raw[TAR]), PORTAL: sha(raw[PORTAL])}
    with tarfile.open(fileobj=io.BytesIO(raw[TAR]), mode="r:gz") as archive:
        for entry in archive:
            check(
                entry.isfile()
                and entry.name.startswith(WRAPPER)
                and entry.name in frozen
                and entry.name not in originals,
                "Archive membership",
            )
            name = entry.name[len(WRAPPER) :]
            check(name in listed, "Missing project source")
            value = archive.extractfile(entry).read()
            check(value == (ROOT / name).read_bytes(), f"Archive mismatch in {name}")
            originals[entry.name] = sha(value)
    sources = {k[len(WRAPPER) :]: v for k, v in originals.items() if k.startswith(WRAPPER)}
    check(len(sources) == 146 and sum(k.endswith(".lean") for k in sources) == 141, "Source counts")
    check(
        sources[EXPORTER] == "219f2f45acbab1cc3deee3a3a006f6b9b15af130423eeae83880cbf9a4566355",
        "Exporter identity",
    )
    manifest = gzip.decompress(raw[PORTAL])
    originals["portal_manifest_33B.json"] = sha(manifest)
    check(all(frozen[k] == v for k, v in originals.items()), "Source or manifest freeze digest")
    mapping = json.loads(raw[MAP])
    expected = EXTRAS | needed | set(sources) | {"numerics-public/" + r["file"] for r in mapping}
    check(expected == set(listed), "Unexpected distribution inventory")
    print(
        f"Distribution checksums: {len(listed)}/{len(listed)}. All 146 project files match the archive."
    )
    return frozen, originals, sources, manifest, mapping


def check_catalogue(exp, sources, raw):
    check(exp.snapshot() == sources, "Frozen source inventory")
    manifest = json.loads(raw)
    digest = manifest.pop("dataSha256")
    check(manifest["sourceFiles"] == sources, "Portal source digests")
    check(exp.serialize(manifest) == (raw, digest), "Portal serialization and internal links")
    modules = manifest["modules"]
    core = set(manifest["coreImports"])
    reached = set()
    stack = ["SeedCore.L7_UnifiedArchitectureV4"]
    while stack:
        name = stack.pop()
        if name not in reached:
            reached.add(name)
            stack.extend(modules[name]["imports"])
    check(
        len(modules) == 141 and len(core) == 100 and core - reached == {"SeedCore.L8_LegacyCompat"},
        "Core and adapter",
    )
    declarations = manifest["declarations"]
    kinds = Counter(r["kind"] for r in declarations.values())
    check(
        kinds == {"theorem": 4573, "lemma": 20} and len(manifest["cards"]) == 3609,
        "Catalogue counts",
    )
    names = set(declarations)
    edges = sum(
        len(names & (set(r["direct"]["proof"]) | set(r["direct"]["type"])))
        for r in declarations.values()
    )
    check(edges == 8112, "Declaration edge count")
    axioms = {a for r in declarations.values() for a in r["axioms"]}
    check(axioms == {"propext", "Classical.choice", "Quot.sound"}, "Recorded axiom set")
    check(
        {o["claim"] for o in manifest["openClaims"].values()}
        == {exp.NONLINEAR + " 1", "Nonempty " + exp.CANDIDATE},
        "Two registered open goals",
    )
    frontier = manifest["frontierV4"]
    check(
        frontier["physicalBindingProved"] is False
        and frontier["weakDefinitionWitness"] == exp.LITERAL,
        "Standing-wave boundary",
    )
    print("Portal: 141 modules, 99 in the L7 certificate + L8 adapter, 4573 theorems + 20 lemmas,")
    print("8112 edges, 3609 cards, 2 registered open goals. physicalBindingProved = false.")
    return manifest


def check_numerics(exp, manifest, mapping, frozen, originals):
    rows = {r["file"]: r for r in mapping}
    check(len(rows) == len(mapping) == 30, "Numerical inventory")
    evidence = manifest["numericalEvidence"]
    check(set(evidence) == {str(i) + "B" for i in range(1, 7)}, "Protocol set")
    seen, changes = set(), set()
    citation_lines = 0
    for stage, record in evidence.items():
        check(
            record["linkToProof"] == "thematicOnly" and set(record["files"]) == set(ROLES),
            f"Scope and file roles of {stage}",
        )
        data = {}
        for role, ref in record["files"].items():
            name = ref["file"]
            check(name not in seen and name in rows, f"File assignment in {stage}")
            seen.add(name)
            row = rows[name]
            key = "numerics/" + name
            blob = (ROOT / "numerics-public" / name).read_bytes()
            check((stage, role) == (row["protocol"], row["role"]), "Protocol map")
            check(
                row["frozen_sha256"] == frozen[key] == ref["sha256"]
                and row["frozen_bytes"] == ref["bytes"],
                f"Frozen reference to {name}",
            )
            check(
                sha(blob) == row["public_sha256"] and len(blob) == row["public_bytes"],
                f"Public copy of {name}",
            )
            edits = row["changes"]
            if edits:
                check(
                    name.endswith(".md")
                    and role in ("protocol", "report")
                    and sha(blob) != frozen[key],
                    f"Redaction scope of {name}",
                )
                changes.add(key)
                n = len(blob.decode("utf-8").splitlines())
                indices = {e["line"] for e in edits}
                check(
                    len(indices) == len(edits) and all(1 <= i <= n for i in indices),
                    "Redaction locations",
                )
            else:
                check(sha(blob) == frozen[key], f"Original file {name}")
                originals[key] = sha(blob)
            data[role] = blob
        observation = exp.observations(stage, data["results"], data["report"])
        check(observation == record["observation"], f"{stage} observations")
        report = rows[record["files"]["report"]["file"]]
        for lo, hi in observation["reportLines"]:
            check(
                all(not (lo <= e["line"] <= hi) for e in report["changes"]),
                "Change listed within a cited report range",
            )
            citation_lines += hi - lo + 1
    omitted = set(frozen) - set(originals) - changes
    check(
        len(seen) == 30
        and len(originals) == 169
        and len(changes) == 10
        and len(omitted) == 3
        and citation_lines == 62,
        "Freeze coverage",
    )
    one = evidence["1B"]["observation"]
    six = evidence["6B"]["observation"]
    check(
        (one["verdict"], one["inconsistentProbes"], one["totalProbes"], one["permitted"])
        == ("FAIL", 10, 306, 0),
        "Historical 1B outcome",
    )
    check(
        (six["technicalVerdict"], six["partIIPhysics"]) == ("PASS", "INCONCLUSIVE"),
        "Technical vs physical outcome in 6B",
    )
    print(
        "Protocols: 30/30 distributed files, 6/6 observations. 1B FAIL. 6B technical PASS, II INCONCLUSIVE."
    )
    print(
        "Original freeze: 169/182 digests checked directly. 10 redacted descriptions and 3 omitted"
    )
    print("working files cannot be verified against their original bytes from this distribution.")


def from_lean(exp, manifest, sources):
    """Compare compiler data directly, keeping the private-input exporter intact."""
    print("Querying the compiled Lean environment...", flush=True)
    data = exp.query_lean()
    index = data["index"][0]
    check("leanprover/lean4:v" + index["leanVersion"] == manifest["toolchain"], "Lean version")
    lines = exp.source_lines(row["module"] for row in data["module"])
    modules = exp.module_graph(data["module"], lines, sources)
    public, symbols, by_name = exp.catalogue(data, modules, lines)
    proofs, goals, reports, topics = exp.check_index(data, public, modules)
    evidence = manifest["numericalEvidence"]
    check(len(reports) == 6, "Lean evidence records")
    for record in evidence.values():
        refs = record["files"]
        row = reports[refs["report"]["file"]]
        check(
            row["refs"] == [[refs[role]["file"], refs[role]["sha256"]] for role in ROLES],
            "Original numerical references in Lean",
        )
        check(
            row["module"] == record["sourceModule"]
            and row["observable"] == record["observable"]
            and row["tolerance"] == record["tolerance"]
            and row["outcome"] == record["registryOutcome"],
            "Lean numerical record metadata",
        )
    rebuilt = {
        "modules": modules,
        "coreImports": modules[exp.AGG]["imports"],
        "declarations": public,
        "symbols": symbols,
        "openClaims": exp.current_claims(index, by_name, lines),
        "historicalClaims": exp.historical_claims(goals, by_name, lines),
        "cards": exp.make_cards(proofs, topics, public, symbols, by_name, lines, evidence),
    }
    for field, value in rebuilt.items():
        check(exp.canonical(value) == exp.canonical(manifest[field]), "Lean mismatch in " + field)
    check(exp.snapshot() == sources, "Source tree changed during comparison")
    print("Compiled Lean catalogue, dependencies, references, open claims and cards match.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--from-lean", action="store_true", help="also read an existing Lean build")
    args = parser.parse_args()
    frozen, originals, sources, raw, mapping = inventory()
    exp = SimpleNamespace(**runpy.run_path(str(ROOT / EXPORTER)))
    manifest = check_catalogue(exp, sources, raw)
    check_numerics(exp, manifest, mapping, frozen, originals)
    if args.from_lean:
        from_lean(exp, manifest, sources)
    else:
        print("Offline file checks only. Run ./verify_seedcore_v2.sh to build and replay proofs.")
    print("No numerical simulation was rerun.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, IndexError, tarfile.TarError) as exc:
        sys.exit(f"Verification failed: {exc}")
