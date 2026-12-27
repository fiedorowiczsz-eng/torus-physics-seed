"""Build the 1,910 frozen Lean modules using external dependencies only, or inspect a trusted build."""
from __future__ import annotations

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
tools = runpy.run_path(str(ROOT / "scripts/check_release.py"))
require, sha = tools["require"], tools["sha"]

CLOSURE = r"""import Wave96Tests.Coverage
import Lean
open Lean
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let targets := Std.HashSet.ofList (((← IO.FS.readFile "targets.txt").trimAscii.toString).splitOn "\n")
  let mut found : Nat := 0
  let mut entries : Nat := 0
  for h : i in [:names.size] do
    let m := names[i]
    unless targets.contains m.toString do continue
    found := found + 1
    let md := env.header.moduleData[i]!
    unless md.constants.size == md.constNames.size do throwError "bad module {m}"
    for ci in md.constants, key in md.constNames do
      let n := ci.name
      unless key == n do throwError "bad declaration {n}"
      if let .axiomInfo _ := ci then throwError "local axiom {n}"
      let val := ci.value? (allowOpaque := true)
      if ci.type.hasSorry || val.any Expr.hasSorry then throwError "placeholder {n}"
      for a in (← collectAxioms n) do
        unless [`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "unexpected axiom {a} in {n}"
      entries := entries + 1
  unless targets.size == 1910 && found == 1910 && entries == 54742 do
    throwError "unexpected coverage {found}, {entries}"
  IO.println s!"verified {found} modules, {entries} declaration entries"
"""


def libraries(packages, names):
    deps = json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]
    require(len(deps) == 9, "external dependency count")
    result = []
    prefixes = {m.split(".")[0] for m in names}
    for item in deps:
        repo = packages / item["name"]
        commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
        require(commit == item["rev"], "dependency revision " + item["name"])
        directory = repo / ".lake/build/lib/lean"
        if directory.is_dir():
            for n in prefixes:
                require(not (directory / n).exists() and not (directory / (n+".olean")).exists(),
                        "possible shadowing in " + item["name"])
            result.append(directory)
        else:
            require(item["name"] == "Cli", "missing build " + item["name"])
    return result


def object_name(name):
    return name.replace(".", "/") + ".olean"


def objects(paths, names):
    got = {}
    for path in paths:
        require(path.is_dir(), "missing object directory")
        for p in path.rglob("*.olean"):
            key = p.relative_to(path).as_posix()
            require(p.resolve() == p and key not in got, "object alias")
            got[key] = sha(p)
    require(set(got) == {object_name(m) for m in names}, "object inventory")
    return got


def compile_one(m, path, output, env):
    tests = path.startswith("tests/")
    folder = ROOT / "tests" if tests else ROOT
    dest = output / object_name(m)
    dest.parent.mkdir(parents=True, exist_ok=True)
    require(not dest.exists(), "stale object " + m)
    cmd = ["lean", "-j1", "-DwarningAsError=true", "-o", str(dest), path.removeprefix("tests/")]
    subprocess.run(cmd, check=True, cwd=folder, env=env)
    require(dest.is_file(), "missing result " + m)


def audit(env, names):
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)
        (path / "ReferenceCheck.lean").write_text(CLOSURE, encoding="utf-8")
        (path / "targets.txt").write_text("\n".join(sorted(names))+"\n", encoding="utf-8")
        audit_run = subprocess.run(["lean", "-j1", "-DwarningAsError=true", "ReferenceCheck.lean"],
                                   cwd=path, text=True, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(audit_run.stdout.strip(), flush=True)
        audit_run.check_returncode()
        require(audit_run.stdout.strip() == "verified 1910 modules, 54742 declaration entries", "axiom audit")


def replay(env, names):
    roots = sorted({m.split(".")[0] for m in names})
    raw = subprocess.check_output(["leanchecker", "-v", *roots], cwd=ROOT, env=env,
                                  text=True, stderr=subprocess.STDOUT)
    expected = Counter("replaying " + m for m in names)
    require(Counter(raw.splitlines()) == expected, "incomplete kernel replay")
    print("Kernel replay completed for", len(expected), "modules", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--plan", action="store_true", help="check the release and local import order only")
    mode.add_argument("--build", type=Path, help="new directory outside the checkout")
    mode.add_argument("--audit-objects", nargs="+", type=Path, help="existing trusted project libraries")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="external Lake packages with their previously built libraries")
    parser.add_argument("--replay", action="store_true", help="also run a complete leanchecker replay")
    args = parser.parse_args()
    require(not (args.plan and args.replay), "plan cannot do a replay")
    frozen, _ = tools["verify_layout"](ROOT)
    names, order = tools["modules"](ROOT, frozen)
    print("Validated source layout and import order for", len(names), "modules", flush=True)
    if args.plan:
        return
    version = subprocess.check_output(["lean", "--version"], text=True, cwd=ROOT)
    require("4.37.0-rc1" in version and "0b77e12952ad39077d80d8bd6b66d601f225c321" in version, "toolchain")
    deps = libraries(args.packages.resolve(), names)
    env = dict(os.environ, LEAN_NUM_THREADS="1", ELAN_TOOLCHAIN=(ROOT/"lean-toolchain").read_text().strip())
    env.pop("SEED_DELTA_ONLY", None)
    if args.build:
        out = args.build.resolve()
        require(ROOT not in out.parents and out != ROOT, "use a new directory outside the checkout")
        out.mkdir(exist_ok=False)
        libs = [out]
    else:
        libs = [d.resolve() for d in args.audit_objects]
        print("Using existing objects. This mode does not establish source provenance.", flush=True)
    env["LEAN_PATH"] = os.pathsep.join(map(str, libs + deps))
    if args.build:
        for i, m in enumerate(order, 1):
            print(i, m, flush=True)
            compile_one(m, names[m], libs[0], env)
    before = objects(libs, names)
    audit(env, names)
    if args.replay:
        replay(env, names)
    require(objects(libs, names) == before, "objects changed during audit")
    tools["verify_layout"](ROOT)
    print("PASS. Kernel replay requested:", args.replay)


if __name__ == "__main__":
    main()
