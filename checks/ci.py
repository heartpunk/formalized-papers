#!/usr/bin/env python3
"""Run from the repository root with Python 3.11+ and Lean 4.36.0."""
import json
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import time

IFM = Path("arxiv/2606.21698")
PAPERLIB = "6fbdced1be1cb1154052f19f5ca64052e32dc819"
LINTERS = ".unusedVariables,.unusedSimpArgs,.deprecated,.extra.unreachableTactic"


def run(*args, cwd="."):
    print("+", *args, flush=True)
    sp.run(args, cwd=cwd, check=True)


def tracked(pattern):
    return [Path(p) for p in sp.check_output(
        ["git", "ls-files", "-z", pattern], text=True).split("\0") if p]


def inventory():
    packages = [p.parent for p in tracked("*/formalization.yaml")]
    modules = []
    for path in tracked("*.lean"):
        if path.parts[0] == "checks" or path.name == "lakefile.lean":
            continue
        root = next((p for p in packages if path.is_relative_to(p)), Path("."))
        mod = path.relative_to(root).with_suffix("")
        if not (Path(".lake/build/lib/lean") / mod.with_suffix(".olean")).is_file():
            sys.exit(f"Root build missed tracked module {path}")
        modules.append(".".join(mod.parts))
    if not modules or len(set(modules)) != len(modules):
        sys.exit("Empty or ambiguous proof module inventory")
    return packages, modules


# A non-module import sees private helpers too. Check the actual module names
# in the environment, including modules that only re-export other modules.
AUDIT = """
open Lean in
run_cmd do
  let header := (← getEnv).header
  let expected : Array Name := #[MODULES]
  let strict := #[`Comparison, `Papers.arxiv_2606_21698,
    `Papers.symbolic_execution_formally_explained, `Papers.katamaran,
    `Papers.compositional_symbolic_por, `Papers.jones_optimal_partial_evaluation]
  for mod in expected do
    let some idx := header.moduleNames.idxOf? mod
      | throwError "Missing module {mod}"
    let names := header.moduleData[idx]!.constNames
    for name in names do
      for ax in ← collectAxioms name do
        unless ax == ``propext || ax == ``Quot.sound ||
            (ax == ``Classical.choice && !strict.any (·.isPrefixOf mod)) do
          throwError "{mod}: {name} uses unexpected axiom {ax}"
    logInfo m!"Audited {mod}: {names.size} declarations"
"""


def audit(modules):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Audit.lean"
        imports = "".join(f"import {name}\n" for name in modules)
        names = ", ".join("`" + name for name in modules)
        path.write_text("import Lean\n" + imports + AUDIT.replace("MODULES", names))
        run("lake", "env", "lean", path)


# Lake repeats diagnostics for imports across batches. Match only known
# unreachable tactics, by source location and message, never by total count.
JONES = "journals/jones-optimal-partial-evaluation/Papers/jones_optimal_partial_evaluation"
UNREACHABLE = {
    "arxiv/2611.28916/Papers/arxiv_2611_28916/Allocation.lean:42:42",
    f"{JONES}/Context.lean:31:40",
    f"{JONES}/DBLookup.lean:62:28",
    f"{JONES}/DBLookup.lean:62:36",
    f"{JONES}/DBLookup.lean:62:44",
    f"{JONES}/Renaming.lean:44:68",
    f"{JONES}/Scott.lean:134:42",
    f"{JONES}/Scott.lean:199:28",
    f"{JONES}/Scott.lean:199:36",
    f"{JONES}/Scott.lean:199:44",
    f"{JONES}/Scott.lean:199:63",
    f"{JONES}/Substitution.lean:30:67",
    f"{JONES}/Substitution.lean:38:67",
    f"{JONES}/Substitution.lean:66:69",
}


def lint(modules):
    # Limit peak memory when Lake imports environments for linting.
    for i in range(0, len(modules), 12):
        result = sp.run(["lake", "lint", "--lint-only", LINTERS, *modules[i:i+12]],
                        stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
        print(result.stdout, flush=True)
        known_warning = False
        for line in result.stdout.splitlines():
            if "warning:" in line:
                location, _, message = line.partition(": warning: ")
                if (location.removeprefix(f"{Path.cwd()}/") not in UNREACHABLE
                        or message != "this tactic is never executed"):
                    sys.exit(f"New lint warning: {line}")
                known_warning = True
        # Lake returns 1 for lint findings as well as errors.
        if (result.returncode != 1 or not known_warning or "error:" in result.stdout):
            result.check_returncode()


def paperlib(packages):
    policy = IFM / ".lake/packages/PaperLib"
    for root in packages:
        deps = json.loads((root / "lake-manifest.json").read_text())["packages"]
        if not any(d["name"] == "PaperLib" and d["rev"] == PAPERLIB for d in deps):
            sys.exit(f"Unexpected PaperLib pin in {root}")
    if not policy.exists():
        run("git", "init", policy)
        run("git", "remote", "add", "origin",
            "https://github.com/google-deepmind/formal-papers", cwd=policy)
        run("git", "fetch", "--depth=1", "origin", PAPERLIB, cwd=policy)
        run("git", "checkout", "--detach", PAPERLIB, cwd=policy)
    if sp.check_output(["git", "rev-parse", "HEAD"], cwd=policy, text=True).strip() != PAPERLIB:
        sys.exit("Unexpected PaperLib checkout")
    scripts = policy.resolve() / "scripts"
    for root in packages:
        print(root, flush=True)
        run(sys.executable, scripts / "formalization_yaml.py", "validate",
            "formalization.yaml", cwd=root)
        run(sys.executable, scripts / "check_source_options.py", "Papers", cwd=root)
    run("lake", "exe", "PaperLib/cache", "get", cwd=IFM)
    run("lake", "build", cwd=IFM)
    run("lake", "exe", "runLinter", "--no-build", "Papers.arxiv_2606_21698", cwd=IFM)
    run("lake", "exe", "module-system", "Papers", cwd=IFM)
    run("lake", "exe", "axioms", "--root", "Papers", cwd=IFM)


def fast():
    run("lake", "build")
    packages, modules = inventory()
    audit(modules)
    for check in sorted(Path("checks").glob("*.lean")):
        run("lake", "env", "lean", check)
    lint(modules)
    paperlib(packages)


def paranoid():
    start = time.monotonic()
    try:
        run("bwrap", "--ro-bind", "/", "/", "true")
        with sp.Popen(["lake", "check", "--paranoid"], stdout=sp.PIPE,
                      stderr=sp.STDOUT, text=True) as proc:
            sandbox_error = False
            for line in proc.stdout:
                print(line, end="", flush=True)
                sandbox_error |= "bwrap:" in line
            status = proc.wait()
    except (OSError, sp.CalledProcessError) as error:
        print(error)
        print("Setup failed — not checked")
        sys.exit(2)
    finally:
        print(f"Elapsed: {time.monotonic() - start:.1f}s", flush=True)
    if sandbox_error or status == 2:
        print("Sandbox or Lake setup failed — not checked")
        sys.exit(2)
    if status:
        sys.exit("Check failed — see build, export and kernel results above")


if __name__ == "__main__":
    if sys.argv[1:] == ["fast"]:
        fast()
    elif sys.argv[1:] == ["paranoid"]:
        paranoid()
    else:
        sys.exit("Usage: python3 checks/ci.py fast|paranoid")
