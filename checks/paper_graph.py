"""Fetch pinned checker sources, then expose per-paper static checks to Bazel."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

# All packages share this lock, including the exact PaperLib and Batteries pins.
LOCK = "59bde072d5ce42b28c5c93e310da22a70675aab171cf399bcd866f6c854d09fb"


def fetch(root, destination):
    raw = subprocess.check_output(["git", "-C", str(root), "ls-files", "-z", "--", "*/formalization.yaml"])
    papers = [root / Path(name).parent for name in raw.decode().split("\0") if name]
    if not papers:
        raise ValueError("empty package inventory")
    for paper in papers:
        lock = paper / "lake-manifest.json"
        if lock.is_symlink() or hashlib.sha256(lock.read_bytes()).hexdigest() != LOCK:
            raise ValueError(f"{paper} needs the reviewed PaperLib lock")
        if (paper / "lean-toolchain").read_bytes() != (root / "lean-toolchain").read_bytes():
            raise ValueError(f"{paper} needs the root toolchain")
    pins = {p["name"]: p for p in json.loads(lock.read_text())["packages"]}
    for package, paths in [("PaperLib", ["scripts", "PaperLib/Meta"]), ("batteries", ["Batteries"])]:
        repo = destination / package
        pin = pins[package]
        subprocess.run(["git", "init", "-q", str(repo)], check=True)
        git = ["git", "-C", str(repo)]
        subprocess.run([*git, "remote", "add", "origin", pin["url"]], check=True)
        subprocess.run([*git, "sparse-checkout", "set", "--cone", *paths], check=True)
        subprocess.run([*git, "fetch", "-q", "--depth=1", "--filter=blob:none", "origin", pin["rev"]], check=True)
        subprocess.run([*git, "checkout", "-q", "--detach", pin["rev"]], check=True)
        if subprocess.check_output([*git, "rev-parse", "HEAD"]).decode().strip() != pin["rev"]:
            raise ValueError(f"wrong {package} revision")


def attach(root, source):
    ws = Path.cwd()
    papers = json.loads((ws / "ci-targets.json").read_text())["papers"]
    shutil.copyfile(root / "checks/paperlib.bzl", ws / "checks/paperlib.bzl")
    scripts = source / "PaperLib/scripts"
    for file in ["formalization_yaml.py", "check_source_options.py", "lean_source.py",
                 "schema/formalization.v0.4.schema.json"]:
        dest = ws / "paper-validation" / file
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(scripts / file, dest)

    with (ws / "BUILD.bazel").open("a") as stream:
        print('load("//:checks/paperlib.bzl", "paper_metadata")', file=stream)
        targets = []
        for src, spec in sorted(papers.items()):
            slug = spec["package"].replace("-", "_")
            name = "metadata_" + slug
            sources = [m.replace(".", "/") + ".lean" for m in spec["modules"]]
            metadata = f"paper-validation/{slug}/formalization.yaml"
            (ws / metadata).parent.mkdir()
            shutil.copyfile(root / src / "formalization.yaml", ws / metadata)
            print(f'paper_metadata(name={name!r}, python={sys.executable!r}, '
                  f'metadata={metadata!r}, sources={sources!r}, '
                  'scripts=glob(["paper-validation/*.py", "paper-validation/schema/*.json"]))', file=stream)
            targets.append(":" + name)
        print(f'filegroup(name="metadata", srcs={targets!r})', file=stream)


if __name__ == "__main__":
    {"fetch": fetch, "attach": attach}[sys.argv[1]](Path(sys.argv[2]), Path(sys.argv[3]))
