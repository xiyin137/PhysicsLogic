#!/usr/bin/env python3
"""Build source-backed physics clients as a genuinely separate Lake package."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_proof_trust import strip_lean_comments_and_strings


ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "tests" / "consumer"
CONSUMER_NAME = "PhysicsLogicConsumer"
SHARED_PACKAGES = "../library/.lake/packages"
FULL_REVISION = re.compile(r"[0-9a-f]{40}\Z")
PACKAGE_NAME = re.compile(r"[A-Za-z0-9_-]+\Z")
ALLOWED_IMPORTS = (
    "PhysicsLogic.Framework.",
    "PhysicsLogic.Philosophy.",
    "PhysicsLogic.Paradigm.",
    "PhysicsLogicConsumer.",
    "Mathlib.",
    "Lean.",
)
EXCLUDED_DIRECTORIES = {".git", ".lake", "__pycache__"}


def dependency_lock_errors(config: dict, manifest: dict) -> list[str]:
    errors: list[str] = []
    if manifest.get("packagesDir") != ".lake/packages":
        errors.append("the locked dependency cache must be .lake/packages")
    requirements = [entry for entry in config.get("require", []) if entry.get("name") == "mathlib"]
    packages = manifest.get("packages", [])
    mathlibs = [entry for entry in packages if entry.get("name") == "mathlib"]
    if len(requirements) != 1 or len(mathlibs) != 1:
        errors.append("exactly one direct and locked Mathlib dependency is required")
    else:
        requested = requirements[0].get("rev", "")
        locked = mathlibs[0].get("rev", "")
        if not FULL_REVISION.fullmatch(requested) or requested != locked:
            errors.append("lakefile.toml must pin the locked full Mathlib revision")
        if mathlibs[0].get("inputRev") != requested:
            errors.append("Mathlib manifest inputRev must match the direct revision")
    names: set[str] = set()
    for entry in packages:
        name = entry.get("name", "")
        if not PACKAGE_NAME.fullmatch(name) or name in names:
            errors.append(f"invalid or duplicate locked package name: {name!r}")
        names.add(name)
        if entry.get("type") != "git" or not FULL_REVISION.fullmatch(entry.get("rev", "")):
            errors.append(f"{name}: expected an exact Git revision")
        if entry.get("subDir") not in (None, ""):
            errors.append(f"{name}: shared-cache check does not support a package subdirectory")
    return errors


def consumer_manifest(manifest: dict) -> dict:
    return {
        "version": manifest["version"],
        "name": CONSUMER_NAME,
        "lakeDir": ".lake",
        "packagesDir": SHARED_PACKAGES,
        "packages": [
            {**entry, "inherited": True} for entry in manifest["packages"]
        ] + [{
            "type": "path",
            "name": "PhysicsLogic",
            "scope": "",
            "inherited": False,
            "configFile": "lakefile.toml",
            "manifestFile": "lake-manifest.json",
            "dir": "../library",
        }],
    }


def consumer_source_errors(source: str) -> list[str]:
    visible = strip_lean_comments_and_strings(source)
    errors: list[str] = []
    for match in re.finditer(r"(?m)^\s*(?:public\s+)?import\s+([^\n]+)", visible):
        for module in match.group(1).split():
            if not module.startswith(ALLOWED_IMPORTS):
                errors.append(f"nonpublic consumer import: {module}")
    for match in re.finditer(
        r"\b(?:sorry|sorryAx|admit|native_decide)\b|"
        r"(?m:^\s*(?:(?:private|protected|unsafe)\s+)*axiom\b)", visible
    ):
        errors.append(f"forbidden consumer proof escape: {match.group().strip()}")
    if re.search(r"\.[A-Za-z0-9_]*(?:Countermodels|Controls|FourPhaseControl)(?:\.|\b)", visible):
        errors.append("consumer refers to a canned countermodel or control namespace")
    return errors


def fixture_files(fixture: Path) -> list[Path]:
    files: list[Path] = []
    for path in sorted(fixture.rglob("*")):
        relative = path.relative_to(fixture)
        if any(part in EXCLUDED_DIRECTORIES for part in relative.parts):
            continue
        if path.is_symlink():
            raise ValueError(f"consumer source must not contain a symlink: {relative}")
        if not path.is_file():
            continue
        if path.name != "lean-toolchain" and path.suffix not in {".lean", ".toml", ".md"}:
            raise ValueError(f"non-source file in consumer fixture: {relative}")
        if path.suffix == ".lean":
            errors = consumer_source_errors(path.read_text())
            if errors:
                raise ValueError(f"{relative}: " + "; ".join(errors))
        files.append(relative)
    if Path(f"{CONSUMER_NAME}.lean") not in files:
        raise ValueError("consumer root module is missing")
    return files


def checked_output(command: list[str], directory: Path) -> str:
    return subprocess.check_output(command, cwd=directory, text=True).strip()


def check_cached_dependencies(root: Path, manifest: dict) -> None:
    for entry in manifest["packages"]:
        directory = root / manifest["packagesDir"] / entry["name"]
        if not directory.is_dir():
            raise ValueError(f"missing locked dependency {entry['name']}; build PhysicsLogic first")
        revision = checked_output(["git", "rev-parse", "HEAD"], directory)
        if revision != entry["rev"]:
            raise ValueError(f"{entry['name']}: cached revision differs from lockfile")
        subprocess.run(["git", "diff", "--quiet", "HEAD", "--"], cwd=directory, check=True)
        if checked_output(["git", "ls-files", "--others", "--exclude-standard"], directory):
            raise ValueError(f"{entry['name']}: cached dependency has untracked source files")


def prepare_inputs(root: Path, fixture: Path) -> tuple[dict, list[Path]]:
    config = tomllib.loads((root / "lakefile.toml").read_text())
    manifest = json.loads((root / "lake-manifest.json").read_text())
    errors = dependency_lock_errors(config, manifest)
    consumer = tomllib.loads((fixture / "lakefile.toml").read_text())
    if consumer.get("name") != CONSUMER_NAME or consumer.get("packagesDir") != SHARED_PACKAGES:
        errors.append("consumer package identity or shared dependency directory changed")
    if consumer.get("require") != [{"name": "PhysicsLogic", "path": "../library"}]:
        errors.append("consumer must depend only on the sibling PhysicsLogic library")
    if (fixture / "lean-toolchain").read_text().strip() != (root / "lean-toolchain").read_text().strip():
        errors.append("consumer and library Lean toolchains differ")
    if errors:
        raise ValueError("; ".join(errors))
    files = fixture_files(fixture)
    check_cached_dependencies(root, manifest)
    return manifest, files


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true", help="check sources and locked dependencies without building")
    parser.add_argument(
        "--compare-reference", action="store_true",
        help="also compare every registered consumer/API combination with fresh kernel dependency traversals",
    )
    args = parser.parse_args()
    if args.check_only and args.compare_reference:
        parser.error("--compare-reference requires a build and cannot be combined with --check-only")
    try:
        manifest, files = prepare_inputs(ROOT, FIXTURE)
        if args.check_only:
            print(f"External consumer preflight passed: {len(files)} source files, {len(manifest['packages'])} locked dependencies.")
            return 0
        with tempfile.TemporaryDirectory(prefix="physicslogic-consumer-") as temporary:
            workspace = Path(temporary).resolve()
            (workspace / "library").symlink_to(ROOT, target_is_directory=True)
            consumer = workspace / "consumer"
            consumer.mkdir()
            for relative in files:
                target = consumer / relative
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(FIXTURE / relative, target)
            (consumer / "lake-manifest.json").write_text(
                json.dumps(consumer_manifest(manifest), indent=2) + "\n"
            )
            environment = os.environ.copy()
            for name in ("LEAN_PATH", "LEAN_SRC_PATH"):
                environment.pop(name, None)
            print(f"Building independent consumer with {len(manifest['packages'])} locked dependencies.", flush=True)
            subprocess.run(
                ["lake", "--no-cache", "build", CONSUMER_NAME],
                cwd=consumer, env=environment, check=True,
            )
            if args.compare_reference:
                subprocess.run(
                    ["lake", "env", "lean", "--stdin"],
                    input=("import PhysicsLogicConsumer.Audit\n"
                           "audit_external_consumers_with_reference\n"),
                    text=True, cwd=consumer, env=environment, check=True,
                )
        print("External source-only consumer verification passed.")
        return 0
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"External consumer verification failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
