#!/usr/bin/env python3
"""Run reproducible source, semantics, documentation, and proof-trust checks."""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
VerificationCheck = tuple[str, str, list[str]]
SOURCE_DIRECTORIES = ("PhysicsLogic", "scripts", "tests", "docs")
SOURCE_FILES = (
    "AGENTS.md", "CONTRIBUTING.md", "README.md", "PhysicsLogic.lean",
    "lakefile.toml", "lake-manifest.json", "lean-toolchain",
)
CACHE_DIRECTORIES = frozenset({".git", ".lake", "__pycache__", ".pytest_cache", ".ruff_cache"})
ASSURANCE_NOTICE = (
    "Assurance scope: automated checks only. This run does not establish physical fidelity, "
    "human semantic review, or project completion."
)


def verification_snapshot(root: Path, reference_root: Path) -> dict[str, str]:
    """Hash actual inputs afresh, including untracked files and reference contents."""
    snapshot: dict[str, str] = {}

    def record(path: Path, label: str) -> None:
        digest = hashlib.sha256()
        # Retargeting a file link also changes the selected input, even when its
        # current bytes agree. Directory links are rejected below, never skipped.
        if path.is_symlink():
            digest.update(b"link\0" + os.readlink(path).encode() + b"\0")
        else:
            digest.update(b"file\0")
        if not path.is_file():
            raise ValueError(f"verification input is not a regular file: {path}")
        with path.open("rb") as source:
            for block in iter(lambda: source.read(1024 * 1024), b""):
                digest.update(block)
        snapshot[label] = digest.hexdigest()

    def unreadable(error: OSError) -> None:
        raise error

    for name in SOURCE_FILES:
        record(root / name, name)
    # Lake also accepts a Lean configuration; adding it changes which build
    # configuration is selected even when lakefile.toml is untouched.
    lean_configuration = root / "lakefile.lean"
    if lean_configuration.exists() or lean_configuration.is_symlink():
        record(lean_configuration, "lakefile.lean")
    trees = [(name, root / name) for name in SOURCE_DIRECTORIES]
    trees.append(("references", reference_root))
    for label, tree in trees:
        if not tree.is_dir():
            raise ValueError(f"missing verification input directory: {tree}")
        for directory, children, files in os.walk(tree, onerror=unreadable):
            parent = Path(directory)
            children[:] = sorted(name for name in children if name not in CACHE_DIRECTORIES)
            for name in children:
                if (parent / name).is_symlink():
                    raise ValueError(f"directory link in verification inputs: {parent / name}")
            for name in sorted(files):
                if name.endswith((".pyc", ".pyo")) or name == ".DS_Store":
                    continue
                path = parent / name
                record(path, f"{label}/{path.relative_to(tree).as_posix()}")
    return snapshot


def snapshot_digest(snapshot: dict[str, str]) -> str:
    payload = json.dumps(sorted(snapshot.items()), ensure_ascii=True, separators=(",", ":"))
    return hashlib.sha256(payload.encode()).hexdigest()


def snapshot_changes(before: dict[str, str], after: dict[str, str]) -> list[str]:
    return [
        f"{'added' if name not in before else 'removed' if name not in after else 'changed'}: {name}"
        for name in sorted(before.keys() | after.keys())
        if before.get(name) != after.get(name)
    ]


def verify_snapshot(before: dict[str, str], root: Path, reference_root: Path, stage: str) -> bool:
    try:
        changes = snapshot_changes(before, verification_snapshot(root, reference_root))
    except (OSError, ValueError) as error:
        changes = [f"cannot read verification inputs: {error}"]
    if not changes:
        return True
    print(f"Verification invalidated {stage}: input snapshot changed.", file=sys.stderr, flush=True)
    for change in changes[:20]:
        print(f"  {change}", file=sys.stderr, flush=True)
    if len(changes) > 20:
        print(f"  ... and {len(changes) - 20} further changes", file=sys.stderr, flush=True)
    print("Rerun verification on a stable source tree.", file=sys.stderr, flush=True)
    return False


def verification_checks(
    python: str,
    *,
    skip_build: bool = False,
    legacy_axiom_trace: bool = False,
) -> list[VerificationCheck]:
    checks: list[VerificationCheck] = [
        (
            "policy-keys",
            "Lightweight governance policy-key preflight",
            [python, "scripts/check_policy_integrity.py", "--keys-only"],
        ),
        (
            "physical-countermodels",
            "Structured technical physical-countermodel governance",
            [python, "scripts/technical_countermodel_governance.py"],
        ),
        (
            "sources",
            "Primary-source provenance",
            [python, "scripts/check_sources.py"],
        ),
        (
            "proof-trust",
            "Compiler-trust boundary",
            [python, "scripts/check_proof_trust.py"],
        ),
        ("policy", "Formalization policy", [python, "scripts/check_policy.py"]),
        (
            "foundation-clients",
            "Foundational, technical-framework, nonvacuity, and composition client coverage",
            [python, "scripts/check_foundation_clients.py"],
        ),
        (
            "html-sync",
            "Edition synchronization",
            [python, "scripts/sync_html_papers.py"],
        ),
        (
            "html-semantics",
            "Complete paper-edition semantics",
            [python, "scripts/check_html_papers.py", "--require-complete"],
        ),
    ]
    if not skip_build:
        checks.append(("build", "Lean library build", ["lake", "build", "PhysicsLogic"]))
    checks.append(
        (
            "paper-fidelity",
            "Independent paper-fidelity ledgers, routes, and countermodel boundaries",
            ["lake", "env", "lean", "scripts/CheckPaperFidelity.lean"],
        )
    )
    checks.append(
        (
            "foundation-reuse",
            "Elaborated foundation, technical-framework, nonvacuity, and composition reuse",
            ["lake", "env", "lean", "scripts/CheckFoundationReuse.lean"],
        )
    )
    checks.append(
        (
            "trusted-axioms",
            "Foundational proof-axiom audit",
            ["lake", "env", "lean", "scripts/CheckTrustedAxioms.lean"],
        )
    )
    checks.append(
        (
            "axiom-inventory",
            "Exhaustive production-axiom inventory",
            ["lake", "env", "lean", "scripts/CheckAxiomInventory.lean"],
        )
    )
    checks.append(
        (
            "downstream-reuse",
            "Independent downstream reuse",
            ["lake", "env", "lean", "scripts/CheckIndependentReuse.lean"],
        )
    )
    checks.append(
        (
            "external-consumer",
            "Source-only external Lake consumer and public-API proof audit",
            [python, "scripts/check_external_consumer.py"],
        )
    )
    checks.append(
        (
            "semantic-graph",
            "Lean-grounded semantic-review graph and version synchronization",
            [python, "scripts/build_semantic_graph.py", "--check"],
        )
    )
    checks.append(
        (
            "policy-integrity",
            "Exhaustive governance and semantic regression integrity",
            [python, "scripts/check_policy_integrity.py"],
        )
    )
    if legacy_axiom_trace:
        checks.append(
            (
                "legacy-axiom-trace",
                "Legacy declaration-by-declaration axiom trace",
                ["lake", "env", "lean", "scripts/CheckFormalLogic.lean"],
            )
        )
    return checks


def select_verification_checks(
    checks: list[VerificationCheck],
    *,
    selected_keys: list[str] | None = None,
    from_key: str | None = None,
    through_key: str | None = None,
) -> list[tuple[int, VerificationCheck]]:
    indexed = list(enumerate(checks, start=1))
    positions: dict[str, int] = {}
    for index, (key, _description, _command) in indexed:
        if key in positions:
            raise ValueError(f"duplicate verification-check identifier: {key}")
        positions[key] = index

    if selected_keys and (from_key is not None or through_key is not None):
        raise ValueError("--check cannot be combined with --from-check or --through-check")

    for key in (selected_keys or []) + [
        boundary for boundary in (from_key, through_key) if boundary is not None
    ]:
        if key not in positions:
            raise ValueError(f"unknown verification check: {key}")

    if selected_keys:
        selected = set(selected_keys)
        return [(index, check) for index, check in indexed if check[0] in selected]

    first = positions[from_key] if from_key is not None else 1
    last = positions[through_key] if through_key is not None else len(checks)
    if first > last:
        raise ValueError("--from-check must not come after --through-check")
    return [(index, check) for index, check in indexed if first <= index <= last]


def report_destination(path: Path, root: Path, reference_root: Path) -> Path:
    path = path.expanduser().absolute()
    if path.exists() or path.is_symlink():
        raise FileExistsError(f"verification report already exists: {path}")
    path = path.parent.resolve() / path.name
    for protected in (root.resolve(), reference_root.resolve()):
        if path.is_relative_to(protected):
            raise ValueError(f"verification report must be outside source and reference trees: {path}")
    if not path.parent.is_dir():
        raise FileNotFoundError(f"verification report directory does not exist: {path.parent}")
    return path


def write_verification_report(path: Path, report: dict) -> None:
    """Publish a complete JSON document atomically, without replacing any file."""
    descriptor, temporary = tempfile.mkstemp(prefix=".physicslogic-report-", dir=path.parent)
    published = False
    try:
        with os.fdopen(descriptor, "w", encoding="utf-8") as output:
            json.dump(report, output, ensure_ascii=True, indent=2, sort_keys=True)
            output.write("\n")
            output.flush()
            os.fsync(output.fileno())
        # Same-directory hard linking is atomic and fails if a destination was
        # created since preflight. Unlike replace(), it cannot clobber that file.
        os.link(temporary, path)
        published = True
    finally:
        try:
            os.unlink(temporary)
        except OSError as error:
            if not published:
                raise
            print(f"Warning: report published, but temporary-file cleanup failed: {temporary}: {error}",
                  file=sys.stderr, flush=True)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Run automated verification of the active PhysicsLogic production library."
    )
    parser.add_argument(
        "--skip-build",
        action="store_true",
        help="reuse existing Lean build artifacts instead of rebuilding the library",
    )
    parser.add_argument(
        "--full-axiom-audit",
        action="store_true",
        help="compatibility alias: exhaustive production-axiom coverage now runs by default",
    )
    parser.add_argument(
        "--legacy-axiom-trace",
        action="store_true",
        help="also print the slow legacy declaration-by-declaration proof-axiom trace",
    )
    parser.add_argument(
        "--list-checks",
        action="store_true",
        help="list stable verification-check identifiers without running them",
    )
    parser.add_argument(
        "--report",
        type=Path,
        metavar="PATH",
        help="write a new JSON result outside the source/reference trees; never overwrite",
    )
    parser.add_argument(
        "--check",
        action="append",
        metavar="IDENTIFIER",
        help="run one selected check; repeat to select multiple checks",
    )
    parser.add_argument(
        "--from-check",
        metavar="IDENTIFIER",
        help="resume at this stable check identifier, inclusive",
    )
    parser.add_argument(
        "--through-check",
        metavar="IDENTIFIER",
        help="stop after this stable check identifier, inclusive",
    )
    arguments = parser.parse_args()
    checks = verification_checks(
        sys.executable,
        skip_build=arguments.skip_build,
        legacy_axiom_trace=arguments.legacy_axiom_trace,
    )

    if arguments.list_checks:
        if arguments.check or arguments.from_check or arguments.through_check or arguments.report:
            parser.error("--list-checks cannot be combined with stage-selection options or --report")
        for index, (key, description, _command) in enumerate(checks, start=1):
            print(f"[{index}/{len(checks)}] {key}: {description}")
        return 0

    try:
        selected_checks = select_verification_checks(
            checks,
            selected_keys=arguments.check,
            from_key=arguments.from_check,
            through_key=arguments.through_check,
        )
    except ValueError as error:
        parser.error(str(error))

    started = time.monotonic()
    reference_root = Path(os.environ.get("PHYSICSLOGIC_REFERENCE_ROOT", ROOT / "references")).expanduser().resolve()
    environment = {**os.environ, "PHYSICSLOGIC_REFERENCE_ROOT": str(reference_root)}
    destination = None
    if arguments.report is not None:
        try:
            destination = report_destination(arguments.report, ROOT, reference_root)
        except (OSError, ValueError) as error:
            print(f"Cannot prepare verification report: {error}", file=sys.stderr, flush=True)
            return 2
    required_keys = [key for key, _description, _command in verification_checks(sys.executable)]
    report = {
        "schema_version": 2,
        "started_at_utc": datetime.now(timezone.utc).isoformat(),
        "repository": str(ROOT.resolve()),
        "reference_root": str(reference_root),
        "runtime": {"python": sys.version, "executable": sys.executable, "platform": sys.platform},
        "scope": {
            "required_standard_checks": required_keys,
            "selected_checks": [check[0] for _index, check in selected_checks],
            "build_reused": arguments.skip_build,
            "legacy_axiom_trace": arguments.legacy_axiom_trace,
        },
        "assurance": {
            "kind": "automated-check-results",
            "establishes_physical_fidelity": False,
            "establishes_human_semantic_review": False,
            "establishes_project_completion": False,
        },
        "input_snapshot": None,
        "snapshot_stable_at_observed_boundaries": False,
        "stages": [],
    }
    print(ASSURANCE_NOTICE, flush=True)

    def finish(status: str, code: int, detail: str | None = None) -> int:
        # Keep a child's signed signal returncode in its stage, but give the
        # runner a conventional shell exit status rather than sys.exit(-signal).
        if code < 0:
            code = 128 - code
        completed = [stage["key"] for stage in report["stages"] if stage["status"] == "passed"]
        report.update({
            "status": status,
            "exit_code": code,
            "finished_at_utc": datetime.now(timezone.utc).isoformat(),
            "elapsed_seconds": time.monotonic() - started,
            "completed_checks": completed,
            "complete_standard_suite": status == "passed" and not arguments.skip_build
                and report["snapshot_stable_at_observed_boundaries"]
                and all(key in completed for key in required_keys),
            "detail": detail,
        })
        if destination is not None:
            try:
                checked = report_destination(destination, ROOT, reference_root)
                write_verification_report(checked, report)
            except (OSError, ValueError) as error:
                print(f"Cannot publish verification report: {error}", file=sys.stderr, flush=True)
                return 2
            print(f"Verification report: {destination}", flush=True)
        return code

    try:
        snapshot = verification_snapshot(ROOT, reference_root)
    except (OSError, ValueError) as error:
        print(f"Cannot capture verification inputs: {error}", file=sys.stderr, flush=True)
        return finish("error", 2, str(error))
    digest = snapshot_digest(snapshot)
    report["input_snapshot"] = {"sha256": digest, "file_count": len(snapshot), "files": snapshot}
    report["snapshot_stable_at_observed_boundaries"] = True
    print(f"Input snapshot: sha256:{digest} ({len(snapshot)} files)", flush=True)
    print(f"Reference inputs: {reference_root}", flush=True)
    for index, (key, description, command) in selected_checks:
        if not verify_snapshot(snapshot, ROOT, reference_root, f"before {description}"):
            report["snapshot_stable_at_observed_boundaries"] = False
            return finish("invalidated", 2, f"inputs changed before {key}")
        print(f"[{index}/{len(checks)}] {description}", flush=True)
        stage = {"key": key, "index": index, "description": description,
                 "command": command, "status": "running", "returncode": None}
        report["stages"].append(stage)
        stage_started = time.monotonic()
        try:
            result = subprocess.run(command, cwd=ROOT, env=environment, check=False)
        except OSError as error:
            stage.update({"status": "error", "elapsed_seconds": time.monotonic() - stage_started})
            print(f"Cannot run verification check {key}: {error}", file=sys.stderr, flush=True)
            return finish("error", 2, str(error))
        stage.update({"returncode": result.returncode, "elapsed_seconds": time.monotonic() - stage_started})
        if not verify_snapshot(snapshot, ROOT, reference_root, f"after {description}"):
            stage["status"] = "invalidated"
            report["snapshot_stable_at_observed_boundaries"] = False
            return finish("invalidated", 2, f"inputs changed after {key}")
        if result.returncode:
            stage["status"] = "failed"
            print(
                f"Verification failed during: {description}",
                file=sys.stderr,
                flush=True,
            )
            return finish("failed", result.returncode, f"check failed: {key}")
        stage["status"] = "passed"
        print(f"Completed {key} in {stage['elapsed_seconds']:.1f}s.", flush=True)

    elapsed = time.monotonic() - started
    code = finish("passed", 0)
    if code:
        return code
    print(f"Input snapshot unchanged at every stage boundary: sha256:{digest}")
    if len(selected_checks) == len(checks):
        print(f"All {len(checks)} verification checks passed in {elapsed:.1f}s.")
    else:
        print(
            f"All {len(selected_checks)} selected verification checks passed "
            f"in {elapsed:.1f}s."
        )
    if arguments.skip_build:
        print("Library build reused: this is not a fresh complete-suite verification.")
    print(ASSURANCE_NOTICE)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
