"""Extract complete paper meaning inventories from the built Lean environment.

The inventory is conservative: generated declarations and unused local definitions
remain visible. Its size is not a count of independent physical assumptions.
Fresh Lean extraction is the default; the optional cache is never the default
evidence used by synchronization checks.
"""

from __future__ import annotations

from copy import deepcopy
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
import os
import platform
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "PHYSICSLOGIC_SEMANTIC_INVENTORY|"


def paper_semantic_modules(stem: str, *, root: Path = ROOT) -> list[str]:
    """Include every semantic helper file, including helpers not imported by main."""
    if not stem.isidentifier():
        raise ValueError(f"Invalid paper module stem: {stem!r}")
    main = root / "PhysicsLogic" / "Papers" / f"{stem}.lean"
    if not main.is_file():
        raise ValueError(f"Missing main paper source: {main}")
    files = [main, *sorted(main.with_suffix("").rglob("*.lean"))]
    return [".".join(path.relative_to(root).with_suffix("").parts) for path in files]


def inventory_source_snapshot(root: Path = ROOT) -> str:
    files = [*sorted((root / "PhysicsLogic").rglob("*.lean")), root / "PhysicsLogic.lean",
             *(root / name for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                                        "scripts/InspectMeaning.lean", "scripts/companion_inventory.py"))]
    records = [(path.relative_to(root).as_posix(), sha256(path.read_bytes()).hexdigest())
               for path in files if path.is_file()]
    return sha256(json.dumps(records, separators=(",", ":")).encode()).hexdigest()


def _named(items: list[dict], label: str) -> dict[str, dict]:
    result = {}
    for item in items:
        name = item.get("name")
        if not isinstance(name, str) or not name or name in result:
            raise ValueError(f"Invalid or duplicate {label}: {name!r}")
        result[name] = item
    return result


def validate_inventory(report: dict) -> None:
    if report.get("schemaVersion") != 1 or report.get("humanSemanticApproval") is not False:
        raise ValueError("Invalid inventory schema or purported human approval")
    if report.get("externalDefinitionsExpanded") is not False:
        raise ValueError("External definition bodies must remain explicit boundaries")
    nodes = _named(report["nodes"], "inventory declaration")
    external = _named(report["externalNodes"], "external boundary")
    if nodes.keys() & external.keys():
        raise ValueError("Inventory declaration is also an external boundary")
    roots = report.get("roots")
    if not roots or roots != sorted(set(roots)) or set(roots) - nodes.keys():
        raise ValueError("Missing, duplicate, or unresolved inventory roots")
    declarations = {**nodes, **external}
    for node in nodes.values():
        dependencies = node.get("dependencies")
        if not isinstance(dependencies, list) or dependencies != sorted(set(dependencies)):
            raise ValueError(f"Invalid meaning dependencies: {node['name']}")
        if set(dependencies) - declarations.keys():
            raise ValueError(f"Unresolved meaning dependency: {node['name']}")
        if node.get("proofReferences"):
            raise ValueError(f"Proof references entered meaning inventory: {node['name']}")
        if node.get("proofValued") and ("body" in node or "explicitBody" in node):
            raise ValueError(f"Proof body entered meaning inventory: {node['name']}")
        if node.get("proofValued") and not isinstance(node.get("statement"), dict):
            raise ValueError(f"Missing theorem assumptions: {node['name']}")
        for field in node.get("fields", []):
            if field["name"] not in dependencies:
                raise ValueError(f"Missing structure field dependency: {field['name']}")
            if field["type"] != declarations[field["name"]]["type"]:
                raise ValueError(f"Structure field differs from projection: {field['name']}")
        for parent in node.get("parents", []):
            if {parent["structure"], parent["projection"]} - set(dependencies):
                raise ValueError(f"Missing inherited restriction: {node['name']}")
    reached, pending = set(), list(roots)
    while pending:
        name = pending.pop()
        if name in reached:
            continue
        reached.add(name)
        if name in nodes:
            pending.extend(nodes[name]["dependencies"])
    if reached != declarations.keys():
        raise ValueError("Inventory contains declarations outside its complete meaning closure")
    modules = report.get("modules")
    if modules is not None:
        owned = {name for name, node in nodes.items() if node["module"] in modules}
        if owned != set(roots):
            raise ValueError("Owned declarations do not match the discovered root census")


def inventory_from_review(report: dict) -> dict:
    """Union every selected review root's meaning closure, excluding proof-only nodes."""
    roots = sorted({item["root"] for item in report["roots"]})
    selected = set().union(*(set(item["declarations"]) for item in report["roots"]))
    boundaries = set().union(*(set(item["externalBoundaries"]) for item in report["roots"]))
    nodes = [deepcopy(node) for node in report["nodes"] if node["name"] in selected]
    for node in nodes:
        node["proofReferences"] = []
    result = {
        "schemaVersion": 1, "module": report["module"], "roots": roots,
        "scope": "Every selected argument on this review page and the union of its complete project meaning dependencies. Proof bodies are excluded; external declaration bodies remain unexpanded. This page does not cover every argument in the original paper.",
        "humanSemanticApproval": False, "externalDefinitionsExpanded": False,
        "nodes": sorted(nodes, key=lambda node: node["name"]),
        "externalNodes": sorted((deepcopy(node) for node in report["externalNodes"]
                                  if node["name"] in boundaries), key=lambda node: node["name"]),
    }
    if "sourceSnapshot" in report:
        result["sourceSnapshot"] = report["sourceSnapshot"]
    if "moduleSources" in report:
        result["moduleSources"] = deepcopy(report["moduleSources"])
    validate_inventory(result)
    return result



def _native_inventory_executable(root: Path) -> Path:
    """Compile the pinned Lean exporter using its bundled native C toolchain.

    Native and interpreted exports are byte-identical for the same imported
    environment. The native executable reduces memory use, making bounded
    concurrent per-paper extraction practical. Generated C and executables are
    disposable local build artifacts, never repository sources.
    """
    signature = {
        "exporter": sha256((root / "scripts/InspectMeaning.lean").read_bytes()).hexdigest(),
        "toolchain": (root / "lean-toolchain").read_text(),
        "platform": platform.system(), "machine": platform.machine(),
        "flags": "-O3 -rdynamic" if os.name != "nt" else "-O3 -leanshared",
    }
    key = sha256(json.dumps(signature, sort_keys=True).encode()).hexdigest()
    directory = root / ".lake" / "companion-inventories" / "native" / key
    binary = directory / ("inspect-meaning.exe" if os.name == "nt" else "inspect-meaning")
    if binary.is_file():
        return binary
    directory.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="build-", dir=directory) as temporary:
        generated = Path(temporary) / "InspectMeaning.c"
        output = Path(temporary) / binary.name
        commands = [
            ["lake", "env", "lean", "-c", str(generated), "scripts/InspectMeaning.lean"],
            ["lake", "env", "leanc", "-O3", *( ["-rdynamic"] if os.name != "nt" else ["-leanshared"] ),
             "-o", str(output), str(generated)],
        ]
        for command in commands:
            result = subprocess.run(command, cwd=root, text=True, capture_output=True)
            if result.returncode:
                raise ValueError("Native Lean inventory build failed:\n" + result.stdout + result.stderr)
        output.replace(binary)
    return binary


def _inventory_jobs() -> int:
    value = os.environ.get("PHYSICSLOGIC_INVENTORY_JOBS", "2")
    try:
        count = int(value)
    except ValueError as error:
        raise ValueError("PHYSICSLOGIC_INVENTORY_JOBS must be an integer from 1 to 32") from error
    if not 1 <= count <= 32:
        raise ValueError("PHYSICSLOGIC_INVENTORY_JOBS must be an integer from 1 to 32")
    return count


def _extract_paper(stem: str, modules: list[str], root: Path, binary: Path,
                   snapshot: str) -> dict:
    # A paper always has its own import environment, independently of which other
    # pages were requested. This keeps readable qualification and extraction stable
    # between a single-page update and a complete census.
    result = subprocess.run(["lake", "env", str(binary), "--inventory-batch", *modules],
                            cwd=root, text=True, capture_output=True)
    records = [line[len(PREFIX):] for line in result.stdout.splitlines()
               if line.startswith(PREFIX)]
    if result.returncode or len(records) != 1:
        raise ValueError(f"Lean inventory extraction failed for {stem} ({result.returncode}):\n"
                         + result.stdout[-12000:] + result.stderr[-12000:])
    report = json.loads(records[0])
    if report["module"] != "PhysicsLogic.Papers." + stem or report["modules"] != sorted(modules):
        raise ValueError(f"Incomplete or unexpected semantic module inventory: {stem}")
    report["paper"] = stem
    report["sourceSnapshot"] = snapshot
    validate_inventory(report)
    return report


def load_paper_inventories(stems: list[str], *, root: Path = ROOT, fresh: bool = True,
                          build: bool = True) -> dict[str, dict]:
    """Freshly build and extract a complete inventory for every requested paper.

    ``fresh=False`` is an explicit development optimization keyed to all production
    Lean sources, the exporter/helper, dependency lock, and toolchain. Checks should
    retain the default fresh extraction.
    """
    root = root.resolve()
    if not stems or len(stems) != len(set(stems)):
        raise ValueError("Expected a nonempty, duplicate-free paper list")
    modules = {stem: paper_semantic_modules(stem, root=root) for stem in sorted(stems)}
    snapshot = inventory_source_snapshot(root)
    cache = root / ".lake" / "companion-inventories" / snapshot
    results = {}
    if not fresh:
        for stem in modules:
            path = cache / f"{stem}.json"
            if path.is_file():
                report = json.loads(path.read_text())
                if report.get("sourceSnapshot") != snapshot:
                    raise ValueError(f"Invalid cached inventory fingerprint: {stem}")
                validate_inventory(report)
                results[stem] = report
    missing = [stem for stem in modules if stem not in results]
    if missing:
        selected_modules = [module for stem in missing for module in modules[stem]]
        if build:
            subprocess.run(["lake", "--log-level=error", "build", *selected_modules], cwd=root, check=True,
                           stdout=sys.stderr, stderr=sys.stderr)
        binary = _native_inventory_executable(root)
        jobs = min(_inventory_jobs(), len(missing))
        print(f"Extracting {len(missing)} paper inventories with {jobs} native workers.", file=sys.stderr)
        with ThreadPoolExecutor(max_workers=jobs) as executor:
            pending = {executor.submit(_extract_paper, stem, modules[stem], root, binary, snapshot): stem
                       for stem in missing}
            try:
                for future in as_completed(pending):
                    stem = pending[future]
                    report = future.result()
                    results[stem] = report
                    print(f"Extracted {stem}: {len(report['roots'])} local declarations, "
                          f"{len(report['nodes'])} total meaning declarations.", file=sys.stderr)
            except BaseException:
                for future in pending:
                    future.cancel()
                raise
        if inventory_source_snapshot(root) != snapshot:
            raise ValueError("Source inputs changed during inventory extraction")
        cache.mkdir(parents=True, exist_ok=True)
        for stem in missing:
            path = cache / f"{stem}.json"
            temporary = path.with_suffix(".tmp")
            temporary.write_text(json.dumps(results[stem], ensure_ascii=False, separators=(",", ":")) + "\n")
            temporary.replace(path)
    return {stem: results[stem] for stem in sorted(stems)}


def load_paper_inventory(stem: str, *, root: Path = ROOT, fresh: bool = True,
                         build: bool = True) -> dict:
    return load_paper_inventories([stem], root=root, fresh=fresh, build=build)[stem]
