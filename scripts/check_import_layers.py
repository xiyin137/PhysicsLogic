#!/usr/bin/env python3
"""Check production import layers using Lean's real header parser."""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
import sys
from typing import Mapping

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_proof_trust import paper_module_role, production_lean_files

ROOT = Path(__file__).resolve().parents[1]
PARSER = Path(__file__).with_name("ReadLeanImports.lean")
Module = tuple[str, ...]


@dataclass(frozen=True)
class ParsedImports:
    modules: tuple[Module, ...]
    names: tuple[str, ...]
    errors: tuple[str, ...]


# Batch misses, but key individual entries by exact source contents.
_PARSE_CACHE: dict[str, ParsedImports] = {}


def parse_import_sources(sources: tuple[str, ...]) -> tuple[ParsedImports, ...]:
    missing = tuple(dict.fromkeys(source for source in sources if source not in _PARSE_CACHE))
    if missing:
        environment = os.environ.copy()
        for name in ("LEAN_PATH", "LEAN_SRC_PATH"):
            environment.pop(name, None)
        result = subprocess.run(
            ["lean", "--run", str(PARSER)],
            cwd=ROOT, env=environment, input=json.dumps(missing),
            text=True, capture_output=True, check=False,
        )
        if result.returncode:
            raise ValueError(
                f"Lean import parser failed ({result.returncode}): "
                f"{result.stderr.strip()} {result.stdout.strip()}"
            )
        try:
            records = json.loads(result.stdout)
            if not isinstance(records, list) or len(records) != len(missing):
                raise ValueError("wrong result count")
            parsed = []
            for record in records:
                if not isinstance(record, dict) or set(record) != {"modules", "names", "errors"}:
                    raise ValueError("invalid import record")
                modules, names, errors = record["modules"], record["names"], record["errors"]
                if not isinstance(modules, list) or any(
                    not isinstance(module, list) or not module or
                    any(not isinstance(part, str) or not part for part in module)
                    for module in modules
                ):
                    raise ValueError("invalid module name components")
                if not isinstance(names, list) or len(names) != len(modules) or any(
                    not isinstance(name, str) or not name for name in names
                ):
                    raise ValueError("invalid rendered module names")
                if not isinstance(errors, list) or any(not isinstance(error, str) for error in errors):
                    raise ValueError("invalid parser errors")
                parsed.append(ParsedImports(tuple(tuple(module) for module in modules), tuple(names), tuple(errors)))
        except (ValueError, TypeError) as error:
            raise ValueError(f"Invalid Lean import parser response: {error}") from error
        _PARSE_CACHE.update(zip(missing, parsed, strict=True))
    return tuple(_PARSE_CACHE[source] for source in sources)


def physicslogic_imports(source: str) -> list[str]:
    parsed = parse_import_sources((source,))[0]
    if parsed.errors:
        raise ValueError("Invalid Lean import header: " + "; ".join(parsed.errors))
    return [name for module, name in zip(parsed.modules, parsed.names, strict=True) if module[0] == "PhysicsLogic"]


def module_name(root: Path, path: Path) -> Module:
    return path.relative_to(root).with_suffix("").parts


def module_role(root: Path, module: Module) -> str:
    if module in {("PhysicsLogic",), ("PhysicsLogic", "Papers")}:
        return "aggregate"
    if len(module) >= 2 and module[:2] == ("PhysicsLogic", "Logic"):
        return "provenance"
    path = root.joinpath(*module[:-1], module[-1] + ".lean")
    paper_role = paper_module_role(path, root=root)
    if paper_role == "semantic":
        return "paper"
    if paper_role is not None:
        return "auxiliary"
    if len(module) >= 2 and module[0] == "PhysicsLogic":
        if module[1] in {"Philosophy", "Paradigm", "Framework"}:
            return module[1].lower()
    return "other"


ALLOWED_PROJECT_LAYERS = {
    "philosophy": frozenset({"philosophy"}),
    "paradigm": frozenset({"philosophy", "paradigm"}),
    "framework": frozenset({"philosophy", "paradigm", "framework"}),
    "paper": frozenset({"philosophy", "paradigm", "framework", "paper", "other"}),
    "other": frozenset({"philosophy", "paradigm", "framework", "paper", "other"}),
}


def import_graph_errors(root: Path, parsed: Mapping[Path, ParsedImports]) -> list[str]:
    discovered = {module_name(root, path) for path in parsed}
    graph: dict[Module, tuple[Module, ...]] = {}
    rendered: dict[Module, str] = {}
    errors: list[str] = []
    for path, header in parsed.items():
        dependencies = []
        for module, name in zip(header.modules, header.names, strict=True):
            rendered[module] = name
            if any(part in {".", ".."} or "/" in part or "\\" in part for part in module):
                errors.append(f"{path.relative_to(root)}: noncanonical import path {name}")
                continue
            if module[0].casefold() == "physicslogic" and module[0] != "PhysicsLogic":
                errors.append(f"{path.relative_to(root)}: noncanonical project import {name}")
                continue
            if module[0] != "PhysicsLogic":
                continue
            if module not in discovered:
                errors.append(f"{path.relative_to(root)}: noncanonical or missing project import {name}")
            dependencies.append(module)
        graph[module_name(root, path)] = tuple(dependencies)
    roles = {module: module_role(root, module) for module in graph}
    for path, header in parsed.items():
        relative = path.relative_to(root)
        errors.extend(f"{relative}: invalid Lean import header: {error.strip()}" for error in header.errors)
        source = module_name(root, path)
        source_role = roles[source]
        allowed = ALLOWED_PROJECT_LAYERS.get(source_role)
        if allowed is None:
            continue
        pending = deque((target, (source, target)) for target in graph[source])
        seen: set[Module] = set()
        while pending:
            target, route = pending.popleft()
            if target in seen:
                continue
            seen.add(target)
            target_role = roles.get(target) or module_role(root, target)
            if target_role not in allowed:
                chain = " -> ".join(rendered.get(module, ".".join(module)) for module in route)
                if source_role == "paper" and target_role in {"provenance", "auxiliary"}:
                    diagnostic = "primary formal logic imports the source-map layer (including coverage/fidelity)"
                else:
                    diagnostic = f"{source_role} imports forbidden {target_role} layer"
                errors.append(f"{relative}: {diagnostic} via {chain}")
                continue
            pending.extend((child, (*route, child)) for child in graph.get(target, ()))
    return errors


def production_import_errors(root: Path, sources: Mapping[Path, str]) -> list[str]:
    paths = tuple(sources)
    try:
        parsed = parse_import_sources(tuple(sources[path] for path in paths))
    except (OSError, ValueError) as error:
        return [f"production import analysis failed: {error}"]
    return import_graph_errors(root, dict(zip(paths, parsed, strict=True)))


def main() -> int:
    files = production_lean_files(ROOT)
    errors = production_import_errors(ROOT, {path: path.read_text() for path in files})
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print(f"Production import layers passed: {len(files)} recursively discovered Lean files, compiler-parsed headers, and transitive layer boundaries.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
