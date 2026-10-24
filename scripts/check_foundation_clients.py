#!/usr/bin/env python3
"""Require every foundational module to have actual downstream physics users."""

from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[1]
FRAMEWORK_ROOT = ROOT / "PhysicsLogic" / "Framework"
PAPER_ROOT = ROOT / "PhysicsLogic" / "Papers"
SOURCE_PORTFOLIO_PATH = ROOT / "scripts" / "paper_source_portfolios.json"
FOUNDATION_ROOTS = (
    ROOT / "PhysicsLogic" / "Philosophy",
    ROOT / "PhysicsLogic" / "Paradigm",
)
CLIENT_ROOTS = (
    FRAMEWORK_ROOT,
    PAPER_ROOT,
)
IMPORT = re.compile(
    r"(?m)^\s*import\s+"
    r"(PhysicsLogic\.(?:Philosophy|Paradigm)\.[A-Za-z0-9_.]+)\s*$"
)
FRAMEWORK_IMPORT = re.compile(
    r"(?m)^\s*import\s+"
    r"(PhysicsLogic\.Framework\.[A-Za-z0-9_.]+)\s*$"
)
SEMANTIC_DECLARATION = re.compile(r"(?m)^(?:structure|def|theorem)\s+")
NONVACUOUS_DECLARATION = re.compile(
    r"(?m)^\s*(?:(?:private|noncomputable)\s+)*def\s+"
    r"(?:[A-Za-z0-9_]+\.)*(Nonvacuous[A-Za-z0-9_]*)\b"
)
NONVACUOUS_REFERENCE = re.compile(r"\b(Nonvacuous[A-Za-z0-9_]*)\b")


def client_files() -> list[Path]:
    frameworks = list(CLIENT_ROOTS[0].rglob("*.lean"))
    papers = list(CLIENT_ROOTS[1].glob("*.lean"))
    return sorted([*frameworks, *papers])


def main() -> int:
    foundation_files = sorted(
        path for root in FOUNDATION_ROOTS for path in root.rglob("*.lean")
    )
    framework_files = sorted(FRAMEWORK_ROOT.rglob("*.lean"))
    paper_files = sorted(PAPER_ROOT.glob("*.lean"))
    failures: list[str] = []
    try:
        source_portfolio = json.loads(SOURCE_PORTFOLIO_PATH.read_text())
    except (OSError, json.JSONDecodeError) as error:
        print(
            f"PhysicsLogic foundational-client check failed: "
            f"cannot load {SOURCE_PORTFOLIO_PATH}: {error}",
            file=sys.stderr,
        )
        return 1

    families = source_portfolio.get("families")
    specialized_scopes = source_portfolio.get("singleFamilyFoundationScopes")
    three_family_requirements = source_portfolio.get("threeFamilyFoundationRequirements")
    if (
        not isinstance(families, dict)
        or not isinstance(specialized_scopes, dict)
        or not isinstance(three_family_requirements, dict)
    ):
        print(
            "PhysicsLogic foundational-client check failed: source portfolios "
            "must define object-valued families, single-family scopes, and "
            "three-family requirements",
            file=sys.stderr,
        )
        return 1

    paper_families: dict[str, str] = {}
    for family, paper_names in families.items():
        if not isinstance(family, str) or not family:
            failures.append("source portfolio contains an unnamed physics family")
            continue
        if not isinstance(paper_names, list) or not paper_names:
            failures.append(f"{family}: source family has no primary papers")
            continue
        for paper_name in paper_names:
            if not isinstance(paper_name, str) or not paper_name:
                failures.append(f"{family}: source family has an invalid paper name")
                continue
            if paper_name in paper_families:
                failures.append(
                    f"{paper_name}: primary paper belongs to both "
                    f"{paper_families[paper_name]} and {family}"
                )
            paper_families[paper_name] = family

    active_papers = {path.stem for path in paper_files}
    unclassified_papers = sorted(active_papers - paper_families.keys())
    inactive_portfolio_papers = sorted(paper_families.keys() - active_papers)
    if unclassified_papers:
        failures.append(
            f"primary-paper source portfolio leaves papers unclassified: "
            f"{unclassified_papers}"
        )
    if inactive_portfolio_papers:
        failures.append(
            f"primary-paper source portfolio names inactive papers: "
            f"{inactive_portfolio_papers}"
        )

    for paper_name in active_papers:
        for certificate in ("SourceMap", "Fidelity"):
            if not (PAPER_ROOT / paper_name / f"{certificate}.lean").is_file():
                failures.append(
                    f"{paper_name}: source portfolio requires its independent "
                    f"{certificate} certificate"
                )

    framework_nonvacuous_names = {
        ".".join(path.relative_to(ROOT).with_suffix("").parts):
            set(NONVACUOUS_DECLARATION.findall(path.read_text()))
        for path in framework_files
    }

    clients: Counter[str] = Counter()
    direct_foundation_papers: dict[str, set[str]] = defaultdict(set)
    framework_foundation_imports: dict[str, set[str]] = {}
    for path in client_files():
        imports = set(IMPORT.findall(path.read_text()))
        clients.update(imports)
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        if path.parent == PAPER_ROOT:
            for foundation in imports:
                direct_foundation_papers[foundation].add(path.stem)
        elif path.is_relative_to(FRAMEWORK_ROOT):
            framework_foundation_imports[module] = imports

    framework_clients: Counter[str] = Counter()
    framework_nonvacuous_clients: Counter[str] = Counter()
    foundation_paper_clients: dict[str, set[str]] = defaultdict(set)
    for foundation, papers in direct_foundation_papers.items():
        foundation_paper_clients[foundation].update(papers)

    for path in paper_files:
        source = path.read_text()
        imported = set(FRAMEWORK_IMPORT.findall(source))
        framework_clients.update(imported)
        referenced = set(NONVACUOUS_REFERENCE.findall(source))
        framework_nonvacuous_clients.update(
            module for module in imported
            if framework_nonvacuous_names.get(module, set()) & referenced
        )
        for module in imported:
            for foundation in framework_foundation_imports.get(module, set()):
                foundation_paper_clients[foundation].add(path.stem)

    framework_modules = {
        ".".join(path.relative_to(ROOT).with_suffix("").parts)
        for path in framework_files
    }
    framework_composition_edges: set[tuple[str, str]] = set()
    framework_composition_nonvacuous_edges: set[tuple[str, str]] = set()
    foundation_modules = {
        ".".join(path.relative_to(ROOT).with_suffix("").parts)
        for path in foundation_files
    }
    for module, scope in specialized_scopes.items():
        if module not in foundation_modules:
            failures.append(
                f"{module}: single-family source scope names an inactive foundation"
            )
        elif not module.startswith("PhysicsLogic.Paradigm."):
            failures.append(
                f"{module}: domain-neutral philosophy cannot have a "
                "single-family source scope"
            )
        if not isinstance(scope, str) or not scope.strip():
            failures.append(f"{module}: single-family source scope has no reason")
    for module, reason in three_family_requirements.items():
        if module not in foundation_modules:
            failures.append(
                f"{module}: three-family requirement names an inactive foundation"
            )
        if module in specialized_scopes:
            failures.append(
                f"{module}: a specialized single-family foundation cannot "
                "also require three independent families"
            )
        if not isinstance(reason, str) or not reason.strip():
            failures.append(f"{module}: three-family requirement has no reason")

    grounded_foundation_dependencies = 0
    cross_domain_foundations = 0
    specialized_foundations = 0

    for path in foundation_files:
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        if (
            module.startswith("PhysicsLogic.Philosophy.")
            and module not in three_family_requirements
        ):
            failures.append(
                f"{module}: every domain-neutral philosophy module requires "
                "at least three independently grounded physics families"
            )
        if not SEMANTIC_DECLARATION.search(path.read_text()):
            failures.append(f"{module}: no formal semantic declarations")
        uses = clients[module]
        if uses == 0:
            failures.append(
                f"{module}: no direct technical-framework or primary-paper client"
            )
        elif uses == 1:
            failures.append(
                f"{module}: only one direct technical-framework or "
                "primary-paper client"
            )

        grounded_papers = foundation_paper_clients[module]
        grounded_foundation_dependencies += len(grounded_papers)
        grounded_families = {
            paper_families[paper]
            for paper in grounded_papers
            if paper in paper_families
        }
        if len(grounded_papers) < 2:
            failures.append(
                f"{module}: only {len(grounded_papers)} independently "
                "source-grounded primary-paper clients"
            )
        elif module in specialized_scopes:
            specialized_foundations += 1
            if len(grounded_families) != 1:
                failures.append(
                    f"{module}: declared single-family scope is stale or "
                    f"ungrounded ({sorted(grounded_families)})"
                )
        else:
            cross_domain_foundations += 1
            if len(grounded_families) < 2:
                failures.append(
                    f"{module}: generic foundation has only "
                    f"{len(grounded_families)} independently grounded "
                    f"physics families ({sorted(grounded_families)})"
                )
            elif module in three_family_requirements and len(grounded_families) < 3:
                failures.append(
                    f"{module}: reviewed domain-neutral foundation requires "
                    f"at least three independent physics families, found "
                    f"{sorted(grounded_families)}"
                )
            elif (
                module.startswith("PhysicsLogic.Paradigm.")
                and len(grounded_families) >= 3
                and module not in three_family_requirements
            ):
                failures.append(
                    f"{module}: a domain-neutral paradigm with at least three "
                    "independently grounded physics families requires an "
                    "explicitly reviewed three-family source registration"
                )
            elif grounded_families.issubset(
                {"particle-quantum-field-theory", "string-holography"}
            ):
                failures.append(
                    f"{module}: generic foundation has no primary-paper "
                    "validation outside high-energy theory"
                )

    for path in framework_files:
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        source = path.read_text()
        if not SEMANTIC_DECLARATION.search(source):
            failures.append(f"{module}: no formal technical-framework declarations")
        if not NONVACUOUS_DECLARATION.search(source):
            failures.append(
                f"{module}: no explicit nonvacuous physical-result proposition"
            )
        uses = framework_clients[module]
        if uses < 2:
            failures.append(
                f"{module}: only {uses} direct independent primary-paper clients"
            )
        nonvacuous_uses = framework_nonvacuous_clients[module]
        if nonvacuous_uses < 2:
            failures.append(
                f"{module}: only {nonvacuous_uses} direct independent "
                "primary-paper clients consume its nonvacuous physical result"
            )
        for child in set(FRAMEWORK_IMPORT.findall(source)):
            if child not in framework_modules:
                failures.append(f"{module}: imports inactive technical framework {child}")
            elif child == module:
                failures.append(f"{module}: imports itself as a technical framework")
            else:
                framework_composition_edges.add((module, child))
                referenced = set(NONVACUOUS_REFERENCE.findall(source))
                if framework_nonvacuous_names[child] & referenced:
                    framework_composition_nonvacuous_edges.add((module, child))
                else:
                    failures.append(
                        f"{module}: composes {child} without consuming its "
                        "nonvacuous physical-result proposition"
                    )

    if not framework_composition_edges:
        failures.append("no active technical-framework composition edges")

    if failures:
        print("PhysicsLogic foundational-client check failed:", file=sys.stderr)
        for failure in failures:
            print(f"- {failure}", file=sys.stderr)
        return 1

    print(
        "Foundational-client coverage passed: "
        f"{len(foundation_files)} philosophy/paradigm modules have "
        "at least two direct downstream physics clients."
    )
    print(
        "Primary-source foundation portfolios passed: "
        f"{len(families)} physics families classify {len(paper_families)} "
        f"primary papers with formal source and fidelity ledgers; {cross_domain_foundations} generic "
        "foundations have registered primary-paper clients in multiple "
        f"families, {len(three_family_requirements)} registered "
        "foundations require at least three registered physics families, "
        f"{specialized_foundations} paradigm foundations retain "
        f"declared physical scopes, and {grounded_foundation_dependencies} "
        "foundation-to-primary-paper dependencies are checked against source registrations."
    )
    print(
        "Technical-framework client coverage passed: "
        f"{len(framework_files)} shared frameworks have at least two "
        "direct independent primary-paper clients."
    )
    print(
        "Technical-framework nonvacuity coverage passed: "
        f"{len(framework_files)} shared frameworks expose explicit "
        "nonvacuous physical-result propositions."
    )
    print(
        "Technical-framework paper nonvacuity coverage passed: "
        f"{len(framework_files)} shared frameworks have at least two "
        "direct independent primary-paper clients consuming their physical "
        f"results ({sum(framework_nonvacuous_clients.values())} dependencies)."
    )
    print(
        "Technical-framework composition coverage passed: "
        f"{len(framework_composition_edges)} active framework-to-framework edges."
    )
    print(
        "Technical-framework composition nonvacuity coverage passed: "
        f"{len(framework_composition_nonvacuous_edges)} active "
        "framework-to-framework edges consume child physical results."
    )
    print("This automated coverage audit does not establish physical fidelity or human semantic review.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
