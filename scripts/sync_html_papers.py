#!/usr/bin/env python3
"""Synchronize readable paper editions with their checked Lean formalizations."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from html import escape
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from paper_route_details import load_elaborated_routes, synchronize_route_details
from paper_semantic_ledger import remove_legacy_semantic_updates, synchronize_semantic_lists

from check_html_papers import (
    ARCHITECTURE_BOUNDARY_PATTERN,
    ARCHITECTURE_CLAIM_PATTERN,
    ARCHITECTURE_COVERAGE_THEOREM_PATTERN,
    ARCHITECTURE_PRIMARY_THEOREM_PATTERN,
    ARCHITECTURE_ROUTE_PATTERN,
    ARCHITECTURE_SOURCE_MAP_THEOREM_PATTERN,
    ARCHITECTURE_STEP_PATTERN,
    ARCHITECTURE_VALUE_PATTERN,
    CATALOG_PATH,
    EDITIONS_ROOT,
    EditionParser,
    SEMANTIC_HEADING_FIELDS,
    SEMANTIC_HEADING_PATTERN,
    active_papers,
    ambiguous_inventory_scope_errors,
    identifier_occurs,
    paper_semantic_inventory,
    required_semantic_identifiers,
    source_paths,
)


DOCUMENTED_DECLARATION = re.compile(
    r"/--(?P<documentation>[\s\S]*?)-/\s*"
    r"(?:set_option[^\n]*\n)*"
    r"(?P<kind>theorem|def|structure|inductive|abbrev)\s+"
    r"(?P<name>[A-Za-z_][A-Za-z_0-9]*)",
    re.MULTILINE,
)
MODULE_COMMENT = re.compile(r"/-!(?P<comment>[\s\S]*?)-/")
ROUTE_DEFINITION = re.compile(
    r"(?ms)^def\s+(?P<name>[A-Za-z_][A-Za-z_0-9]*Route)\b"
    r"(?P<body>.*?)(?=^def\s+|^theorem\s+|^end\b|\Z)"
)
ROUTE_LIST = re.compile(r"\.([A-Za-z_][A-Za-z_0-9]*)")


@dataclass(frozen=True)
class Route:
    identifier: str
    kind: str
    predecessors: tuple[str, ...]
    outputs: tuple[str, ...]


def normalized_comment(comment: str) -> str:
    lines = [line.strip() for line in comment.strip().splitlines()]
    return " ".join(line for line in lines if line and not line.startswith("#"))


def title_and_abstract(source: str, stem: str) -> tuple[str, list[str]]:
    match = MODULE_COMMENT.search(source)
    if match is None:
        return stem, []
    lines = match.group("comment").strip().splitlines()
    headings = [line.lstrip("# ").strip() for line in lines if line.startswith("#")]
    title = headings[0] if headings else stem
    paragraphs = re.split(r"\n\s*\n", "\n".join(lines[1:]))
    return title, [normalized_comment(paragraph) for paragraph in paragraphs if paragraph.strip()]


def documented_declarations(source: str) -> list[tuple[str, str, str]]:
    declarations = []
    for match in DOCUMENTED_DECLARATION.finditer(source):
        documentation = normalized_comment(match.group("documentation"))
        if documentation:
            declarations.append(
                (match.group("kind"), match.group("name"), documentation)
            )
    return declarations


def route_field(body: str, name: str) -> tuple[str, ...]:
    match = re.search(rf"\b{name}\s*:=\s*\[(.*?)\]", body, re.DOTALL)
    return tuple(ROUTE_LIST.findall(match.group(1))) if match else ()


def paper_routes(source_map: str) -> list[Route]:
    routes = []
    for match in ROUTE_DEFINITION.finditer(source_map):
        body = match.group("body")
        identifier = re.search(r"\bid\s*:=\s*\.([A-Za-z_][A-Za-z_0-9]*)", body)
        kind = re.search(r"\bkind\s*:=\s*\.([A-Za-z_][A-Za-z_0-9]*)", body)
        if identifier is None or kind is None:
            continue
        routes.append(
            Route(
                identifier=identifier.group(1),
                kind=kind.group(1),
                predecessors=route_field(body, "dependsOn"),
                outputs=route_field(body, "outputs"),
            )
        )
    return routes


def code_list(names: list[str] | tuple[str, ...]) -> str:
    if not names:
        return "none"
    return ", ".join(f"<code>{escape(name)}</code>" for name in names)


def source_work(source_map: str) -> str:
    work = re.search(r"\bwork\s*:=\s*\"([^\"]+)\"", source_map)
    return work.group(1) if work else "Original source recorded by the Lean source map"


def formal_ledger(stem: str) -> str:
    groups = required_semantic_identifiers(stem)
    labels = {
        "primary theorems": "Checked paper-local theorems",
        "coverage theorems": "Checked route-realization theorems",
        "source-map theorems": "Checked source-map theorems",
        "Atom": "Semantic atoms",
        "ClaimId": "Source claims",
        "StepId": "Source-ordered inference steps",
        "RouteId": "Independent argument routes",
        "RouteKind": "Argument-route classifications",
    }
    entries = []
    for group, names in groups.items():
        if names:
            entries.append(
                f"        <p><strong>{labels[group]}:</strong> {code_list(names)}.</p>"
            )
    return "\n".join(entries)


def new_edition(stem: str, ordinal: int) -> str:
    primary_path, source_map_path, _coverage_path = source_paths(stem)
    primary = primary_path.read_text()
    source_map = source_map_path.read_text()
    title, paragraphs = title_and_abstract(primary, stem)
    declarations = documented_declarations(primary)
    routes = paper_routes(source_map)
    abstract = "".join(f"<p>{escape(paragraph)}</p>" for paragraph in paragraphs)
    semantic_entries = "\n".join(
        "        <article class=\"semantic-entry\">"
        f"<h3><code>{escape(name)}</code> <span>({escape(kind)})</span></h3>"
        f"<p>{escape(documentation)}</p></article>"
        for kind, name, documentation in declarations
    )
    route_entries = "\n".join(
        "        <article class=\"route-entry\">"
        f"<h3><code>{escape(route.identifier)}</code></h3>"
        f"<p><strong>Logical kind:</strong> <code>{escape(route.kind)}</code>. "
        f"<strong>Required predecessor routes:</strong> {code_list(route.predecessors)}. "
        f"<strong>Exported conclusions:</strong> {code_list(route.outputs)}.</p></article>"
        for route in routes
    )
    return f"""<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta name="description" content="A Lean-derived logical reconstruction of {escape(title, quote=True)}.">
  <title>{escape(title)} - Logical Anatomy</title>
  <link rel="stylesheet" href="paper.css?v=20260615h">
</head>
<body>
  <a class="skip-link" href="#article">Skip to article</a>
  <article class="paper-shell">
    <header class="masthead">
      <div class="journal-line"><span>PhysicsLogic - Paper-first edition</span><span>Lean-extracted article {ordinal}</span></div>
      <p class="kicker">Formal reconstruction - source-grounded physical definitions - explicit assumptions - checked inference routes</p>
      <h1>{escape(title)}</h1>
      <p class="subtitle">A reconstruction derived directly from proposition-valued Lean definitions and checked theorems</p>
      <div class="byline"><span><strong>Original source:</strong> {escape(source_work(source_map))}</span><span><strong>Edition:</strong> formal-logic reconstruction</span></div>
      <div class="abstract"><h2>Abstract</h2>{abstract}</div>
      <p class="source-discipline"><strong>Source discipline.</strong> This edition is derived only from <a href="../../PhysicsLogic/Papers/{stem}.lean">the paper-local semantics</a>, <a href="../../PhysicsLogic/Papers/{stem}/SourceMap.lean">the source map</a>, and <a href="../../PhysicsLogic/Papers/{stem}/Coverage.lean">the exhaustive coverage proof</a>. Imported mathematics and physical calculations remain explicit theorem hypotheses.</p>
    </header>
    <nav class="toc" aria-label="Contents"><a href="#semantic-content">1 - Physical semantics</a><a href="#logical-routes">2 - Logical routes</a><a href="#formal-ledger">A - Formal ledger</a></nav>
    <main id="article">
      <section id="semantic-content">
        <div class="section-head"><span class="section-number">01</span><h2>Physical definitions and checked implications</h2></div>
{semantic_entries}
      </section>
      <section id="logical-routes">
        <div class="section-head"><span class="section-number">02</span><h2>Source-ordered inference routes</h2></div>
{route_entries}
      </section>
      <section id="formal-ledger" class="appendix-section">
        <div class="section-head"><span class="section-number">A</span><h2>Exhaustive Lean semantic ledger</h2></div>
{formal_ledger(stem)}
      </section>
    </main>
  </article>
</body>
</html>
"""


def missing_identifier_groups(stem: str, text: str) -> dict[str, list[str]]:
    return {
        group: missing
        for group, names in required_semantic_identifiers(stem).items()
        if (missing := [name for name in names if not identifier_occurs(text, name)])
    }


def synchronized_inventory_counts(text: str, inventory: dict[str, int]) -> str:
    parser = EditionParser()
    parser.feed(text)
    scope_errors = ambiguous_inventory_scope_errors(parser.metadata_values)
    if scope_errors:
        raise ValueError("; ".join(scope_errors))

    def replace_heading(match: re.Match[str]) -> str:
        field = SEMANTIC_HEADING_FIELDS[match.group("label")]
        return (
            match.group("prefix")
            + match.group("label")
            + f" ({inventory[field]})"
            + match.group("suffix")
        )

    def replace_architecture(match: re.Match[str]) -> str:
        value = match.group("value")
        for pattern, field in (
            (ARCHITECTURE_ROUTE_PATTERN, "sourceRouteCount"),
            (ARCHITECTURE_CLAIM_PATTERN, "sourceClaimCount"),
            (ARCHITECTURE_STEP_PATTERN, "sourceStepCount"),
            (ARCHITECTURE_PRIMARY_THEOREM_PATTERN, "primaryTheoremCount"),
            (ARCHITECTURE_COVERAGE_THEOREM_PATTERN, "coverageTheoremCount"),
            (ARCHITECTURE_SOURCE_MAP_THEOREM_PATTERN, "sourceMapTheoremCount"),
            (ARCHITECTURE_BOUNDARY_PATTERN, "fidelityBoundaryCount"),
        ):
            value = pattern.sub(
                lambda count: (
                    count.group("prefix")
                    + str(inventory[field])
                    + count.group("suffix")
                ),
                value,
            )
        return match.group("prefix") + value + match.group("suffix")

    return ARCHITECTURE_VALUE_PATTERN.sub(
        replace_architecture,
        SEMANTIC_HEADING_PATTERN.sub(replace_heading, text),
    )


def synchronized_edition(stem: str, text: str) -> str:
    return synchronized_inventory_counts(
        synchronize_semantic_lists(
            remove_legacy_semantic_updates(text),
            required_semantic_identifiers(stem),
        ),
        paper_semantic_inventory(stem),
    )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--write",
        action="store_true",
        help="write new and synchronized HTML editions and update their catalog",
    )
    arguments = parser.parse_args()

    catalog = json.loads(CATALOG_PATH.read_text())
    papers = active_papers()
    print("Refreshing elaborated source-route details from the local Lean build...", flush=True)
    try:
        route_details = load_elaborated_routes(CATALOG_PATH.parents[2], papers)
    except (OSError, ValueError) as error:
        print(f"Cannot synchronize source-route details: {error}", file=sys.stderr)
        return 1
    entries = {entry["paper"]: entry for entry in catalog["editions"]}
    changed: list[tuple[Path, str]] = []
    created: list[str] = []
    inventory_totals: dict[str, int] = {}

    for ordinal, stem in enumerate(papers, start=1):
        path = EDITIONS_ROOT / f"{stem}.html"
        inventory = paper_semantic_inventory(stem)
        for field, count in inventory.items():
            inventory_totals[field] = inventory_totals.get(field, 0) + count
        if not path.exists():
            edition = synchronize_route_details(new_edition(stem, ordinal), route_details[stem])
            created.append(stem)
            changed.append((path, edition))
        else:
            original = path.read_text()
            try:
                edition = synchronize_route_details(
                    synchronized_edition(stem, original), route_details[stem]
                )
            except ValueError as error:
                print(f"Cannot synchronize {stem}: {error}", file=sys.stderr)
                return 1
            if edition != original:
                changed.append((path, edition))
        entries[stem] = {
            **entries.get(stem, {}),
            "paper": stem,
            "html": path.name,
            "semanticAudit": "complete",
            "structureAudit": "complete",
            "semanticInventory": inventory,
            "routeDetails": [route.to_json() for route in route_details[stem]],
        }

    active = len(papers)
    catalog["inventory"]["activePaperCount"] = active
    catalog["inventory"]["papersWithSourceMap"] = active
    catalog["inventory"]["papersWithCoverage"] = active
    catalog["inventory"]["papersWithFidelity"] = active
    catalog["inventory"].update(inventory_totals)
    catalog["editions"] = sorted(entries.values(), key=lambda entry: entry["paper"])
    catalog["summary"]["complete"] = len(catalog["editions"])
    catalog["summary"]["remaining"] = active - len(catalog["editions"])
    catalog_text = json.dumps(catalog, indent=2, ensure_ascii=False) + "\n"
    if catalog_text != CATALOG_PATH.read_text():
        changed.append((CATALOG_PATH, catalog_text))

    if not arguments.write:
        if changed:
            print(
                f"HTML synchronization needed: {len(created)} missing editions, "
                f"{len(changed) - len(created)} stale editions or catalogs"
            )
            return 1
        print(f"HTML paper editions synchronized ({active} active papers).")
        return 0

    for path, content in changed:
        path.write_text(content)
    print(
        f"Synchronized {len(changed)} HTML editions or catalogs "
        f"({len(created)} newly generated, {active} active papers)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
