#!/usr/bin/env python3
"""Synchronize readable paper editions with their checked Lean formalizations."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from html import escape
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from paper_route_details import load_elaborated_routes, synchronize_route_details
from paper_semantic_ledger import remove_legacy_semantic_updates, synchronize_semantic_lists
from companion_inventory import load_paper_inventories
from companion_inventory_html import synchronize_html as synchronize_companion_inventory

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


def paper_title(source: str, stem: str) -> str:
    match = MODULE_COMMENT.search(source)
    if match is None:
        return stem
    lines = match.group("comment").strip().splitlines()
    headings = [line.lstrip("# ").strip() for line in lines if line.startswith("#")]
    return headings[0] if headings else stem


class _AbstractBlocks(HTMLParser):
    """Recognize only the existing header abstract grammar, preserving all else."""

    inline = {"em", "strong", "i", "var", "sub", "sup", "code", "a", "br"}
    void = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source", "track", "wbr"}
    review_links = {"../review/LightConePropagation.html", "../review/PhaseMixingRecovery.html"}

    def __init__(self, source: str):
        super().__init__(convert_charrefs=True)
        self.source = source
        self.line_offsets = [0]
        for line in source.splitlines(keepends=True):
            self.line_offsets.append(self.line_offsets[-1] + len(line))
        self.stack: list[str] = []
        self.active: tuple[int, int] | None = None
        self.ranges: list[tuple[int, int]] = []
        self.errors: list[str] = []
        self.children: list[str] = []
        self.heading: list[str] = []
        self.paragraphs = 0
        self.removed_id: str | None = None
        self.hrefs: list[str] = []

    def source_offset(self) -> int:
        line, column = self.getpos()
        return self.line_offsets[line - 1] + column

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        attributes = dict(attrs)
        if tag == "a" and attributes.get("href"):
            self.hrefs.append(attributes["href"])
        marked = ("abstract" in (attributes.get("class") or "").split()
                  or attributes.get("id") in {"abstract", "paper-abstract"})
        if marked:
            if self.active is not None or self.ranges:
                self.errors.append("duplicate or nested abstract blocks")
            elif (tag != "div" or attributes.get("class") != "abstract"
                  or set(attributes) - {"class", "id"}
                  or attributes.get("id") not in {None, "abstract", "paper-abstract"}
                  or not self.stack or self.stack[-1] != "header"):
                self.errors.append("unrecognized abstract container or location")
            else:
                self.active = (self.source_offset(), len(self.stack))
                self.removed_id = attributes.get("id")
        elif self.active is not None:
            _start, depth = self.active
            parent = self.stack[-1]
            if len(self.stack) == depth + 1:
                self.children.append(tag)
                if tag not in {"h2", "p", "div"}:
                    self.errors.append("custom content inside abstract")
                if tag == "div":
                    if attributes not in ({}, {"style": "display: grid; gap: 1rem;"}):
                        self.errors.append("unrecognized abstract body wrapper")
                elif attributes:
                    self.errors.append("custom attributes or anchors inside abstract")
            elif parent == "div" and len(self.stack) == depth + 2:
                if tag != "p" or attributes:
                    self.errors.append("custom content inside abstract body wrapper")
            elif parent not in {"p", *self.inline} or tag not in self.inline:
                self.errors.append("unrecognized markup inside abstract prose")
            if tag == "a":
                if set(attributes) != {"href"} or attributes["href"] not in self.review_links:
                    self.errors.append("unrecognized link inside abstract")
            elif tag in self.inline and attributes:
                self.errors.append("custom inline attributes inside abstract")
            if tag == "p":
                self.paragraphs += 1
        if tag not in self.void:
            self.stack.append(tag)

    def handle_endtag(self, tag: str) -> None:
        if self.active is not None:
            start, depth = self.active
            if not self.stack or self.stack[-1] != tag:
                self.errors.append("malformed abstract markup")
            elif len(self.stack) == depth + 1:
                ending = re.match(r"</div\s*>", self.source[self.source_offset():], re.IGNORECASE)
                if tag != "div" or ending is None:
                    self.errors.append("malformed abstract container end")
                else:
                    self.ranges.append((start, self.source_offset() + ending.end()))
                if (not self.children or self.children[0] != "h2"
                        or (self.children[1:] != ["div"] and any(child != "p" for child in self.children[1:]))
                        or " ".join("".join(self.heading).split()) != "Abstract" or not self.paragraphs):
                    self.errors.append("unrecognized abstract heading or body")
                self.active = None
        if tag in self.stack:
            index = len(self.stack) - 1 - self.stack[::-1].index(tag)
            del self.stack[index:]

    def handle_startendtag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        self.handle_starttag(tag, attrs)
        if tag not in self.void:
            self.handle_endtag(tag)

    def handle_data(self, data: str) -> None:
        if self.active is not None:
            _start, depth = self.active
            if self.stack[-1] == "h2":
                self.heading.append(data)
            elif data.strip() and "p" not in self.stack[depth + 1:]:
                self.errors.append("unwrapped custom text inside abstract")

    def handle_comment(self, data: str) -> None:
        if self.active is not None:
            self.errors.append("custom comment inside abstract")


def _standalone_deletion_range(text: str, start: int, stop: int) -> tuple[int, int]:
    """Include indentation only when deleting the sole block on its line(s)."""
    line_start = text.rfind("\n", 0, start) + 1
    line_end = text.find("\n", stop)
    if line_end < 0:
        line_end = len(text)
    elif line_end > stop and text[line_end - 1] == "\r":
        line_end -= 1
    if not text[line_start:start].strip(" \t") and not text[stop:line_end].strip(" \t"):
        return line_start, line_end
    return start, stop


def remove_paper_abstract(text: str) -> str:
    """Remove the recognized header abstract and its standalone indentation.

    Ambiguous/custom content is refused instead of deleting a broader prose
    region. This is also usable on prior editions for preservation comparisons.
    """
    parser = _AbstractBlocks(text)
    parser.feed(text)
    parser.close()
    if parser.active is not None:
        parser.errors.append("unclosed abstract block")
    if parser.removed_id and any(href == "#" + parser.removed_id for href in parser.hrefs):
        parser.errors.append("abstract has an incoming anchor link")
    if parser.errors:
        raise ValueError("Cannot remove paper abstract: " + "; ".join(dict.fromkeys(parser.errors)))
    if not parser.ranges:
        return text
    start, stop = _standalone_deletion_range(text, *parser.ranges[0])
    return text[:start] + text[stop:]


class _SourceDisciplineBlocks(HTMLParser):
    """Locate the known header boxes without deleting their physical caveats."""

    labels = {"Source discipline.", "Current fidelity scope.", "Finite witnesses.", "Article boundary."}
    inline = {"strong", "em", "i", "var", "sub", "sup", "code", "a", "span", "br"}

    def __init__(self, source: str):
        super().__init__(convert_charrefs=True)
        self.source = source
        self.line_offsets = [0]
        for line in source.splitlines(keepends=True):
            self.line_offsets.append(self.line_offsets[-1] + len(line))
        self.stack: list[str] = []
        self.active: tuple[int, int, int, bool] | None = None
        self.parts: list[str] = []
        self.blocks: list[tuple[int, int, str, str, bool]] = []
        self.errors: list[str] = []

    def source_offset(self) -> int:
        line, column = self.getpos()
        return self.line_offsets[line - 1] + column

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        attributes = dict(attrs)
        if "source-discipline" in (attributes.get("class") or "").split():
            header = bool(self.stack and self.stack[-1] == "header")
            main_section = bool(self.stack and self.stack[-1] == "section" and "main" in self.stack)
            if (self.active is not None or tag != "p" or attributes != {"class": "source-discipline"}
                    or not (header or main_section)):
                self.errors.append("unrecognized source-discipline box or location")
            else:
                start = self.source_offset()
                self.active = (start, start + len(self.get_starttag_text()), len(self.stack), header)
                self.parts = []
        elif self.active is not None:
            if tag not in self.inline:
                self.errors.append("non-prose content inside source-discipline box")
            elif tag == "a":
                if set(attributes) != {"href"} or not attributes["href"]:
                    self.errors.append("custom link attributes inside source-discipline box")
            elif tag == "span":
                if attributes not in ({"class": "math"}, {"aria-label": "hyperbolic secant squared"}):
                    self.errors.append("unrecognized source-discipline inline wrapper")
            elif attributes:
                self.errors.append("custom attributes or anchors inside source-discipline box")
        if tag not in _AbstractBlocks.void:
            self.stack.append(tag)

    def handle_endtag(self, tag: str) -> None:
        if self.active is not None:
            start, body_start, depth, header = self.active
            if not self.stack or self.stack[-1] != tag:
                self.errors.append("malformed source-discipline markup")
            elif len(self.stack) == depth + 1:
                ending = re.match(r"</p\s*>", self.source[self.source_offset():], re.IGNORECASE)
                if tag != "p" or ending is None:
                    self.errors.append("malformed source-discipline box end")
                else:
                    body = self.source[body_start:self.source_offset()]
                    label = re.match(r"\s*<strong>([^<>]+)</strong>", body)
                    if (label is None or label.group(1) not in self.labels
                            or (not header and label.group(1) != "Finite witnesses.")):
                        self.errors.append("unrecognized source-discipline label")
                    else:
                        # Keep the original physical prose and inline citations
                        # byte-for-byte after removing only its known label.
                        retained = body[label.end():]
                        self.blocks.append((start, self.source_offset() + ending.end(), retained,
                                            " ".join("".join(self.parts).split()), header))
                self.active = None
        if tag in self.stack:
            index = len(self.stack) - 1 - self.stack[::-1].index(tag)
            del self.stack[index:]

    def handle_startendtag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        self.handle_starttag(tag, attrs)
        if tag not in _AbstractBlocks.void:
            self.handle_endtag(tag)

    def handle_data(self, data: str) -> None:
        if self.active is not None:
            self.parts.append(data)

    def handle_comment(self, data: str) -> None:
        if self.active is not None:
            self.errors.append("custom comment inside source-discipline box")


def remove_source_discipline(text: str) -> str:
    """Drop exact generic source boilerplate; move custom qualifications to main.

    Only the recognized label and boxed styling are removed from custom prose.
    Every remaining sentence and inline citation moves intact into an ordinary
    paragraph, ahead of the existing main content. The companion synchronizer
    subsequently places the definition inventory first.
    """
    parser = _SourceDisciplineBlocks(text)
    parser.feed(text)
    parser.close()
    if parser.active is not None:
        parser.errors.append("unclosed source-discipline box")
    if parser.errors:
        raise ValueError("Cannot simplify source-discipline boxes: " + "; ".join(dict.fromkeys(parser.errors)))
    if not parser.blocks:
        return text
    generic = ("Source discipline. This edition is derived only from the paper-local semantics, "
               "the source map, and the exhaustive coverage proof. Imported mathematics and "
               "physical calculations remain explicit theorem hypotheses.")
    generic_markup = (
        r'This edition is derived only from <a href="\.\./\.\./PhysicsLogic/Papers/(?P<stem>[A-Za-z_0-9]+)\.lean">'
        r'the paper-local semantics</a>, <a href="\.\./\.\./PhysicsLogic/Papers/(?P=stem)/SourceMap\.lean">'
        r'the source map</a>, and <a href="\.\./\.\./PhysicsLogic/Papers/(?P=stem)/Coverage\.lean">'
        r'the exhaustive coverage proof</a>\. Imported mathematics and physical calculations remain explicit theorem hypotheses\.'
    )
    for _start, _stop, body, plain, _header in parser.blocks:
        if plain == generic and re.fullmatch(generic_markup, " ".join(body.split())) is None:
            raise ValueError("Generic source-discipline box contains unrecognized markup or links")
    retained = ["<p>" + body + "</p>" for _start, _stop, body, plain, header in parser.blocks
                if header and plain != generic]
    for start, stop, body, _plain, header in reversed(parser.blocks):
        replacement = "" if header else "<p>" + body + "</p>"
        if header:
            start, stop = _standalone_deletion_range(text, start, stop)
        text = text[:start] + replacement + text[stop:]
    if retained:
        mains = list(re.finditer(r"<main\b[^>]*>", text, re.IGNORECASE))
        if len(mains) != 1:
            raise ValueError("Custom physical qualifications need exactly one main insertion point")
        position = mains[0].end()
        text = text[:position] + "\n" + "\n".join(retained) + "\n" + text[position:]
    return text


def remove_paper_boilerplate(text: str) -> str:
    """Apply the user's concise edition format, also to preservation baselines."""
    return remove_source_discipline(remove_paper_abstract(text))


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
    title = paper_title(primary, stem)
    declarations = documented_declarations(primary)
    routes = paper_routes(source_map)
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
    text = remove_paper_boilerplate(text)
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
        print("Extracting complete paper meaning inventories from Lean...", flush=True)
        meaning_inventories = load_paper_inventories(papers)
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
            edition = synchronize_companion_inventory(edition, meaning_inventories[stem])
            created.append(stem)
            changed.append((path, edition))
        else:
            original = path.read_text()
            try:
                edition = synchronize_route_details(
                    synchronized_edition(stem, original), route_details[stem]
                )
                edition = synchronize_companion_inventory(edition, meaning_inventories[stem])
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
