"""Elaborated route data and its managed, independently readable HTML projection."""

from __future__ import annotations

from dataclasses import dataclass
from html import escape
from html.parser import HTMLParser
import hashlib
import json
from pathlib import Path
import subprocess


SECTION_ID = "checked-route-details"
EXPORT_PREFIX = "PHYSICSLOGIC_ROUTE_DETAILS|"
FIELDS = ("identifier", "kind", "predecessors", "steps", "outputs")
LABELS = {"kind": "Logical kind", "predecessors": "Required predecessor routes",
          "steps": "Ordered inference steps", "outputs": "Exported conclusions"}
VOID_ELEMENTS = {"area", "base", "br", "col", "embed", "hr", "img", "input",
                 "link", "meta", "param", "source", "track", "wbr"}


@dataclass(frozen=True)
class RouteDetails:
    identifier: str
    kind: str
    predecessors: tuple[str, ...]
    steps: tuple[str, ...]
    outputs: tuple[str, ...]

    @classmethod
    def from_json(cls, value: object) -> RouteDetails:
        if not isinstance(value, dict) or set(value) != set(FIELDS):
            raise ValueError("route record must contain exactly the five declared fields")
        for name in FIELDS[:2]:
            if not isinstance(value[name], str) or not value[name]:
                raise ValueError(f"route {name} must be a nonempty identifier")
        for name in FIELDS[2:]:
            if not isinstance(value[name], list) or any(
                not isinstance(item, str) or not item for item in value[name]
            ):
                raise ValueError(f"route {name} must be an ordered identifier list")
        return cls(value["identifier"], value["kind"],
                   *(tuple(value[name]) for name in FIELDS[2:]))

    def to_json(self) -> dict[str, object]:
        return {"identifier": self.identifier, "kind": self.kind,
                "predecessors": list(self.predecessors), "steps": list(self.steps),
                "outputs": list(self.outputs)}


def decode_routes(value: object) -> tuple[RouteDetails, ...]:
    if not isinstance(value, list) or not value:
        raise ValueError("route details must be a nonempty ordered list")
    routes = tuple(RouteDetails.from_json(item) for item in value)
    if len({route.identifier for route in routes}) != len(routes):
        raise ValueError("route details contain duplicate route identifiers")
    return routes


def route_source_fingerprint(root: Path) -> str:
    paths = list((root / "PhysicsLogic").rglob("*.lean")) + [
        root / name for name in ("PhysicsLogic.lean", "lakefile.toml",
                                 "lake-manifest.json", "lean-toolchain",
                                 "scripts/ExportPaperRoutes.lean")]
    digest = hashlib.sha256()
    for path in sorted(paths):
        digest.update(str(path.relative_to(root)).encode() + b"\0")
        digest.update(path.read_bytes())
        digest.update(b"\0")
    return digest.hexdigest()


def load_elaborated_routes(root: Path, papers: list[str]) -> dict[str, tuple[RouteDetails, ...]]:
    # Never export stale .olean data or accept a cached/user-supplied route manifest.
    before = route_source_fingerprint(root)
    for command in (["lake", "build", "PhysicsLogic"],
                    ["lake", "env", "lean", "scripts/ExportPaperRoutes.lean"]):
        result = subprocess.run(command, cwd=root, text=True, capture_output=True)
        if result.returncode:
            raise ValueError(f"{' '.join(command)} failed:\n{result.stdout[-6000:]}\n{result.stderr[-6000:]}")
    if route_source_fingerprint(root) != before:
        raise ValueError("production sources changed during the build/export; retry on a stable tree")
    records = [line[len(EXPORT_PREFIX):] for line in result.stdout.splitlines()
               if line.startswith(EXPORT_PREFIX)]
    if len(records) != 1:
        raise ValueError("Lean route exporter did not return exactly one complete record")
    exported = json.loads(records[0])
    if not isinstance(exported, list):
        raise ValueError("Lean route exporter returned a non-list census")
    routes = {}
    for entry in exported:
        if not isinstance(entry, dict) or set(entry) != {"paper", "routes"}:
            raise ValueError("malformed exported paper route record")
        paper = entry["paper"]
        if not isinstance(paper, str) or paper in routes:
            raise ValueError("invalid or duplicate exported paper identifier")
        routes[paper] = decode_routes(entry["routes"])
    if set(routes) != set(papers):
        raise ValueError("elaborated route census does not match the active source-paper census")
    return routes


def _code_list(names: tuple[str, ...]) -> str:
    return ", ".join(f"<code>{escape(name)}</code>" for name in names) or "none"


def render_route_cards(routes: tuple[RouteDetails, ...], *, legacy: bool = False) -> str:
    cards = []
    for route in routes:
        css = "route-entry" if legacy else "checked-route"
        rows = [f'<article class="{css}" data-route-id="{escape(route.identifier, quote=True)}">',
                f'<h3 data-route-field="identifier"><code>{escape(route.identifier)}</code></h3>']
        for field, label in LABELS.items():
            values = (route.kind,) if field == "kind" else getattr(route, field)
            rows.append(f'<p><strong>{label}:</strong> <span data-route-field="{field}">'
                        f'{_code_list(values)}</span>.</p>')
        cards.append("\n        ".join(rows + ["</article>"]))
    return "\n        ".join(cards)


def render_route_section(routes: tuple[RouteDetails, ...]) -> str:
    return (f'<section id="{SECTION_ID}" class="appendix-section checked-route-details">\n'
            '        <div class="section-head"><span class="section-number">R</span>'
            '<h2>Checked source-route details</h2></div>\n'
            '        <p>This ledger is generated from the elaborated Lean route records. '
            'It lists direct predecessors, ordered inference steps, and exported claims. '
            'The independent fidelity audit checks every field; this ledger does not '
            'replace the physical semantics or certify every explanatory diagram.</p>\n'
            f'        {render_route_cards(routes)}\n      </section>')


class RouteDetailsParser(HTMLParser):
    """Read visible code cells, not hidden attributes as substitutes for their values."""

    def __init__(self, text: str):
        super().__init__(convert_charrefs=True)
        self.text = text
        self.line_offsets = [0]
        for line in text.splitlines(keepends=True):
            self.line_offsets.append(self.line_offsets[-1] + len(line))
        self.stack: list[tuple[str, int, dict[str, str | None]]] = []
        self.sections: list[tuple[int, int]] = []
        self.legacy_spans: list[tuple[int, int]] = []
        self.main_ends: list[int] = []
        self.cards: list[dict[str, object]] = []
        self.legacy_cards: list[dict[str, object]] = []
        self.errors: list[str] = []
        self.card: dict[str, object] | None = None
        self.field: str | None = None
        self.field_depth = 0
        self.code_depth = 0
        self.code_parts: list[str] = []
        self.field_text: list[str] = []
        self.legacy = False
        self.feed(text)
        self.close()
        if self.stack:
            self.errors.append("unclosed HTML elements while reading route details")

    def source_position(self) -> int:
        line, column = self.getpos()
        return self.line_offsets[line - 1] + column

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        attributes = dict(attrs)
        if len(attributes) != len(attrs):
            self.errors.append("duplicate HTML attributes in route-document parsing")
        if tag in VOID_ELEMENTS:
            return
        classes = (attributes.get("class") or "").split()
        if tag == "article" and ("checked-route" in classes or "route-entry" in classes):
            if self.card is not None:
                self.errors.append("nested route cards")
            self.legacy = "route-entry" in classes
            if not self.legacy and not any(item[2].get("id") == SECTION_ID for item in self.stack):
                self.errors.append("checked route card outside the managed section")
            self.card = {"attribute_identifier": attributes.get("data-route-id")}
        self.stack.append((tag, self.source_position(), attributes))
        if self.card is not None and "data-route-field" in attributes:
            field = attributes["data-route-field"]
            if self.field is not None or field not in FIELDS or field in self.card:
                self.errors.append("unknown, nested or duplicate route field")
            else:
                self.field = field
                self.field_depth = len(self.stack)
                self.card[field] = []
                self.field_text = []
        if self.field is not None and tag == "code":
            self.code_depth = len(self.stack)
            self.code_parts = []
        elif self.code_depth:
            self.errors.append("markup inside a route identifier")
        elif self.field is not None and len(self.stack) > self.field_depth:
            self.errors.append("unexpected markup inside a route field")

    def handle_data(self, value: str) -> None:
        if self.code_depth:
            self.code_parts.append(value)
        if self.field is not None:
            self.field_text.append(value)

    def handle_endtag(self, tag: str) -> None:
        if not self.stack or self.stack[-1][0] != tag:
            self.errors.append(f"malformed HTML while reading route details: {tag}")
            return
        _, start, attributes = self.stack[-1]
        end = self.source_position() + len(f"</{tag}>")
        if self.code_depth == len(self.stack):
            self.card[self.field].append("".join(self.code_parts).strip())
            self.code_depth = 0
        if self.field_depth == len(self.stack) and self.field is not None:
            visible = " ".join("".join(self.field_text).split())
            expected = ", ".join(self.card[self.field]) or "none"
            if visible != expected:
                self.errors.append("route field text does not match its displayed identifier list")
            self.field = None
            self.field_depth = 0
        if tag == "section" and attributes.get("id") == SECTION_ID:
            self.sections.append((start, end))
        if tag == "main":
            self.main_ends.append(self.source_position())
        classes = (attributes.get("class") or "").split()
        if tag == "article" and ("checked-route" in classes or "route-entry" in classes):
            if self.legacy:
                self.legacy_spans.append((start, end))
                self.legacy_cards.append(self.card)
            else:
                self.cards.append(self.card)
            self.card = None
        self.stack.pop()

    def handle_startendtag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag in VOID_ELEMENTS:
            return
        self.handle_starttag(tag, attrs)
        self.handle_endtag(tag)


class LegacyGeneratedCardParser(HTMLParser):
    """Recognize the old generator's exact visible grammar before replacing it."""

    def __init__(self, text: str):
        super().__init__(convert_charrefs=True)
        self.field = "identifier"
        self.values = {name: [] for name in ("identifier", "kind", "predecessors", "outputs")}
        self.capture = None
        self.parts = []
        self.visible = []
        self.valid = True
        self.feed(text)

    def handle_starttag(self, tag, attrs):
        if tag not in {"article", "h3", "p", "strong", "code"}:
            self.valid = False
        if tag in {"h3", "p"}:
            self.visible.append(" ")
        if tag in {"strong", "code"}:
            if self.capture is not None:
                self.valid = False
            self.capture, self.parts = tag, []

    def handle_data(self, text):
        self.visible.append(text)
        if self.capture:
            self.parts.append(text)

    def handle_endtag(self, tag):
        if tag in {"h3", "p"}:
            self.visible.append(" ")
        if tag != self.capture:
            return
        value = "".join(self.parts).strip()
        if tag == "strong":
            self.field = {label + ":": field for field, label in LABELS.items()}.get(value)
            if self.field not in self.values:
                self.valid = False
        elif self.field in self.values:
            self.values[self.field].append(value)
        self.capture = None

    def is_generated(self) -> bool:
        if not self.valid or len(self.values["identifier"]) != 1 or len(self.values["kind"]) != 1:
            return False
        expected = self.values["identifier"][0]
        for field in ("kind", "predecessors", "outputs"):
            expected += f" {LABELS[field]}: {', '.join(self.values[field]) or 'none'}."
        return " ".join("".join(self.visible).split()) == expected


def route_detail_errors(text: str, raw_routes: object) -> list[str]:
    try:
        routes = decode_routes(raw_routes)
    except ValueError as error:
        return [f"invalid catalog route details: {error}"]
    parser = RouteDetailsParser(text)
    errors = list(parser.errors)
    if len(parser.sections) != 1:
        errors.append("expected exactly one checked source-route section")
    expected = [{"attribute_identifier": route.identifier,
                 "identifier": [route.identifier], "kind": [route.kind],
                 "predecessors": list(route.predecessors), "steps": list(route.steps),
                 "outputs": list(route.outputs)} for route in routes]
    if parser.cards != expected:
        errors.append("displayed route fields or order disagree with the catalog")
    if parser.legacy_cards and parser.legacy_cards != expected:
        errors.append("legacy route cards disagree with the current route details")
    return errors


def synchronize_route_details(text: str, routes: tuple[RouteDetails, ...]) -> str:
    parser = RouteDetailsParser(text)
    if len(parser.sections) > 1 or len(parser.main_ends) != 1:
        raise ValueError("ambiguous managed route section or main article")
    section = render_route_section(routes)
    edits = []
    if parser.sections:
        start, end = parser.sections[0]
        edits.append((start, end, section))
    else:
        end = parser.main_ends[0]
        edits.append((end, end, f"      {section}\n    "))
    # Only generated legacy cards are replaced; surrounding prose and diagrams stay byte-identical.
    if parser.legacy_spans:
        for (start, end), card in zip(parser.legacy_spans, parser.legacy_cards):
            old = text[start:end]
            if card.get("attribute_identifier") is None:
                recognized = LegacyGeneratedCardParser(old).is_generated()
            else:
                try:
                    record = RouteDetails.from_json({
                        "identifier": card["identifier"][0], "kind": card["kind"][0],
                        **{name: card[name] for name in FIELDS[2:]}})
                    recognized = " ".join(old.split()) == " ".join(render_route_cards((record,), legacy=True).split())
                except (KeyError, IndexError, TypeError, ValueError):
                    recognized = False
            if not recognized:
                raise ValueError("custom or malformed content inside a legacy route card")
        for previous, following in zip(parser.legacy_spans, parser.legacy_spans[1:]):
            if text[previous[1]:following[0]].strip():
                raise ValueError("custom content interleaved with generated legacy route cards")
        edits.append((parser.legacy_spans[0][0], parser.legacy_spans[-1][1],
                      render_route_cards(routes, legacy=True)))
    for start, end, replacement in sorted(edits, reverse=True):
        text = text[:start] + replacement + text[end:]
    errors = route_detail_errors(text, [route.to_json() for route in routes])
    if errors:
        raise ValueError("; ".join(errors))
    return text
