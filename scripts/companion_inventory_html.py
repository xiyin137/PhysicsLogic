"""Render a complete, inspectable human-meaning inventory without replacing prose.

The input is an elaborated inventory, not a source-text declaration census.
Managed blocks are checksummed so synchronization refuses to erase local edits.
"""

from __future__ import annotations

from collections import defaultdict
import base64
import binascii
import gzip
from hashlib import sha256
from html import escape
from html.parser import HTMLParser
import json
from io import BytesIO
from pathlib import Path
import re
from urllib.parse import urlsplit
import zlib

from companion_source import enrich_source_snippets


MARKER_PREFIX = "PHYSICSLOGIC COMPANION"
DETAIL_COMPRESSION_THRESHOLD = 4096
SOURCE_ROOT = Path(__file__).resolve().parents[1]
VOID_ELEMENTS = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source", "track", "wbr"}
GROUPS = (
    ("structures", "Structures, classes, and inductive alternatives"),
    ("definitions", "Definitions and domain choices"),
    ("instances", "Selected instances and coercions"),
    ("source-mappings", "Source mappings and interpretation choices"),
    ("statements", "Checked statements: parameters, hypotheses, and interpretation"),
    ("axioms", "Axioms and trust boundaries"),
    ("generated", "Constructors, projections, and other meaning dependencies"),
)


def _nodes(report: dict) -> tuple[list[dict], list[dict]]:
    if report.get("schemaVersion") != 1:
        raise ValueError("Unsupported companion inventory schema")
    nodes, external = report.get("nodes"), report.get("externalNodes")
    if not isinstance(nodes, list) or not isinstance(external, list):
        raise ValueError("Companion inventory needs project and external declarations")
    names = [node.get("name") for node in nodes + external]
    if any(not isinstance(name, str) or not name for name in names):
        raise ValueError("Every companion declaration needs an exact name")
    if len(names) != len(set(names)):
        raise ValueError("Duplicate companion declaration names")
    return nodes, external


def kind_label(node: dict) -> str:
    if node.get("kind") == "axiom":
        return "axiom / trust boundary"
    if node.get("isClass"):
        return "class"
    if node.get("isStructure"):
        return "structure"
    if node.get("isInstance"):
        return "instance"
    if node.get("proofValued") or node.get("kind") == "theorem":
        return "checked statement"
    return str(node.get("kind", "declaration"))


def _group(node: dict) -> str:
    if node.get("kind") == "axiom":
        return "axioms"
    if node.get("sourceRole") in {"source-map", "coverage-interpretation",
                                  "fidelity-ledger-and-boundaries", "auxiliary-interpretation"}:
        return "source-mappings"
    if node.get("isStructure") or node.get("isClass") or node.get("kind") == "inductive":
        return "structures"
    if node.get("isInstance"):
        return "instances"
    if node.get("proofValued") or node.get("kind") == "theorem":
        return "statements"
    if node.get("kind") in ("definition", "abbrev", "opaque"):
        return "definitions"
    return "generated"


def _entry(node: dict, boundary: bool = False) -> str:
    name = escape(node["name"], quote=True)
    label = (("external axiom / trust boundary" if node.get("kind") == "axiom"
              else "external type boundary") if boundary else kind_label(node))
    documentation = node.get("documentation") or node.get("docString") or ""
    description = (
        '<span class="companion-inventory-description">'
        + escape(" ".join(str(documentation).split())) + "</span>"
        if documentation else ""
    )
    return (
        '<li class="companion-inventory-entry"'
        f' data-companion-boundary="{str(boundary).lower()}">'
        '<button type="button" class="companion-inventory-link"'
        f' data-companion-declaration="{name}"'
        ' aria-controls="companion-details-panel" aria-expanded="false">'
        f'<span class="companion-declaration-name">{name}</span></button>'
        f'<span class="companion-inventory-kind">{escape(label)}</span>'
        f'{description}</li>'
    )


def render_inventory(report: dict) -> str:
    """Render every inventory entry into visible main text, before JavaScript."""
    nodes, external = _nodes(report)
    grouped: dict[str, list[dict]] = defaultdict(list)
    for node in nodes:
        grouped[_group(node)].append(node)
    parts = [
        '<section id="human-review-inventory" class="companion-inventory"'
        ' aria-labelledby="human-review-inventory-title">',
        '<h2 id="human-review-inventory-title">Definitions, structures, and assumptions</h2>',
        '<noscript><p>Enable JavaScript to open the Lean code panel.</p></noscript>',
    ]
    for group, title in GROUPS:
        entries = grouped[group]
        if not entries:
            continue
        parts.extend([
            f'<div class="companion-inventory-group" data-companion-group="{group}">',
            f'<h3>{escape(title)}</h3>',
            '<ul class="companion-inventory-list">',
            *(_entry(node) for node in entries),
            '</ul></div>',
        ])
    parts.extend([
        '<div class="companion-inventory-group" data-companion-group="external">',
        '<h3>External mathematical declarations</h3>',
        '<ul class="companion-inventory-list">',
        *(_entry(node, True) for node in external),
        '</ul></div></section>',
    ])
    return "\n".join(parts)


def _safe_json(report: dict) -> str:
    # Raw-text script elements do not recognize HTML entities.
    return (json.dumps(report, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
            .replace("&", "\\u0026").replace("<", "\\u003c").replace(">", "\\u003e")
            .replace("\u2028", "\\u2028").replace("\u2029", "\\u2029"))


def encode_payload(report: dict) -> tuple[str, str]:
    """Keep small records readable; losslessly compress larger exact records."""
    canonical = json.dumps(report, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")
    if len(canonical) < DETAIL_COMPRESSION_THRESHOLD:
        return "json", _safe_json(report)
    buffer = BytesIO()
    # GzipFile uses a stable OS-neutral header; filename and time must not leak
    # machine paths or make otherwise identical generated HTML change.
    with gzip.GzipFile(fileobj=buffer, filename="", mode="wb", mtime=0, compresslevel=9) as stream:
        stream.write(canonical)
    return "gzip-base64", base64.b64encode(buffer.getvalue()).decode("ascii")


def decode_payload(contents: str, encoding: str = "json") -> dict:
    """Decode the embedded transport for independent audits and regression tests."""
    try:
        if encoding == "gzip-base64":
            raw = gzip.decompress(base64.b64decode(contents, validate=True))
            value = json.loads(raw.decode("utf-8"))
        elif encoding == "json":
            value = json.loads(contents)
        else:
            raise ValueError(f"Unsupported companion payload encoding: {encoding}")
    except (binascii.Error, OSError, EOFError, UnicodeDecodeError, json.JSONDecodeError, zlib.error) as error:
        raise ValueError("Invalid companion inventory payload") from error
    if not isinstance(value, dict):
        raise ValueError("Companion inventory payload must be an object")
    return value


def render_panel(report: dict) -> str:
    _nodes(report)
    encoding, payload = encode_payload(report)
    mime = "application/octet-stream" if encoding == "gzip-base64" else "application/json"
    return "\n".join([
        '<aside id="companion-details-panel" class="companion-details-panel"'
        ' role="region" aria-labelledby="companion-details-title" tabindex="-1" hidden>',
        '<div class="companion-details-toolbar">',
        '<div><p class="companion-details-eyebrow">Lean declaration</p>',
        '<h2 id="companion-details-title" aria-live="polite">Declaration details</h2></div>',
        '<button type="button" id="companion-details-close" class="companion-details-close"'
        ' aria-label="Close declaration details">Close <span aria-hidden="true">×</span></button>',
        '</div>',
        '<div class="companion-details-options"><label><input type="checkbox"'
        ' id="companion-details-explicit"> Show explicit elaborated arguments</label>',
        '</div>',
        '<div id="companion-details-content" class="companion-details-content"'
        ' tabindex="0" aria-label="Declaration specification"></div>',
        '</aside>',
        f'<script type="{mime}" id="companion-inventory-data" data-encoding="{encoding}">'
        + payload + '</script>',
    ])


def _managed(label: str, content: str) -> str:
    digest = sha256(content.encode()).hexdigest()
    return (f'<!-- BEGIN {MARKER_PREFIX} {label} sha256={digest} -->\n{content}\n'
            f'<!-- END {MARKER_PREFIX} {label} -->')


def _replace(source: str, label: str, content: str, anchor: str, *, after: bool = False,
             ensure_position: bool = False) -> str:
    beginning = f"<!-- BEGIN {MARKER_PREFIX} {label}"
    ending = f"<!-- END {MARKER_PREFIX} {label} -->"
    begin_count, end_count = source.count(beginning), source.count(ending)
    block = _managed(label, content)
    if begin_count or end_count:
        if begin_count != 1 or end_count != 1:
            raise ValueError(f"Malformed or duplicate companion {label.lower()} markers")
        pattern = re.compile(re.escape(beginning) + r" sha256=([0-9a-f]{64}) -->\n"
                             r"([\s\S]*?)\n" + re.escape(ending))
        match = pattern.search(source)
        if not match or sha256(match.group(2).encode()).hexdigest() != match.group(1):
            raise ValueError(f"Edited or malformed companion {label.lower()} block; preserve it for review")
        if not ensure_position:
            return source[:match.start()] + block + source[match.end():]
        anchors = list(re.finditer(anchor, source, re.IGNORECASE))
        if len(anchors) != 1:
            raise ValueError(f"Expected exactly one insertion anchor for companion {label.lower()}")
        position = anchors[0].end() if after else anchors[0].start()
        gap = (source[position:match.start()] if after and position <= match.start()
               else source[match.end():position] if not after and position >= match.end()
               else None)
        if gap is not None and not re.sub(r"<!--[\s\S]*?-->", "", gap).strip():
            return source[:match.start()] + block + source[match.end():]
        # Moving an intact owned block retains all surrounding authored bytes.
        source = source[:match.start()] + source[match.end():]
    matches = list(re.finditer(anchor, source, re.IGNORECASE))
    if len(matches) != 1:
        raise ValueError(f"Expected exactly one insertion anchor for companion {label.lower()}")
    position = matches[0].end() if after else matches[0].start()
    return source[:position] + "\n" + block + "\n" + source[position:]


def synchronize_html(source: str, report: dict, asset_prefix: str = "../", *,
                     inventory_position: str = "start", source_root: Path = SOURCE_ROOT,
                     source_files: dict[str, str] | None = None) -> str:
    """Install owned blocks, placing the visible list first or last inside main.

    Papers put their inventory first. Interactive reviews put it last so their
    controls and inspector remain adjacent. Unowned source bytes are retained.
    """
    report = enrich_source_snippets(report, source_root=source_root, source_files=source_files)
    return _synchronize_html(source, report, asset_prefix, inventory_position=inventory_position)


def _synchronize_html(source: str, report: dict, asset_prefix: str, *, inventory_position: str) -> str:
    """Render already refreshed source data; public entry points always refresh."""
    if inventory_position not in ("start", "end"):
        raise ValueError("Companion inventory position must be 'start' or 'end'")
    parsed = urlsplit(asset_prefix)
    relative = bool(re.fullmatch(r"(?:\./|\.\./)*", asset_prefix))
    local_absolute = parsed.path.startswith("/") and parsed.path.endswith("/") and (
        (parsed.scheme == "file" and parsed.netloc in ("", "localhost"))
        or (not parsed.scheme and not parsed.netloc))
    if (not (relative or local_absolute) or parsed.query or parsed.fragment
            or any(character in asset_prefix for character in ("\0", "\r", "\n", "\t"))):
        raise ValueError("Companion assets require a relative directory or absolute local file directory")
    prefix = escape(asset_prefix, quote=True)
    assets = (f'<link rel="stylesheet" href="{prefix}companion-inventory.css">\n'
              f'<script src="{prefix}companion-inventory.js" defer></script>')
    result = _replace(source, "ASSETS", assets, r"</head\s*>")
    result = _replace(result, "INVENTORY", render_inventory(report),
                      r"<main\b[^>]*>" if inventory_position == "start" else r"</main\s*>",
                      after=inventory_position == "start", ensure_position=True)
    return _replace(result, "PANEL", render_panel(report), r"</body\s*>")


def inventory_errors(source: str, expected_report: dict, asset_prefix: str = "../", *,
                     inventory_position: str = "start", source_root: Path = SOURCE_ROOT,
                     source_files: dict[str, str] | None = None) -> list[str]:
    """Compare with fresh elaborated data, not merely an embedded checksum."""
    errors = []
    try:
        expected_report = enrich_source_snippets(expected_report, source_root=source_root,
                                                source_files=source_files)
        expected = _synchronize_html(source, expected_report, asset_prefix,
                                     inventory_position=inventory_position)
        if source != expected:
            errors.append("Companion inventory, exact payload, panel, or assets are missing or stale")
    except (ValueError, TypeError, KeyError) as error:
        errors.append(str(error))
    parser = _PlacementAudit()
    parser.feed(source)
    errors.extend(parser.errors)
    if parser.payload is not None:
        try:
            if decode_payload(parser.payload, parser.encoding) != expected_report:
                errors.append("Decoded companion inventory differs from the fresh elaborated data")
        except ValueError as error:
            errors.append(str(error))
    for identifier in ("human-review-inventory", "human-review-inventory-title",
                       "companion-details-panel", "companion-details-title", "companion-details-close",
                       "companion-details-explicit", "companion-details-content", "companion-inventory-data"):
        if parser.ids.count(identifier) != 1:
            errors.append(f"Expected exactly one {identifier} element")
    return errors


class _PlacementAudit(HTMLParser):
    """Audit actual markup, including ancestors outside the generated block."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.stack: list[tuple[str, dict]] = []
        self.ids: list[str] = []
        self.errors: list[str] = []
        self.payload: str | None = None
        self.encoding = "json"
        self.reading_payload = False

    @staticmethod
    def hidden(tag: str, attributes: dict) -> bool:
        style = re.sub(r"/\*[\s\S]*?\*/", "", attributes.get("style") or "")
        return ("hidden" in attributes or (attributes.get("aria-hidden") or "").lower() == "true"
                or (tag == "details" and "open" not in attributes)
                or bool(re.search(r"(?:^|;)\s*(?:display\s*:\s*none|visibility\s*:\s*(?:hidden|collapse)|content-visibility\s*:\s*hidden)\b", style, re.IGNORECASE)))

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        attributes = dict(attrs)
        identifier = attributes.get("id")
        if identifier:
            self.ids.append(identifier)
        if identifier == "companion-inventory-data" and tag == "script":
            self.reading_payload = True
            self.payload = ""
            self.encoding = attributes.get("data-encoding") or "json"
        if identifier == "human-review-inventory":
            if not any(parent == "main" for parent, _ in self.stack):
                self.errors.append("Companion inventory must appear in the main text")
            elif self.stack[-1][0] != "main":
                self.errors.append("Companion inventory must be a direct child of main")
            if any(self.hidden(parent, values) for parent, values in self.stack + [(tag, attributes)]):
                self.errors.append("Companion inventory must be visible by default, including its ancestors")
        if identifier == "companion-details-panel" and not any(parent == "body" for parent, _ in self.stack):
            self.errors.append("Companion details panel must appear inside the document body")
        if tag not in VOID_ELEMENTS:
            self.stack.append((tag, attributes))

    def handle_startendtag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        self.handle_starttag(tag, attrs)
        if tag not in VOID_ELEMENTS:
            self.handle_endtag(tag)

    def handle_endtag(self, tag: str) -> None:
        if tag == "script":
            self.reading_payload = False
        for index in range(len(self.stack) - 1, -1, -1):
            if self.stack[index][0] == tag:
                del self.stack[index:]
                break

    def handle_data(self, data: str) -> None:
        if self.reading_payload:
            self.payload = (self.payload or "") + data
