"""Check and synchronize explicitly scoped, displayed Lean identifier lists."""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, field
from html import escape
from html.parser import HTMLParser
import re


SECTION_ID = "checked-semantic-identifiers"
SECTION_TITLE = "Current checked semantic identifiers"
SECTION_NOTE = (
    "These complete lists follow current Lean declaration order. "
    "Historical and selected explanatory lists elsewhere retain their separate scope."
)
SCOPES = {"semantic-traceability", "formal-ledger", SECTION_ID}
VOID_ELEMENTS = {"area", "base", "br", "col", "embed", "hr", "img", "input",
                 "link", "meta", "param", "source", "track", "wbr"}
HEADINGS = {
    "primary theorems": "Primary semantic theorems",
    "coverage theorems": "Coverage theorems",
    "source-map theorems": "Source-map audit theorems",
    "Atom": "Semantic atoms",
    "ClaimId": "Claim identifiers",
    "StepId": "Step identifiers",
    "RouteId": "Route identifiers",
    "RouteKind": "Route kinds",
}
PARAGRAPH_LABELS = {
    "primary theorems": "Checked paper-local theorems",
    "coverage theorems": "Checked route-realization theorems",
    "source-map theorems": "Checked source-map theorems",
    "Atom": "Semantic atoms",
    "ClaimId": "Source claims",
    "StepId": "Source-ordered inference steps",
    "RouteId": "Independent argument routes",
    "RouteKind": "Argument-route classifications",
}
LEGACY_SECTION_ID = "formal-development-updates"
LEGACY_LABELS = {
    "primary theorems": "Additional checked paper-local implications",
    "coverage theorems": "Additional checked route-realization theorems",
    "source-map theorems": "Additional checked source-map theorems",
    "Atom": "Additional physical semantic atoms",
    "ClaimId": "Additional source-grounded claims",
    "StepId": "Additional source-ordered inference steps",
    "RouteId": "Additional argument routes",
    "RouteKind": "Additional argument-route classifications",
}


@dataclass
class Element:
    tag: str
    attributes: dict[str, str | None]
    start: int
    content_start: int
    parent: Element | None
    content_end: int = 0
    end: int = 0
    children: list[Element] = field(default_factory=list)
    text_parts: list[str] = field(default_factory=list)
    own_text_parts: list[str] = field(default_factory=list)

    @property
    def text(self) -> str:
        return " ".join("".join(self.text_parts).split())

    def ancestors(self):
        node = self
        while node is not None:
            yield node
            node = node.parent

    def descendants(self):
        for child in self.children:
            yield child
            yield from child.descendants()

    def has_class(self, name: str) -> bool:
        return name in (self.attributes.get("class") or "").split()

    def hidden(self) -> bool:
        for node in self.ancestors():
            style = re.sub(r"\s+", "", node.attributes.get("style") or "").lower()
            if (node.tag in {"script", "style", "template"}
                    or "hidden" in node.attributes
                    or (node.attributes.get("aria-hidden") or "").lower() == "true"
                    or "display:none" in style or "visibility:hidden" in style):
                return True
        return False


class LedgerParser(HTMLParser):
    def __init__(self, text: str):
        super().__init__(convert_charrefs=True)
        self.source = text
        self.offsets = [0]
        for line in text.splitlines(keepends=True):
            self.offsets.append(self.offsets[-1] + len(line))
        self.stack: list[Element] = []
        self.elements: list[Element] = []
        self.errors: list[str] = []
        self.comments: list[tuple[int, int]] = []
        self.feed(text)
        self.close()
        if self.stack:
            self.errors.append("unclosed elements in semantic identifier ledger")

    def position(self) -> int:
        line, column = self.getpos()
        return self.offsets[line - 1] + column

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if len(dict(attrs)) != len(attrs):
            self.errors.append("duplicate attributes in semantic-ledger HTML")
        start = self.position()
        end = start + len(self.get_starttag_text())
        node = Element(tag, dict(attrs), start, end, self.stack[-1] if self.stack else None)
        if node.parent is not None:
            node.parent.children.append(node)
        self.elements.append(node)
        if tag in VOID_ELEMENTS:
            node.content_end = node.end = end
        else:
            self.stack.append(node)

    def handle_startendtag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        self.handle_starttag(tag, attrs)
        if tag not in VOID_ELEMENTS:
            node = self.stack.pop()
            node.content_end = node.end = node.content_start

    def handle_endtag(self, tag: str) -> None:
        if not self.stack or self.stack[-1].tag != tag:
            self.errors.append(f"malformed semantic-ledger HTML at </{tag}>")
            return
        node = self.stack.pop()
        node.content_end = self.position()
        closing = self.source.find(">", node.content_end)
        node.end = len(self.source) if closing < 0 else closing + 1

    def handle_data(self, value: str) -> None:
        for node in self.stack:
            node.text_parts.append(value)
        if self.stack:
            self.stack[-1].own_text_parts.append(value)

    def handle_comment(self, value: str) -> None:
        start = self.position()
        end = self.source.find("-->", start)
        self.comments.append((start, len(self.source) if end < 0 else end + 3))


@dataclass
class IdentifierGroup:
    key: str
    owner: Element
    label: Element
    lists: list[Element]
    identifiers: tuple[str, ...]
    paragraph: bool = False


def _heading_key(text: str) -> str | None:
    label = re.sub(r"\s*\([0-9]+\)$", "", text)
    return next((key for key, value in HEADINGS.items() if value == label), None)


def _list_identifiers(node: Element, errors: list[str], *, label: Element | None = None) -> list[str]:
    codes = [child for child in node.children if child.tag == "code"]
    for code in codes:
        if code.hidden() or code.children or not code.text:
            errors.append("hidden, empty, or marked-up identifier in a semantic list")
        if code.attributes:
            errors.append("custom identifier attributes in a generated semantic list; preserve them separately")
    # A generated identifier run contains identifiers and separators only.
    allowed = {id(code) for code in codes}
    if label is not None:
        allowed.add(id(label))
    for child in node.children:
        if id(child) in allowed:
            continue
        if (child.tag != "span" or child.children or child.text.strip(" ,;.\u00b7-")
                or child.attributes not in ({}, {"aria-hidden": "true"})):
            errors.append("custom markup inside a generated semantic list; preserve it separately")
    if any(not re.fullmatch(r"\s*(?:[,;.\u00b7-]|and)?\s*", part)
           for part in node.own_text_parts):
        errors.append("custom text inside a generated semantic list; preserve it separately")
    return [code.text for code in codes if not code.hidden() and not code.children and code.text]


def identifier_groups(parser: LedgerParser) -> list[IdentifierGroup]:
    groups = []
    paragraphs_in_groups: set[int] = set()
    for node in parser.elements:
        marker = node.attributes.get("data-semantic-group")
        marked = "data-semantic-group" in node.attributes
        if not any(parent.attributes.get("id") in SCOPES for parent in node.ancestors()):
            if marked:
                parser.errors.append("marked semantic identifier group is outside a ledger")
            continue
        if not node.has_class("identifier-group") and not marked:
            continue
        headings = [child for child in node.children if re.fullmatch(r"h[1-6]", child.tag)]
        if len(headings) != 1:
            if marked or any(_heading_key(heading.text) for heading in headings):
                parser.errors.append("marked semantic group must have one visible heading")
            continue
        key = _heading_key(headings[0].text)
        if marked and (marker is None or marker != key):
            parser.errors.append("semantic group attribute disagrees with its visible heading")
        if key is None:
            continue
        if headings[0].children:
            parser.errors.append("custom markup inside a generated semantic heading")
        if node.hidden() or headings[0].hidden():
            parser.errors.append("hidden semantic identifier group")
        lists = [child for child in node.children if child.tag == "p" and child.has_class("identifier-run")
                 and not (child.children and child.children[0].tag == "strong"
                          and child.children[0].text.startswith("Selected ")
                          and child.children[0].text.endswith(":"))]
        identifiers = []
        for child in lists:
            paragraphs_in_groups.add(id(child))
            identifiers.extend(_list_identifiers(child, parser.errors))
        groups.append(IdentifierGroup(key, node, headings[0], lists, tuple(identifiers)))
    for node in parser.elements:
        if node.tag != "p" or id(node) in paragraphs_in_groups:
            continue
        if not any(parent.attributes.get("id") == "formal-ledger" for parent in node.ancestors()):
            continue
        if not node.children or node.children[0].tag != "strong":
            continue
        label = node.children[0]
        key = next((key for key, value in PARAGRAPH_LABELS.items() if label.text == value + ":"), None)
        if key is not None:
            if label.children:
                parser.errors.append("custom markup inside a generated semantic label")
            if node.hidden() or label.hidden():
                parser.errors.append("hidden semantic identifier paragraph")
            groups.append(IdentifierGroup(key, node, label, [node],
                tuple(_list_identifiers(node, parser.errors, label=label)), paragraph=True))
    return groups


def _managed_sections(parser: LedgerParser, groups: list[IdentifierGroup]) -> list[Element]:
    sections = [node for node in parser.elements if node.attributes.get("id") == SECTION_ID]
    if len(sections) > 1:
        parser.errors.append("duplicate managed semantic identifier sections")
    owners = {id(group.owner): group for group in groups}
    for section in sections:
        valid = (section.tag == "section"
                 and section.attributes == {"id": SECTION_ID, "class": "appendix-section"}
                 and not section.hidden() and len(section.children) >= 2
                 and not any(part.strip() for part in section.own_text_parts))
        for child, tag, value in zip(section.children[:2], ("h2", "p"), (SECTION_TITLE, SECTION_NOTE)):
            valid = valid and child.tag == tag and child.text == value and not child.children and not child.attributes
        for child in section.children[2:]:
            group = owners.get(id(child))
            if group is None:
                valid = False
                continue
            valid = (valid and child.tag == "div"
                     and child.attributes == {"class": "identifier-group", "data-semantic-group": group.key}
                     and len(child.children) == 2 and len(group.lists) == 1
                     and not group.label.attributes
                     and group.lists[0].attributes == {"class": "identifier-run"}
                     and not any(part.strip() for part in child.own_text_parts))
        if any(section.start <= start < section.end for start, _end in parser.comments):
            valid = False
        if not valid:
            parser.errors.append("custom or malformed managed semantic section; refusing to erase its content")
    return sections


def semantic_list_errors(text: str, expected: dict[str, list[str]]) -> list[str]:
    parser = LedgerParser(text)
    groups = identifier_groups(parser)
    _managed_sections(parser, groups)
    errors = parser.errors.copy()
    seen = Counter(group.key for group in groups)
    for key, names in expected.items():
        if names and not seen[key]:
            errors.append(f"missing complete displayed identifier group: {key}")
    for group in groups:
        names = expected.get(group.key, [])
        count = re.search(r"\(([0-9]+)\)$", group.label.text)
        if count and int(count[1]) != len(names):
            errors.append(f"{group.key}: displayed heading count disagrees with source")
        if group.identifiers != tuple(names):
            missing = list((Counter(names) - Counter(group.identifiers)).elements())
            extra = list((Counter(group.identifiers) - Counter(names)).elements())
            errors.append(f"{group.key}: displayed identifiers disagree with source order/content "
                          f"(missing {missing[:5]!r}, extra {extra[:5]!r})")
    return errors


def _codes(names: list[str], separator: str) -> str:
    return separator.join(f"<code>{escape(name)}</code>" for name in names)


def _removal_span(text: str, node: Element) -> tuple[int, int]:
    """Remove indentation with an isolated element, but preserve inline neighbors."""
    start = text.rfind("\n", 0, node.start) + 1
    newline = text.find("\n", node.end)
    end = len(text) if newline < 0 else newline
    if not text[start:node.start].strip() and not text[node.end:end].strip():
        return start, end + (newline >= 0)
    return node.start, node.end


def remove_legacy_semantic_updates(text: str) -> str:
    """Retire only the old generated appendix, never similarly named custom content."""
    parser = LedgerParser(text)
    sections = [node for node in parser.elements if node.attributes.get("id") == LEGACY_SECTION_ID]
    if not sections:
        return text
    if len(sections) != 1 or parser.errors:
        raise ValueError("ambiguous legacy semantic update section")
    section = sections[0]
    rows = []
    for child in section.children[2:]:
        if not child.children or child.children[0].text not in {value + ":" for value in LEGACY_LABELS.values()}:
            raise ValueError("custom legacy semantic update content; refusing to erase it")
        label = child.children[0]
        names = _list_identifiers(child, parser.errors, label=label)
        rows.append(f'<p><strong>{escape(label.text)}</strong> {_codes(names, ", ")}.</p>')
    canonical = (
        f'<section id="{LEGACY_SECTION_ID}" class="appendix-section">'
        '<div class="section-head"><span class="section-number">B</span>'
        '<h2>Subsequent checked formal developments</h2></div>'
        '<p>The following source-grounded definitions, inference steps, or theorems '
        "were added after this edition's original reconstruction. They remain part "
        'of the formal argument and its explicit epistemic boundaries.</p>'
        + ''.join(rows) + '</section>'
    )

    def shape(node: Element):
        return (node.tag, node.attributes,
                " ".join("".join(node.own_text_parts).split()),
                [shape(child) for child in node.children])

    if (parser.errors or shape(section) != shape(LedgerParser(canonical).elements[0])
            or any(section.start <= start < section.end for start, _ in parser.comments)):
        raise ValueError("custom legacy semantic update content; refusing to erase it")
    start, end = _removal_span(text, section)
    return text[:start] + text[end:]


def render_missing_groups(groups: dict[str, list[str]]) -> str:
    rows = []
    for key, names in groups.items():
        if names:
            rows.append(f'<div class="identifier-group" data-semantic-group="{escape(key, quote=True)}">'
                        f'<h3>{HEADINGS[key]} ({len(names)})</h3>'
                        f'<p class="identifier-run">{_codes(names, ", ")}</p></div>')
    return (f'<section id="{SECTION_ID}" class="appendix-section">\n'
            f'        <h2>{SECTION_TITLE}</h2>\n'
            f'        <p>{SECTION_NOTE}</p>\n'
            '        ' + "\n        ".join(rows) + '\n      </section>')


def synchronize_semantic_lists(text: str, expected: dict[str, list[str]]) -> str:
    parser = LedgerParser(text)
    groups = identifier_groups(parser)
    sections = _managed_sections(parser, groups)
    if parser.errors:
        raise ValueError("; ".join(dict.fromkeys(parser.errors)))
    edits: list[tuple[int, int, str]] = []
    seen = set()
    for group in groups:
        if any(node.attributes.get("id") == SECTION_ID for node in group.owner.ancestors()):
            continue
        seen.add(group.key)
        names = expected.get(group.key, [])
        if group.paragraph:
            start = group.label.end
            edits.append((start, group.owner.content_end, " " + _codes(names, ", ") + "."))
        else:
            edits.append((group.label.content_start, group.label.content_end,
                          f"{HEADINGS[group.key]} ({len(names)})"))
            body = _codes(names, '<span aria-hidden="true"> · </span>')
            if group.lists:
                edits.append((group.lists[0].content_start, group.lists[0].content_end, body))
                if any(node.attributes != {"class": "identifier-run"} for node in group.lists[1:]):
                    raise ValueError("custom attributes on a surplus semantic list; refusing to erase them")
                edits.extend((*_removal_span(text, node), "") for node in group.lists[1:])
            else:
                edits.append((group.label.end, group.label.end,
                              '\n            <p class="identifier-run">' + body + '</p>'))
    missing = {key: names for key, names in expected.items() if names and key not in seen}
    if sections:
        section = sections[0]
        if missing:
            edits.append((section.start, section.end, render_missing_groups(missing)))
        else:
            edits.append((*_removal_span(text, section), ""))
    elif missing:
        containers = [node for node in parser.elements if node.attributes.get("id") == "semantic-traceability"]
        if not containers:
            containers = [node for node in parser.elements if node.attributes.get("id") == "formal-ledger"]
        if not containers:
            containers = [node for node in parser.elements if node.tag == "main"]
        if len(containers) != 1:
            raise ValueError("cannot select one container for complete semantic identifier lists")
        end = containers[0].content_end
        edits.append((end, end, "      " + render_missing_groups(missing) + "\n    "))
    edits.sort()
    if any(left[1] > right[0] for left, right in zip(edits, edits[1:])):
        raise ValueError("overlapping semantic list edits")
    for start, end, replacement in reversed(edits):
        if replacement != text[start:end] and any(start <= position < end for position, _ in parser.comments):
            raise ValueError("custom comment inside a regenerated semantic list; refusing to erase it")
        text = text[:start] + replacement + text[end:]
    errors = semantic_list_errors(text, expected)
    if errors:
        raise ValueError("synchronized semantic lists remain invalid: " + "; ".join(errors))
    return text
