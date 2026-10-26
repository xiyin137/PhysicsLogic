"""Attach bounded, source-pinned Lean excerpts to already extracted inventories.

This is presentation metadata, not another semantic extraction. Exact elaborated
types remain authoritative for implicit parameters and surrounding context.
"""

from __future__ import annotations

from bisect import bisect_right
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import re

from check_proof_trust import strip_lean_comments_and_strings
from lean_source_contracts import Declaration, LeanSourceIndex


CONTEXT = (
    "This excerpt is copied from the pinned source declaration. Its surrounding imports, "
    "namespace, section variables, notation and attributes outside the declaration may be "
    "omitted; it is not a standalone Lean file. The exact elaborated specification below "
    "retains the actual implicit parameters and selected instances. Source display is not "
    "new proof evidence or human semantic approval."
)


def _trivia_spans(source: str) -> list[tuple[int, int, str]]:
    """Locate comments and attributes without mistaking string contents for them."""
    spans: list[tuple[int, int, str]] = []
    position = 0
    while position < len(source):
        if source[position] == '"':
            position += 1
            while position < len(source):
                if source[position] == "\\":
                    position += 2
                elif source[position] == '"':
                    position += 1
                    break
                else:
                    position += 1
        elif source.startswith("--", position):
            stop = source.find("\n", position)
            stop = len(source) if stop < 0 else stop
            spans.append((position, stop, "comment"))
            position = stop
        elif source.startswith("/-", position):
            start, depth = position, 1
            position += 2
            while position < len(source) and depth:
                if source.startswith("/-", position):
                    depth += 1
                    position += 2
                elif source.startswith("-/", position):
                    depth -= 1
                    position += 2
                else:
                    position += 1
            if depth:
                raise ValueError("Unterminated source comment")
            spans.append((start, position, "doc" if source.startswith("/--", start) else "comment"))
        else:
            position += 1
    visible = strip_lean_comments_and_strings(source, strict=True)
    position = 0
    while position < len(visible):
        if not visible.startswith("@[", position):
            position += 1
            continue
        start, depth = position, 1
        position += 2
        while position < len(visible) and depth:
            depth += (visible[position] == "[") - (visible[position] == "]")
            position += 1
        if depth:
            raise ValueError("Unterminated source attribute")
        spans.append((start, position, "attribute"))
    # Comments inside an attribute are part of that single outer trivia unit.
    # Keeping both would let an inner comment obscure the attribute's end when
    # removing the next declaration's leading material.
    outer: list[tuple[int, int, str]] = []
    for span in sorted(spans):
        if not outer or span[1] > outer[-1][1]:
            outer.append(span)
    return outer


class _Source:
    def __init__(self, path: str, contents: bytes, compiler: dict | None):
        self.path = path
        self.hash = sha256(contents).hexdigest()
        self.text = contents.decode("utf-8")
        self.index = LeanSourceIndex(self.text)
        self.trivia = _trivia_spans(self.text)
        self.newlines = [index for index, character in enumerate(self.text) if character == "\n"]
        self.lines = self.text.splitlines(keepends=True)
        self.line_offsets = [0]
        for line in self.lines:
            self.line_offsets.append(self.line_offsets[-1] + len(line))
        self.compiler = compiler

    def line(self, offset: int) -> int:
        return bisect_right(self.newlines, offset - 1) + 1

    def lexical_span(self, declaration: Declaration) -> tuple[int, int]:
        start = declaration.start
        for left, right, kind in reversed(self.trivia):
            if right > start:
                continue
            if self.text[right:start].strip() or kind not in {"doc", "attribute"}:
                break
            start = left
        line_start = self.text.rfind("\n", 0, start) + 1
        if not self.text[line_start:start].strip():
            start = line_start
        stop = declaration.stop
        while stop > start and self.text[stop - 1].isspace():
            stop -= 1
        # A lexical declaration block can contain the next command's leading
        # doc comment or multiline attribute. Remove only trailing trivia;
        # string literals are never trivia and are retained in full.
        for left, right, _kind in reversed(self.trivia):
            if right > stop:
                continue
            if left < declaration.start or self.text[right:stop].strip():
                break
            line_start = self.text.rfind("\n", 0, left) + 1
            if self.text[line_start:left].strip():
                break
            stop = left
            while stop > start and self.text[stop - 1].isspace():
                stop -= 1
        return start, stop

    def _offset(self, line: int, column: int) -> int:
        """Lean .ilean v5 ranges use zero-based LSP UTF-16 coordinates."""
        if type(line) is not int or type(column) is not int or line < 0 or column < 0:
            raise ValueError("Invalid compiler source position")
        if line == len(self.lines) and column == 0:
            return len(self.text)
        if line >= len(self.lines):
            raise ValueError("Compiler source line is outside source")
        units = 0
        for index, character in enumerate(self.lines[line]):
            if units == column:
                return self.line_offsets[line] + index
            units += 2 if ord(character) > 0xFFFF else 1
            if units > column:
                raise ValueError("Compiler source column splits a Unicode character")
        if units == column:
            return self.line_offsets[line + 1]
        raise ValueError("Compiler source column is outside source")

    def _only_trivia(self, start: int, stop: int) -> bool:
        cursor = start
        for left, right, _kind in self.trivia:
            if right <= cursor or left >= stop:
                continue
            if self.text[cursor:max(cursor, left)].strip():
                return False
            cursor = min(stop, right)
        return not self.text[cursor:stop].strip()

    def span(self, declaration: Declaration, full_name: str) -> tuple[int, int, str]:
        start, stop = self.lexical_span(declaration)
        encoded = self.compiler.get("decls", {}).get(full_name) if self.compiler else None
        if isinstance(encoded, list) and len(encoded) >= 8:
            try:
                left, right = self._offset(*encoded[:2]), self._offset(*encoded[2:4])
                header = declaration.start
                while header < stop and self.index.visible[header].isspace():
                    header += 1
                # Reject stale/truncated ranges rather than dropping later fields
                # or a changed data body. Compiler ranges may exclude final comments.
                if (start <= left <= header < right <= declaration.stop
                        and self._only_trivia(start, left)
                        and self._only_trivia(right, stop)):
                    return left, right, "compiler-declaration-range"
            except (TypeError, ValueError):
                pass
        return start, stop, "indexed-declaration-range"


@lru_cache(maxsize=128)
def _indexed_source(path: str, contents: bytes, compiler_contents: bytes | None,
                    module: str) -> _Source:
    """Reuse pure indexing only when every source/metadata byte is identical.

    The caller still reads current files and validates their pinned hashes before
    consulting this cache. No path, timestamp, prior audit verdict, or previously
    enriched report can substitute for those checks.
    """
    compiler = None
    if compiler_contents is not None:
        try:
            candidate = json.loads(compiler_contents)
            if candidate.get("version") == 5 and candidate.get("module") == module:
                compiler = candidate
        except (ValueError, UnicodeDecodeError):
            pass
    return _Source(path, contents, compiler)


def _source_path(module: str, mappings: dict) -> str | None:
    path = mappings.get(module)
    if path is None and (module == "PhysicsLogic" or module.startswith("PhysicsLogic.")):
        path = module.replace(".", "/") + ".lean"
    if not isinstance(path, str):
        return None
    parsed = PurePosixPath(path)
    if parsed.is_absolute() or ".." in parsed.parts or parsed.suffix != ".lean" or "\\" in path:
        raise ValueError(f"Invalid companion source path: {path!r}")
    return parsed.as_posix()


def _authored(source: _Source, node: dict) -> Declaration | None:
    name = node["name"]
    candidates = source.index.by_name.get(name, ())
    private = False
    if not candidates:
        match = re.fullmatch(r"_private\." + re.escape(node.get("module", "")) + r"\.\d+\.(.+)", name)
        if match:
            candidates = source.index.by_name.get(match.group(1), ())
            private = True
    if len(candidates) != 1:
        return None
    declaration = candidates[0]
    start, _stop = source.lexical_span(declaration)
    line = node.get("sourceLine")
    if type(line) is not int or not source.line(start) <= line <= declaration.line:
        return None
    if private and not re.match(r"\s*(?:(?:noncomputable|unsafe)\s+)*private\b", declaration.visible):
        return None
    return declaration


def enrich_source_snippets(report: dict, *, source_root: Path,
                           source_files: dict[str, str] | None = None) -> dict:
    """Return new node dictionaries with verified, declaration-sized source previews.

    Paper inventories carry their extraction snapshot. Review callers pass their
    original ``sourceFiles`` hash map. Missing pinning produces an honest fallback;
    a mismatched pinned source is an error, never silently refreshed evidence.
    """
    root = Path(source_root).resolve()
    expected = source_files if source_files is not None else report.get("sourceFiles")
    if isinstance(expected, dict) and report.get("sourceSnapshot") and not report.get("paper"):
        fingerprint = sha256(json.dumps(expected, sort_keys=True, ensure_ascii=True,
                                        separators=(",", ":")).encode()).hexdigest()
        if fingerprint != report["sourceSnapshot"]:
            raise ValueError("Review source hashes do not match the elaborated source snapshot")
    paper_pin = False
    if expected is None and report.get("paper") and report.get("sourceSnapshot"):
        from companion_inventory import inventory_source_snapshot
        if inventory_source_snapshot(root) != report["sourceSnapshot"]:
            raise ValueError("Paper source changed after the elaborated inventory snapshot")
        paper_pin = True
    result = dict(report)
    nodes = [{key: value for key, value in node.items()
              if key not in {"sourceSnippet", "sourceSnippetUnavailable"}} for node in report["nodes"]]
    result["nodes"] = nodes
    result["externalNodes"] = [
        {key: value for key, value in node.items()
         if key not in {"sourceSnippet", "sourceSnippetUnavailable"}}
        for node in report.get("externalNodes", [])
    ]
    indexed_nodes = {node["name"]: node for node in nodes}
    owners: dict[str, set[str]] = {}
    for node in nodes:
        for field in node.get("fields", []):
            owners.setdefault(field["name"], set()).add(node["name"])
        for parent in node.get("parents", []):
            owners.setdefault(parent["projection"], set()).add(node["name"])
        if node.get("constructorInductive"):
            owners.setdefault(node["name"], set()).add(node["constructorInductive"])
    sources: dict[str, _Source | str] = {}
    pinned: dict[str, str] = {}
    mappings = report.get("moduleSources", {})

    def obtain(node: dict) -> _Source | str:
        module = node.get("module", "")
        path = _source_path(module, mappings)
        if path is None:
            return "No authoritative local source path is recorded for this module."
        if not paper_pin and (not isinstance(expected, dict) or path not in expected):
            return "This module's source bytes are not pinned in the available extraction snapshot."
        if path in sources:
            return sources[path]
        absolute = (root / path).resolve()
        if not absolute.is_relative_to(root):
            raise ValueError(f"Companion source path escapes the source root: {path}")
        if not absolute.is_file():
            sources[path] = "The pinned local source file is unavailable; use the exact elaborated specification shown in this panel."
            return sources[path]
        raw = absolute.read_bytes()
        file_hash = sha256(raw).hexdigest()
        if not paper_pin and expected[path] != file_hash:
            raise ValueError(f"Companion source changed after extraction: {path}")
        compiler_path = root / ".lake/build/lib/lean" / (module.replace(".", "/") + ".ilean")
        compiler_contents = compiler_path.read_bytes() if compiler_path.is_file() else None
        try:
            sources[path] = _indexed_source(path, raw, compiler_contents, module)
        except (ValueError, UnicodeDecodeError):
            sources[path] = "This declaration's source syntax cannot be indexed reliably; use its exact elaborated specification shown in this panel."
        pinned[path] = file_hash
        return sources[path]

    for node in nodes:
        if node.get("proofValued"):
            node["sourceSnippetUnavailable"] = (
                "This axiom or generated trust declaration has no checked proof body; its exact type is shown in this panel."
                if node.get("kind") == "axiom" else
                "Proof implementations are outside this meaning inventory; the exact statement and assumptions are shown in this panel."
            )
            continue
        source = obtain(node)
        declaration = _authored(source, node) if isinstance(source, _Source) else None
        match, target = "declaration", node
        if declaration is None and len(owners.get(node["name"], ())) == 1:
            owner_name = next(iter(owners[node["name"]]))
            owner = indexed_nodes.get(owner_name)
            if owner is not None and owner.get("module") == node.get("module"):
                owner_source = obtain(owner)
                owner_declaration = _authored(owner_source, owner) if isinstance(owner_source, _Source) else None
                if owner_declaration and owner_declaration.kind in {"structure", "class", "inductive"}:
                    source, declaration, match, target = owner_source, owner_declaration, "owning-declaration", owner
        if declaration is None:
            node["sourceSnippetUnavailable"] = source if isinstance(source, str) else (
                "No uniquely matched authored declaration is available for this generated or unmatched name; "
                "the exact elaborated specification is shown in this panel."
            )
            continue
        start, stop, extraction = source.span(declaration, target["name"])
        label = "Original Lean declaration" if match == "declaration" else "Owning Lean declaration for this generated entry"
        node["sourceSnippet"] = {
            "code": source.text[start:stop], "path": source.path,
            "startLine": source.line(start), "endLine": source.line(max(start, stop - 1)),
            "declaration": declaration.name, "match": match, "label": label,
            "context": CONTEXT, "sourceSha256": source.hash, "rangeSource": extraction,
        }
    # Record exactly which source bytes supplied the presentation. This does not
    # replace the elaborated inventory's own snapshot or grant semantic approval.
    if paper_pin and inventory_source_snapshot(root) != report["sourceSnapshot"]:
        raise ValueError("Paper source changed while preparing declaration previews")
    result["sourceSnippetSources"] = dict(sorted(pinned.items()))
    return result
