"""Indexed lexical source guards, complementary to Lean's compiler checks.

These guards inspect declaration text, not elaborated semantics. They reject
ambiguous names and preserve source offsets through comments and attributes.
Only a closed, single-declaration edit can use the local mutation fast path.
"""

from __future__ import annotations

from bisect import bisect_right
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
import re

from check_proof_trust import (
    DECLARATION,
    mask_lean_attributes,
    strip_lean_comments_and_strings,
)


SourceContract = tuple[str, str, tuple[str, ...], tuple[str, ...]]
SourceMutation = tuple[str, str, str, str]
SCOPE_COMMAND = re.compile(
    r"(?m)^[ \t]*(?:noncomputable[ \t]+)?"
    r"(?P<kind>namespace|section|end)\b(?P<tail>[^\n]*)"
)
OTHER_COMMAND = re.compile(
    r"(?m)^[ \t]*(?:set_option|variable|variables|universe|universes|"
    r"open|export|include|omit|import|mutual|noncomputable[ \t]+section)\b|^[ \t]*#"
)
NAME_PART_PATTERN = r"«[^»\n]+»|[\w'][\w'!?]*"
NAME = re.compile(rf"(?:{NAME_PART_PATTERN})(?:\.(?:{NAME_PART_PATTERN}))*\Z")
NAME_PART = re.compile(NAME_PART_PATTERN)


def model_profile_errors(
    source: str, namespace: tuple[str, ...], context_type: str,
    profiles: dict[str, tuple[str, ...]], label: str,
) -> list[str]:
    """Apply reviewed model profiles and retain fallback guards on other declarations."""
    context = re.compile(r":\s*" + re.escape(context_type) + r"\b")
    declarations = [declaration for declaration in LeanSourceIndex(source).declarations
                    if declaration.namespace[:len(namespace)] == namespace]
    models = [declaration for declaration in declarations
              if declaration.kind == "def" and context.search(declaration.visible)]
    relative_name = lambda declaration: ".".join((*declaration.namespace[len(namespace):], declaration.short_name))
    names = [relative_name(declaration) for declaration in models]
    failures: list[str] = []
    if len(names) != len(set(names)):
        failures.append(f"{label}: duplicate context model declaration")
    if set(names) != set(profiles):
        failures.append(f"{label}: unreviewed or missing context model profile")
    fallback = tuple(dict.fromkeys(fragment for fragments in profiles.values() for fragment in fragments))
    for declaration in declarations:
        name = relative_name(declaration)
        for forbidden in profiles.get(name, fallback):
            if forbidden in declaration.normalized:
                failures.append(f"{label}: {name} contains forbidden model fragment {forbidden}")
    return failures


@dataclass(frozen=True)
class Declaration:
    name: str
    short_name: str
    namespace: tuple[str, ...]
    kind: str
    start: int
    stop: int
    line: int
    raw: str
    visible: str

    @property
    def normalized(self) -> str:
        return " ".join(self.visible.split())


class LeanSourceIndex:
    def __init__(self, source: str, namespace: tuple[str, ...] = ()) -> None:
        self.source = source
        self.visible = mask_lean_attributes(
            strip_lean_comments_and_strings(source, strict=True), strict=True
        )
        masked = self.visible
        matches = list(DECLARATION.finditer(masked))
        self.declaration_commands = len(matches)
        scopes = list(SCOPE_COMMAND.finditer(masked))
        other = list(OTHER_COMMAND.finditer(masked))
        self.scope_changes = bool(scopes)
        self.other_commands = bool(other)
        boundaries = sorted({len(source), *(m.start() for m in matches + scopes + other)})
        newlines = [m.start() for m in re.finditer("\n", source)]
        events = sorted(
            [(m.start(), "declaration", m) for m in matches]
            + [(m.start(), "scope", m) for m in scopes],
            key=lambda event: event[0],
        )
        frames: list[tuple[str, tuple[str, ...]]] = []
        current = namespace
        declarations: list[Declaration] = []
        by_name: dict[str, list[Declaration]] = defaultdict(list)
        by_short_name: dict[str, list[Declaration]] = defaultdict(list)
        for _offset, event, match in events:
            if event == "scope":
                kind, label = match.group("kind"), match.group("tail").strip()
                if label and NAME.fullmatch(label) is None:
                    raise ValueError(f"unsupported Lean scope command: {match.group(0).strip()}")
                if kind == "end":
                    if not frames:
                        raise ValueError("Lean scope closes outside the indexed source")
                    opened, previous = frames.pop()
                    if label and label != opened:
                        raise ValueError(f"Lean scope end {label!r} does not match {opened!r}")
                    current = previous
                else:
                    if kind == "namespace" and not label:
                        raise ValueError("Lean namespace needs a name")
                    frames.append((label, current))
                    if kind == "namespace":
                        parts = tuple(NAME_PART.findall(label))
                        current = parts[1:] if parts[0] == "_root_" else current + parts
                continue
            local_name = match.group("name")
            if not local_name or NAME.fullmatch(local_name) is None:
                continue
            parts = tuple(NAME_PART.findall(local_name))
            qualified = parts[1:] if parts[0] == "_root_" else current + parts
            start = match.start()
            stop = boundaries[bisect_right(boundaries, start)]
            declaration = Declaration(
                ".".join(qualified), parts[-1], current, match.group("kind"),
                start, stop, bisect_right(newlines, start) + 1,
                source[start:stop], self.visible[start:stop],
            )
            declarations.append(declaration)
            by_name[declaration.name].append(declaration)
            by_short_name[declaration.short_name].append(declaration)
        # Lean closes remaining sections and namespaces at end of file.
        self.open_scopes = tuple(frames)
        self.declarations = tuple(declarations)
        self.by_name = dict(by_name)
        self.by_short_name = dict(by_short_name)

    def resolve(self, name: str) -> Declaration | None:
        if NAME.fullmatch(name) is None:
            raise ValueError(f"unsupported Lean declaration name: {name!r}")
        parts = tuple(NAME_PART.findall(name))
        if parts and parts[0] == "_root_":
            candidates = self.by_name.get(".".join(parts[1:]), ())
        elif len(parts) > 1:
            candidates = self.by_name.get(name, ())
        else:
            candidates = self.by_short_name.get(name, ())
        if len(candidates) > 1:
            choices = ", ".join(f"{d.name}:{d.line}" for d in candidates)
            raise ValueError(f"ambiguous Lean declaration {name!r}: {choices}")
        return candidates[0] if candidates else None


@lru_cache(maxsize=128)
def source_index(source: str) -> LeanSourceIndex:
    """Cache by immutable source contents, never by path or modification time."""
    return LeanSourceIndex(source)


def declaration_block(source: str, name: str, *, visible: bool = False) -> str | None:
    try:
        declaration = source_index(source).resolve(name)
    except ValueError:
        return None
    if declaration is None:
        return None
    return declaration.visible if visible else declaration.raw


def index_contract_errors(
    index: LeanSourceIndex, contracts: tuple[SourceContract, ...], label: str
) -> list[str]:
    failures: list[str] = []
    for path, name, required, forbidden in contracts:
        try:
            declaration = index.resolve(name)
        except ValueError as error:
            failures.append(f"{label} source contract {path}: {error}")
            continue
        if declaration is None:
            failures.append(f"{label} source contract lost {path}:{name}")
            continue
        normalized = declaration.normalized
        for fragment in required:
            if fragment not in normalized:
                failures.append(f"{label} source contract {name} lost {fragment!r}")
        for fragment in forbidden:
            if fragment in normalized:
                failures.append(f"{label} source contract {name} reintroduced {fragment!r}")
    return failures


def named_source_contract(
    sources: dict[str, str], contracts: tuple[SourceContract, ...], label: str
) -> list[str]:
    grouped: dict[str, list[SourceContract]] = defaultdict(list)
    for contract in contracts:
        grouped[contract[0]].append(contract)
    failures: list[str] = []
    for path, selected in grouped.items():
        try:
            index = source_index(sources[path])
        except (KeyError, ValueError) as error:
            failures.append(f"{label} cannot index {path}: {error}")
            continue
        failures.extend(index_contract_errors(index, tuple(selected), label))
    return failures


def mutation_contract_errors(
    sources: dict[str, str], contracts: tuple[SourceContract, ...],
    mutation: SourceMutation, label: str, *, local: bool = True,
) -> list[str]:
    """Check one actual source edit; local=False is the full-file reference path."""
    path, name, original, replacement = mutation
    selected = tuple(c for c in contracts if c[0] == path)
    target = tuple(c for c in selected if c[1] == name)
    if not target:
        raise ValueError(f"mutation has no named source contract: {path}:{name}")
    if not original or original == replacement:
        raise ValueError(f"mutation is empty or unchanged: {path}:{name}")
    index = source_index(sources[path])
    declaration = index.resolve(name)
    if declaration is None or original not in declaration.raw:
        raise ValueError(f"mutation did not find {path}:{name}:{original!r}")
    changed = declaration.raw.replace(original, replacement, 1)
    if local and (declaration.stop == len(index.source) or changed.endswith("\n")):
        try:
            candidate = LeanSourceIndex(changed, declaration.namespace)
            if (not candidate.scope_changes and not candidate.other_commands
                    and candidate.declaration_commands == 1
                    and len(candidate.declarations) == 1
                    and candidate.declarations[0].name == declaration.name):
                affected = tuple(c for c in selected if index.resolve(c[1]) is declaration)
                return index_contract_errors(candidate, affected, label)
        except ValueError:
            pass
    variant = index.source[:declaration.start] + changed + index.source[declaration.stop:]
    try:
        candidate = LeanSourceIndex(variant)
    except ValueError as error:
        return [f"{label} cannot index mutated {path}:{name}: {error}"]
    return index_contract_errors(candidate, selected, label)


def source_mutation_regressions(
    sources: dict[str, str], contracts: tuple[SourceContract, ...],
    mutations: tuple[SourceMutation, ...], label: str, *, reference: bool = False,
) -> list[str]:
    failures = named_source_contract(sources, contracts, label)
    if failures:
        return failures
    for mutation in mutations:
        try:
            rejected = mutation_contract_errors(sources, contracts, mutation, label)
            if reference:
                full = mutation_contract_errors(sources, contracts, mutation, label, local=False)
                if rejected != full:
                    failures.append(
                        f"{label} local mutation check disagrees with full-file reference: "
                        f"{mutation[0]}:{mutation[1]}"
                    )
        except (KeyError, ValueError) as error:
            failures.append(f"{label} invalid source mutation: {error}")
            continue
        if not rejected:
            failures.append(
                f"{label} source contract accepted mutation in {mutation[1]}: {mutation[2]!r}"
            )
    return failures
