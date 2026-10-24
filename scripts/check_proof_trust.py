#!/usr/bin/env python3
"""Confine compiler-trusted reduction to auxiliary paper-provenance modules."""

from __future__ import annotations

from bisect import bisect_right
from dataclasses import dataclass
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[1]
ACTIVE_ROOT = ROOT / "PhysicsLogic"
NATIVE_DECISION = re.compile(r"\bnative_decide\b")
DECLARATION = re.compile(
    r"(?m)^[ \t]*(?P<modifiers>(?:(?:private|protected|noncomputable|unsafe|local|scoped)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|instance|example|opaque|axiom|"
    r"structure|class|inductive|syntax|macro_rules|macro|elab_rules|elab|"
    r"run_cmd|run_elab|builtin_initialize|initialize|attribute)\b"
    r"(?:\s+(?P<name>«[^»\n]+»|[^\s:(\[]+))?"
)
ALLOWED_AUXILIARY_NAMES = {"Coverage.lean", "SourceMap.lean"}
PAPER_AUXILIARY_NAMES = ALLOWED_AUXILIARY_NAMES | {"Fidelity.lean"}


@dataclass(frozen=True)
class NativeDecisionSite:
    line: int
    declaration: str
    kind: str


def production_lean_files(root: Path = ROOT) -> tuple[Path, ...]:
    """Discover production sources independently of the paper registries."""
    aggregator = root / "PhysicsLogic.lean"
    if not aggregator.is_file():
        raise FileNotFoundError(aggregator)
    return (aggregator, *sorted(
        path for path in (root / "PhysicsLogic").rglob("*.lean")
        if path.is_file()
    ))


def paper_module_role(path: Path, *, root: Path = ROOT) -> str | None:
    """Only exact paper auxiliary paths are exempt from semantic-file rules."""
    try:
        parts = path.relative_to(root / "PhysicsLogic").parts
    except ValueError:
        return None
    if len(parts) < 2 or parts[0] != "Papers" or path.suffix != ".lean":
        return None
    if len(parts) == 3 and parts[2] in PAPER_AUXILIARY_NAMES:
        return parts[2]
    return "semantic"


def auxiliary_paper_module(path: Path, *, root: Path = ROOT) -> bool:
    return paper_module_role(path, root=root) in ALLOWED_AUXILIARY_NAMES


def strip_lean_comments_and_strings(source: str, *, strict: bool = False) -> str:
    retained = list(source)
    index = 0
    block_depth = 0
    line_comment = False
    quoted = False
    escaped = False

    while index < len(source):
        current = source[index]
        following = source[index + 1] if index + 1 < len(source) else ""

        if line_comment:
            if current == "\n":
                line_comment = False
            else:
                retained[index] = " "
            index += 1
        elif block_depth:
            if current == "/" and following == "-":
                retained[index : index + 2] = [" ", " "]
                block_depth += 1
                index += 2
            elif current == "-" and following == "/":
                retained[index : index + 2] = [" ", " "]
                block_depth -= 1
                index += 2
            else:
                if current != "\n":
                    retained[index] = " "
                index += 1
        elif quoted:
            if current != "\n":
                retained[index] = " "
            if escaped:
                escaped = False
            elif current == "\\":
                escaped = True
            elif current == '"':
                quoted = False
            index += 1
        elif current == "-" and following == "-":
            retained[index : index + 2] = [" ", " "]
            line_comment = True
            index += 2
        elif current == "/" and following == "-":
            retained[index : index + 2] = [" ", " "]
            block_depth = 1
            index += 2
        elif current == '"':
            retained[index] = " "
            quoted = True
            index += 1
        else:
            index += 1

    if strict and (block_depth or quoted):
        raise ValueError("unterminated Lean block comment or string")
    return "".join(retained)


def mask_lean_attributes(visible_source: str, *, strict: bool = False) -> str:
    """Mask balanced attribute lists while preserving source offsets and lines."""
    retained = list(visible_source)
    index = 0
    depth = 0
    while index < len(visible_source):
        current = visible_source[index]
        if depth:
            if current == "[":
                depth += 1
            elif current == "]":
                depth -= 1
            if current != "\n":
                retained[index] = " "
            index += 1
        elif visible_source.startswith("@[", index):
            retained[index : index + 2] = [" ", " "]
            depth = 1
            index += 2
        else:
            index += 1
    if strict and depth:
        raise ValueError("unterminated Lean attribute list")
    return "".join(retained)


def lean_declaration_matches(source: str) -> list[re.Match[str]]:
    return list(
        DECLARATION.finditer(
            mask_lean_attributes(strip_lean_comments_and_strings(source))
        )
    )


def native_decision_sites(source: str) -> tuple[list[NativeDecisionSite], list[str]]:
    visible_source = strip_lean_comments_and_strings(source)
    declaration_source = mask_lean_attributes(visible_source)
    declarations = list(DECLARATION.finditer(declaration_source))
    declaration_offsets = [declaration.start() for declaration in declarations]
    sites: list[NativeDecisionSite] = []
    failures: list[str] = []

    for match in NATIVE_DECISION.finditer(visible_source):
        line = visible_source.count("\n", 0, match.start()) + 1
        if declaration_source[match.start() : match.end()].isspace():
            failures.append(
                f"line {line}: native_decide in declaration attributes is not a named theorem proof"
            )
            continue
        declaration_index = bisect_right(declaration_offsets, match.start()) - 1
        if declaration_index < 0:
            failures.append(f"line {line}: native_decide is outside a named theorem")
            continue
        declaration = declarations[declaration_index]
        kind = declaration.group("kind")
        name = declaration.group("name")
        if kind not in {"theorem", "lemma"} or not name:
            failures.append(
                f"line {line}: compiler-trusted native_decide belongs to "
                f"{kind} {name or '<anonymous>'}, not a named auxiliary theorem"
            )
            continue
        sites.append(NativeDecisionSite(line, name, kind))

    return sites, failures


def check_scanner_regressions() -> list[str]:
    sample = (
        '-- native_decide\n'
        '/- native_decide /- nested native_decide -/ -/\n'
        'def description : String := "escaped \\\" native_decide"\n'
        'private theorem finite_provenance : True := by\n'
        '  native_decide\n'
    )
    sites, failures = native_decision_sites(sample)
    if failures or sites != [NativeDecisionSite(5, "finite_provenance", "theorem")]:
        return ["nested comments, escaped strings, or theorem ownership evade proof-trust scanning"]

    sites, failures = native_decision_sites("def trusted : True := by native_decide\n")
    if sites or len(failures) != 1 or "def trusted" not in failures[0]:
        return ["native_decide inside an auxiliary definition is not rejected"]

    attributed = (
        "@[simp, test (nested := [one, two])] private theorem first : True := by native_decide\n"
        "@[simp,\n  test] protected lemma second : True := by native_decide\n"
    )
    sites, failures = native_decision_sites(attributed)
    if failures or [(site.declaration, site.kind) for site in sites] != [
        ("first", "theorem"), ("second", "lemma")
    ]:
        return ["attributed theorem or lemma ownership is not recognized"]

    attributed_definition = (
        "theorem earlier : True := by trivial\n"
        "@[simp] def concealed : True := by native_decide\n"
    )
    sites, failures = native_decision_sites(attributed_definition)
    if sites or len(failures) != 1 or "def concealed" not in failures[0]:
        return ["an attributed definition borrows the preceding theorem's proof trust"]

    sites, failures = native_decision_sites(
        "@[test (by native_decide)] theorem attributed : True := by trivial\n"
    )
    if sites or len(failures) != 1 or "declaration attributes" not in failures[0]:
        return ["masking declaration attributes hides a native_decide site"]

    sites, failures = native_decision_sites(
        "theorem nested_option : True := by\n"
        "  set_option maxRecDepth 1024 in\n  native_decide\n"
    )
    if failures or [site.declaration for site in sites] != ["nested_option"]:
        return ["a tactic-local option is mistaken for a new declaration"]

    for command in ("macro_rules", "elab", "run_cmd", "initialize", "structure"):
        sites, failures = native_decision_sites(
            "theorem earlier : True := by trivial\n"
            f"{command} concealed := by native_decide\n"
        )
        if sites or len(failures) != 1 or command not in failures[0]:
            return [f"{command} borrows the preceding theorem's proof trust"]

    outside = ACTIVE_ROOT / "Framework" / "Unapproved.lean"
    nested = ACTIVE_ROOT / "Papers" / "Example" / "Nested" / "Coverage.lean"
    approved = ACTIVE_ROOT / "Papers" / "Example" / "Coverage.lean"
    if auxiliary_paper_module(outside) or auxiliary_paper_module(nested):
        return ["non-paper or nested paths evade the auxiliary-module boundary"]
    if not auxiliary_paper_module(approved):
        return ["the approved exact paper-coverage module is not recognized"]

    return []


def main() -> int:
    failures = check_scanner_regressions()
    auxiliary_files = 0
    auxiliary_sites = {name: 0 for name in sorted(ALLOWED_AUXILIARY_NAMES)}
    auxiliary_declarations: set[tuple[Path, str]] = set()

    for path in production_lean_files(ROOT):
        sites, ownership_failures = native_decision_sites(path.read_text())
        if not sites and not ownership_failures:
            continue
        if auxiliary_paper_module(path, root=ROOT) and not ownership_failures:
            auxiliary_files += 1
            auxiliary_sites[path.name] += len(sites)
            auxiliary_declarations.update(
                (path, site.declaration) for site in sites
            )
            continue
        if not auxiliary_paper_module(path, root=ROOT):
            lines = sorted({site.line for site in sites})
            failures.append(
                f"{path.relative_to(ROOT)}:{','.join(map(str, lines))}: "
                "compiler-trusted native_decide is forbidden outside auxiliary "
                "paper source maps and coverage modules"
            )
        failures.extend(
            f"{path.relative_to(ROOT)}:{failure}"
            for failure in ownership_failures
        )

    if failures:
        for failure in failures:
            print(failure, file=sys.stderr)
        return 1

    print(
        "Proof-trust boundary passed: compiler-assisted finite checks are "
        f"confined to {auxiliary_sites['SourceMap.lean']} source-map sites and "
        f"{auxiliary_sites['Coverage.lean']} semantic-coverage sites across "
        f"{len(auxiliary_declarations)} named auxiliary theorems in "
        f"{auxiliary_files} paper modules; nested comments, strings, "
        "non-theorem declarations, and non-auxiliary paths are excluded."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
