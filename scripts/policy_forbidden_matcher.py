"""Compile exhaustive forbidden-policy patterns without changing regex semantics."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
import re


_LEADING_LITERAL = re.compile(
    r"^(?:\(\?[a-zA-Z-]+\))?\^?(?:\\s[+*])?(?:\\b)?"
    r"([A-Za-z_][A-Za-z0-9_']*)"
)
_DECLARATION_LITERAL = re.compile(
    r"^(?:\(\?[a-zA-Z-]+\))?\^def ([A-Za-z_][A-Za-z0-9_']*)"
)


@dataclass(frozen=True, slots=True)
class ForbiddenPolicyPattern:
    expression: re.Pattern[str]
    description: str
    required_literals: tuple[str, ...] | None


def _top_level_branches(pattern: str) -> tuple[str, ...]:
    branches: list[str] = []
    depth = 0
    in_character_class = False
    escaped = False
    start = 0

    for index, character in enumerate(pattern):
        if escaped:
            escaped = False
            continue
        if character == "\\":
            escaped = True
            continue
        if in_character_class:
            if character == "]":
                in_character_class = False
            continue
        if character == "[":
            in_character_class = True
        elif character == "(":
            depth += 1
        elif character == ")":
            depth -= 1
        elif character == "|" and depth == 0:
            branches.append(pattern[start:index])
            start = index + 1

    branches.append(pattern[start:])
    return tuple(branches)


def _required_branch_literal(branch: str) -> str | None:
    declaration = _DECLARATION_LITERAL.match(branch)
    if declaration is not None:
        return declaration.group(1)

    match = _LEADING_LITERAL.match(branch)
    if match is None:
        return None
    if match.end() < len(branch) and branch[match.end()] in "?*{":
        return None
    return match.group(1)


def compile_forbidden_patterns(
    patterns: Mapping[str, str],
) -> tuple[ForbiddenPolicyPattern, ...]:
    compiled: list[ForbiddenPolicyPattern] = []
    for expression, description in patterns.items():
        regex = re.compile(expression)
        literals: list[str] = []
        if not regex.flags & re.IGNORECASE:
            for branch in _top_level_branches(expression):
                literal = _required_branch_literal(branch)
                if literal is None:
                    literals.clear()
                    break
                literals.append(literal)
        compiled.append(
            ForbiddenPolicyPattern(regex, description, tuple(literals) or None)
        )
    return tuple(compiled)


def forbidden_descriptions(
    text: str, patterns: tuple[ForbiddenPolicyPattern, ...]
) -> tuple[str, ...]:
    return tuple(
        pattern.description
        for pattern in patterns
        if (
            pattern.required_literals is None
            or any(literal in text for literal in pattern.required_literals)
        )
        and pattern.expression.search(text) is not None
    )
