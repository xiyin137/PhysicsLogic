r"""Indexed counts for the policy's literal, complete-line text assertions.

This preserves ``(?m)^`` + re.escape(literal) + ``\s*$`` counts. It is not a
Lean parser: comments, strings, and command semantics belong to the existing
source and elaborated checks. Only nonempty, newline-free literals ending in
a non-whitespace character are supported.
"""

from collections import Counter
from functools import lru_cache


@lru_cache(maxsize=8)
def _line_counts(source: str) -> Counter[str]:
    # Only LF is a regex MULTILINE boundary. splitlines() would also split
    # vertical tabs, form feeds, NEL, and Unicode line/paragraph separators.
    return Counter(line.rstrip() for line in source.split("\n"))


def count_exact_lines(source: str, literal: str) -> int:
    if not literal or "\n" in literal or literal[-1].isspace():
        raise ValueError("exact-line literal must be nonempty, LF-free, and end in non-whitespace")
    return _line_counts(source)[literal]
