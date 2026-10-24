"""Differential tests for exact-line audit counts and content-keyed caching."""

from __future__ import annotations

from collections import Counter
import io
from pathlib import Path
import random
import re
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from policy_line_index import _line_counts, count_exact_lines


def reference_count(source: str, literal: str) -> int:
    return len(re.findall(r"(?m)^" + re.escape(literal) + r"\s*$", source))


class PolicyLineIndexTests(unittest.TestCase):
    def setUp(self) -> None:
        _line_counts.cache_clear()

    def assert_reference(self, source: str, literal: str) -> None:
        self.assertEqual(count_exact_lines(source, literal), reference_count(source, literal))

    def test_complete_names_and_duplicate_registrations(self) -> None:
        literal = "#check PhysicsLogic.Example.response"
        source = "\n".join((literal, literal + "?", literal + "_extra", " " + literal,
                            literal + " -- comment", literal + "\t", "prefix " + literal))
        self.assertEqual(count_exact_lines(source, literal), 2)
        self.assert_reference(source, literal)
        self.assertEqual(count_exact_lines(source, literal + "!"), 0)

    def test_raw_text_behavior_is_not_relabelled_as_lean_parsing(self) -> None:
        literal = "assert_foundational_axioms PhysicsLogic.Example.result"
        source = "/-\n" + literal + "\n-/\n" + literal + "\n"
        self.assertEqual(count_exact_lines(source, literal), 2)
        self.assert_reference(source, literal)

    def test_whitespace_and_line_boundaries_match_regex_exactly(self) -> None:
        literals = ("#check X", "#print axioms X", "  X")
        spaces = ("", " ", "\t", "\r", "\v", "\f", "\x1c", "\x1d", "\x1e", "\x1f",
                  "\x85", "\u00a0", "\u1680", "\u2000", "\u2007", "\u2028", "\u2029",
                  "\u202f", "\u205f", "\u3000", "\n", "\r\n", "\n\n")
        for literal in literals:
            for whitespace in spaces:
                for source in (literal + whitespace, "prefix" + whitespace + literal,
                               literal + whitespace + literal,
                               literal + whitespace + "\n" + literal,
                               "\n" + whitespace + literal + "\n"):
                    with self.subTest(literal=literal, whitespace=repr(whitespace), source=repr(source)):
                        self.assert_reference(source, literal)

    def test_punctuation_and_unicode_are_literal(self) -> None:
        for literal in ("#check P.x?", "#check P.x!", "#check P.«a+b.*[x]»", "#check P.αβ₁",
                        "#check P.\\s", "#check P.(x|y)", "#check P.^x$"):
            self.assert_reference(literal + "\n" + literal + "\t\n", literal)
            self.assertEqual(count_exact_lines(literal + "extra", literal), 0)

    def test_changed_contents_never_reuse_old_counts(self) -> None:
        literal = "#check P.value"
        first = literal + "\n"
        second = first + literal + "\n"
        self.assertEqual(count_exact_lines(first, literal), 1)
        self.assertEqual(count_exact_lines(first.encode().decode(), literal), 1)
        self.assertEqual(count_exact_lines(second, literal), 2)
        self.assertEqual(count_exact_lines(first.replace("value", "other"), literal), 0)
        self.assertEqual(_line_counts.cache_info().hits, 1)

    def test_cache_is_bounded_and_eviction_preserves_answers(self) -> None:
        literal = "#check P.value"
        for copies in range(1, 13):
            self.assertEqual(count_exact_lines((literal + "\n") * copies, literal), copies)
        self.assertEqual(_line_counts.cache_info().currsize, 8)
        self.assertEqual(count_exact_lines(literal + "\n", literal), 1)

    def test_invalid_query_domain_is_rejected(self) -> None:
        for literal in ("", " ", "#check P.value\n#check P.other", "#check P.value ", "#check P.value\u2028"):
            with self.subTest(literal=repr(literal)), self.assertRaises(ValueError):
                count_exact_lines("#check P.value\n", literal)

    def test_independently_generated_mixed_audit(self) -> None:
        rng = random.Random(1982)
        literals = [f"{prefix}PhysicsLogic.Test.value{index}{suffix}"
                    for prefix in ("#check ", "#print axioms ", "assert_foundational_axioms ")
                    for index in range(12) for suffix in ("", "?", "!")]
        lines = []
        for literal in literals:
            for _ in range(rng.randrange(4)):
                lines.append(literal + rng.choice(("", " ", "\t", "\r")))
            lines.extend((" " + literal, literal + "_not_the_same", "noise\x85" + literal))
        rng.shuffle(lines)
        source = "\n".join(lines)
        for literal in literals + ["#check PhysicsLogic.Test.missing"]:
            with self.subTest(literal=literal):
                self.assert_reference(source, literal)

    def test_common_fast_path_mutations_are_detected(self) -> None:
        literal = "#check P.value"
        cases = (
            (literal + "\n" + literal, lambda source: {literal: 1}),
            (" " + literal, lambda source: Counter(line.strip() for line in source.split("\n"))),
            ("noise\x85" + literal, lambda source: Counter(line.rstrip() for line in source.splitlines())),
            (literal + "_wrong", lambda source: {literal: source.count(literal)}),
        )
        for source, mutation in cases:
            self.assert_reference(source, literal)
            with patch("policy_line_index._line_counts", side_effect=mutation):
                self.assertNotEqual(count_exact_lines(source, literal), reference_count(source, literal))


def regression_failures() -> list[str]:
    output = io.StringIO()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(PolicyLineIndexTests)
    result = unittest.TextTestRunner(stream=output, verbosity=1).run(suite)
    return [] if result.wasSuccessful() else [output.getvalue()]


if __name__ == "__main__":
    unittest.main()
