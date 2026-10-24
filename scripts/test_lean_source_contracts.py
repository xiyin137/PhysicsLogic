"""Regression tests for declaration targeting and mutation isolation."""

from __future__ import annotations

import io
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_proof_trust import strip_lean_comments_and_strings
from lean_source_contracts import (
    LeanSourceIndex,
    declaration_block,
    mutation_contract_errors,
    named_source_contract,
    source_index,
    source_mutation_regressions,
)


class SourceContractTests(unittest.TestCase):
    def test_bang_and_optional_identifiers_preserve_their_entire_names(self) -> None:
        names = ("energy", "energy?", "energy!", "energy?shift", "energy!scale", "alpha_1'?")
        source = "".join(f"def {name} : Nat := {index}\n" for index, name in enumerate(names))
        index = LeanSourceIndex(source)
        self.assertEqual([entry.name for entry in index.declarations], list(names))
        for name in names:
            with self.subTest(name=name):
                self.assertEqual(index.resolve(name).name, name)
                self.assertEqual(index.resolve(f"_root_.{name}").name, name)

    def test_punctuation_in_scopes_and_root_names_is_not_discarded(self) -> None:
        source = (
            "namespace Data?\ndef value! : Nat := 1\nend Data?\n"
            "namespace Other\ndef _root_.Data?.value? : Nat := 2\nend Other\n"
        )
        index = LeanSourceIndex(source)
        self.assertEqual(index.resolve("Data?.value!").name, "Data?.value!")
        self.assertEqual(index.resolve("_root_.Data?.value?").name, "Data?.value?")
        self.assertIsNone(index.resolve("Data.value"))

    def test_unsupported_queries_never_alias_an_existing_root_name(self) -> None:
        source = "def value : Nat := 17\n"
        index = LeanSourceIndex(source)
        for name in ("_root_.value$", "_root_.value#", "_root_.value ",
                     "_root_.value\n", "_root_..value", "_root_.value.", ""):
            with self.subTest(name=name):
                with self.assertRaisesRegex(ValueError, "unsupported Lean declaration name"):
                    index.resolve(name)
                self.assertIsNone(declaration_block(source, name))

    def test_optional_name_guard_cannot_borrow_a_plain_names_body(self) -> None:
        source = "def value : Nat := 17\ndef value? : Nat := 23\n"
        correct = (("fixture", "_root_.value?", ("23",), ("17",)),)
        wrong = (("fixture", "_root_.value?", ("17",), ()),)
        self.assertEqual(named_source_contract({"fixture": source}, correct, "fixture"), [])
        self.assertTrue(named_source_contract({"fixture": source}, wrong, "fixture"))

    def test_punctuation_does_not_merge_quoted_identifier_parts(self) -> None:
        source = "namespace «Physical.Model»\ndef value? : Nat := 1\nend «Physical.Model»\n"
        index = LeanSourceIndex(source)
        expected = "«Physical.Model».value?"
        self.assertEqual(index.resolve(f"_root_.{expected}").name, expected)
        self.assertIsNone(index.resolve("Physical.Model.value?"))

    def test_nested_namespaces_and_named_and_anonymous_sections(self) -> None:
        source = (
            "namespace Physics.Test\nsection Parameters\nnoncomputable section\n"
            "namespace Response\ndef heat := 2\nend Response\nend\n"
            "end Parameters\ndef energy := 1\nend Physics.Test\n"
        )
        index = LeanSourceIndex(source)
        self.assertEqual(index.resolve("heat").name, "Physics.Test.Response.heat")
        self.assertEqual(index.resolve("energy").name, "Physics.Test.energy")

    def test_ambiguous_names_require_explicit_qualification(self) -> None:
        source = "namespace A\ndef value := 1\nend A\nnamespace B\ndef value := 2\nend B\n"
        index = LeanSourceIndex(source)
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            index.resolve("value")
        self.assertIn(":= 1", index.resolve("A.value").raw)
        self.assertIn(":= 2", index.resolve("B.value").raw)
        self.assertIsNone(declaration_block(source, "value"))

    def test_root_names_do_not_select_a_namespaced_alias(self) -> None:
        index = LeanSourceIndex("def value := 1\nnamespace A\ndef value := 2\nend A\n")
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            index.resolve("value")
        self.assertIn(":= 1", index.resolve("_root_.value").raw)
        self.assertIn(":= 2", index.resolve("A.value").raw)

    def test_qualified_targets_do_not_depend_on_declaration_order(self) -> None:
        first = "namespace A\nnamespace Data\ndef followedBy := statistical\nend Data\nend A\n"
        second = "namespace B\ndef Data.followedBy := observable\nend B\n"
        for source in (first + second, second + first):
            index = LeanSourceIndex(source)
            self.assertIn("statistical", index.resolve("A.Data.followedBy").visible)
            self.assertIn("observable", index.resolve("B.Data.followedBy").visible)
            with self.assertRaisesRegex(ValueError, "ambiguous"):
                index.resolve("followedBy")
            self.assertIsNone(index.resolve("Data.followedBy"))

    def test_root_qualified_declaration_ignores_the_open_namespace(self) -> None:
        index = LeanSourceIndex("namespace A\ndef _root_.Other.value := 1\nend A\n")
        self.assertEqual(index.resolve("value").name, "Other.value")

    def test_quoted_identifier_dots_are_not_namespace_separators(self) -> None:
        index = LeanSourceIndex("namespace «Physical.Model»\ndef «heat.capacity» := 1\nend «Physical.Model»\n")
        self.assertEqual(index.resolve("«heat.capacity»").name, "«Physical.Model».«heat.capacity»")

    def test_comments_strings_and_attributes_cannot_supply_a_guard(self) -> None:
        source = (
            "/- namespace Fake\n/- def target := required -/\nend Fake -/\n"
            "@[required]\ndef target := \"required \\\" def hidden := 0\"\n"
            "-- def decoy := required\n"
        )
        index = LeanSourceIndex(source)
        self.assertEqual([d.name for d in index.declarations], ["target"])
        contracts = (("fixture", "target", ("required",), ()),)
        self.assertTrue(named_source_contract({"fixture": source}, contracts, "fixture"))

    def test_same_line_attributes_and_private_lemmas_are_indexed(self) -> None:
        source = "@[simp] private lemma result : True := by trivial\nprotected theorem next : True := by trivial\n"
        index = LeanSourceIndex(source)
        self.assertEqual(index.resolve("result").kind, "lemma")
        self.assertEqual(index.resolve("next").kind, "theorem")
        self.assertNotIn("next", index.resolve("result").raw)

    def test_no_guard_leaks_from_a_following_private_lemma(self) -> None:
        source = "def target := 0\nprivate lemma required : True := by trivial\n"
        contracts = (("fixture", "target", ("required",), ()),)
        self.assertTrue(named_source_contract({"fixture": source}, contracts, "fixture"))

    def test_other_commands_terminate_a_declaration(self) -> None:
        source = "def target := 0\nset_option required true\n#print required\ndef next := 1\n"
        self.assertNotIn("required", LeanSourceIndex(source).resolve("target").visible)

    def test_raw_offsets_and_line_numbers_survive_masking(self) -> None:
        source = "/- a\n/- nested -/\n-/\n@[simp] theorem target : True := by trivial\n"
        declaration = LeanSourceIndex(source).resolve("target")
        self.assertEqual(declaration.line, 4)
        self.assertEqual(source[declaration.start:declaration.stop], declaration.raw)
        self.assertEqual(len(declaration.visible), len(declaration.raw))

    def test_malformed_scope_structure_fails_closed(self) -> None:
        for source in ("end A\n", "namespace\ndef x := 0\n", "namespace A\nend B\n"):
            with self.subTest(source=source), self.assertRaises(ValueError):
                LeanSourceIndex(source)

    def test_end_of_file_implicitly_closes_lean_scopes(self) -> None:
        index = LeanSourceIndex("noncomputable section\nnamespace A\ndef target := 1\n")
        self.assertEqual(index.resolve("target").name, "A.target")
        self.assertEqual(len(index.open_scopes), 2)

    def test_strict_lexing_rejects_unclosed_comments_and_strings(self) -> None:
        for source in ("def target := 0 /- unfinished", 'def target := "unfinished'):
            with self.subTest(source=source), self.assertRaises(ValueError):
                LeanSourceIndex(source)
            self.assertEqual(len(strip_lean_comments_and_strings(source)), len(source))

    def test_content_keyed_cache_does_not_reuse_changed_text(self) -> None:
        first, second = "def energy := 1\n", "def energy := 2\n"
        self.assertIs(source_index(first), source_index(first))
        self.assertIsNot(source_index(first), source_index(second))
        self.assertIn(":= 2", source_index(second).resolve("energy").visible)

    def test_unclosed_attributes_cannot_hide_later_declarations(self) -> None:
        with self.assertRaisesRegex(ValueError, "attribute"):
            LeanSourceIndex("@[simp\ndef target := required\n")
        source = "def target := required\n@[simp]\ntheorem sibling : True := by trivial\n"
        contracts = (("fixture", "target", ("required",), ()), ("fixture", "sibling", ("True",), ()))
        mutation = ("fixture", "target", "@[simp]", "@[simp")
        fast = mutation_contract_errors({"fixture": source}, contracts, mutation, "fixture")
        self.assertTrue(fast)
        self.assertEqual(fast, mutation_contract_errors({"fixture": source}, contracts, mutation, "fixture", local=False))

    def test_physical_mutations_match_the_full_file_reference(self) -> None:
        source = "namespace A\ndef heat := -temperature * curvature\ndef entropy := -slope\nend A\n"
        contracts = (
            ("fixture", "A.heat", ("-temperature * curvature",), ("assigned",)),
            ("fixture", "A.entropy", ("-slope",), ()),
        )
        variants = (
            ("-temperature", "temperature"),
            ("curvature", "slope"),
            ("curvature", "assigned"),
            ("curvature", "curvature /- scope\nnamespace Fake\n-/"),
            ("curvature", "curvature -- comment"),
        )
        for old, new in variants:
            mutation = ("fixture", "A.heat", old, new)
            with self.subTest(mutation=mutation):
                self.assertEqual(
                    mutation_contract_errors({"fixture": source}, contracts, mutation, "fixture"),
                    mutation_contract_errors({"fixture": source}, contracts, mutation, "fixture", local=False),
                )

    def test_namespace_moving_mutation_uses_full_file_scope(self) -> None:
        source = "namespace A\ndef target := required\ndef sibling := retained\nend A\n"
        contracts = (("fixture", "A.target", ("required",), ()), ("fixture", "A.sibling", ("retained",), ()))
        mutation = ("fixture", "A.target", "def target := required\n", "namespace Inner\ndef target := required\nend Inner\n")
        fast = mutation_contract_errors({"fixture": source}, contracts, mutation, "fixture")
        self.assertTrue(fast)
        self.assertEqual(fast, mutation_contract_errors({"fixture": source}, contracts, mutation, "fixture", local=False))

    def test_removed_line_boundary_cannot_hide_the_next_declaration(self) -> None:
        source = "def target := required\ndef sibling := retained\n"
        contracts = (("fixture", "target", ("required",), ()), ("fixture", "sibling", ("retained",), ()))
        mutation = ("fixture", "target", "required\n", "required")
        fast = mutation_contract_errors({"fixture": source}, contracts, mutation, "fixture")
        self.assertTrue(fast)
        self.assertEqual(fast, mutation_contract_errors({"fixture": source}, contracts, mutation, "fixture", local=False))

    def test_every_contract_spelling_for_the_changed_declaration_is_checked(self) -> None:
        source = "namespace A\ndef target := first + second\nend A\n"
        contracts = (("fixture", "target", ("first",), ()), ("fixture", "A.target", ("second",), ()))
        mutation = ("fixture", "target", "second", "changed")
        fast = mutation_contract_errors({"fixture": source}, contracts, mutation, "fixture")
        self.assertTrue(fast)
        self.assertEqual(fast, mutation_contract_errors({"fixture": source}, contracts, mutation, "fixture", local=False))

    def test_inserted_declaration_cannot_satisfy_the_original_guard(self) -> None:
        source = "namespace A\ndef target := required\nend A\n"
        contracts = (("fixture", "A.target", ("required",), ()),)
        mutation = ("fixture", "A.target", "required", "0\nprivate lemma required : True := by trivial")
        fast = mutation_contract_errors({"fixture": source}, contracts, mutation, "fixture")
        self.assertTrue(fast)
        self.assertEqual(fast, mutation_contract_errors({"fixture": source}, contracts, mutation, "fixture", local=False))

    def test_unclosed_comment_mutation_does_not_hide_later_contracts(self) -> None:
        source = "namespace A\ndef target := required\ndef sibling := retained\nend A\n"
        contracts = (("fixture", "A.target", ("required",), ()), ("fixture", "A.sibling", ("retained",), ()))
        mutation = ("fixture", "A.target", "required", "required /-")
        fast = mutation_contract_errors({"fixture": source}, contracts, mutation, "fixture")
        self.assertTrue(fast)
        self.assertEqual(fast, mutation_contract_errors({"fixture": source}, contracts, mutation, "fixture", local=False))

    def test_comment_only_edit_is_not_misreported_as_a_killed_mutant(self) -> None:
        source = "def target := required /- note -/\n"
        contracts = (("fixture", "target", ("required",), ()),)
        errors = source_mutation_regressions({"fixture": source}, contracts, (("fixture", "target", "note", "changed"),), "fixture")
        self.assertTrue(any("accepted mutation" in error for error in errors))

    def test_stale_empty_and_unprotected_mutations_are_errors(self) -> None:
        source = {"fixture": "def target := required\n"}
        contracts = (("fixture", "target", ("required",), ()),)
        for mutation in (
            ("fixture", "target", "absent", "changed"),
            ("fixture", "target", "required", "required"),
            ("fixture", "target", "", "changed"),
            ("fixture", "unprotected", "required", "changed"),
        ):
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                mutation_contract_errors(source, contracts, mutation, "fixture")

    def test_broken_baseline_cannot_certify_mutation_rejection(self) -> None:
        sources = {"fixture": "def target := unrelated\n"}
        contracts = (("fixture", "target", ("required",), ()),)
        errors = source_mutation_regressions(sources, contracts, (("fixture", "target", "unrelated", "changed"),), "fixture")
        self.assertEqual(errors, named_source_contract(sources, contracts, "fixture"))

    def test_reference_mode_rejects_disagreement_with_the_fast_path(self) -> None:
        sources = {"fixture": "def target := required\n"}
        contracts = (("fixture", "target", ("required",), ()),)
        mutations = (("fixture", "target", "required", "changed"),)
        with patch("lean_source_contracts.mutation_contract_errors", side_effect=[["rejected"], []]) as checker:
            errors = source_mutation_regressions(sources, contracts, mutations, "fixture", reference=True)
        self.assertEqual(checker.call_count, 2)
        self.assertTrue(any("disagrees with full-file reference" in error for error in errors))


def regression_failures() -> list[str]:
    output = io.StringIO()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(SourceContractTests)
    result = unittest.TextTestRunner(stream=output, verbosity=1).run(suite)
    return [] if result.wasSuccessful() else [output.getvalue()]


if __name__ == "__main__":
    unittest.main()
