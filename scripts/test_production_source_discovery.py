"""Exercise the production policy entry points on unregistered source trees."""

from __future__ import annotations

import ast
from contextlib import redirect_stderr, redirect_stdout
import io
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_proof_trust as trust
import check_import_layers as import_layers
from check_import_layers import production_import_errors
from policy_forbidden_matcher import compile_forbidden_patterns, forbidden_descriptions


ROOT = Path(__file__).resolve().parents[1]


def policy_scan_program(source: str):
    # Isolate the real scan and its call site from the unrelated paper registries.
    tree = ast.parse(source)
    assignments = {"ACTIVE_FILES", "BANNED", "COMPILED_BANNED"}
    functions = {"bare_prop_fields", "production_source_errors"}
    selected = []
    found = []
    for node in tree.body:
        if isinstance(node, ast.Assign):
            names = [target.id for target in node.targets if isinstance(target, ast.Name)]
            matched = assignments.intersection(names)
            if matched:
                selected.append(node)
                found.extend(matched)
        elif isinstance(node, ast.FunctionDef) and node.name in functions:
            selected.append(node)
            found.append(node.name)
        elif (
            isinstance(node, ast.Expr)
            and isinstance(node.value, ast.Call)
            and isinstance(node.value.func, ast.Attribute)
            and isinstance(node.value.func.value, ast.Name)
            and node.value.func.value.id == "failures"
            and node.value.func.attr == "extend"
            and any(
                isinstance(child, ast.Call)
                and isinstance(child.func, ast.Name)
                and child.func.id == "production_source_errors"
                for child in ast.walk(node)
            )
        ):
            selected.append(node)
            found.append("scan-entry")
    expected = assignments | functions | {"scan-entry"}
    if set(found) != expected or len(found) != len(expected):
        raise ValueError("production source scan is missing or disconnected from policy entry")
    return compile(ast.Module(body=selected, type_ignores=[]), "check_policy.py", "exec")


class ProductionSourceDiscoveryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.policy_source = (ROOT / "scripts/check_policy.py").read_text()
        cls.policy_program = policy_scan_program(cls.policy_source)

    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory(prefix="physicslogic-source-discovery-")
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.relative_files = (
            "PhysicsLogic.lean",
            "PhysicsLogic/Framework/Unregistered.lean",
            "PhysicsLogic/Papers/Unregistered.lean",
            "PhysicsLogic/Papers/Unregistered/Data.lean",
            "PhysicsLogic/Papers/Unregistered/Nested/Deeper/Fluid.lean",
            "PhysicsLogic/Papers/Unregistered/SourceMap.lean",
            "PhysicsLogic/Papers/Unregistered/Coverage.lean",
            "PhysicsLogic/Papers/Unregistered/Fidelity.lean",
            "PhysicsLogic/Papers/Unregistered/Nested/Coverage.lean",
            "PhysicsLogic/Logic/Argument.lean",
        )
        for relative in self.relative_files:
            self.write(relative, "def physicalCount : Nat := 2\n")
        for relative in (
            ".lake/build/Hidden.lean", "deprecated/Retired.lean",
            "tests/consumer/Client.lean", "scripts/Audit.lean",
        ):
            self.write(relative, "axiom outsideProduction : Prop\n")

    def write(self, relative: str, text: str) -> Path:
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def policy_errors(self, program=None) -> list[str]:
        namespace = {
            "ROOT": self.root, "Path": Path, "re": re, "failures": [],
            "production_lean_files": trust.production_lean_files,
            "paper_module_role": trust.paper_module_role,
            "production_import_errors": production_import_errors,
            "compile_forbidden_patterns": compile_forbidden_patterns,
            "forbidden_descriptions": forbidden_descriptions,
        }
        exec(self.policy_program if program is None else program, namespace)
        return namespace["failures"]

    def trust_result(self) -> tuple[int, str]:
        output = io.StringIO()
        with patch.object(trust, "ROOT", self.root), redirect_stdout(output), redirect_stderr(output):
            result = trust.main()
        return result, output.getvalue()

    def test_recursive_discovery_includes_root_and_unregistered_helpers(self) -> None:
        expected = (self.root / self.relative_files[0], *sorted(
            self.root / relative for relative in self.relative_files[1:]
        ))
        self.assertEqual(trust.production_lean_files(self.root), expected)
        self.assertEqual(self.policy_errors(), [])
        self.assertEqual(self.trust_result()[0], 0)

    def test_root_aggregator_cannot_silently_disappear(self) -> None:
        (self.root / "PhysicsLogic.lean").unlink()
        with self.assertRaises(FileNotFoundError):
            trust.production_lean_files(self.root)

    def test_exact_auxiliary_roles_and_nested_lookalikes(self) -> None:
        for name in ("SourceMap.lean", "Coverage.lean", "Fidelity.lean"):
            exact = self.root / "PhysicsLogic/Papers/Unregistered" / name
            nested = exact.parent / "Nested" / name
            with self.subTest(name=name):
                self.assertEqual(trust.paper_module_role(exact, root=self.root), name)
                self.assertEqual(trust.paper_module_role(nested, root=self.root), "semantic")
                self.assertEqual(
                    trust.auxiliary_paper_module(exact, root=self.root),
                    name != "Fidelity.lean",
                )
                self.assertFalse(trust.auxiliary_paper_module(nested, root=self.root))
        for relative in ("PhysicsLogic.lean", "PhysicsLogic/Papers.lean", "elsewhere.lean"):
            self.assertIsNone(trust.paper_module_role(self.root / relative, root=self.root))
            self.assertFalse(trust.auxiliary_paper_module(self.root / relative, root=self.root))

    def test_general_policy_applies_to_every_production_role(self) -> None:
        violations = (
            ("axiom unproved : Prop\n", "custom axiom"),
            ("structure Opaque where\n  unsupported : Prop\n", "bare Prop proof field"),
        )
        for relative in self.relative_files:
            for source, diagnostic in violations:
                with self.subTest(path=relative, diagnostic=diagnostic):
                    self.write(relative, source)
                    errors = self.policy_errors()
                    self.assertTrue(any(relative in error and diagnostic in error for error in errors))
                    self.write(relative, "def physicalCount : Nat := 2\n")

    def test_paper_semantic_policy_reaches_primary_and_nested_helpers(self) -> None:
        violations = (
            ("import PhysicsLogic.Logic.Argument\n", "imports the source-map layer"),
            ("def recordedClaim : ClaimId := selected\n", "source-map type ClaimId"),
            (
                "namespace Countermodels\nstructure Status where\n  accepted : Bool\nend Countermodels\n",
                "logical status as Bool",
            ),
        )
        for relative in (self.relative_files[2], self.relative_files[3], self.relative_files[4], self.relative_files[8]):
            for source, diagnostic in violations:
                with self.subTest(path=relative, diagnostic=diagnostic):
                    self.write(relative, source)
                    errors = self.policy_errors()
                    self.assertTrue(any(relative in error and diagnostic in error for error in errors))
                    self.write(relative, "def physicalCount : Nat := 2\n")

    def test_auxiliary_source_maps_remain_legal_without_relaxing_general_policy(self) -> None:
        for relative in self.relative_files[5:8]:
            self.write(relative, "import PhysicsLogic.Logic.Argument\ndef claim : ClaimId := selected\n")
        self.assertEqual(self.policy_errors(), [])

    def test_proof_trust_entry_rejects_native_proofs_in_all_nonauxiliary_roles(self) -> None:
        for relative in (*self.relative_files[:5], *self.relative_files[7:]):
            with self.subTest(path=relative):
                self.write(relative, "theorem concealed : True := by native_decide\n")
                result, output = self.trust_result()
                self.assertEqual(result, 1)
                self.assertIn(relative, output)
                self.assertIn("forbidden outside auxiliary", output)
                self.write(relative, "def physicalCount : Nat := 2\n")

    def test_only_named_theorems_in_exact_source_map_and_coverage_are_trusted(self) -> None:
        for relative in self.relative_files[5:7]:
            with self.subTest(path=relative):
                self.write(relative, "theorem finiteCheck : True := by native_decide\n")
                self.assertEqual(self.trust_result()[0], 0)
                self.write(relative, "def concealed : True := by native_decide\n")
                result, output = self.trust_result()
                self.assertEqual(result, 1)
                self.assertIn("not a named auxiliary theorem", output)
                self.write(relative, "def physicalCount : Nat := 2\n")

    def test_both_entry_points_actually_use_shared_discovery(self) -> None:
        with patch.object(trust, "production_lean_files", wraps=trust.production_lean_files) as discovery:
            self.assertEqual(self.policy_errors(), [])
            discovery.assert_called_once_with(self.root)
        with patch.object(trust, "production_lean_files", wraps=trust.production_lean_files) as discovery:
            self.assertEqual(self.trust_result()[0], 0)
            discovery.assert_called_once_with(self.root)

    def test_disconnected_policy_entry_is_rejected(self) -> None:
        disconnected = self.policy_source.replace(
            "failures.extend(production_source_errors(ROOT, ACTIVE_FILES))",
            "failures.extend([])",
        )
        with self.assertRaisesRegex(ValueError, "disconnected"):
            policy_scan_program(disconnected)

    def test_registered_only_and_shallow_policy_mutations_lose_required_diagnostics(self) -> None:
        relative = self.relative_files[4]
        self.write(relative, "axiom unproved : Prop\n")
        expected = self.policy_errors()
        self.assertTrue(any(relative in error for error in expected))
        for replacement in (
            "ACTIVE_FILES = ()",
            'ACTIVE_FILES = tuple((ROOT / "PhysicsLogic/Papers").glob("*.lean"))',
            'ACTIVE_FILES = tuple((ROOT / "PhysicsLogic/Papers").glob("*/*.lean"))',
        ):
            with self.subTest(replacement=replacement):
                mutant = self.policy_source.replace("ACTIVE_FILES = production_lean_files(ROOT)", replacement)
                self.assertNotEqual(self.policy_errors(policy_scan_program(mutant)), expected)



    def test_actual_import_syntax_cannot_hide_auxiliary_dependencies(self) -> None:
        headers = (
            "import PhysicsLogic.Papers.Unregistered.SourceMap\n",
            "module\npublic import PhysicsLogic.Logic.Argument\n",
            "module\nmeta import PhysicsLogic.Papers.Unregistered.Coverage\n",
            "module\nimport all PhysicsLogic.Papers.Unregistered.Fidelity\n",
            "import /- interleaved -/\n PhysicsLogic.Papers.Unregistered.SourceMap\n",
            "import PhysicsLogic.Papers.Unregistered.«Coverage»\n",
            "import PhysicsLogic.Framework.Unregistered import PhysicsLogic.Papers.Unregistered.SourceMap\n",
        )
        for relative in (self.relative_files[2], self.relative_files[3], self.relative_files[4], self.relative_files[8]):
            for header in headers:
                with self.subTest(path=relative, header=header):
                    self.write(relative, header + "def n : Nat := 1\n")
                    self.assertTrue(any(
                        relative in error and "imports the source-map layer" in error
                        for error in self.policy_errors()
                    ))
                    self.write(relative, "def physicalCount : Nat := 2\n")

    def test_comments_strings_and_commands_do_not_supply_imports(self) -> None:
        source = (
            "/-\nimport PhysicsLogic.Logic.Argument\n/- nested -/\n-/\n"
            "-- import PhysicsLogic.Papers.Unregistered.Coverage\n"
            "def exampleText : String := \"import PhysicsLogic.Papers.Unregistered.Fidelity\"\n"
            "run_cmd throwError \"Import extraction must never execute this command\"\n"
        )
        self.write(self.relative_files[4], source)
        self.assertEqual(self.policy_errors(), [])
        self.assertEqual(import_layers.physicslogic_imports(source), [])

    def test_transitive_paper_helper_imports_are_rejected_with_a_route(self) -> None:
        self.write(self.relative_files[2], "import PhysicsLogic.Papers.Unregistered.Data\n")
        self.write(self.relative_files[3], "import PhysicsLogic.Papers.Unregistered.Nested.Deeper.Fluid\n")
        self.write(self.relative_files[4], "import PhysicsLogic.Papers.Unregistered.Fidelity\n")
        errors = self.policy_errors()
        self.assertTrue(any(
            self.relative_files[2] in error and
            "PhysicsLogic.Papers.Unregistered.Data -> PhysicsLogic.Papers.Unregistered.Nested.Deeper.Fluid -> PhysicsLogic.Papers.Unregistered.Fidelity" in error
            for error in errors
        ))

    def test_unregistered_lower_layers_cannot_import_higher_layers(self) -> None:
        violations = (
            ("PhysicsLogic/Philosophy/Unregistered.lean", "PhysicsLogic.Paradigm.Higher"),
            ("PhysicsLogic/Philosophy/Unregistered.lean", "PhysicsLogic.PhilosophyLookalike"),
            ("PhysicsLogic/Paradigm/Unregistered.lean", "PhysicsLogic.Framework.Unregistered"),
            ("PhysicsLogic/Framework/Unregistered.lean", "PhysicsLogic.Papers.Unregistered"),
        )
        for relative, target in violations:
            with self.subTest(path=relative, target=target):
                self.write(relative, f"module\npublic import {target}\n")
                self.assertTrue(any(
                    relative in error and "imports forbidden" in error and target in error
                    for error in self.policy_errors()
                ))
                self.write(relative, "def physicalCount : Nat := 2\n")

    def test_lower_layer_indirect_imports_and_cycles_are_checked(self) -> None:
        first = "PhysicsLogic/Philosophy/First.lean"
        second = "PhysicsLogic/Philosophy/Second.lean"
        self.write(first, "import PhysicsLogic.Philosophy.Second\n")
        self.write(second, "import PhysicsLogic.Philosophy.First\nimport PhysicsLogic.Framework.Unregistered\n")
        errors = self.policy_errors()
        self.assertTrue(any(
            first in error and "PhysicsLogic.Philosophy.Second -> PhysicsLogic.Framework.Unregistered" in error
            for error in errors
        ))

    def test_root_aggregators_are_not_semantic_escape_hatches(self) -> None:
        self.write("PhysicsLogic/Papers.lean", "import PhysicsLogic.Papers.Unregistered.Coverage\n")
        self.write("PhysicsLogic.lean", "import PhysicsLogic.Papers\n")
        self.assertEqual(self.policy_errors(), [])
        for target in ("PhysicsLogic", "PhysicsLogic.Papers"):
            with self.subTest(target=target):
                self.write(self.relative_files[4], f"import {target}\n")
                self.assertTrue(any(
                    self.relative_files[4] in error and "forbidden aggregate" in error
                    for error in self.policy_errors()
                ))

    def test_exact_auxiliary_and_nested_lookalike_import_targets_differ(self) -> None:
        helper = "PhysicsLogic/Papers/Unregistered/Nested/SourceMap.lean"
        self.write(helper, "def localData : Nat := 1\n")
        self.write(self.relative_files[2], "import PhysicsLogic.Papers.Unregistered.Nested.SourceMap\n")
        self.assertEqual(self.policy_errors(), [])
        self.write(helper, "import PhysicsLogic.Papers.Unregistered.SourceMap\n")
        self.assertTrue(any(self.relative_files[2] in error for error in self.policy_errors()))

    def test_quoted_module_components_keep_their_identity(self) -> None:
        source = "import PhysicsLogic.Papers.Unregistered.«SourceMap.extra»\n"
        helper = "PhysicsLogic/Papers/Unregistered/SourceMap.extra.lean"
        self.write(helper, "def physicalCount : Nat := 2\n")
        self.write(self.relative_files[2], source)
        self.assertEqual(self.policy_errors(), [])
        self.assertEqual(
            import_layers.physicslogic_imports(source),
            ["PhysicsLogic.Papers.Unregistered.«SourceMap.extra»"],
        )
        self.assertEqual(
            import_layers.module_role(self.root, ("PhysicsLogic", "Papers", "Unregistered", "SourceMap.extra")),
            "paper",
        )

    def test_legal_layers_and_auxiliary_directions_still_pass(self) -> None:
        self.write("PhysicsLogic/Philosophy/Low.lean", "import Mathlib.Data.Real.Basic\n")
        self.write("PhysicsLogic/Paradigm/Low.lean", "import PhysicsLogic.Philosophy.Low\n")
        self.write(self.relative_files[1], "import PhysicsLogic.Paradigm.Low\n")
        self.write(self.relative_files[3], "import PhysicsLogic.Framework.Unregistered\n")
        self.write(self.relative_files[2], "import PhysicsLogic.Papers.Unregistered.Data\n")
        self.write(self.relative_files[6], "import PhysicsLogic.Papers.Unregistered\nimport PhysicsLogic.Papers.Unregistered.SourceMap\n")
        self.write(self.relative_files[7], "import PhysicsLogic.Papers.Unregistered.Coverage\n")
        self.assertEqual(self.policy_errors(), [])

    def test_path_and_case_aliases_cannot_hide_project_imports(self) -> None:
        headers = (
            "import «PhysicsLogic/Papers/Unregistered/SourceMap»\n",
            "import PhysicsLogic.Papers.«../Logic/Argument»\n",
            "import PhysicsLogic.«Papers\\Unregistered\\SourceMap»\n",
            "import PhysicsLogic.«..».Logic.Argument\n",
            "import physicslogic.Papers.Unregistered.SourceMap\n",
            "import PhysicsLogic.papers.Unregistered.SourceMap\n",
            "import PhysicsLogic.Papers.Unregistered.sourcemap\n",
        )
        relative = self.relative_files[4]
        for source in headers:
            with self.subTest(source=source):
                self.write(relative, source)
                self.assertTrue(any(
                    relative in error and "noncanonical" in error for error in self.policy_errors()
                ))

    def test_project_imports_must_name_discovered_sources(self) -> None:
        self.write(self.relative_files[2], "import PhysicsLogic.Papers.Unregistered.NewHelper\n")
        self.assertTrue(any("missing project import" in error for error in self.policy_errors()))
        self.write("PhysicsLogic/Papers/Unregistered/NewHelper.lean", "def physicalCount : Nat := 2\n")
        self.assertEqual(self.policy_errors(), [])

    def test_malformed_headers_fail_closed(self) -> None:
        for source in ("public import PhysicsLogic.Logic.Argument\n", "import\n"):
            with self.subTest(source=source):
                self.write(self.relative_files[4], source)
                self.assertTrue(any("invalid Lean import header" in error for error in self.policy_errors()))
                with self.assertRaisesRegex(ValueError, "Invalid Lean import header"):
                    import_layers.physicslogic_imports(source)

    def test_import_parser_batches_misses_and_caches_exact_contents(self) -> None:
        sources = ("import CacheProbe.First\n", "import CacheProbe.Second\n")
        for source in (*sources, sources[0] + "-- changed\n"):
            import_layers._PARSE_CACHE.pop(source, None)
        with patch.object(import_layers.subprocess, "run", wraps=import_layers.subprocess.run) as run:
            first = import_layers.parse_import_sources((sources[0], sources[0], sources[1]))
            self.assertEqual(first[0], first[1])
            self.assertEqual(run.call_count, 1)
            import_layers.parse_import_sources(sources[::-1])
            self.assertEqual(run.call_count, 1)
            import_layers.parse_import_sources((sources[0] + "-- changed\n",))
            self.assertEqual(run.call_count, 2)

    def test_parser_failure_is_not_an_empty_import_graph(self) -> None:
        source = "import ParserFailureProbe\n"
        import_layers._PARSE_CACHE.pop(source, None)
        failed = subprocess.CompletedProcess([], 1, "", "parser failed")
        with patch.object(import_layers.subprocess, "run", return_value=failed):
            errors = import_layers.production_import_errors(self.root, {self.root / self.relative_files[4]: source})
        self.assertTrue(any("production import analysis failed" in error for error in errors))
        self.assertNotIn(source, import_layers._PARSE_CACHE)

    def test_invalid_parser_protocol_is_rejected_without_caching(self) -> None:
        source = "import ParserProtocolProbe\n"
        invalid = (
            "not JSON", "[]", "[{}]",
            '[{"modules":[[]],"names":[""],"errors":[]}]',
            '[{"modules":[["Init"]],"names":[],"errors":[]}]',
            '[{"modules":[["Init"]],"names":["Init"],"errors":[1]}]',
        )
        for output in invalid:
            with self.subTest(output=output):
                import_layers._PARSE_CACHE.pop(source, None)
                returned = subprocess.CompletedProcess([], 0, output, "")
                with patch.object(import_layers.subprocess, "run", return_value=returned):
                    with self.assertRaisesRegex(ValueError, "Invalid Lean import parser response"):
                        import_layers.parse_import_sources((source,))
                self.assertNotIn(source, import_layers._PARSE_CACHE)

    def test_import_analysis_is_connected_to_the_production_policy(self) -> None:
        self.write(self.relative_files[4], "import PhysicsLogic.Papers.Unregistered.SourceMap\n")
        self.assertTrue(self.policy_errors())
        disconnected = self.policy_source.replace(
            "errors = production_import_errors(root, sources)", "errors = []",
        )
        self.assertEqual(self.policy_errors(policy_scan_program(disconnected)), [])


def regression_failures() -> list[str]:
    output = io.StringIO()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(ProductionSourceDiscoveryTests)
    result = unittest.TextTestRunner(stream=output, verbosity=1).run(suite)
    return [] if result.wasSuccessful() else [output.getvalue()]


if __name__ == "__main__":
    unittest.main()
