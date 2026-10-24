"""Exercise the standard runner against real temporary input trees and child processes."""

from __future__ import annotations

import ast
from contextlib import redirect_stderr, redirect_stdout
import io
import json
import os
from pathlib import Path
import signal
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_all


class SnapshotTests(unittest.TestCase):
    def setUp(self) -> None:
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        reports = tempfile.TemporaryDirectory()
        self.addCleanup(reports.cleanup)
        self.reports = Path(reports.name)
        self.references = self.root / "references"
        for name in (*check_all.SOURCE_DIRECTORIES, "references"):
            (self.root / name).mkdir()
        for name in check_all.SOURCE_FILES:
            (self.root / name).write_text(f"fixture {name}\n")
        (self.root / "PhysicsLogic/Example.lean").write_text("def value := 1\n")
        (self.references / "original.pdf").write_bytes(b"original primary source")

    def snapshot(self) -> dict[str, str]:
        return check_all.verification_snapshot(self.root, self.references)

    def run_checks(self, commands: list[str], arguments: tuple[str, ...] = (),
                   *, keys: list[str] | None = None) -> tuple[int, str, str]:
        keys = keys if keys is not None else [f"stage-{index}" for index in range(1, len(commands) + 1)]
        self.assertEqual(len(keys), len(commands))
        checks = [(key, f"Fixture {index}", [sys.executable, "-c", command])
                  for index, (key, command) in enumerate(zip(keys, commands, strict=True), start=1)]
        output, errors = io.StringIO(), io.StringIO()
        with patch.object(check_all, "ROOT", self.root), patch.object(
            check_all, "verification_checks", return_value=checks
        ), patch.object(sys, "argv", ["check_all.py", *arguments]), patch.dict(
            os.environ, {"PHYSICSLOGIC_REFERENCE_ROOT": str(self.references)}
        ), redirect_stdout(output), redirect_stderr(errors):
            code = check_all.main()
        return code, output.getvalue(), errors.getvalue()

    def test_production_schedule_retains_every_full_check_after_key_preflight(self) -> None:
        expected = ["policy-keys", "physical-countermodels", "sources", "proof-trust",
            "policy", "foundation-clients", "html-sync", "html-semantics", "build",
            "paper-fidelity", "foundation-reuse", "trusted-axioms", "axiom-inventory",
            "downstream-reuse", "external-consumer", "semantic-graph", "policy-integrity"]
        for skip_build in (False, True):
            for legacy in (False, True):
                checks = check_all.verification_checks(sys.executable,
                    skip_build=skip_build, legacy_axiom_trace=legacy)
                keys = [key for key, _, _ in checks]
                selected = [key for key in expected if key != "build" or not skip_build]
                self.assertEqual(keys, selected + (["legacy-axiom-trace"] if legacy else []))
                commands = {key: command for key, _, command in checks}
                self.assertEqual(commands["policy-keys"],
                    [sys.executable, "scripts/check_policy_integrity.py", "--keys-only"])
                self.assertEqual(commands["policy-integrity"],
                    [sys.executable, "scripts/check_policy_integrity.py"])

    def test_each_prior_stage_failure_prevents_exhaustive_integrity(self) -> None:
        keys = [key for key, _, _ in check_all.verification_checks(sys.executable)]
        self.assertEqual(keys[-1], "policy-integrity")
        for index, failed in enumerate(keys[:-1]):
            with self.subTest(failed=failed):
                commands = [f"print({key!r})\nraise SystemExit({7 if key == failed else 0})" for key in keys]
                destination = self.reports / f"failure-{failed}.json"
                code, _, _ = self.run_checks(commands, ("--report", str(destination)), keys=keys)
                self.assertEqual(code, 7)
                report = json.loads(destination.read_text())
                self.assertEqual([stage["key"] for stage in report["stages"]], keys[:index + 1])
                self.assertEqual(report["completed_checks"], keys[:index])
                self.assertFalse(report["complete_standard_suite"])

    def test_preflight_and_exhaustive_integrity_do_not_substitute_for_each_other(self) -> None:
        keys = [key for key, _, _ in check_all.verification_checks(sys.executable)]
        for index, (selected, complete) in enumerate((
                (["policy-keys"], False), (["policy-integrity"], False),
                (keys[:-1], False), (keys, True))):
            with self.subTest(selected=selected):
                destination = self.reports / f"selection-{index}.json"
                arguments = tuple(value for key in selected for value in ("--check", key))
                code, _, _ = self.run_checks([f"print({key!r})" for key in keys],
                    (*arguments, "--report", str(destination)), keys=keys)
                self.assertEqual(code, 0)
                report = json.loads(destination.read_text())
                self.assertEqual(report["scope"]["required_standard_checks"], keys)
                self.assertEqual(report["completed_checks"], selected)
                self.assertEqual(report["complete_standard_suite"], complete)

    def test_stable_snapshot_and_path_sensitive_digest(self) -> None:
        snapshot = self.snapshot()
        self.assertEqual(snapshot, self.snapshot())
        self.assertEqual(check_all.snapshot_digest(snapshot),
                         check_all.snapshot_digest(dict(reversed(list(snapshot.items())))))
        self.assertNotEqual(check_all.snapshot_digest({"a": "same"}),
                            check_all.snapshot_digest({"b": "same"}))
        self.assertIn("references/original.pdf", snapshot)

    def test_every_input_family_is_hashed_by_content(self) -> None:
        paths = [*check_all.SOURCE_FILES, "PhysicsLogic/Example.lean", "scripts/audit.py",
                 "tests/consumer/Client.lean", "docs/papers/catalog.json", "references/original.pdf"]
        for name in paths:
            with self.subTest(name=name):
                path = self.root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b"first")
                before = self.snapshot()
                stat = path.stat()
                path.write_bytes(b"other")
                os.utime(path, ns=(stat.st_atime_ns, stat.st_mtime_ns))
                self.assertEqual(check_all.snapshot_changes(before, self.snapshot()), [f"changed: {name}"])

    def test_nested_addition_deletion_and_rename(self) -> None:
        before = self.snapshot()
        helper = self.root / "PhysicsLogic/Papers/Example/Nested/Helper.lean"
        helper.parent.mkdir(parents=True)
        helper.write_text("def extra := 2\n")
        name = helper.relative_to(self.root).as_posix()
        added = self.snapshot()
        self.assertEqual(check_all.snapshot_changes(before, added), [f"added: {name}"])
        renamed = helper.with_name("Renamed.lean")
        helper.rename(renamed)
        self.assertEqual(len(check_all.snapshot_changes(added, self.snapshot())), 2)
        renamed.unlink()
        self.assertEqual(before, self.snapshot())

    def test_build_caches_do_not_change_inputs(self) -> None:
        before = self.snapshot()
        for name in (".lake/build/PhysicsLogic.olean", "scripts/__pycache__/check_all.cpython.pyc",
                     "scripts/transient.pyc", "tests/consumer/.lake/build/Client.olean",
                     "docs/.DS_Store"):
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"generated output")
        self.assertEqual(before, self.snapshot())

    def test_alternate_lake_configuration_addition_is_detected(self) -> None:
        before = self.snapshot()
        (self.root / "lakefile.lean").write_text("import Lake\n")
        self.assertEqual(check_all.snapshot_changes(before, self.snapshot()), ["added: lakefile.lean"])

    def test_directory_read_errors_are_not_silently_skipped(self) -> None:
        def inaccessible(tree: Path, *, onerror):
            onerror(PermissionError(f"cannot traverse {tree}"))

        with patch.object(check_all.os, "walk", side_effect=inaccessible):
            with self.assertRaises(PermissionError):
                self.snapshot()

    def test_external_reference_root_is_used(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            external = Path(temporary)
            (external / "SOURCE.md").write_text("selected archive")
            snapshot = check_all.verification_snapshot(self.root, external)
            self.assertIn("references/SOURCE.md", snapshot)
            self.assertNotIn("references/original.pdf", snapshot)
            self.references = external
            code, output, errors = self.run_checks(["pass"])
            self.assertEqual((code, errors), (0, ""))
            self.assertIn(str(external.resolve()), output)

    def test_file_links_are_hashed_and_directory_links_fail_closed(self) -> None:
        link = self.root / "PhysicsLogic/Linked.lean"
        link.symlink_to("Example.lean")
        before = self.snapshot()
        (self.root / "PhysicsLogic/Example.lean").write_text("def value := 3\n")
        self.assertIn("changed: PhysicsLogic/Linked.lean", check_all.snapshot_changes(before, self.snapshot()))
        link.unlink()
        link.symlink_to("missing.lean")
        with self.assertRaises((OSError, ValueError)):
            self.snapshot()
        link.unlink()
        (self.root / "PhysicsLogic/Loop").symlink_to(self.root / "PhysicsLogic", target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "directory link"):
            self.snapshot()

    def test_link_and_regular_file_have_distinct_encodings(self) -> None:
        link = self.root / "PhysicsLogic/Linked.lean"
        link.symlink_to("Example.lean")
        before = self.snapshot()
        contents = b"Example.lean\0" + link.read_bytes()
        link.unlink()
        link.write_bytes(contents)
        self.assertEqual(check_all.snapshot_changes(before, self.snapshot()),
                         ["changed: PhysicsLogic/Linked.lean"])

    def test_children_use_the_pinned_archive_after_selection_link_is_retargeted(self) -> None:
        original = self.references.resolve()
        alternate = self.root / "alternate-archive"
        alternate.mkdir()
        (alternate / "original.pdf").write_bytes(b"different source")
        selection = self.root / "selected-archive"
        selection.symlink_to(original, target_is_directory=True)
        self.references = selection
        retarget = ("from pathlib import Path\n"
                    f"selection = Path({str(selection)!r})\n"
                    "selection.unlink()\n"
                    f"selection.symlink_to({str(alternate)!r}, target_is_directory=True)")
        check = ("from pathlib import Path\nimport os\n"
                 "archive = Path(os.environ['PHYSICSLOGIC_REFERENCE_ROOT'])\n"
                 f"assert archive == Path({str(original)!r})\n"
                 "assert (archive / 'original.pdf').read_bytes() == b'original primary source'")
        code, output, errors = self.run_checks([retarget, check])
        self.assertEqual((code, errors), (0, ""))
        self.assertEqual(selection.resolve(), alternate.resolve())
        self.assertIn("All 2 verification checks passed", output)

    def test_unreadable_inputs_fail_closed(self) -> None:
        with patch.object(Path, "open", side_effect=PermissionError("unreadable source")):
            with self.assertRaises(PermissionError):
                self.snapshot()
            code, output, errors = self.run_checks(["raise AssertionError('must not run')"])
        self.assertEqual(code, 2)
        self.assertIn("Cannot capture verification inputs", errors)
        self.assertNotIn("passed", output)

    def test_successful_and_partial_runs_report_their_scope(self) -> None:
        code, output, errors = self.run_checks(["pass", "pass"])
        self.assertEqual((code, errors), (0, ""))
        self.assertIn("All 2 verification checks passed", output)
        self.assertIn("Input snapshot unchanged at every stage boundary", output)
        code, output, errors = self.run_checks(["pass", "pass"], ("--check", "stage-2"))
        self.assertEqual((code, errors), (0, ""))
        self.assertIn("All 1 selected verification checks passed", output)
        self.assertNotIn("[1/2] Fixture 1", output)

    def test_child_failure_stops_later_stages(self) -> None:
        code, output, errors = self.run_checks([
            "raise SystemExit(7)", "from pathlib import Path; Path('unexpected').touch()"])
        self.assertEqual(code, 7)
        self.assertIn("Verification failed during: Fixture 1", errors)
        self.assertFalse((self.root / "unexpected").exists())
        self.assertNotIn("passed", output)

    def test_real_child_mutations_invalidate_success_including_last_stage(self) -> None:
        mutations = (
            ("Path('PhysicsLogic/Example.lean').write_text('changed')", "changed: PhysicsLogic/Example.lean"),
            ("Path('scripts/new.py').write_text('new')", "added: scripts/new.py"),
            ("Path('references/original.pdf').unlink()", "removed: references/original.pdf"),
            ("Path('tests').rmdir()", "missing verification input directory"),
        )
        for command, diagnostic in mutations:
            with self.subTest(command=command):
                code, output, errors = self.run_checks(["pass", f"from pathlib import Path; {command}",
                    "from pathlib import Path; Path('unexpected').touch()"], ("--through-check", "stage-2"))
                self.assertEqual(code, 2)
                self.assertIn("Verification invalidated after Fixture 2", errors)
                self.assertIn(diagnostic, errors)
                self.assertNotIn("passed", output)
                self.assertFalse((self.root / "unexpected").exists())

    def test_change_before_stage_execution_is_also_detected(self) -> None:
        original = check_all.verification_snapshot
        calls = 0

        def changed(root: Path, references: Path) -> dict[str, str]:
            nonlocal calls
            calls += 1
            if calls == 2:
                (root / "README.md").write_text("concurrent edit")
            return original(root, references)

        with patch.object(check_all, "verification_snapshot", side_effect=changed):
            code, output, errors = self.run_checks(["from pathlib import Path; Path('unexpected').touch()"])
        self.assertEqual(code, 2)
        self.assertIn("Verification invalidated before Fixture 1", errors)
        self.assertFalse((self.root / "unexpected").exists())
        self.assertNotIn("passed", output)

    def test_listing_does_not_require_a_source_tree(self) -> None:
        with patch.object(check_all, "verification_snapshot", side_effect=AssertionError("must not read")):
            code, output, errors = self.run_checks(["pass"], ("--list-checks",))
        self.assertEqual((code, errors), (0, ""))
        self.assertIn("stage-1", output)

    def test_full_report_records_exact_inputs_commands_and_timings(self) -> None:
        destination = self.reports / "full.json"
        before = self.snapshot()
        code, output, errors = self.run_checks(["pass", "pass"], ("--report", str(destination)))
        self.assertEqual((code, errors), (0, ""))
        report = json.loads(destination.read_text())
        self.assertEqual(report["schema_version"], 2)
        self.assertEqual((report["status"], report["exit_code"]), ("passed", 0))
        self.assertTrue(report["complete_standard_suite"])
        self.assertTrue(report["snapshot_stable_at_observed_boundaries"])
        self.assertEqual(report["input_snapshot"], {
            "sha256": check_all.snapshot_digest(before), "file_count": len(before), "files": before})
        self.assertEqual(report["completed_checks"], ["stage-1", "stage-2"])
        self.assertEqual(report["scope"]["selected_checks"], report["completed_checks"])
        self.assertEqual(report["scope"]["required_standard_checks"], report["completed_checks"])
        self.assertFalse(report["scope"]["build_reused"])
        self.assertEqual(report["runtime"]["executable"], sys.executable)
        self.assertEqual(report["reference_root"], str(self.references.resolve()))
        self.assertLessEqual(report["started_at_utc"], report["finished_at_utc"])
        for index, stage in enumerate(report["stages"], start=1):
            self.assertEqual(stage["index"], index)
            self.assertEqual(stage["command"], [sys.executable, "-c", "pass"])
            self.assertEqual((stage["status"], stage["returncode"]), ("passed", 0))
            self.assertGreaterEqual(stage["elapsed_seconds"], 0)
        self.assertGreaterEqual(report["elapsed_seconds"],
                                sum(stage["elapsed_seconds"] for stage in report["stages"]))
        self.assertIn("Completed stage-1 in", output)
        self.assertEqual(before, self.snapshot())

    def assert_assurance_limits(self, report: dict, output: str) -> None:
        self.assertEqual(report["schema_version"], 2)
        self.assertEqual(report["assurance"], {
            "kind": "automated-check-results",
            "establishes_physical_fidelity": False,
            "establishes_human_semantic_review": False,
            "establishes_project_completion": False,
        })
        self.assertIn("This run does not establish physical fidelity, human semantic review, or project completion.", output)

    def test_successful_scopes_do_not_establish_physics_or_human_approval(self) -> None:
        for index, arguments in enumerate(((), ("--check", "stage-2"), ("--skip-build",))):
            with self.subTest(arguments=arguments):
                destination = self.reports / f"assurance-success-{index}.json"
                code, output, errors = self.run_checks(["pass", "pass"], (*arguments, "--report", str(destination)))
                self.assertEqual((code, errors), (0, ""))
                report = json.loads(destination.read_text())
                self.assertEqual(report["complete_standard_suite"], not arguments)
                self.assert_assurance_limits(report, output)

    def test_non_success_reports_retain_the_same_assurance_limits(self) -> None:
        for status, command, expected_code in (
            ("failed", "raise SystemExit(7)", 7),
            ("invalidated", "from pathlib import Path; Path('README.md').write_text('changed')", 2),
        ):
            with self.subTest(status=status):
                destination = self.reports / f"assurance-{status}.json"
                code, output, _errors = self.run_checks([command], ("--report", str(destination)))
                report = json.loads(destination.read_text())
                self.assertEqual((code, report["status"]), (expected_code, status))
                self.assertFalse(report["complete_standard_suite"])
                self.assert_assurance_limits(report, output)
        destination = self.reports / "assurance-error.json"
        with patch.object(check_all.subprocess, "run", side_effect=FileNotFoundError("missing compiler")):
            code, output, _errors = self.run_checks(["pass"], ("--report", str(destination)))
        report = json.loads(destination.read_text())
        self.assertEqual((code, report["status"]), (2, "error"))
        self.assertFalse(report["complete_standard_suite"])
        self.assert_assurance_limits(report, output)

    def test_scoped_review_records_are_not_promoted_to_global_approval(self) -> None:
        ledger = self.root / "docs/review/semantic-reviews.json"
        ledger.parent.mkdir(parents=True)
        ledger.write_text(json.dumps({"schemaVersion": 1, "records": [{
            "declaration": "Fixture.selected", "reviewer": "Synthetic test reviewer",
            "reviewedAt": "2026-01-01", "evidence": "Synthetic scope fixture, not an actual review",
        }]}))
        destination = self.reports / "assurance-scoped-review.json"
        code, output, errors = self.run_checks(["pass"], ("--report", str(destination)))
        self.assertEqual((code, errors), (0, ""))
        report = json.loads(destination.read_text())
        self.assertTrue(report["complete_standard_suite"])
        self.assert_assurance_limits(report, output)

    def test_standalone_audit_messages_describe_automated_evidence(self) -> None:
        scripts = Path(__file__).resolve().parent
        fidelity = (scripts / "CheckPaperFidelity.lean").read_text()
        reuse = (scripts / "CheckFoundationReuse.lean").read_text()
        coverage = (scripts / "check_foundation_clients.py").read_text()
        self.assertIn("paper modules with checked fidelity ledgers", fidelity)
        self.assertIn("public main conclusions covered by both claim ledgers", fidelity)
        self.assertNotIn("certified papers", fidelity)
        self.assertNotIn("public main conclusions reviewed", fidelity)
        self.assertIn("Registered framework-component reuse passed", reuse)
        self.assertNotIn("verified across at least three families", reuse)
        self.assertNotIn("certified primary papers", coverage)
        for source in (fidelity, reuse, coverage):
            self.assertIn("does not establish physical fidelity or human semantic review", source)

    def test_governance_retention_contracts_match_the_assurance_audits(self) -> None:
        scripts = Path(__file__).resolve().parent
        audits = {
            "paper_fidelity_inventory_text": "CheckPaperFidelity.lean",
            "foundation_client_audit_text": "check_foundation_clients.py",
            "foundation_semantic_audit_text": "CheckFoundationReuse.lean",
        }
        # Inspect literal contracts without executing the whole-library policy audit.
        policy = ast.parse((scripts / "check_policy.py").read_text())
        checked = set()
        for loop in ast.walk(policy):
            if not isinstance(loop, ast.For) or not isinstance(loop.iter, ast.Tuple):
                continue
            references = {node.id for statement in loop.body for node in ast.walk(statement)
                          if isinstance(node, ast.Name)}
            for name, filename in audits.items():
                if name not in references:
                    continue
                self.assertNotIn(name, checked)
                checked.add(name)
                fragments = ast.literal_eval(loop.iter)
                self.assertIn("does not establish physical fidelity or human semantic review", fragments)
                source = (scripts / filename).read_text()
                for fragment in fragments:
                    with self.subTest(audit=filename, fragment=fragment):
                        self.assertIn(fragment, source)
        self.assertEqual(checked, set(audits))

    def test_reports_distinguish_selected_reordered_and_reused_build_scopes(self) -> None:
        cases = (
            (("--check", "stage-2"), ["stage-2"], False, False),
            (("--from-check", "stage-2"), ["stage-2"], False, False),
            (("--skip-build",), ["stage-1", "stage-2"], False, True),
            (("--check", "stage-2", "--check", "stage-1", "--check", "stage-2"),
             ["stage-1", "stage-2"], True, False),
        )
        for index, (arguments, selected, complete, reused) in enumerate(cases):
            with self.subTest(arguments=arguments):
                destination = self.reports / f"scope-{index}.json"
                code, output, errors = self.run_checks(["pass", "pass"],
                    (*arguments, "--report", str(destination)))
                self.assertEqual((code, errors), (0, ""))
                report = json.loads(destination.read_text())
                self.assertEqual(report["scope"]["selected_checks"], selected)
                self.assertEqual(report["completed_checks"], selected)
                self.assertEqual(report["complete_standard_suite"], complete)
                self.assertEqual(report["scope"]["build_reused"], reused)
                if reused:
                    self.assertIn("not a fresh complete-suite verification", output)

    def test_failure_report_records_only_completed_checks(self) -> None:
        destination = self.reports / "failed.json"
        code, output, errors = self.run_checks([
            "pass", "raise SystemExit(7)", "from pathlib import Path; Path('unexpected').touch()"
        ], ("--report", str(destination)))
        self.assertEqual(code, 7)
        report = json.loads(destination.read_text())
        self.assertEqual((report["status"], report["exit_code"]), ("failed", 7))
        self.assertFalse(report["complete_standard_suite"])
        self.assertEqual(report["completed_checks"], ["stage-1"])
        self.assertEqual(report["stages"][1]["returncode"], 7)
        self.assertTrue(report["snapshot_stable_at_observed_boundaries"])
        self.assertFalse((self.root / "unexpected").exists())
        self.assertNotIn("passed", output)
        self.assertIn("Fixture 2", errors)

    def test_report_invalidates_changed_inputs_even_when_the_child_also_fails(self) -> None:
        destination = self.reports / "changed.json"
        before = self.snapshot()
        code, output, _errors = self.run_checks([
            "pass", "from pathlib import Path; Path('README.md').write_text('changed'); raise SystemExit(7)"
        ], ("--report", str(destination)))
        self.assertEqual(code, 2)
        report = json.loads(destination.read_text())
        self.assertEqual(report["status"], "invalidated")
        self.assertFalse(report["complete_standard_suite"])
        self.assertFalse(report["snapshot_stable_at_observed_boundaries"])
        self.assertEqual(report["input_snapshot"]["files"], before)
        self.assertNotEqual(before, self.snapshot())
        self.assertEqual(report["completed_checks"], ["stage-1"])
        self.assertEqual(report["stages"][1]["status"], "invalidated")
        self.assertEqual(report["stages"][1]["returncode"], 7)
        self.assertNotIn("passed", output)

    @unittest.skipUnless(os.name == "posix", "POSIX child signal returncodes")
    def test_signal_terminated_check_has_distinct_child_and_runner_exit_statuses(self) -> None:
        destination = self.reports / "signal.json"
        code, output, _errors = self.run_checks([
            "import os, signal; os.kill(os.getpid(), signal.SIGTERM)"
        ], ("--report", str(destination)))
        self.assertEqual(code, 128 + signal.SIGTERM)
        report = json.loads(destination.read_text())
        self.assertEqual(report["status"], "failed")
        self.assertEqual(report["exit_code"], code)
        self.assertEqual(report["stages"][0]["returncode"], -signal.SIGTERM)
        self.assertFalse(report["complete_standard_suite"])
        self.assertNotIn("passed", output)

    def test_report_records_initial_read_failure_without_claiming_a_snapshot(self) -> None:
        destination = self.reports / "unreadable.json"
        with patch.object(Path, "open", side_effect=PermissionError("unreadable source")):
            code, _output, _errors = self.run_checks(["pass"], ("--report", str(destination)))
        self.assertEqual(code, 2)
        report = json.loads(destination.read_text())
        self.assertEqual(report["status"], "error")
        self.assertIsNone(report["input_snapshot"])
        self.assertEqual(report["stages"], [])
        self.assertFalse(report["complete_standard_suite"])
        self.assertFalse(report["snapshot_stable_at_observed_boundaries"])

    def test_report_records_a_change_before_the_first_check_without_a_fake_child_result(self) -> None:
        destination = self.reports / "before.json"
        original = check_all.verification_snapshot
        calls = 0

        def changed(root: Path, references: Path) -> dict[str, str]:
            nonlocal calls
            calls += 1
            if calls == 2:
                (root / "README.md").write_text("concurrent edit")
            return original(root, references)

        with patch.object(check_all, "verification_snapshot", side_effect=changed):
            code, _output, _errors = self.run_checks(["pass"], ("--report", str(destination)))
        self.assertEqual(code, 2)
        report = json.loads(destination.read_text())
        self.assertEqual(report["status"], "invalidated")
        self.assertEqual(report["stages"], [])
        self.assertFalse(report["snapshot_stable_at_observed_boundaries"])
        self.assertFalse(report["complete_standard_suite"])

    def test_command_launch_failure_is_reported_without_a_returncode(self) -> None:
        destination = self.reports / "launch.json"
        with patch.object(check_all.subprocess, "run", side_effect=FileNotFoundError("missing compiler")):
            code, output, errors = self.run_checks(["pass"], ("--report", str(destination)))
        self.assertEqual(code, 2)
        report = json.loads(destination.read_text())
        self.assertEqual(report["status"], "error")
        self.assertEqual(report["stages"][0]["status"], "error")
        self.assertIsNone(report["stages"][0]["returncode"])
        self.assertEqual(report["completed_checks"], [])
        self.assertFalse(report["complete_standard_suite"])
        self.assertIn("missing compiler", errors)
        self.assertNotIn("passed", output)

    def test_report_cannot_overwrite_an_existing_file_or_follow_a_destination_link(self) -> None:
        existing = self.reports / "existing.json"
        existing.write_text("user data")
        link = self.reports / "linked.json"
        link.symlink_to(existing)
        dangling = self.reports / "dangling.json"
        dangling.symlink_to(self.reports / "missing.json")
        for destination in (existing, link, dangling):
            with self.subTest(destination=destination):
                code, output, errors = self.run_checks([
                    "from pathlib import Path; Path('unexpected').touch()"
                ], ("--report", str(destination)))
                self.assertEqual(code, 2)
                self.assertIn("already exists", errors)
                self.assertNotIn("passed", output)
                self.assertFalse((self.root / "unexpected").exists())
        self.assertEqual(existing.read_text(), "user data")
        self.assertTrue(link.is_symlink())
        self.assertTrue(dangling.is_symlink())

    def test_reports_cannot_enter_input_trees_even_through_a_directory_link(self) -> None:
        linked = self.reports / "linked-sources"
        linked.symlink_to(self.root / "scripts", target_is_directory=True)
        for destination in (self.root / "report.json", self.root / "scripts/report.json",
                            self.references / "report.json", linked / "report.json"):
            with self.subTest(destination=destination):
                before = self.snapshot()
                code, _output, errors = self.run_checks(["pass"], ("--report", str(destination)))
                self.assertEqual(code, 2)
                self.assertIn("outside source and reference trees", errors)
                self.assertFalse(destination.exists())
                self.assertEqual(before, self.snapshot())

    def test_report_cannot_enter_an_external_reference_tree(self) -> None:
        self.references = self.reports
        destination = self.references / "report.json"
        code, _output, errors = self.run_checks(["pass"], ("--report", str(destination)))
        self.assertEqual(code, 2)
        self.assertIn("outside source and reference trees", errors)
        self.assertFalse(destination.exists())

    def test_destination_created_during_checks_is_not_overwritten(self) -> None:
        destination = self.reports / "raced.json"
        code, output, errors = self.run_checks([
            f"from pathlib import Path; Path({str(destination)!r}).write_text('another writer')"
        ], ("--report", str(destination)))
        self.assertEqual(code, 2)
        self.assertEqual(destination.read_text(), "another writer")
        self.assertIn("Cannot publish verification report", errors)
        self.assertNotIn("passed", output)

    def test_atomic_publication_failure_leaves_no_partial_or_temporary_report(self) -> None:
        destination = self.reports / "atomic.json"
        published = []

        def unavailable(source, target):
            published.append(json.loads(Path(source).read_text()))
            self.assertFalse(Path(target).exists())
            raise OSError("cannot publish")

        with patch.object(check_all.os, "link", side_effect=unavailable):
            code, output, errors = self.run_checks(["pass"], ("--report", str(destination)))
        self.assertEqual(code, 2)
        self.assertEqual(len(published), 1)
        self.assertEqual(published[0]["status"], "passed")
        self.assertEqual(list(self.reports.iterdir()), [])
        self.assertIn("Cannot publish verification report", errors)
        self.assertNotIn("passed", output)

    def test_an_interrupted_run_never_publishes_a_success_report(self) -> None:
        destination = self.reports / "interrupted.json"
        with patch.object(check_all.subprocess, "run", side_effect=KeyboardInterrupt):
            with self.assertRaises(KeyboardInterrupt):
                self.run_checks(["pass"], ("--report", str(destination)))
        self.assertFalse(destination.exists())
        self.assertEqual(list(self.reports.iterdir()), [])

    def test_atomic_publication_cannot_replace_a_last_instant_writer(self) -> None:
        destination = self.reports / "last-instant.json"
        original_link = check_all.os.link

        def race(source, target):
            Path(target).write_text("other writer's data")
            original_link(source, target)

        with patch.object(check_all.os, "link", side_effect=race):
            code, output, errors = self.run_checks(["pass"], ("--report", str(destination)))
        self.assertEqual(code, 2)
        self.assertEqual(destination.read_text(), "other writer's data")
        self.assertEqual(list(self.reports.iterdir()), [destination])
        self.assertIn("Cannot publish verification report", errors)
        self.assertNotIn("passed", output)

    def test_listing_cannot_create_a_report(self) -> None:
        destination = self.reports / "listing.json"
        with self.assertRaises(SystemExit) as raised:
            self.run_checks(["pass"], ("--list-checks", "--report", str(destination)))
        self.assertEqual(raised.exception.code, 2)
        self.assertFalse(destination.exists())

    def test_cleanup_failure_after_publication_does_not_contradict_the_report(self) -> None:
        destination = self.reports / "published.json"
        with patch.object(check_all.os, "unlink", side_effect=PermissionError("cannot clean temporary")):
            code, output, errors = self.run_checks(["pass"], ("--report", str(destination)))
        self.assertEqual(code, 0)
        report = json.loads(destination.read_text())
        self.assertEqual((report["status"], report["exit_code"]), ("passed", code))
        self.assertTrue(report["complete_standard_suite"])
        self.assertIn("temporary-file cleanup failed", errors)
        self.assertIn("All 1 verification checks passed", output)


def regression_failures() -> list[str]:
    output = io.StringIO()
    result = unittest.TextTestRunner(stream=output).run(unittest.defaultTestLoader.loadTestsFromTestCase(SnapshotTests))
    return [] if result.wasSuccessful() else [output.getvalue()]


if __name__ == "__main__":
    unittest.main()
