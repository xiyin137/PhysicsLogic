"""Exercise the real elaborated meaning inspector on isolated compiled Lean modules."""

from __future__ import annotations

import io
import hashlib
from copy import deepcopy
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_semantic_graph import (CHALLENGE_DIRECTORY, CHALLENGE_MODULE, MODULE, REVIEW_EXERCISES,
                                  FORECAST_MODULE, FORECAST_NAMESPACE, FORECAST_PAGE, FINITE_INFORMATION, DYNAMICS,
                                  DENSITY_MODULE, DENSITY_NAMESPACE, DENSITY_PAGE, DENSITY_GAUGE_PAGE,
                                  RESIDUAL_PAGE, RESIDUAL_RECORD, RESIDUAL_MODULE, FOREGROUND_ERRORS, RADIO_SPECTRUM,
                                  HK_QUOTIENT, HK_QUOTIENT_MODULE, HK_QUOTIENT_PAGE,
                                  HK_COMPARISON, HK_COMPARISON_PAGE,
                                  BELL_PROBABILITY, BELL_SCALAR, BELL_CHALLENGES, BELL_SOURCE, BELL_PROBABILITY_PAGE,
                                  ORDERED_LIMITS, MAGNETIC_LIMITS, ORDERED_CHALLENGES, ORDERED_LIMIT_PAGE,
                                  MERMIN, MERMIN_SPECTRAL, MERMIN_SPIN,
                                  COHERENT_MEASUREMENT, MEASUREMENT_PROCESS, MEASUREMENT_CHALLENGES,
                                  MEASUREMENT_RECORD_PAGE,
                                  REPRESENTATION, REPRESENTATION_CONTEXT, REPRESENTATION_PAGE,
                                  OPERATIONAL_VALUE, OPERATIONAL_CONTEXT,
                                  REFERENCE_MODULE, REFERENCE_CORRECTION,
                                  RECORD_ACCESS, RECORD_REFINEMENT, RECORD_PROCESSING, REVERSAL_CALIBRATION,
                                  BOHM_PAPER, BOHM_OSCILLATOR, BOHM_OBSERVABLE, BOHM_OBSERVABLE_PAGE,
                                  PROBABILITY_ROLES, TYPICALITY_CONTEXT, STATMECH_MODULE,
                                  SIMULTANEOUS_TYPICALITY, THERMAL_TYPICALITY, TYPICALITY_PAGE,
                                  DGZ, DGZ_TIME, DGZ_EMPIRICAL, DGZ_TIME_CONTROLS,
                                  DGZ_TIME_CHALLENGES, DGZ_TIME_PAGE,
                                  WITTEN, WITTEN_SPECTRUM, WITTEN_REPRESENTATION,
                                  WITTEN_TRACE_CONTROLS, CHARGE_ENERGY, GROUND_ATTAINMENT,
                                  WITTEN_SPECTRAL_PAGE,
                                  BETHE, BETHE_INTENSITY, BETHE_BINDING, BETHE_FRAMEWORK,
                                  BJ_THRESHOLD, BETHE_RANGE_PAGE,
                                  OBSERVER, OBSERVER_CONTROLS, EVERETT, EVERETT_OBSERVER, OBSERVER_PAGE,
                                  ROVELLI, ROVELLI_OBSERVER,
                                  COSMIC_INFERENCE, COSMIC_SAMPLING, COSMIC_QUANTIFIERS, COSMIC_INFERENCE_PAGE,
                                  IMPERMEABLE_LAYER, IMPERMEABLE_LAYER_PAGE, BOUNDARY_FIELDS, BOUNDARY_FRAMEWORK,
                                  ONSAGER, ONSAGER_FUNCTIONAL, ONSAGER_SPATIAL, ONSAGER_VARIATION_PAGE,
                                  COARSE_FRAMEWORK, COARSE_DATA, COARSE_CONSUMER, COARSE_DECIMATION, COARSE_LIMIT, COARSE_REVIEW_PAGE,
                                  HUBBLE, HUBBLE_CALIBRATION, HUBBLE_RADIAL, NEBULAR_DATA, NEBULAR_CONSUMER,
                                  HUBBLE_CALIBRATION_PAGE,
                                  EQUIVALENCE, LOCAL_CONTEXT, LOCAL_INVARIANCE, LOCAL_INVARIANCE_PAGE,
                                  FREQUENCY_REFERENCE, FREQUENCY_REFERENCE_PAGE, HUGHES, HUGHES_FRAMEWORK, HUGHES_SPIN,
                                  WORK_TAIL, WORK_TAIL_PAGE, JARZYNSKI, WORK_SAMPLING,
                                  STATE_POSITIVITY, STATE_POSITIVITY_PAGE, STATE_FRAMEWORK,
                                  GROUND_SECTOR, CORRELATION_FUNCTIONAL,
                                  UNITARY_INFLUENCE, UNITARY_INFLUENCE_PAGE,
                                  QUANTUM_COMMUTATOR, COMMUTATOR_FRAMEWORK,
                                  PLASMA_CONSUMER, PHASE_RECOVERY, PHASE_RECOVERY_PAGE,
                                  KINETIC_FRAMEWORK, KINETIC_MEANING, LANDAU, LANDAU_PHASE,
                                  LIGHT_CONE, LIGHT_CONE_PAGE, CAUSAL_LOCALITY, MINKOWSKI, MINKOWSKI_CONE,
                                  MINKOWSKI_COORDINATES,
                                  COVARIANCE, SPACETIME_REDESCRIPTION, SPACETIME_REDESCRIPTION_PAGE,
                                  REALIZATION, REDUCTION_POSITIONS, REALIZER_PREDICTION,
                                  STATE_SUFFICIENCY, INITIAL_ENSEMBLE, STATE_PREDICTION, SELECTED_AUTONOMY_PAGE,
                                  THERMAL_PROBE, THERMAL_FRAMEWORK, THERMAL_PROBE_PAGE,
                                  DESCRIPTIVE_COMPLETENESS, THERMAL_DESCRIPTION,
                                  THERMAL_CALIBRATION, THERMAL_CALIBRATION_PAGE,
                                  SAMPLING_FRAMEWORK, FINITE_KERNEL, PERIODIC_SAMPLING, PERIODIC_SAMPLING_PAGE, SAMPLING_UNIFORM,
                                  REJECTED_MOVES, REJECTED_MOVES_PAGE,
                                  SCF_MODULE, SCF_ENERGY, SCF_ENERGY_PAGE,
                                  CHEMICAL_FORCE, CHEMICAL_CONTROLS, CHEMICAL_FORCE_PAGE,
                                  LOCAL_RESPONSE, LOCALITY_CONSUMER, LOCALITY_AVERAGING, LOCALITY_SUPPORT_PAGE,
                                  NUCLEAR_AMPLITUDE_MODULE, ELASTIC_AMPLITUDE, KSW_SOURCE, KSW_INSERTION,
                                  NUCLEAR_CONSUMER, NUCLEAR_TRUNCATION, NUCLEAR_TRUNCATION_PAGE,
                                  NUCLEAR_READOUT, NUCLEAR_STABILITY, PREDICTION_CORE, APPROXIMATION_CORE,
                                  PION_COUNTERTERM_PAGE,
                                  GAUGE_CURRENT_PAGE, GAUGE_CORE, GAUGE_VALUES, SPATIAL_CONSUMER,
                                  SPATIAL_CURRENT, TRANSVERSE_RESPONSE,
                                  GUTH_PAGE, extract_page, source_snapshot,
                                  REVIEW_SCOPE, INTERPRETATION_FIELDS, interpretation_context,
                                  load_json, prepare_report, render, review_fingerprint,
                                  review_status, validate_report, meaning_groups)
from lean_source_contracts import LeanSourceIndex, OTHER_COMMAND, SCOPE_COMMAND

ROOT = Path(__file__).resolve().parents[1]
INSPECTOR = ROOT / "scripts/InspectMeaning.lean"


def mutation_jobs() -> int:
    value = os.environ.get("PHYSICSLOGIC_MUTATION_JOBS", "2")
    if value not in {"1", "2"}:
        raise ValueError("PHYSICSLOGIC_MUTATION_JOBS must be 1 or 2")
    return int(value)


def compile_mutation_cases(lean, cases, relative, contract, search_path, *, timeout,
        contract_source=None, jobs=None):
    """Compile every case and its contract afresh; only isolated compilers overlap."""
    workers = mutation_jobs() if jobs is None else jobs
    if type(workers) is not int or workers not in (1, 2):
        raise ValueError("Mutation compiler concurrency must be 1 or 2")
    relative = Path(relative)
    if relative.is_absolute() or ".." in relative.parts or relative.suffix != ".lean":
        raise ValueError("Mutation module must be a relative Lean source path")
    environment = dict(os.environ)

    def compile_case(case):
        label, source = case
        # A failed compile must never expose an earlier variant's artifact.
        with tempfile.TemporaryDirectory(prefix="physicslogic-isolated-mutation-") as temporary:
            path = Path(temporary) / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source)
            check = contract
            if contract_source is not None:
                check = Path(temporary) / "CheckIsolatedContract.lean"
                check.write_text(contract_source)
            child_environment = {**environment, "LEAN_PATH": temporary + os.pathsep + search_path}
            compiled = subprocess.run([lean, "--root=" + temporary, "-o",
                str(path.with_suffix(".olean")), str(path)], cwd=ROOT, env=child_environment,
                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
            checked = None
            if compiled.returncode == 0:
                checked = subprocess.run([lean, str(check)], cwd=ROOT, env=child_environment,
                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
            return label, compiled, checked

    # Ordered results keep unittest reporting deterministic. All workers finish
    # and remove their artifacts before callers inspect results or raise.
    with ThreadPoolExecutor(max_workers=workers) as executor:
        return list(executor.map(compile_case, cases))

EXTERNAL = """
namespace ExternalFixture
def threshold : Nat := 7
def accepted (n : Nat) : Prop := n < threshold
end ExternalFixture
namespace PhysicsLogic
def ExternalNamedLikeProduction : Nat := 1
end PhysicsLogic
"""

PRODUCTION = """
namespace Stray
def bound : Nat := 3
def Law (n : Nat) : Prop := n <= bound
def ExtraLaw (n : Nat) : Prop := n = 0

namespace Other
def bound : Nat := 5
def Law (n : Nat) : Prop := n < bound
end Other
def nameCollision (bound : Nat) : Nat × Nat := (Stray.bound + bound, Other.bound)
theorem sameSpelling (Law : Nat → Prop) (n : Nat) (h : Law n) :
    Law n ∧ (Stray.Law n ↔ Stray.Law n) ∧ (Other.Law n ↔ Other.Law n) :=
  ⟨h, Iff.rfl, Iff.rfl⟩

structure Parent where
  datum : Nat
  restriction : Law datum

structure Child extends Parent where
  unusedRestriction : ExtraLaw datum

def Accepted (s : Child) : Prop := s.datum <= bound
def proofOnlyPredicate : Prop := True
theorem proofOnlyWitness : proofOnlyPredicate := True.intro
theorem claim (n : Nat) (h : Law n) : Law n :=
  (And.intro h proofOnlyWitness).left
def claimAsDef (n : Nat) (h : Law n) : Law n := claim n h

class Reading where
  offset : Nat
structure HiddenInputs where
  {scale : Nat}
  [reading : Reading]
  active : Law scale
structure DependentInputs (State : Type) (admitted : State → Prop) [reading : Reading] where
  {count : Nat}
  sample : Fin count → State
  valid : ∀ index, admitted (sample index)
  calibrated : count = Reading.offset
structure RestrictedValue (State : Type) (value : State) (admitted : State → Prop) : Prop where
  holds : admitted value
structure LeftBranch extends Parent where
  leftRestriction : Law datum
structure RightBranch extends Parent where
  rightRestriction : ExtraLaw datum
structure Diamond extends LeftBranch, RightBranch where
  remainingRestriction : Law datum
instance actualReading : Reading := ⟨bound⟩
def read [Reading] : Nat := Reading.offset
def calibrated : Nat := read
theorem implicitClaim {n : Nat} [reading : Reading] (h : Law n) : read = read := rfl
theorem dependentProof (n : Nat) (h : Law n) : (Subtype.mk n h : Subtype Law).val = n := rfl
theorem nestedParameters (n : Nat) (h : ∀ m : Nat, Law n → Law m → Law n) :
    ∀ m : Nat, Law n → Law m → Law n := h
theorem shadowedParameters (n : Nat) (h : Law n) (n : Nat) (h : ExtraLaw n) : ExtraLaw n := h
def ScopedPredicate {State : Type} (admitted : State → Prop) (value : State) (n : Nat)
    [reading : Reading] : Prop := admitted value ∧ Law n ∧ read = read
theorem scopedPredicateClaim {State : Type} (admitted : State → Prop) (value : State)
    (n : Nat) [reading : Reading] (h : ScopedPredicate admitted value n) :
    ScopedPredicate admitted value n := h
def ProofIndexed (n : Nat) (h : Law n) : Prop := (Subtype.mk n h : Subtype Law).val = n
theorem proofIndexedClaim (n : Nat) (h : Law n) : ProofIndexed n h := rfl
theorem localPredicate (n : Nat) :
    let sample := n + bound
    ∀ h : Law sample, Law sample := by
  dsimp
  intro h
  exact h
theorem localData (n : Nat) :
    let sample := n + bound
    ∀ reading : Nat, reading = sample →
    let shifted := reading + 1
    shifted = sample + 1 := by
  dsimp
  intro reading same
  rw [same]
theorem localProof (n : Nat) :
    let proof : n = n := rfl
    let witness : {m : Nat // m = n} := ⟨n, proof⟩
    witness.val = n := rfl
theorem unusedLocal (n : Nat) : let unused := calibrated; n = n := rfl
theorem shadowedLocal (n : Nat) : let n := n + bound; ∀ n : Nat, n = n := by
  dsimp
  intro n
  rfl
theorem nestedLocal : (let n := bound; n = n) ∧ True := ⟨rfl, True.intro⟩
opaque suppliedCalibration : Nat := calibrated

private def hiddenValue : Nat := bound
def visibleValue : Nat := hiddenValue

inductive Outcome where
  | left
  | right (restriction : Law 0)
def outcomeCode : Outcome → Nat
  | .left => 0
  | .right _ => 1

mutual
  inductive First where
    | unit
    | second : Second → First
  inductive Second where
    | first : First → Second
end
end Stray
"""

SELECTED = """
import PhysicsLogic.InspectionFixture
import ExternalFixture

abbrev AcceptedAlias := Stray.Accepted
theorem localClaim (s : Stray.Child) (h : AcceptedAlias s) : AcceptedAlias s := h
def externalUse : Prop := ExternalFixture.accepted Stray.bound
theorem externalPredicate (n : Nat) (h : ExternalFixture.accepted n) : ExternalFixture.accepted n := h
def misleadingName : Nat := PhysicsLogic.ExternalNamedLikeProduction
theorem diamondClaim (value : Stray.Diamond) : value.datum = value.datum := rfl
theorem hiddenClaim (value : Stray.HiddenInputs) : value.scale = value.scale := rfl
theorem contextualClaim {State : Type} {admitted : State → Prop} [Stray.Reading]
    (value : Stray.DependentInputs State admitted) : value.count = value.count := rfl
theorem restrictedClaim {State : Type} {value : State} {admitted : State → Prop}
    (witness : Stray.RestrictedValue State value admitted) : admitted value := witness.holds
"""

ROOTS = (
    "localClaim", "externalUse", "misleadingName",
    "Stray.claim", "Stray.claimAsDef", "Stray.proofOnlyWitness",
    "Stray.calibrated", "Stray.suppliedCalibration", "Stray.visibleValue",
    "Stray.outcomeCode", "Stray.Outcome.rec", "Stray.First", "Stray.implicitClaim",
    "Stray.dependentProof", "Stray.nestedParameters", "Stray.shadowedParameters",
    "Stray.scopedPredicateClaim", "Stray.proofIndexedClaim", "Stray.localPredicate", "externalPredicate",
    "Stray.localData", "Stray.localProof", "Stray.unusedLocal", "Stray.shadowedLocal", "Stray.nestedLocal",
    "diamondClaim", "hiddenClaim", "contextualClaim", "restrictedClaim",
)


class MeaningInspectionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        temporary = tempfile.TemporaryDirectory(prefix="physicslogic-meaning-")
        cls.addClassCleanup(temporary.cleanup)
        cls.root = Path(temporary.name)
        prefix = subprocess.run(
            ["lake", "env", "lean", "--print-prefix"], cwd=ROOT, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True, timeout=60,
        ).stdout.strip()
        cls.lean = str(Path(prefix) / "bin/lean")
        cls.environment = {**os.environ, "LEAN_PATH": str(cls.root)}
        for name, source in (
            ("ExternalFixture", EXTERNAL),
            ("PhysicsLogic/InspectionFixture", PRODUCTION),
            ("SelectedFixture", SELECTED),
        ):
            path = cls.root / (name + ".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source)
            result = subprocess.run(
                [cls.lean, "--root=" + str(cls.root), "-o", str(path.with_suffix(".olean")), str(path)],
                cwd=cls.root, env=cls.environment, text=True, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, check=False, timeout=60,
            )
            if result.returncode:
                raise AssertionError("Meaning fixture failed to compile:\n" + result.stdout)
        result = cls.invoke("SelectedFixture", *ROOTS)
        if result.returncode:
            raise AssertionError("Meaning inspector failed:\n" + result.stdout)
        cls.report = json.loads(result.stdout)
        cls.nodes = {node["name"]: node for node in cls.report["nodes"]}
        cls.routes = {item["root"]: item for item in cls.report["roots"]}

    @classmethod
    def invoke(cls, *arguments: str) -> subprocess.CompletedProcess:
        return subprocess.run(
            [cls.lean, "--run", str(INSPECTOR), *arguments], cwd=ROOT,
            env=cls.environment, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, check=False, timeout=90,
        )

    def closure(self, root: str) -> set[str]:
        return set(self.routes[root]["declarations"])

    def test_predicate_bodies_and_statement_hypotheses_are_retained(self) -> None:
        self.assertTrue({"Stray.Law", "Stray.bound"} <= self.closure("Stray.claim"))
        predicate = self.nodes["Stray.Law"]
        self.assertFalse(predicate["proofValued"])
        self.assertIn("Stray.bound", predicate["explicitBody"])
        self.assertIn("Stray.Law", self.nodes["Stray.claim"]["explicitType"])

    def test_local_statement_context_retains_assigned_values_and_scope(self) -> None:
        validate_report(self.report)
        context = self.nodes["Stray.localData"]["localStatementContext"]
        self.assertTrue(context["reconstructionChecked"])
        entries = context["entries"]
        self.assertEqual([entry["defined"] for entry in entries], [False, True, False, False, True])
        self.assertEqual([entry["propositionValued"] for entry in entries], [False, False, False, True, False])
        self.assertEqual(entries[1]["valueReferences"]["binders"], [0])
        self.assertEqual(entries[3]["references"]["binders"], [1, 2])
        self.assertEqual(entries[4]["valueReferences"]["binders"], [2])
        self.assertEqual(context["conclusionReferences"]["binders"], [1, 4])
        self.assertIn("Stray.bound", entries[1]["valueReferences"]["declarations"])
        proof = self.nodes["Stray.localProof"]["localStatementContext"]["entries"]
        self.assertTrue(proof[1]["defined"] and proof[1]["propositionValued"])
        self.assertEqual(proof[2]["valueReferences"]["binders"], [0, 1])
        unused = self.nodes["Stray.unusedLocal"]["localStatementContext"]
        self.assertTrue(unused["entries"][1]["defined"])
        self.assertIn("Stray.calibrated", unused["entries"][1]["valueReferences"]["declarations"])
        self.assertEqual(unused["conclusionReferences"]["binders"], [0])
        shadowed = self.nodes["Stray.shadowedLocal"]["localStatementContext"]
        self.assertEqual(shadowed["entries"][1]["valueReferences"]["binders"], [0])
        self.assertEqual(shadowed["conclusionReferences"]["binders"], [2])
        self.assertIsNone(self.nodes["Stray.nestedLocal"]["localStatementContext"])

    def test_applied_predicates_substitute_once_without_losing_local_scope(self) -> None:
        validate_report(self.report)
        entries = self.nodes["Stray.claim"]["appliedPredicates"]["entries"]
        self.assertEqual([e["part"] for e in entries], ["1", "conclusion"])
        for entry in entries:
            self.assertEqual(entry["definition"], "Stray.Law")
            self.assertEqual(entry["expression"], "n ≤ Stray.bound")
            self.assertEqual(entry["references"]["binders"], [0])
            self.assertIn("Stray.bound", entry["references"]["declarations"])
            self.assertTrue(entry["kernelChecked"])
        alias = self.nodes["localClaim"]["appliedPredicates"]["entries"][-1]
        self.assertEqual(alias["definition"], "AcceptedAlias")
        self.assertEqual(alias["expression"], "Stray.Accepted s")
        scoped = self.nodes["Stray.scopedPredicateClaim"]["appliedPredicates"]["entries"][-1]
        self.assertEqual(scoped["references"]["binders"], [1, 2, 3, 4])
        self.assertIn("Stray.Law n", scoped["expression"])
        self.assertIn("@Stray.read reading", scoped["explicitExpression"])
        proof = self.nodes["Stray.proofIndexedClaim"]["appliedPredicates"]["entries"][-1]
        self.assertEqual(proof["references"]["binders"], [0, 1])
        self.assertIn("Subtype.mk", proof["explicitExpression"])
        local = self.nodes["Stray.localPredicate"]["appliedPredicates"]
        self.assertEqual(local["scope"], "local")
        self.assertEqual([e["part"] for e in local["entries"]], ["2", "conclusion"])
        self.assertTrue(all(e["expression"] == "sample ≤ Stray.bound" and
                            e["references"]["binders"] == [1] for e in local["entries"]))
        shadowed = self.nodes["Stray.shadowedParameters"]["appliedPredicates"]["entries"]
        self.assertEqual([e["references"]["binders"] for e in shadowed], [[0], [2], [2]])
        self.assertEqual(self.nodes["externalPredicate"]["appliedPredicates"]["entries"], [])
        self.assertEqual(self.nodes["restrictedClaim"]["appliedPredicates"]["entries"], [])

    def test_applied_predicate_equality_is_actually_kernel_checked(self) -> None:
        with tempfile.TemporaryDirectory(prefix="physicslogic-predicate-check-") as temporary:
            inspector = Path(temporary) / "InspectMeaning.lean"
            original = INSPECTOR.read_text()
            before = "let expanded := (mkAppN value expr.getAppArgs).headBeta"
            self.assertEqual(original.count(before), 1)
            inspector.write_text(original.replace(before, "let expanded := mkConst ``True"))
            result = subprocess.run([self.lean, "--run", str(inspector), "SelectedFixture", "Stray.claim"],
                cwd=ROOT, env=self.environment, text=True, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, timeout=90)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn("kernel type checker failed", result.stdout)

    def test_applied_predicate_imports_reject_invalid_scope_and_preserve_legacy_exports(self) -> None:
        sources = {name: hashlib.sha256((self.root / name).read_bytes()).hexdigest()
            for name in ("PhysicsLogic/InspectionFixture.lean", "SelectedFixture.lean")}
        sources.update({name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
            for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")})
        report = prepare_report(deepcopy(self.report), sources,
                                {"schemaVersion": 1, "records": []})
        mutations = ("missing", "scope", "unchecked", "missing-expression", "wrong-part", "duplicate-part",
                     "data-part", "external", "unreferenced", "proof", "forward-reference", "boolean-index",
                     "unknown-declaration", "missing-references", "nonproof")
        invalid = []
        for mutation in mutations:
            broken = deepcopy(report)
            nodes = {node["name"]: node for node in broken["nodes"]}
            node = nodes["Stray.claim"]
            expansion = node["appliedPredicates"]
            entry = expansion["entries"][0]
            if mutation == "missing": del node["appliedPredicates"]
            if mutation == "scope": expansion["scope"] = "local"
            if mutation == "unchecked": entry["kernelChecked"] = False
            if mutation == "missing-expression": del entry["explicitExpression"]
            if mutation == "wrong-part": entry["part"] = "01"
            if mutation == "duplicate-part": expansion["entries"].insert(0, deepcopy(entry))
            if mutation == "data-part": entry["part"] = "0"
            if mutation == "external": entry["definition"] = "Nat.le"
            if mutation == "unreferenced": entry["definition"] = "Stray.ExtraLaw"
            if mutation == "proof": entry["definition"] = "Stray.proofOnlyWitness"
            if mutation == "forward-reference": entry["references"]["binders"] = [1]
            if mutation == "boolean-index": entry["references"]["binders"] = [False]
            if mutation == "unknown-declaration": entry["references"]["declarations"] = ["Stray.ExtraLaw"]
            if mutation == "missing-references": del entry["references"]["binders"]
            if mutation == "nonproof": nodes["Stray.Law"]["appliedPredicates"] = expansion
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                validate_report(broken)
            invalid.append(broken)
        program = """
const assert = require('node:assert/strict');
const fs = require('node:fs');
require(LIBRARY);
const { report, invalid } = JSON.parse(fs.readFileSync(0, 'utf8'));
const api = globalThis.PhysicsLogicComparison;
assert.deepEqual(api.decode(api.encode(report)).report, report);
for (const broken of invalid) assert.throws(() => api.index(broken));
const legacy = structuredClone(report); legacy.schemaVersion = 6;
legacy.nodes.forEach(node => { delete node.appliedPredicates; });
assert.deepEqual(api.decode(api.encode(legacy)).report, legacy);
const change = api.compare(api.index(legacy), api.index(report), 'Stray.claim');
assert.equal(change.schemaChanged, true);
assert.deepEqual(change.readableOnly, []);
const incorrectLegacy = structuredClone(report); incorrectLegacy.schemaVersion = 6;
assert.throws(() => api.index(incorrectLegacy), /schema 7/);
const altered = structuredClone(report);
altered.nodes.find(node => node.name === 'Stray.claim').appliedPredicates.entries[0].explicitExpression += ' changed';
const alteredChange = api.compare(api.index(report), api.index(altered), 'Stray.claim');
assert.ok(alteredChange.changed.includes('Stray.claim'));
assert.deepEqual(alteredChange.readableOnly, []);
assert.equal(report.nodes.find(node => node.name === 'Stray.claim').review.status, 'pending');
""".replace("LIBRARY", json.dumps(str(ROOT / "docs/review/semantic-comparison.js")))
        checked = subprocess.run(["node", "-e", program], cwd=ROOT,
            input=json.dumps({"report": report, "invalid": invalid}), text=True, capture_output=True, timeout=60)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_malformed_local_statement_contexts_fail_closed(self) -> None:
        for mutation in ("missing", "unchecked", "empty", "definition-kind", "missing-value", "missing-value-references",
                         "self-reference", "forward-reference", "duplicate-reference", "unknown-declaration",
                         "outer-prefix", "value-on-parameter", "missing-conclusion", "nonproof"):
            broken = deepcopy(self.report)
            nodes = {node["name"]: node for node in broken["nodes"]}
            node = nodes["Stray.localData"]
            context = node["localStatementContext"]
            if mutation == "missing": del node["localStatementContext"]
            if mutation == "unchecked": context["reconstructionChecked"] = False
            if mutation == "empty": context["entries"] = []
            if mutation == "definition-kind": context["entries"][1]["defined"] = "yes"
            if mutation == "missing-value": del context["entries"][1]["explicitValue"]
            if mutation == "missing-value-references": del context["entries"][1]["valueReferences"]
            if mutation == "self-reference": context["entries"][1]["valueReferences"]["binders"] = [1]
            if mutation == "forward-reference": context["entries"][1]["references"]["binders"] = [4]
            if mutation == "duplicate-reference": context["entries"][1]["valueReferences"]["binders"] = [0, 0]
            if mutation == "unknown-declaration": context["entries"][1]["valueReferences"]["declarations"] = ["Absent"]
            if mutation == "outer-prefix": context["entries"][0]["binding"] = "implicit"
            if mutation == "value-on-parameter": context["entries"][0]["value"] = "0"
            if mutation == "missing-conclusion": del context["conclusionReferences"]
            if mutation == "nonproof": nodes["Stray.bound"]["localStatementContext"] = context
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                validate_report(broken)

    def test_shared_explicit_display_preserves_scopes_instances_and_proof_arguments(self) -> None:
        chain = "sharedTerm"
        for _ in range(25):
            chain = f"(Nat.add {chain} (Nat.succ sharedTerm))"
        term = f"(@LargeDisplay.read (LargeDisplay.Reading.mk {chain}) sharedTerm)"
        repeated = term
        for _ in range(15):
            repeated = f"(Nat.add {repeated} {term})"
        source = f"""
namespace LargeDisplay
class Reading where
  offset : Nat
def read [r : Reading] (n : Nat) : Nat := r.offset + n
def dependent (sharedTerm : Nat) (h : {repeated} = {repeated}) :
    {{value : Nat // value = value}} :=
  ⟨{repeated}, h⟩
def nested (sharedTerm : Nat) : Nat :=
  let localFunction := fun (sharedTerm : Nat) => {repeated}
  localFunction sharedTerm + localFunction (sharedTerm + 1)
theorem claim (sharedTerm : Nat) (h : {repeated} = {repeated}) :
    {repeated} = {repeated} := h
end LargeDisplay
"""
        with tempfile.TemporaryDirectory(prefix="physicslogic-shared-display-") as temporary:
            directory = Path(temporary)
            environment = {**os.environ, "LEAN_PATH": temporary}
            fixture = directory / "LargeDisplay.lean"
            fixture.write_text("set_option maxRecDepth 10000\n" + source)
            compiled = subprocess.run([self.lean, "--root=" + temporary, "-o",
                str(fixture.with_suffix(".olean")), str(fixture)], cwd=directory,
                env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
            self.assertEqual(compiled.returncode, 0, compiled.stdout)
            roots = ["LargeDisplay.dependent", "LargeDisplay.nested", "LargeDisplay.claim"]
            def inspect(inspector: Path) -> subprocess.CompletedProcess:
                return subprocess.run([self.lean, "--run", str(inspector), "LargeDisplay", *roots],
                    cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT, timeout=120)
            original_inspector = INSPECTOR.read_text()
            raw_inspector = directory / "UnsharedInspector.lean"
            guard = "if !explicit || original.utf8ByteSize <= 16384 then return original"
            self.assertEqual(original_inspector.count(guard), 1)
            raw_inspector.write_text(original_inspector.replace(guard, "if true then return original"))
            raw, shared, again = inspect(raw_inspector), inspect(INSPECTOR), inspect(INSPECTOR)
            for result in (raw, shared, again):
                self.assertEqual(result.returncode, 0, result.stdout[:2000])
            self.assertEqual(shared.stdout, again.stdout)
            before, after = json.loads(raw.stdout), json.loads(shared.stdout)
            validate_report(after)
            def without_explicit(value):
                if isinstance(value, dict):
                    return {key: without_explicit(item) for key, item in value.items()
                            if not key.startswith("explicit")}
                if isinstance(value, list):
                    return [without_explicit(item) for item in value]
                return value
            self.assertEqual(without_explicit(before), without_explicit(after))
            old = {node["name"]: node for node in before["nodes"]}
            new = {node["name"]: node for node in after["nodes"]}
            self.assertLess(len(shared.stdout), len(raw.stdout) // 2)
            contracts = ["import LargeDisplay", "set_option maxRecDepth 10000",
                         "set_option maxHeartbeats 0"]
            for name in roots:
                key = "explicitType" if name.endswith(".claim") else "explicitBody"
                self.assertIn("let sharedTerm", new[name][key])
                self.assertNotIn("⋯", new[name][key])
                self.assertIn("@LargeDisplay.read", new[name][key])
                self.assertIn("offset :=", new[name][key])
                if key == "explicitBody":
                    contracts.append(f"example : ({new[name][key]}) = ({old[name][key]}) := rfl")
                else:
                    contracts.append(f"example : {new[name][key]} := {name}")
            self.assertIn("@Subtype.mk", new[roots[0]]["explicitBody"])
            self.assertTrue(new[roots[0]]["explicitBody"].rstrip().endswith("h"))
            contract = directory / "RoundTrip.lean"
            contract.write_text("\n".join(contracts) + "\n")
            checked = subprocess.run([self.lean, str(contract)], cwd=directory, env=environment,
                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
            self.assertEqual(checked.returncode, 0, checked.stdout[:3000])
            corrupted = directory / "CorruptedInspector.lean"
            transformation = "let shared ← shareDisplayTerms expr"
            self.assertEqual(original_inspector.count(transformation), 1)
            corrupted.write_text(original_inspector.replace(transformation, "let shared := mkConst ``True"))
            rejected = inspect(corrupted)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("Shared display changed the elaborated expression", rejected.stdout)

    def test_proof_implementations_are_not_semantic_dependencies(self) -> None:
        for root in ("Stray.claim", "Stray.claimAsDef", "Stray.proofOnlyWitness"):
            self.assertTrue(self.nodes[root]["proofValued"])
            self.assertNotIn("body", self.nodes[root])
        self.assertNotIn("Stray.proofOnlyWitness", self.closure("Stray.claim"))
        self.assertNotIn("Stray.proofOnlyPredicate", self.closure("Stray.claim"))
        self.assertNotIn("Stray.claim", self.closure("Stray.claimAsDef"))
        self.assertIn("Stray.proofOnlyPredicate", self.closure("Stray.proofOnlyWitness"))

    def test_all_fields_including_unused_inherited_restrictions_are_visible(self) -> None:
        closure = self.closure("localClaim")
        self.assertTrue({
            "AcceptedAlias", "Stray.Accepted", "Stray.Child", "Stray.Parent",
            "Stray.Child.toParent", "Stray.Parent.datum", "Stray.Parent.restriction",
            "Stray.Child.unusedRestriction", "Stray.Law", "Stray.ExtraLaw",
        } <= closure)
        fields = {field["name"] for field in self.nodes["Stray.Child"]["fields"]}
        self.assertTrue({"Stray.Child.toParent", "Stray.Child.unusedRestriction"} <= fields)
        self.assertIn("Stray.ExtraLaw", self.nodes["Stray.Child.unusedRestriction"]["explicitType"])

    def test_primitive_projection_records_its_structure(self) -> None:
        self.assertIn("Stray.Parent", self.nodes["Stray.Parent.datum"]["dependencies"])
        self.assertIn("Stray.Child", self.nodes["Stray.Child.toParent"]["dependencies"])

    def test_structure_fields_follow_elaborated_positions_and_retain_binding_kinds(self) -> None:
        for structure, expected in (
            ("Stray.Parent", ["datum", "restriction"]),
            ("Stray.Child", ["toParent", "unusedRestriction"]),
            ("Stray.HiddenInputs", ["scale", "reading", "active"]),
        ):
            fields = self.nodes[structure]["fields"]
            self.assertEqual([field["name"] for field in fields], [structure + "." + name for name in expected])
            self.assertEqual([field["position"] for field in fields], list(range(len(expected))))
        self.assertEqual([field["binding"] for field in self.nodes["Stray.HiddenInputs"]["fields"]],
                         ["implicit", "instance", "explicit"])
        self.assertEqual(self.nodes["Stray.Child"]["fields"][0]["subobject"], "Stray.Parent")
        self.assertIsNone(self.nodes["Stray.Child"]["fields"][1]["subobject"])
        validate_report(self.report)

    def test_diamond_parents_include_the_reconstructed_projection_and_its_constraints(self) -> None:
        parents = self.nodes["Stray.Diamond"]["parents"]
        self.assertEqual([(p["position"], p["structure"], p["projection"], p["embedded"]) for p in parents],
                         [(0, "Stray.LeftBranch", "Stray.Diamond.toLeftBranch", True),
                          (1, "Stray.RightBranch", "Stray.Diamond.toRightBranch", False)])
        fields = {field["name"] for field in self.nodes["Stray.Diamond"]["fields"]}
        self.assertNotIn("Stray.Diamond.toRightBranch", fields)
        self.assertTrue({"Stray.Diamond.toLeftBranch", "Stray.Diamond.rightRestriction",
                         "Stray.Diamond.remainingRestriction"} <= fields)
        self.assertTrue({"Stray.RightBranch", "Stray.Diamond.toRightBranch", "Stray.RightBranch.rightRestriction",
                         "Stray.Parent.restriction", "Stray.ExtraLaw"} <= self.closure("diamondClaim"))
        self.assertIn("body", self.nodes["Stray.Diamond.toRightBranch"])
        for parent in parents:
            projection = self.nodes[parent["projection"]]
            self.assertEqual(parent["type"], projection["type"])
            self.assertEqual(parent["explicitType"], projection["explicitType"])
        validate_report(self.report)

    def test_contextual_fields_keep_dependent_and_instance_arguments(self) -> None:
        node = self.nodes["Stray.DependentInputs"]
        context = node["structureContext"]
        self.assertEqual(context["constructor"], "Stray.DependentInputs.mk")
        self.assertEqual([(b["name"], b["binding"]) for b in context["parameters"]],
                         [("State", "implicit"), ("admitted", "implicit"), ("reading", "instance")])
        fields = [field["context"] for field in node["fields"]]
        self.assertEqual([b["name"] for b in fields], ["count", "sample", "valid", "calibrated"])
        self.assertEqual([b["type"] for b in fields], ["Nat", "Fin count → State",
            "∀ (index : Fin count), admitted (sample index)", "count = Stray.Reading.offset"])
        self.assertEqual([b["references"]["binders"] for b in fields], [[], [0, 3], [1, 3, 4], [2, 3]])
        self.assertEqual([b["hypothesis"] for b in fields], [False, False, True, True])
        self.assertEqual(fields[0]["binding"], "implicit")
        self.assertIn("@Stray.Reading.offset reading", fields[3]["explicitType"])
        self.assertEqual(context["resultReferences"]["binders"], [0, 1, 2])
        self.assertEqual(context["explicitResult"], "@Stray.DependentInputs State admitted reading")
        self.assertEqual(self.nodes["Stray.Diamond"]["fields"][1]["context"]["references"]["binders"], [0])
        self.assertIn("toLeftBranch.datum", self.nodes["Stray.Diamond"]["fields"][1]["context"]["type"])
        validate_report(self.report)

    def test_contextual_proposition_structure_retains_its_actual_premise(self) -> None:
        node = self.nodes["Stray.RestrictedValue"]
        field = node["fields"][0]["context"]
        self.assertEqual(field["type"], "admitted value")
        self.assertTrue(field["hypothesis"])
        self.assertEqual(field["references"], {"binders": [1, 2], "declarations": []})
        constructor = self.nodes[node["structureContext"]["constructor"]]
        self.assertTrue(constructor["proofValued"])
        self.assertEqual(constructor["statement"]["binders"][-1], field)
        self.assertEqual(node["structureContext"]["result"], constructor["statement"]["conclusion"])
        self.assertIn("Stray.RestrictedValue.holds", self.closure("restrictedClaim"))

    def test_contextual_layout_rejects_missing_or_invalid_scope(self) -> None:
        for mutation in ("missing-context", "wrong-constructor", "missing-parameter", "parameter-order",
                         "parameter-kind", "missing-field-context", "binding", "forward-reference",
                         "duplicate-reference", "unknown-reference", "omitted-reference", "missing-result",
                         "result-reference", "nonstructure"):
            broken = deepcopy(self.report)
            nodes = {node["name"]: node for node in broken["nodes"]}
            node = nodes["Stray.DependentInputs"]
            context, field = node["structureContext"], node["fields"][1]["context"]
            if mutation == "missing-context": del node["structureContext"]
            if mutation == "wrong-constructor": context["constructor"] = "Stray.DependentInputs"
            if mutation == "missing-parameter": context["parameters"].pop()
            if mutation == "parameter-order": context["parameters"].reverse()
            if mutation == "parameter-kind": context["parameters"][0]["binding"] = "erased"
            if mutation == "missing-field-context": del node["fields"][0]["context"]
            if mutation == "binding": field["binding"] = "implicit"
            if mutation == "forward-reference": field["references"]["binders"] = [4]
            if mutation == "duplicate-reference": field["references"]["binders"] = [0, 0]
            if mutation == "unknown-reference": field["references"]["declarations"] = ["Absent"]
            if mutation == "omitted-reference": node["fields"][3]["context"]["references"]["declarations"].remove("Eq")
            if mutation == "missing-result": del context["result"]
            if mutation == "result-reference": context["resultReferences"]["binders"] = [len(context["parameters"]) + len(node["fields"])]
            if mutation == "nonstructure": nodes["Stray.Law"]["structureContext"] = context
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                validate_report(broken)

    def test_contextual_field_changes_invalidate_review_fingerprints(self) -> None:
        before = review_fingerprint(self.report, "contextualClaim", self.review_sources())
        changed = deepcopy(self.report)
        node = next(item for item in changed["nodes"] if item["name"] == "Stray.DependentInputs")
        node["fields"][2]["context"]["type"] = "True"
        self.assertNotEqual(before, review_fingerprint(changed, "contextualClaim", self.review_sources()))

    def test_compiled_dependent_field_changes_appear_in_context_types(self) -> None:
        for old, new, field in (
            ("sample : Fin count → State", "sample : Fin (count + 1) → State", "sample"),
            ("calibrated : count = Reading.offset", "calibrated : count = Reading.offset + 1", "calibrated"),
        ):
            with self.subTest(field=field), tempfile.TemporaryDirectory(prefix="physicslogic-context-change-") as temporary:
                directory = Path(temporary)
                environment = {**os.environ, "LEAN_PATH": temporary + os.pathsep + str(self.root)}
                self.assertEqual(PRODUCTION.count(old), 1)
                for module, source in (("PhysicsLogic/InspectionFixture", PRODUCTION.replace(old, new)), ("SelectedFixture", SELECTED)):
                    path = directory / (module + ".lean"); path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text(source)
                    compiled = subprocess.run([self.lean, "--root=" + temporary, "-o", str(path.with_suffix(".olean")), str(path)],
                        cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
                    self.assertEqual(compiled.returncode, 0, compiled.stdout)
                result = subprocess.run([self.lean, "--run", str(INSPECTOR), "SelectedFixture", "contextualClaim"],
                    cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
                self.assertEqual(result.returncode, 0, result.stdout)
                report = load_json(result.stdout); validate_report(report)
                after = next(n for n in report["nodes"] if n["name"] == "Stray.DependentInputs")
                left = next(f for f in self.nodes[after["name"]]["fields"] if f["name"].endswith("." + field))
                right = next(f for f in after["fields"] if f["name"].endswith("." + field))
                self.assertNotEqual(left["context"]["explicitType"], right["context"]["explicitType"])
                self.assertNotEqual(left["explicitType"], right["explicitType"])
                self.assertIn("+ 1", right["context"]["type"])

    def test_malformed_structure_layouts_and_parent_edges_fail_closed(self) -> None:
        for mutation in ("old-schema", "field-order", "field-position", "field-binding", "field-type", "field-subobject",
                         "duplicate-field", "missing-parents", "parent-order", "parent-position", "parent-kind",
                         "parent-type", "parent-edge", "parent-structure", "duplicate-parent", "missing-embedded-parent"):
            broken = deepcopy(self.report)
            nodes = {node["name"]: node for node in broken["nodes"]}
            child, diamond = nodes["Stray.Child"], nodes["Stray.Diamond"]
            if mutation == "old-schema": broken["schemaVersion"] = 3
            if mutation == "field-order": child["fields"].reverse()
            if mutation == "field-position": del child["fields"][0]["position"]
            if mutation == "field-binding": child["fields"][0]["binding"] = "hidden"
            if mutation == "field-type": child["fields"][0]["explicitType"] = "True"
            if mutation == "field-subobject": child["fields"][0]["subobject"] = "Stray.RightBranch"
            if mutation == "duplicate-field": child["fields"].append(deepcopy(child["fields"][0]))
            if mutation == "missing-parents": del diamond["parents"]
            if mutation == "parent-order": diamond["parents"].reverse()
            if mutation == "parent-position": diamond["parents"][0]["position"] = False
            if mutation == "parent-kind": diamond["parents"][1]["embedded"] = True
            if mutation == "parent-type": diamond["parents"][1]["type"] = "True"
            if mutation == "parent-edge": diamond["dependencies"].remove("Stray.Diamond.toRightBranch")
            if mutation == "parent-structure": diamond["parents"][1]["structure"] = "Absent"
            if mutation == "duplicate-parent": diamond["parents"].append(deepcopy(diamond["parents"][1]))
            if mutation == "missing-embedded-parent": child["parents"] = []
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                validate_report(broken)

    def test_reconstructed_parent_changes_invalidate_semantic_review(self) -> None:
        before = review_fingerprint(self.report, "diamondClaim", self.review_sources())
        changed = deepcopy(self.report)
        projection = next(node for node in changed["nodes"] if node["name"] == "Stray.Diamond.toRightBranch")
        projection["body"] += " changed"
        self.assertNotEqual(before, review_fingerprint(changed, "diamondClaim", self.review_sources()))

    def test_comparison_fixtures_capture_real_compiled_definition_and_field_changes(self) -> None:
        result = subprocess.run([sys.executable, "-B", str(Path(__file__).resolve()), "--comparison-fixtures"],
                                cwd=ROOT, capture_output=True, text=True, check=True, timeout=120)
        reports = load_json(result.stdout)
        for report in reports.values():
            validate_report(report)
        old, new = ({node["name"]: node for node in reports[key]["nodes"]} for key in ("before", "after"))
        self.assertNotEqual(old["Stray.Law"]["explicitBody"], new["Stray.Law"]["explicitBody"])
        self.assertNotEqual(old["Stray.localData"]["localStatementContext"]["entries"][1]["explicitValue"],
                            new["Stray.localData"]["localStatementContext"]["entries"][1]["explicitValue"])
        self.assertNotEqual(old["Stray.localData"]["review"]["fingerprint"], new["Stray.localData"]["review"]["fingerprint"])
        self.assertNotEqual(old["Stray.LeftBranch.leftRestriction"]["explicitType"],
                            new["Stray.LeftBranch.leftRestriction"]["explicitType"])
        self.assertIn("Stray.Diamond.extraDatum", new)
        self.assertNotIn("Stray.Diamond.extraDatum", old)
        old_root, new_root = (next(r for r in reports[key]["roots"] if r["root"] == "diamondClaim")
                              for key in ("before", "after"))
        self.assertIn("Stray.bound", old_root["declarations"])
        self.assertNotIn("Stray.bound", new_root["declarations"])
        self.assertIn("Stray.replacementBound", new_root["declarations"])
        self.assertNotIn("Stray.replacementBound", old_root["declarations"])

    def test_argument_scope_comparison_matches_every_compiled_fixture_pair(self) -> None:
        sources = {name: hashlib.sha256((self.root / name).read_bytes()).hexdigest()
            for name in ("PhysicsLogic/InspectionFixture.lean", "SelectedFixture.lean")}
        sources.update({name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
            for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")})
        report = prepare_report(deepcopy(self.report), sources, {"schemaVersion": 1, "records": []})
        expected = []
        for left in report["roots"]:
            for right in report["roots"]:
                entry = {"left": left["root"], "right": right["root"]}
                for role, field in (("project", "declarations"), ("boundary", "externalBoundaries")):
                    first, second = set(left[field]), set(right[field])
                    entry[role] = {"shared": sorted(first & second),
                        "leftOnly": sorted(first - second), "rightOnly": sorted(second - first)}
                expected.append(entry)
        program = """
const assert = require('node:assert/strict');
const fs = require('node:fs');
require(LIBRARY);
const input = JSON.parse(fs.readFileSync(0, 'utf8'));
const original = JSON.stringify(input.report);
const api = globalThis.PhysicsLogicComparison, indexed = api.index(input.report);
for (const expected of input.expected) {
  const actual = api.compareScopes(indexed, expected.left, expected.right);
  assert.deepEqual(actual, expected);
  for (const role of ['project', 'boundary']) {
    const items = Object.values(actual[role]).flat();
    assert.equal(new Set(items).size, items.length);
  }
}
const own = api.compareScopes(indexed, 'Stray.claim', 'Stray.claim');
assert.ok(!own.project.shared.includes('Stray.proofOnlyWitness'));
assert.ok(indexed.nodes.get('Stray.claim').proofReferences.includes('Stray.proofOnlyWitness'));
for (const pair of [['Missing', 'Stray.claim'], ['Stray.claim', 'Missing'], ['Stray.bound', 'Stray.claim']])
  assert.throws(() => api.compareScopes(indexed, ...pair), /selected statements/);
assert.equal(JSON.stringify(input.report), original);
console.log('Checked ' + input.expected.length + ' ordered compiled-fixture scope pairs.');
""".replace("LIBRARY", json.dumps(str(ROOT / "docs/review/semantic-comparison.js")))
        result = subprocess.run(["node", "-e", program], input=json.dumps({"report": report, "expected": expected}),
            cwd=ROOT, capture_output=True, text=True, check=False, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(str(len(expected)) + " ordered compiled-fixture scope pairs", result.stdout)

    def test_meaning_paths_retain_compiled_scope_and_exclude_proof_only_references(self) -> None:
        sources = {name: hashlib.sha256(value.encode()).hexdigest() for name, value in self.review_sources().items()}
        report = prepare_report(deepcopy(self.report), sources, {"schemaVersion": 1, "records": []})
        expected = {}
        for selected in report["roots"]:
            distances = {selected["root"]: 0}
            # Independent relaxation checks shortest length, without requiring
            # the implementation's breadth-first predecessor choices.
            while True:
                previous = dict(distances)
                for node in report["nodes"]:
                    if node["name"] in previous:
                        for dependency in node["dependencies"]:
                            distances[dependency] = min(distances.get(dependency, len(report["nodes"]) + 1),
                                previous[node["name"]] + 1)
                if distances == previous:
                    break
            self.assertEqual(set(distances), set(selected["declarations"] + selected["externalBoundaries"]))
            expected[selected["root"]] = distances
        program = """
const assert = require('node:assert/strict'), fs = require('node:fs');
require(LIBRARY);
const { report, expected } = JSON.parse(fs.readFileSync(0, 'utf8'));
const original = JSON.stringify(report), api = globalThis.PhysicsLogicComparison;
const indexed = api.index(report), reversed = structuredClone(report);
reversed.nodes.forEach(node => node.dependencies.reverse());
const reordered = api.index(reversed);
for (const [root, distances] of Object.entries(expected)) {
  for (const target of indexed.all.keys()) {
    const path = api.meaningPath(indexed, root, target);
    assert.deepEqual(path, api.meaningPath(reordered, root, target));
    if (!(target in distances)) { assert.equal(path, null); continue; }
    assert.equal(path[0], root); assert.equal(path.at(-1), target);
    assert.equal(path.length - 1, distances[target]);
    assert.equal(new Set(path).size, path.length);
    for (let i = 1; i < path.length; i++) {
      assert.ok(indexed.nodes.has(path[i - 1]), 'An external boundary must be terminal');
      assert.ok(indexed.nodes.get(path[i - 1]).dependencies.includes(path[i]));
    }
  }
}
for (const [root, target] of [
  ['diamondClaim', 'Stray.RightBranch.rightRestriction'],
  ['Stray.calibrated', 'Stray.actualReading'],
  ['Stray.unusedLocal', 'Stray.bound'],
  ['Stray.First', 'Stray.Second'],
]) assert.ok(api.meaningPath(indexed, root, target));
assert.deepEqual(api.meaningPath(indexed, 'externalUse', 'ExternalFixture.accepted'),
  ['externalUse', 'ExternalFixture.accepted']);
assert.ok(!indexed.all.has('ExternalFixture.threshold'));
assert.ok(indexed.nodes.get('Stray.claim').proofReferences.includes('Stray.proofOnlyWitness'));
assert.equal(api.meaningPath(indexed, 'Stray.claim', 'Stray.proofOnlyWitness'), null);
assert.throws(() => api.meaningPath(indexed, 'Missing', 'Stray.bound'), /selected statement/);
assert.throws(() => api.meaningPath(indexed, 'Stray.claim', 'Missing'), /Unknown target/);
assert.equal(JSON.stringify(report), original);
console.log('Compiled meaning paths preserve all scopes, shortest lengths, cycles and external boundaries.');
""".replace("LIBRARY", json.dumps(str(ROOT / "docs/review/semantic-comparison.js")))
        result = subprocess.run(["node", "-e", program], input=json.dumps({"report": report, "expected": expected}),
            cwd=ROOT, capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_meaning_paths_match_all_small_graphs(self) -> None:
        program = """
const assert = require('node:assert/strict');
require(LIBRARY);
const api = globalThis.PhysicsLogicComparison, names = ['a', 'b', 'c'], all = [...names, 'external'];
for (let mask = 0; mask < (1 << 12); mask++) {
  const nodes = new Map(names.map((name, i) => [name, {
    dependencies: all.filter((_, j) => mask & (1 << (4 * i + j))), proofReferences: all,
  }]));
  const external = new Map([['external', {}]]);
  const indexed = { nodes, external, all: new Map([...nodes, ...external]), roots: new Map(names.map(name => [name, {}])) };
  for (const root of names) for (const target of all) {
    const candidates = [];
    function visit(path) {
      const last = path.at(-1);
      if (last === target) { candidates.push(path); return; }
      for (const next of nodes.get(last)?.dependencies || [])
        if (!path.includes(next)) visit([...path, next]);
    }
    visit([root]);
    candidates.sort((a, b) => a.length - b.length || (a.join('|') < b.join('|') ? -1 : 1));
    assert.deepEqual(api.meaningPath(indexed, root, target), candidates[0] || null);
  }
}
console.log('All 4096 directed small graphs preserve shortest paths, ties, cycles and terminal boundaries.');
""".replace("LIBRARY", json.dumps(str(ROOT / "docs/review/semantic-comparison.js")))
        result = subprocess.run(["node", "-e", program], cwd=ROOT, capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_module_ownership_not_declaration_namespace_controls_expansion(self) -> None:
        self.assertEqual(self.nodes["Stray.bound"]["module"], "PhysicsLogic.InspectionFixture")
        self.assertIn("Stray.bound", self.closure("externalUse"))
        self.assertNotIn("PhysicsLogic.ExternalNamedLikeProduction", self.nodes)
        self.assertIn("PhysicsLogic.ExternalNamedLikeProduction",
                      self.routes["misleadingName"]["externalBoundaries"])

    def test_external_bodies_remain_explicit_unexpanded_boundaries(self) -> None:
        external = {node["name"]: node for node in self.report["externalNodes"]}
        self.assertEqual(external["ExternalFixture.accepted"]["module"], "ExternalFixture")
        self.assertIn("ExternalFixture.accepted", self.routes["externalUse"]["externalBoundaries"])
        self.assertNotIn("ExternalFixture.threshold", external)
        self.assertNotIn("ExternalFixture.accepted", self.nodes)
        self.assertFalse(self.report["externalDefinitionsExpanded"])
        self.assertFalse(self.report["humanSemanticApproval"])

    def test_selected_instances_and_opaque_data_bodies_are_retained(self) -> None:
        expected = {"Stray.Reading", "Stray.read", "Stray.actualReading", "Stray.bound"}
        self.assertTrue(expected <= self.closure("Stray.calibrated"))
        self.assertTrue(expected <= self.closure("Stray.suppliedCalibration"))
        self.assertEqual(self.nodes["Stray.suppliedCalibration"]["kind"], "opaque")
        self.assertIn("Stray.calibrated", self.nodes["Stray.suppliedCalibration"]["explicitBody"])

    def test_structures_classes_and_instances_are_explicitly_distinguished(self) -> None:
        self.assertTrue(self.nodes["Stray.Child"]["isStructure"])
        self.assertFalse(self.nodes["Stray.Child"]["isClass"])
        self.assertTrue(self.nodes["Stray.Reading"]["isClass"])
        self.assertTrue(self.nodes["Stray.actualReading"]["isInstance"])

    def test_ambiguous_json_review_records_are_rejected(self) -> None:
        for source in ('{"records":[],"records":[]}', '{"record":{"reviewer":"A","reviewer":"B"}}'):
            with self.assertRaisesRegex(ValueError, "Duplicate JSON key"):
                load_json(source)

    def test_private_data_helpers_are_not_silently_filtered(self) -> None:
        hidden = [name for name in self.closure("Stray.visibleValue") if name.endswith(".hiddenValue")]
        self.assertEqual(len(hidden), 1)
        self.assertEqual(self.nodes[hidden[0]]["module"], "PhysicsLogic.InspectionFixture")
        self.assertIn("Stray.bound", self.nodes[hidden[0]]["dependencies"])

    def test_inductive_alternatives_and_recursor_rules_are_retained(self) -> None:
        self.assertTrue({"Stray.Outcome.left", "Stray.Outcome.right", "Stray.Law"}
                        <= self.closure("Stray.outcomeCode"))
        rules = self.nodes["Stray.Outcome.rec"]["recursorRules"]
        self.assertEqual({rule["constructor"] for rule in rules},
                         {"Stray.Outcome.left", "Stray.Outcome.right"})
        self.assertTrue(all(rule["explicitRhs"] for rule in rules))

    def test_mutual_types_and_all_their_constructors_are_retained(self) -> None:
        self.assertTrue({"Stray.First", "Stray.Second", "Stray.First.unit",
                         "Stray.First.second", "Stray.Second.first"} <= self.closure("Stray.First"))

    def test_graph_has_no_silent_edges_and_is_deterministic(self) -> None:
        for root in ROOTS:
            internal = self.closure(root)
            external = set(self.routes[root]["externalBoundaries"])
            self.assertFalse(internal & external)
            for name in internal:
                self.assertTrue(set(self.nodes[name]["dependencies"]) <= internal | external)
        repeated = self.invoke("SelectedFixture", *ROOTS)
        self.assertEqual(repeated.returncode, 0, repeated.stdout)
        self.assertEqual(json.loads(repeated.stdout), self.report)

    def test_invalid_or_external_roots_fail_instead_of_producing_empty_success(self) -> None:
        for arguments, message in (
            ((), "Usage:"),
            (("SelectedFixture",), "At least one declaration"),
            (("SelectedFixture", "absent"), "Unknown root"),
            (("SelectedFixture", "Nat"), "not owned"),
        ):
            with self.subTest(arguments=arguments):
                result = self.invoke(*arguments)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(message, result.stdout)

    def test_additional_inspection_import_preserves_independent_module_boundaries(self) -> None:
        path = self.root / "PhysicsLogic/SeparateReviewFixture.lean"
        path.write_text("namespace SeparateReview\ndef bound : Nat := 11\n"
                        "def accepted (n : Nat) : Prop := n < bound\nend SeparateReview\n")
        selected = (self.root / "SelectedFixture.lean").read_bytes()
        compiled = subprocess.run(
            [self.lean, "--root=" + str(self.root), "-o", str(path.with_suffix(".olean")), str(path)],
            cwd=self.root, env=self.environment, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, check=False, timeout=60)
        self.assertEqual(compiled.returncode, 0, compiled.stdout)
        absent = self.invoke("SelectedFixture", "SeparateReview.accepted")
        self.assertNotEqual(absent.returncode, 0)
        self.assertIn("Unknown root", absent.stdout)
        combined = self.invoke("--display-namespace", "SeparateReview", "--also-import",
            "PhysicsLogic.SeparateReviewFixture", "SelectedFixture", "Stray.claim", "SeparateReview.accepted")
        self.assertEqual(combined.returncode, 0, combined.stdout)
        report = json.loads(combined.stdout)
        validate_report(report)
        self.assertEqual([item["root"] for item in report["roots"]], ["Stray.claim", "SeparateReview.accepted"])
        nodes = {node["name"]: node for node in report["nodes"]}
        self.assertEqual(nodes["SeparateReview.accepted"]["module"], "PhysicsLogic.SeparateReviewFixture")
        self.assertIn("SeparateReview.bound", report["roots"][1]["declarations"])
        self.assertEqual((self.root / "SelectedFixture.lean").read_bytes(), selected)
        missing = self.invoke("--also-import", "PhysicsLogic.MissingReviewFixture",
            "SelectedFixture", "Stray.claim")
        self.assertNotEqual(missing.returncode, 0)
        self.assertIn("MissingReviewFixture", missing.stdout)

    def test_joint_hypotheses_and_implicit_parameters_are_retained(self) -> None:
        binders = self.nodes["Stray.implicitClaim"]["statement"]["binders"]
        self.assertEqual([(item["name"], item["binding"], item["hypothesis"]) for item in binders],
                         [("n", "implicit", False), ("reading", "instance", False), ("h", "explicit", True)])
        self.assertIn("Stray.Law", binders[-1]["explicitType"])
        self.assertIn("Stray.read", self.nodes["Stray.implicitClaim"]["statement"]["explicitConclusion"])

    def test_proof_references_are_separate_but_complete(self) -> None:
        self.assertIn("Stray.proofOnlyWitness", self.nodes["Stray.claim"]["proofReferences"])
        self.assertIn("Stray.proofOnlyPredicate", self.routes["Stray.claim"]["proofDeclarations"])
        self.assertNotIn("Stray.proofOnlyPredicate", self.closure("Stray.claim"))
        validate_report(self.report)

    def test_statement_references_distinguish_premises_conclusion_and_instance(self) -> None:
        statement = self.nodes["Stray.implicitClaim"]["statement"]
        self.assertEqual([binder["references"] for binder in statement["binders"]], [
            {"declarations": ["Nat"], "binders": []},
            {"declarations": ["Stray.Reading"], "binders": []},
            {"declarations": ["Stray.Law"], "binders": [0]},
        ])
        self.assertEqual(statement["conclusionReferences"],
                         {"declarations": ["Eq", "Nat", "Stray.read"], "binders": [1]})
        # Absence of a premise from the conclusion is not absence from the proof.
        claim = self.nodes["Stray.claim"]["statement"]
        self.assertEqual(claim["conclusionReferences"],
                         {"declarations": ["Stray.Law"], "binders": [0]})
        self.assertNotIn("Stray.proofOnlyWitness", claim["conclusionReferences"]["declarations"])

    def test_statement_references_preserve_proof_arguments_and_nested_scope(self) -> None:
        dependent = self.nodes["Stray.dependentProof"]["statement"]
        self.assertEqual(dependent["conclusionReferences"]["binders"], [0, 1])
        self.assertIn("Subtype.mk", dependent["conclusionReferences"]["declarations"])
        nested = self.nodes["Stray.nestedParameters"]["statement"]
        self.assertEqual(nested["binders"][1]["references"],
                         {"declarations": ["Nat", "Stray.Law"], "binders": [0]})
        self.assertEqual(nested["binders"][4]["references"]["binders"], [2])
        self.assertEqual(nested["conclusionReferences"]["binders"], [0])
        shadowed = self.nodes["Stray.shadowedParameters"]["statement"]
        self.assertEqual(shadowed["binders"][1]["references"]["binders"], [0])
        self.assertEqual(shadowed["binders"][3]["references"]["binders"], [2])
        self.assertEqual(shadowed["conclusionReferences"]["binders"], [2])

    def test_statement_reference_validation_rejects_missing_and_malformed_scopes(self) -> None:
        for mutation in ("missing", "omitted", "unresolved", "duplicate", "self", "future", "negative", "boolean", "duplicate-binder"):
            report = deepcopy(self.report)
            statement = next(node for node in report["nodes"] if node["name"] == "Stray.implicitClaim")["statement"]
            refs = statement["binders"][2]["references"]
            if mutation == "missing": del statement["conclusionReferences"]
            if mutation == "omitted": statement["binders"][1]["references"]["declarations"] = []
            if mutation == "unresolved": refs["declarations"] = ["absent"]
            if mutation == "duplicate": refs["declarations"] *= 2
            if mutation == "self": refs["binders"] = [2]
            if mutation == "future": refs["binders"] = [3]
            if mutation == "negative": refs["binders"] = [-1]
            if mutation == "boolean": refs["binders"] = [False]
            if mutation == "duplicate-binder": refs["binders"] = [0, 0]
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                validate_report(report)

    def test_display_namespace_does_not_change_dependency_ownership(self) -> None:
        result = self.invoke("--display-namespace", "Stray", "SelectedFixture", "Stray.claim")
        self.assertEqual(result.returncode, 0, result.stdout)
        report = json.loads(result.stdout)
        self.assertEqual(report["module"], "SelectedFixture")
        self.assertEqual(report["displayNamespace"], "Stray")
        self.assertEqual(report["roots"][0], self.routes["Stray.claim"])
        node = next(node for node in report["nodes"] if node["name"] == "Stray.Law")
        self.assertNotIn("Stray.bound", node["body"])
        self.assertIn("Stray.bound", node["explicitBody"])

    def test_open_namespaces_preserve_exact_terms_ownership_and_shadowing(self) -> None:
        roots = (*ROOTS, "Stray.nameCollision", "Stray.sameSpelling")
        raw = self.invoke("SelectedFixture", *roots)
        opened = self.invoke("--open-namespace", "Stray", "--open-namespace", "Stray.Other",
                             "SelectedFixture", *roots)
        for result in (raw, opened):
            self.assertEqual(result.returncode, 0, result.stdout)
        before, after = (json.loads(result.stdout) for result in (raw, opened))
        validate_report(after)
        self.assertEqual(after["displayOpenNamespaces"], ["Stray", "Stray.Other"])

        def without_readable(value):
            if isinstance(value, dict):
                return {key: without_readable(item) for key, item in value.items()
                        if key not in {"type", "body", "value", "conclusion", "result", "expression", "displayOpenNamespaces"}}
            if isinstance(value, list):
                return [without_readable(item) for item in value]
            return value

        self.assertEqual(without_readable(before), without_readable(after))
        old = {node["name"]: node for node in before["nodes"]}
        new = {node["name"]: node for node in after["nodes"]}
        self.assertNotEqual(old["Stray.Accepted"]["type"], new["Stray.Accepted"]["type"])
        self.assertNotIn("Stray.Child", new["Stray.Accepted"]["type"])
        self.assertIn("Stray.bound", new["Stray.nameCollision"]["body"])
        self.assertIn("Other.bound", new["Stray.nameCollision"]["body"])
        for name in ("Stray.Law", "Other.Law"):
            self.assertIn(name, new["Stray.sameSpelling"]["type"])
        contracts = ["import SelectedFixture", "namespace SelectedFixture", "open Stray Stray.Other"]
        for name in ("Stray.nameCollision", "Stray.sameSpelling", "Stray.claim", "Stray.Accepted", "Stray.localData"):
            contracts.append(f"example : ({new[name]['type']}) = ({old[name]['explicitType']}) := rfl")
            if "body" in new[name]:
                contracts.append(f"example : ({new[name]['body']}) = @{name} := rfl")
        contracts.append("end SelectedFixture")
        with tempfile.TemporaryDirectory(prefix="physicslogic-name-context-") as temporary:
            contract = Path(temporary) / "RoundTrip.lean"
            contract.write_text("\n".join(contracts) + "\n")
            checked = subprocess.run([self.lean, str(contract)], cwd=self.root, env=self.environment,
                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
            self.assertEqual(checked.returncode, 0, checked.stdout)

    def test_display_open_metadata_rejects_invalid_inputs_and_accepts_older_exports(self) -> None:
        sources = {name: hashlib.sha256((self.root / name).read_bytes()).hexdigest()
            for name in ("PhysicsLogic/InspectionFixture.lean", "SelectedFixture.lean")}
        sources.update({name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
            for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")})
        report = prepare_report(deepcopy(self.report), sources, {"schemaVersion": 1, "records": []})
        legacy = deepcopy(report)
        del legacy["displayOpenNamespaces"]
        validate_report(legacy)
        invalid = [None, "Stray", [False], [""], ["Stray", "Stray"], [{}]]
        for opened in invalid:
            broken = {**report, "displayOpenNamespaces": opened}
            with self.subTest(opened=opened), self.assertRaises(ValueError):
                validate_report(broken)
        program = """
const assert = require('node:assert/strict');
const fs = require('node:fs');
require(LIBRARY);
const { report, legacy, invalid } = JSON.parse(fs.readFileSync(0, 'utf8'));
const api = globalThis.PhysicsLogicComparison;
api.index(report); api.index(legacy);
for (const displayOpenNamespaces of invalid)
  assert.throws(() => api.index({ ...report, displayOpenNamespaces }), /display open namespaces/);
""".replace("LIBRARY", json.dumps(str(ROOT / "docs/review/semantic-comparison.js")))
        checked = subprocess.run(["node", "-e", program], cwd=ROOT,
            input=json.dumps({"report": report, "legacy": legacy, "invalid": invalid}),
            text=True, capture_output=True, timeout=60)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        for names, message in ((["AbsentNamespace"], "Unknown display open namespace"),
                               (["Stray", "Stray"], "Duplicate display open namespace")):
            result = self.invoke(*(arg for name in names for arg in ("--open-namespace", name)),
                                 "SelectedFixture", "Stray.claim")
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(message, result.stdout)

    def test_readable_form_comparison_retains_explicit_specifications_and_stale_review(self) -> None:
        opened = self.invoke("--open-namespace", "Stray", "SelectedFixture", *ROOTS)
        self.assertEqual(opened.returncode, 0, opened.stdout)
        sources = {name: hashlib.sha256((self.root / name).read_bytes()).hexdigest()
            for name in ("PhysicsLogic/InspectionFixture.lean", "SelectedFixture.lean")}
        sources.update({name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
            for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")})
        before = prepare_report(deepcopy(self.report), sources, {"schemaVersion": 1, "records": []})
        after = prepare_report(load_json(opened.stdout), sources, {"schemaVersion": 1, "records": []})
        old = next(node for node in before["nodes"] if node["name"] == "Stray.Law")
        new = next(node for node in after["nodes"] if node["name"] == "Stray.Law")
        self.assertNotEqual(old["body"], new["body"])
        self.assertEqual(old["explicitBody"], new["explicitBody"])
        ledger = {"schemaVersion": 1, "records": [{"declaration": "Stray.Law",
            "fingerprint": old["review"]["fingerprint"], "scope": REVIEW_SCOPE,
            "reviewer": "Fixture human", "reviewedAt": "2000-01-01", "evidence": "Synthetic test only"}]}
        self.assertEqual(review_status("Stray.Law", new["review"]["fingerprint"], ledger)["status"], "stale")
        program = """
const assert = require('node:assert/strict'), fs = require('node:fs');
require(LIBRARY);
const { before, after } = JSON.parse(fs.readFileSync(0, 'utf8'));
const untouched = JSON.stringify({ before, after });
const api = globalThis.PhysicsLogicComparison, old = api.index(before), current = api.index(after);
let readable = 0;
for (const root of before.roots) {
  const change = api.compare(old, current, root.root);
  assert.deepEqual(change.changed, []);
  assert.deepEqual(change.added, []); assert.deepEqual(change.removed, []);
  assert.deepEqual(change.changedSources, []);
  const names = [...root.declarations, ...root.externalBoundaries];
  const differing = names.filter(name => api.differences(api.specification(old.all.get(name)),
    api.specification(current.all.get(name))).length).sort();
  assert.deepEqual(change.readableOnly, differing);
  assert.equal(change.unchanged + change.readableOnly.length, names.length);
  readable += change.readableOnly.length;
}
assert.ok(readable > 0);
assert.ok(api.compare(old, current, 'Stray.claim').readableOnly.includes('Stray.Law'));
assert.ok(after.nodes.every(node => node.review.status === 'pending'));
assert.equal(JSON.stringify({ before, after }), untouched);
console.log('Readable-only comparisons preserve the complete explicit specification and review state.');
""".replace("LIBRARY", json.dumps(str(ROOT / "docs/review/semantic-comparison.js")))
        result = subprocess.run(["node", "-e", program], input=json.dumps({"before": before, "after": after}),
            cwd=ROOT, capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_readable_form_comparison_does_not_hide_explicit_scope_or_unknown_fields(self) -> None:
        sources = {name: hashlib.sha256(value.encode()).hexdigest() for name, value in self.review_sources().items()}
        report = prepare_report(deepcopy(self.report), sources, {"schemaVersion": 1, "records": []})
        program = """
const assert = require('node:assert/strict'), fs = require('node:fs');
require(LIBRARY);
const report = JSON.parse(fs.readFileSync(0, 'utf8'));
const api = globalThis.PhysicsLogicComparison, before = api.index(report);
const changes = [
  ['Stray.claim', 'Stray.Law', ['explicitType']],
  ['Stray.claim', 'Stray.Law', ['explicitBody']],
  ['Stray.claim', 'Stray.claim', ['statement', 'binders', 0, 'explicitType']],
  ['Stray.claim', 'Stray.claim', ['statement', 'explicitConclusion']],
  ['Stray.localData', 'Stray.localData', ['localStatementContext', 'entries', 1, 'explicitValue']],
  ['Stray.localData', 'Stray.localData', ['localStatementContext', 'entries', 1, 'explicitType']],
  ['Stray.localData', 'Stray.localData', ['localStatementContext', 'explicitConclusion']],
  ['Stray.Outcome.rec', 'Stray.Outcome.rec', ['recursorRules', 0, 'explicitRhs']],
  ['externalUse', 'ExternalFixture.accepted', ['explicitType']],
  ['Stray.claim', 'Stray.claim', ['statement', 'binders', 0, 'binding'], 'implicit'],
  ['Stray.claim', 'Stray.claim', ['statement', 'binders', 0, 'hypothesis'], true],
];
for (const [root, name, path, replacement] of changes) {
  const changed = structuredClone(report);
  const node = [...changed.nodes, ...changed.externalNodes].find(node => node.name === name);
  const parent = path.slice(0, -1).reduce((item, key) => item[key], node), key = path.at(-1);
  assert.notEqual(parent[key], undefined);
  parent[key] = replacement ?? parent[key] + ' changed';
  const result = api.compare(before, api.index(changed), root);
  assert.ok(result.changed.includes(name), name + ':' + path);
  assert.ok(!result.readableOnly.includes(name));
}
for (const replacement of [null, '', undefined]) {
  const changed = structuredClone(report), node = changed.nodes.find(node => node.name === 'Stray.Law');
  node.body += ' changed';
  if (replacement === undefined) delete node.explicitBody; else node.explicitBody = replacement;
  const result = api.compare(before, api.index(changed), 'Stray.claim');
  assert.ok(result.changed.includes('Stray.Law')); assert.deepEqual(result.readableOnly, []);
}
const unknown = structuredClone(report);
unknown.nodes.find(node => node.name === 'Stray.Law').futureConstraint = { type: 'old', explicitType: 'same' };
const changedUnknown = structuredClone(unknown);
changedUnknown.nodes.find(node => node.name === 'Stray.Law').futureConstraint.type = 'new';
assert.ok(api.compare(api.index(unknown), api.index(changedUnknown), 'Stray.claim').changed.includes('Stray.Law'));
const source = structuredClone(report);
source.nodes.find(node => node.name === 'Stray.Law').body += ' readable change';
source.sourceFiles['PhysicsLogic/InspectionFixture.lean'] = 'f'.repeat(64);
const result = api.compare(before, api.index(source), 'Stray.claim');
assert.ok(result.readableOnly.includes('Stray.Law'));
assert.deepEqual(result.changedSources, ['PhysicsLogic/InspectionFixture.lean']);
console.log('Explicit fields, binding roles, unknown metadata, missing counterparts and source changes remain visible.');
""".replace("LIBRARY", json.dumps(str(ROOT / "docs/review/semantic-comparison.js")))
        result = subprocess.run(["node", "-e", program], input=json.dumps(report),
            cwd=ROOT, capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_review_exercises_require_complete_checked_diagnostic_roots(self) -> None:
        report = deepcopy(self.report)
        report["primaryRoot"] = ROOTS[0]
        diagnostics = [name for name in ROOTS[1:] if self.nodes[name]["proofValued"]]
        report["roots"] = [item for item in report["roots"] if item["root"] in [ROOTS[0], *diagnostics]]
        report["reviewExercises"] = [{"id": "fixture", "inspect": ["Stray.Law"], "roots": diagnostics}]
        validate_report(report)
        for mutation in ("missing", "duplicate", "definition", "primary", "empty", "data"):
            broken = deepcopy(report)
            exercise = broken["reviewExercises"][0]
            if mutation == "missing": exercise["roots"].pop()
            if mutation == "duplicate": broken["reviewExercises"].append(deepcopy(exercise))
            if mutation == "definition": exercise["inspect"] = ["absent"]
            if mutation == "primary": exercise["roots"].append(ROOTS[0])
            if mutation == "empty": exercise["roots"] = []
            if mutation == "data":
                exercise["roots"].append("Stray.calibrated")
                broken["roots"].append(self.routes["Stray.calibrated"])
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                validate_report(broken)

    def review_sources(self) -> dict[str, str]:
        return {"PhysicsLogic/InspectionFixture.lean": "fixture-source", "SelectedFixture.lean": "selected-source",
                "lean-toolchain": "pinned", "lake-manifest.json": "locked", "lakefile.toml": "configuration"}

    def test_review_defaults_to_pending_and_is_not_inferred_from_a_proof(self) -> None:
        report = prepare_report(deepcopy(self.report), self.review_sources(), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in report["nodes"]))
        self.assertFalse(report["humanSemanticApproval"])

    def test_notebook_is_a_separate_versioned_surface_not_a_review_ledger(self) -> None:
        report = prepare_report(deepcopy(self.report), self.review_sources(), {"schemaVersion": 1, "records": []})
        before = deepcopy(report)
        html = render(report)
        self.assertEqual(report, before)
        self.assertIn("docs/review/semantic-notebook.js", source_snapshot(ROOT))
        self.assertIn('<script src="semantic-notebook.js" defer></script>', html)
        for identifier in ("inspection-panel", "note-form", "note-declaration", "note-scope", "note-kind",
                           "note-text", "notebook-storage", "notebook-message", "notebook-count",
                           "notebook-entries", "export-notebook", "notebook-file"):
            self.assertEqual(html.count(f'id="{identifier}"'), 1)
        self.assertIn("Notes and questions", html)
        self.assertNotIn("Nothing here changes the repository's human-review ledger.", html)
        self.assertTrue(all(node["review"]["status"] == "pending" for node in report["nodes"]))
        exported = html.split('<script type="application/json" id="graph-data">')[1].split('</script>')[0]
        self.assertEqual(json.loads(exported), before)

    def test_matching_scoped_review_and_stale_dependencies_are_distinct(self) -> None:
        sources = self.review_sources()
        fingerprint = review_fingerprint(self.report, "localClaim", sources)
        record = {"declaration": "localClaim", "fingerprint": fingerprint, "scope": REVIEW_SCOPE,
                  "reviewer": "Fixture human", "reviewedAt": "2000-01-01", "evidence": "Synthetic test only"}
        ledger = {"schemaVersion": 1, "records": [record]}
        self.assertEqual(review_status("localClaim", fingerprint, ledger)["status"], "reviewed")
        sources["PhysicsLogic/InspectionFixture.lean"] = "changed inherited restriction"
        changed = review_fingerprint(self.report, "localClaim", sources)
        self.assertNotEqual(fingerprint, changed)
        self.assertEqual(review_status("localClaim", changed, ledger)["status"], "stale")
        self.assertEqual(review_status("Stray.claim", fingerprint, ledger)["status"], "pending")
        for key in ("evidence", "reviewer", "scope", "fingerprint"):
            broken = deepcopy(ledger); broken["records"][0][key] = ""
            with self.assertRaises(ValueError):
                review_status("localClaim", fingerprint, broken)

    def test_fingerprints_do_not_depend_on_render_order_or_other_review_records(self) -> None:
        sources = self.review_sources()
        first = prepare_report(deepcopy(self.report), sources, {"schemaVersion": 1, "records": []})
        reversed_report = deepcopy(self.report); reversed_report["nodes"].reverse()
        second = prepare_report(reversed_report, sources, {"schemaVersion": 1, "records": []})
        self.assertEqual({node["name"]: node["review"]["fingerprint"] for node in first["nodes"]},
                         {node["name"]: node["review"]["fingerprint"] for node in second["nodes"]})

    def interpretation_fixture(self):
        page = replace(GUTH_PAGE, primary="localClaim", exercises=[],
            title="Synthetic review fixture", scope="Synthetic physical interpretation")
        report = deepcopy(self.report)
        report["roots"] = [root for root in report["roots"] if root["root"] == page.primary]
        report["primaryRoot"] = page.primary
        report["reviewExercises"] = []
        report["interpretationContext"] = interpretation_context(page)
        sources = self.review_sources()
        sources[report["interpretationContext"]["source_file"]] = "synthetic linked edition"
        return report, sources, page

    def test_interpretation_changes_invalidate_review_without_lean_changes(self) -> None:
        report, sources, page = self.interpretation_fixture()
        fingerprint = review_fingerprint(report, page.primary, sources)
        ledger = {"schemaVersion": 1, "records": [{"declaration": page.primary,
            "fingerprint": fingerprint, "scope": REVIEW_SCOPE, "reviewer": "Synthetic fixture human",
            "reviewedAt": "2000-01-01", "evidence": "In-memory test, not an actual review"}]}
        for field in INTERPRETATION_FIELDS:
            with self.subTest(field=field):
                changed = deepcopy(report)
                changed["interpretationContext"][field] += " changed"
                current = review_fingerprint(changed, page.primary, sources)
                self.assertEqual(review_status(page.primary, current, ledger)["status"], "stale")
                self.assertEqual(changed["nodes"], report["nodes"])
        changed = deepcopy(report)
        changed["interpretationContext"]["exercises"].append({"question": "Changed attribution"})
        self.assertNotEqual(fingerprint, review_fingerprint(changed, page.primary, sources))
        self.assertEqual(page.exercises, [])

    def test_linked_edition_is_versioned_but_unrelated_sources_are_not_review_dependencies(self) -> None:
        report, sources, page = self.interpretation_fixture()
        fingerprint = review_fingerprint(report, page.primary, sources)
        sources["docs/papers/UnrelatedFixture.html"] = "unrelated edition change"
        sources["PhysicsLogic/UnrelatedFixture.lean"] = "unrelated source change"
        self.assertEqual(fingerprint, review_fingerprint(report, page.primary, sources))
        path = report["interpretationContext"]["source_file"]
        sources[path] = "changed source interpretation"
        self.assertNotEqual(fingerprint, review_fingerprint(report, page.primary, sources))
        del sources[path]
        with self.assertRaisesRegex(ValueError, "Missing review input"):
            review_fingerprint(report, page.primary, sources)

    def test_render_rejects_changed_or_missing_interpretation_behind_an_approval(self) -> None:
        report, sources, page = self.interpretation_fixture()
        fingerprint = review_fingerprint(report, page.primary, sources)
        ledger = {"schemaVersion": 1, "records": [{"declaration": page.primary,
            "fingerprint": fingerprint, "scope": REVIEW_SCOPE, "reviewer": "Synthetic fixture human",
            "reviewedAt": "2000-01-01", "evidence": "In-memory test, not an actual review"}]}
        prepared = prepare_report(report, sources, ledger)
        self.assertIn("Synthetic fixture human", render(prepared, page))
        for field in INTERPRETATION_FIELDS:
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "Rendered interpretation"):
                render(prepared, replace(page, **{field: getattr(page, field) + " changed"}))
        del prepared["interpretationContext"]
        with self.assertRaisesRegex(ValueError, "without a versioned interpretation"):
            render(prepared, page)

    def test_review_context_rejects_missing_fields_hidden_data_and_unsafe_edition_paths(self) -> None:
        report, sources, page = self.interpretation_fixture()
        validate_report(report)
        for mutation in ("missing", "hidden", "wrong-exercises", "absolute", "outside"):
            broken = deepcopy(report)
            context = broken["interpretationContext"]
            if mutation == "missing": del context["scope"]
            if mutation == "hidden": context["hiddenInterpretation"] = "not displayed"
            if mutation == "wrong-exercises": context["exercises"] = [{"question": "unmatched"}]
            if mutation == "absolute": context["source_file"] = "/outside.html"
            if mutation == "outside": context["source_file"] = "docs/papers/../../outside.html"
            with self.subTest(mutation=mutation), self.assertRaisesRegex(ValueError, "interpretation"):
                validate_report(broken)
        for link in ("https://example.org/paper", "../../../outside.html"):
            with self.subTest(link=link), self.assertRaises(ValueError):
                interpretation_context(replace(page, source_link=link))

    def test_comparison_keeps_interpretation_changes_separate_from_lean_specifications(self) -> None:
        report, sources, page = self.interpretation_fixture()
        sources = {name: hashlib.sha256(value.encode()).hexdigest() for name, value in sources.items()}
        report = prepare_report(report, sources, {"schemaVersion": 1, "records": []})
        program = """
const assert = require('node:assert/strict'), fs = require('node:fs');
require(LIBRARY);
const report = JSON.parse(fs.readFileSync(0, 'utf8')), api = globalThis.PhysicsLogicComparison;
const before = api.index(report), changed = structuredClone(report);
changed.interpretationContext.scope = '<img src=x onerror="throw 1">Different physical scope';
let result = api.compare(before, api.index(changed), 'localClaim');
assert.deepEqual(result.changed, []); assert.deepEqual(result.readableOnly, []);
assert.deepEqual(result.changedSources, []);
assert.deepEqual(result.interpretationChanges.map(part => part.path), [['scope']]);
changed.sourceFiles[changed.interpretationContext.source_file] = 'a'.repeat(64);
result = api.compare(before, api.index(changed), 'localClaim');
assert.deepEqual(result.changedSources, [changed.interpretationContext.source_file]);
const legacy = structuredClone(report); delete legacy.interpretationContext;
assert.equal(api.compare(api.index(legacy), before, 'localClaim').interpretationChanges.length, 1);
for (const mutation of ['missing', 'hidden', 'unsafe', 'unversioned', 'exercises']) {
  const broken = structuredClone(report), context = broken.interpretationContext;
  if (mutation === 'missing') delete context.scope;
  if (mutation === 'hidden') context.hidden = 'not displayed';
  if (mutation === 'unsafe') context.source_file = 'docs/papers/../../outside.html';
  if (mutation === 'unversioned') delete broken.sourceFiles[context.source_file];
  if (mutation === 'exercises') context.exercises = [{question:'unmatched'}];
  assert.throws(() => api.index(broken));
}
assert.ok(report.nodes.every(node => node.review.status === 'pending'));
""".replace("LIBRARY", json.dumps(str(ROOT / "docs/review/semantic-comparison.js")))
        result = subprocess.run(["node", "-e", program], input=json.dumps(report),
            cwd=ROOT, capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_changed_predicate_or_hidden_field_changes_review_fingerprint(self) -> None:
        before = review_fingerprint(self.report, "localClaim", self.review_sources())
        changed = deepcopy(self.report)
        node = next(item for item in changed["nodes"] if item["name"] == "Stray.ExtraLaw")
        node["body"] = "fun n => n = 1"
        self.assertNotEqual(before, review_fingerprint(changed, "localClaim", self.review_sources()))

    def test_test_module_source_bytes_are_in_the_review_fingerprint(self) -> None:
        report = deepcopy(self.report)
        path = "tests/semantic_review/SelectedFixture.lean"
        report["moduleSources"] = {"SelectedFixture": path}
        sources = self.review_sources()
        sources[path] = sources.pop("SelectedFixture.lean")
        before = review_fingerprint(report, "localClaim", sources)
        sources[path] = "changed fixture semantics"
        self.assertNotEqual(before, review_fingerprint(report, "localClaim", sources))
        del sources[path]
        with self.assertRaisesRegex(ValueError, "Missing review input"):
            review_fingerprint(report, "localClaim", sources)

    def test_independent_radiation_contracts_reject_weakened_results(self) -> None:
        targets = [name for exercise in GUTH_PAGE.exercises for name in exercise["roots"]
            if name.startswith(CHALLENGE_MODULE + ".")
            and not name.endswith(".one_regular_event_reaches_the_whole_selected_interval")]
        self.assertEqual(len(targets), 8)
        self.check_independent_contracts(GUTH_PAGE, include_primary=False, targets=targets)

    def test_radiation_common_past_results_reject_weakened_worldline_and_region_claims(self) -> None:
        page = replace(GUTH_PAGE, module=MODULE, directory=".",
            contract="tests/semantic_review/CheckRadiationCommonPast.lean")
        self.check_independent_contracts(page, include_primary=False, targets=[
            MODULE + ".a_regular_signal_between_worldlines_exists_iff_its_displacement_is_reachable",
            MODULE + ".entropy_rescaling_places_the_selected_closed_region_in_one_common_past"],
            module_alias="RadiationCommonPastMutant")

    def test_radiation_kinematics_reject_weakened_trajectory_and_velocity_results(self) -> None:
        page = replace(GUTH_PAGE, module=MODULE, directory=".",
            contract="tests/semantic_review/CheckRadiationKinematics.lean")
        self.check_independent_contracts(page, include_primary=False, targets=[
            MODULE + ".an_explicit_incoming_null_ray_is_causal_and_arrives",
            MODULE + ".the_incoming_null_ray_has_distinct_local_and_proper_distance_rates"],
            module_alias="RadiationKinematicsMutant")

    def test_radiation_definitions_reject_compiled_curve_and_common_event_changes(self) -> None:
        module = MODULE + ".Definitions"
        projection = (ROOT / (module.replace(".", "/") + ".lean")).read_text()
        self.assertEqual(len(LeanSourceIndex(projection).declarations), 8)
        mutations = [(MODULE + "." + name, old, new) for name, old, new in (
            ("scaleFactor", "normalization * Real.sqrt time", "normalization * time"),
            ("conformalTime", "(scaleFactor normalization earlier)⁻¹", "scaleFactor normalization earlier"),
            ("physicalHorizon", "scaleFactor normalization time * ", ""),
            ("CausalOn", "emission ≤ reception", "emission < reception"),
            ("CausalOn", "∀ first ∈ Icc emission reception,", "∃ first ∈ Icc emission reception,"),
            ("CausalOn", "∀ second ∈ Icc emission reception,", "∃ second ∈ Icc emission reception,"),
            ("CausalOn", "|position second - position first| ≤ |second - first|",
                "|position second - position first| ≤ 2 * |second - first|"),
            ("SignalFrom", "0 < emission", "0 ≤ emission"),
            ("SignalFrom", "emission < reception", "emission ≤ reception"),
            ("SignalFrom", "position (conformalTime normalization emission) = coordinate", "True"),
            ("SignalFrom", "position (conformalTime normalization reception) = 0", "True"),
            ("Reachable", "∃ emission,", "∀ emission,"),
            ("SignalBetween", "0 < emission", "0 ≤ emission"),
            ("SignalBetween", "emission < reception", "emission ≤ reception"),
            ("SignalBetween", "position (conformalTime normalization emission) = source", "True"),
            ("SignalBetween", "position (conformalTime normalization reception) = target", "True"),
            ("CommonPastFor", "region.Nonempty", "True"),
            ("CommonPastFor", "∀ target ∈ region,", "∃ target ∈ region,"),
            ("CommonPastFor", "SignalBetween normalization emission reception source target",
                "SignalBetween normalization emission reception source source"),
            ("CommonPastFor", "∃ emission source : Real,\n    ∀ target ∈ region,",
                "∀ target ∈ region, ∃ emission source : Real,"),
        )]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckRadiationDefinitions.lean", mutations, "RadiationDefinitionProjection")

    def test_radiation_graph_exposes_common_event_quantifiers_and_the_rescaled_region(self) -> None:
        report = extract_page(GUTH_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 16)
        self.assertEqual(len(GUTH_PAGE.exercises), 8)
        nodes = {node["name"]: node for node in report["nodes"]}
        result = MODULE + ".entropy_rescaling_places_the_selected_closed_region_in_one_common_past"
        selected = next(item for item in report["roots"] if item["root"] == result)
        self.assertTrue({MODULE + "." + name for name in
            ("CommonPastFor", "SignalBetween", "CausalOn", "scaleFactor", "conformalTime")} <= set(selected["declarations"]))
        self.assertEqual([b["name"] for b in nodes[result]["statement"]["binders"] if b["hypothesis"]],
            ["normalizationPositive", "receptionPositive", "radiusPositive", "entropyPositive", "inside"])
        self.assertIn("originalRadius / entropyScale", nodes[result]["type"])
        self.assertIn("Set.Nonempty", nodes[MODULE + ".CommonPastFor"]["explicitBody"])
        self.assertIn("SignalBetween", nodes[MODULE + ".CommonPastFor"]["body"])
        kinematics = nodes[MODULE + ".the_incoming_null_ray_has_distinct_local_and_proper_distance_rates"]
        self.assertEqual([b["name"] for b in kinematics["statement"]["binders"] if b["hypothesis"]],
            ["normalizationPositive", "timePositive", "later"])
        for term in ("HasDerivAt", "deriv", "scaleFactor", "conformalTime", "-1"):
            self.assertIn(term, kinematics["type"])
        hubble = nodes[MODULE + ".the_radiation_hubble_length_equals_its_particle_horizon"]
        for term in ("deriv", "scaleFactor", "physicalHorizon", "2 * time"):
            self.assertIn(term, hubble["type"])
        diagnostic = nodes[CHALLENGE_MODULE + ".an_initially_receding_light_ray_outside_the_hubble_sphere_still_arrives"]
        self.assertEqual([entry["name"] for entry in diagnostic["localStatementContext"]["entries"]],
            ["position", "distance"])
        self.assertIn("8 -", diagnostic["localStatementContext"]["entries"][0]["value"])
        for term in ("CausalOn", "SignalFrom", "HasDerivAt distance 2 1", "Reachable 1 1 6"):
            self.assertIn(term, diagnostic["type"])
        self.assertIn("tests/semantic_review/CheckRadiationKinematics.lean", source_snapshot(ROOT))
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("or a thermalization argument", render(prepared, GUTH_PAGE))
        self.assertIn("not observational claims", render(prepared, GUTH_PAGE))

    def test_independent_forecast_contracts_reject_weakened_results(self) -> None:
        targets = [FORECAST_PAGE.primary, *(name for exercise in FORECAST_PAGE.exercises
            for name in exercise["roots"] if name.startswith(FORECAST_MODULE + "."))]
        self.assertEqual(len(targets), 7)
        self.check_independent_contracts(FORECAST_PAGE, include_primary=True, targets=targets)

    def test_dynamics_readback_rejects_weakened_unique_successors(self) -> None:
        page = replace(FORECAST_PAGE, module=DYNAMICS, directory=".",
            contract="tests/semantic_review/CheckDynamicsReadback.lean", build_modules=(DYNAMICS,))
        self.check_independent_contracts(page, include_primary=False,
            targets=[DYNAMICS + ".total_deterministic_evolution_iff_unique_successors"],
            module_alias="DynamicsReadbackMutant")

    def test_dynamics_legacy_interfaces_preserve_their_exact_contracts(self) -> None:
        built = subprocess.run(["lake", "build", "PhysicsLogic.Framework.EquilibriumSampling"],
            cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
        self.assertEqual(built.returncode, 0, built.stdout)
        checked = subprocess.run(["lake", "env", "lean", "tests/semantic_review/CheckDynamicsCompatibility.lean"],
            cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
        self.assertEqual(checked.returncode, 0, checked.stdout)
        self.assertEqual(checked.stdout.count("has been deprecated"), 5)

    def test_dynamics_definitions_reject_compiled_quantifier_changes(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Paradigm/Dynamics.lean").read_text())
        context = DYNAMICS + ".Dynamics"
        names = ("ForwardDeterministic", "ForwardDeterministicAt", "HasForwardEvolutionAt",
                 "UniqueForwardEvolutionAt", "ForwardTotal", "TotalDeterministicEvolution",
                 "WellPosedForwardEvolution")
        projection = ("set_option autoImplicit false\nnamespace PhysicsLogic.Paradigm.Dynamics\n"
            "universe u v\n" + index.resolve(context).raw + "\n" +
            "\n".join(index.resolve(context + "." + name).raw for name in names) +
            "\nend PhysicsLogic.Paradigm.Dynamics\n")
        projected = LeanSourceIndex(projection)
        self.assertEqual([item.kind for item in projected.declarations], ["structure", *(["def"] * 6), "abbrev"])
        mutations = (
            ("ForwardDeterministic", "first = second", "True"),
            ("ForwardDeterministicAt", "first = second", "True"),
            ("HasForwardEvolutionAt", "∃ final,", "∀ final,"),
            ("UniqueForwardEvolutionAt", "∃ final,", "∀ final,"),
            ("UniqueForwardEvolutionAt", "candidate = final", "True"),
            ("ForwardTotal", "∀ time initial,", "∃ time initial,"),
            ("TotalDeterministicEvolution", "∧", "∨"),
            ("TotalDeterministicEvolution", "dynamics.ForwardTotal", "True"),
        )
        contract = (ROOT / "tests/semantic_review/CheckDynamicsDefinitions.lean").read_text().replace(
            "import " + DYNAMICS + "\n", "import DynamicsProjection\n", 1)
        with tempfile.TemporaryDirectory(prefix="physicslogic-dynamics-definitions-") as temporary:
            path = Path(temporary) / "DynamicsProjection.lean"
            check = Path(temporary) / "CheckDefinitions.lean"
            check.write_text(contract)
            environment = {**os.environ, "LEAN_PATH": temporary}
            for mutation in [None, *mutations]:
                with self.subTest(mutation=mutation or "positive control"):
                    changed = projection
                    if mutation:
                        name, old, new = mutation
                        item = projected.resolve(context + "." + name)
                        self.assertEqual(item.raw.count(old), 1)
                        changed = projection[:item.start] + item.raw.replace(old, new) + projection[item.stop:]
                    path.write_text(changed)
                    compiled = subprocess.run([self.lean, "--root=" + temporary, "-o", str(path.with_suffix(".olean")), str(path)],
                        cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    self.assertEqual(compiled.returncode, 0, compiled.stdout)
                    checked = subprocess.run([self.lean, str(check)], cwd=ROOT, env=environment, text=True,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    if mutation is None:
                        self.assertEqual(checked.returncode, 0, checked.stdout)
                    else:
                        self.assertNotEqual(checked.returncode, 0, "Changed dynamics passed its literal definition contract")
                        self.assertIn("rfl", checked.stdout)

    def test_typicality_readbacks_reject_weakened_joint_obligations(self) -> None:
        page = replace(TYPICALITY_PAGE, module=PROBABILITY_ROLES, directory=".",
            contract="tests/semantic_review/CheckTypicalityReadbacks.lean", build_modules=(PROBABILITY_ROLES,))
        self.check_independent_contracts(page, include_primary=True, targets=[TYPICALITY_PAGE.primary,
            PROBABILITY_ROLES + ".sound_nonempty_selection_has_simultaneous_properties"],
            module_alias="TypicalityReadbackMutant")

    def test_typicality_consumer_contracts_reject_weakened_probability_results(self) -> None:
        targets = [SIMULTANEOUS_TYPICALITY + "." + name for name in (
            "sound_nonempty_selection_requires_a_state_outside_the_test_family",
            "individually_likely_tests_need_not_have_a_common_passing_state",
            "individual_nonvacuity_does_not_supply_a_sound_joint_selection",
            "a_restricted_family_has_a_sound_but_rare_common_passing_set")]
        targets += [THERMAL_TYPICALITY + "." + name for name in (
            "high_gibbs_measure_does_not_force_every_actual_sample_to_agree",
            "typical_agreement_does_not_identify_a_finite_frequency_with_the_ensemble_mean")]
        self.check_independent_contracts(TYPICALITY_PAGE, include_primary=False, targets=targets)

    def test_typicality_definitions_reject_compiled_scope_changes(self) -> None:
        source = (ROOT / "PhysicsLogic/Philosophy/ProbabilityRoles.lean").read_text()
        index = LeanSourceIndex(source)
        prefix = source[index.resolve(TYPICALITY_CONTEXT).start:index.resolve(TYPICALITY_PAGE.primary).start]
        self.assertNotIn('"', prefix)
        projection = ("set_option autoImplicit false\nnamespace " + PROBABILITY_ROLES +
            "\nuniverse uTypicalState uProperty uTypicalEnsemble\n" + prefix.replace("/--", "/-") +
            "\nend " + PROBABILITY_ROLES + "\n")
        projected = LeanSourceIndex(projection)
        self.assertEqual([item.kind for item in projected.declarations], ["structure", *(["def"] * 4)])
        mutations = (
            ("TypicalPropertyBridge", "∀ measure property,", "∃ measure property,"),
            ("TypicalPropertyBridge", "context.propertyTypicalFor measure property →", "True →"),
            ("TypicalPropertyBridge", "∀ state,", "∃ state,"),
            ("TypicalPropertyBridge", "context.typical measure state →", "True →"),
            ("TypicalPropertyBridge", "context.hasProperty state property", "¬context.hasProperty state property"),
            ("UniversalProperty", "∀ state,", "∃ state,"),
            ("TypicalStateScopeInhabitedFor", "∃ state,", "∀ state,"),
            ("NonvacuousTypicalPropertyFor", "∧", "∨"),
            ("NonvacuousTypicalPropertyFor", "context.propertyTypicalFor measure property", "True"),
            ("NonvacuousTypicalPropertyFor", "context.TypicalStateScopeInhabitedFor measure", "True"),
        )
        contract = (ROOT / "tests/semantic_review/CheckTypicalityDefinitions.lean").read_text().replace(
            "import " + PROBABILITY_ROLES + "\n", "import TypicalityProjection\n", 1)
        with tempfile.TemporaryDirectory(prefix="physicslogic-typicality-definitions-") as temporary:
            path = Path(temporary) / "TypicalityProjection.lean"
            check = Path(temporary) / "CheckDefinitions.lean"
            check.write_text(contract)
            environment = {**os.environ, "LEAN_PATH": temporary}
            for mutation in [None, *mutations]:
                with self.subTest(mutation=mutation or "positive control"):
                    changed = projection
                    if mutation:
                        name, old, new = mutation
                        item = projected.resolve(TYPICALITY_CONTEXT + "." + name)
                        self.assertEqual(item.raw.count(old), 1)
                        changed = projection[:item.start] + item.raw.replace(old, new) + projection[item.stop:]
                    path.write_text(changed)
                    compiled = subprocess.run([self.lean, "--root=" + temporary, "-o", str(path.with_suffix(".olean")), str(path)],
                        cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    self.assertEqual(compiled.returncode, 0, compiled.stdout)
                    checked = subprocess.run([self.lean, str(check)], cwd=ROOT, env=environment, text=True,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    if mutation is None:
                        self.assertEqual(checked.returncode, 0, checked.stdout)
                    else:
                        self.assertNotEqual(checked.returncode, 0, "Changed typicality passed its literal definition contract")
                        self.assertIn("rfl", checked.stdout)

    def test_typicality_graph_exposes_joint_quantifiers_and_actual_canonical_law(self) -> None:
        report = extract_page(TYPICALITY_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 10)
        self.assertEqual(len(TYPICALITY_PAGE.exercises), 5)
        self.assertEqual(report["moduleSources"][STATMECH_MODULE], "tests/consumer/PhysicsLogicConsumer/StatMech.lean")
        nodes = {node["name"]: node for node in report["nodes"]}
        fields = [item["name"] for item in nodes[TYPICALITY_CONTEXT]["fields"]]
        self.assertEqual(fields, [TYPICALITY_CONTEXT + "." + name for name in ("typical", "hasProperty", "propertyTypicalFor")])
        self.assertTrue(set(fields) <= set(report["roots"][0]["declarations"]))
        self.assertFalse(any(binder["hypothesis"] for binder in nodes[TYPICALITY_PAGE.primary]["statement"]["binders"]))
        simultaneous = nodes[PROBABILITY_ROLES + ".sound_nonempty_selection_has_simultaneous_properties"]
        self.assertEqual([binder["name"] for binder in simultaneous["statement"]["binders"] if binder["hypothesis"]], ["bridge", "inhabited"])
        self.assertRegex(simultaneous["statement"]["conclusion"], r"(?s)∃.*∀")
        for root in report["roots"]:
            if root["root"].startswith(SIMULTANEOUS_TYPICALITY):
                self.assertTrue({SIMULTANEOUS_TYPICALITY + ".law", STATMECH_MODULE + ".gibbsPMF"} <= set(root["declarations"]))
        self.assertIn("99 / 100", nodes[SIMULTANEOUS_TYPICALITY + ".individually_likely_tests_need_not_have_a_common_passing_state"]["type"])
        self.assertIn("1 / 100", nodes[SIMULTANEOUS_TYPICALITY + ".a_restricted_family_has_a_sound_but_rare_common_passing_set"]["type"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("not a model of the Bohmian universe", render(prepared, TYPICALITY_PAGE))

    def test_dgz_time_readbacks_reject_weakened_empirical_bounds(self) -> None:
        page = replace(DGZ_TIME_PAGE, module=DGZ, directory=".",
            contract="tests/semantic_review/CheckDGZTimeReadbacks.lean")
        self.check_independent_contracts(page, include_primary=False, targets=[DGZ_TIME + "." + name for name in (
            "joint_failure_bound_iff_explicit_empirical_union",
            "most_times_bound_iff_explicit_empirical_fraction")], module_alias="DGZReadbackMutant")

    def test_dgz_time_paper_contracts_reject_weakened_boundary_results(self) -> None:
        page = replace(DGZ_TIME_PAGE, module=DGZ, directory=".",
            contract="tests/semantic_review/CheckDGZTimePaperResults.lean")
        targets = [DGZ_TIME_CONTROLS + "." + name for name in (
            "the_joint_budget_and_average_budget_are_different",
            "most_times_agreement_does_not_supply_all_times_agreement",
            "time_dependent_zero_failures_do_not_give_a_common_zero_failure",
            "empty_time_selection_does_not_realize_the_empirical_domain")]
        targets.append(DGZ + ".EmpiricalAgreementControls.RareEnvironment."
            "small_averaged_failure_does_not_control_every_admissible_environment")
        self.check_independent_contracts(page, include_primary=False, targets=targets, module_alias="DGZPaperMutant")

    def test_dgz_time_diagnostics_reject_weakened_positive_and_negative_controls(self) -> None:
        self.check_independent_contracts(DGZ_TIME_PAGE, include_primary=False,
            targets=[DGZ_TIME_CHALLENGES + "." + name for name in (
                "the_same_initial_configuration_passes_both_times_iff_it_is_the_third_cell",
                "a_strict_joint_budget_exhibits_passers_without_certifying_every_configuration",
                "the_bad_time_tail_includes_its_exact_threshold")])

    def test_dgz_time_definitions_reject_compiled_probability_scope_changes(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/DurrGoldsteinZanghi1992.lean").read_text()
        index = LeanSourceIndex(source)
        empirical = ("empiricalMean", "referenceMean", "AgreementAt", "disagreementSet", "probeFailureSet",
            "conditionalFailure", "unconditionalFailure", "SamplingDomain", "ConditionedDomainAt",
            "ProbabilityDomain", "BudgetDomain", "JointFailureBounds", "AgreementDisintegration",
            "NonvacuousConditionedAgreement")
        times = ("disagreementAt", "CommonInitialLaw", "Domain", "PerTimeInputs", "TimewiseFailureBounds",
            "summedBudget", "anyDisagreement", "disagreementFraction", "averageBudget", "JointFailureBound",
            "MostTimesFailureBounds", "SourceDomainAt", "SourceResultAt")
        projection = (source[:index.resolve(DGZ_EMPIRICAL).start] + index.resolve(DGZ_EMPIRICAL).visible +
            "\nnamespace EmpiricalAgreementData\n"
            "variable {Configuration : Type u} {Environment : Type v}\n"
            "[MeasurableSpace Configuration] [MeasurableSpace Environment]\n" +
            "\n".join(index.resolve(DGZ_EMPIRICAL + "." + name).visible for name in empirical) +
            "\nend EmpiricalAgreementData\nuniverse w\n" + index.resolve(DGZ_TIME).visible +
            "\nnamespace TimeAgreementData\n"
            "variable {Configuration : Type u} {Environment : Type v} {Time : Type w}\n"
            "[MeasurableSpace Configuration] [MeasurableSpace Environment]\n" +
            "\n".join(index.resolve(DGZ_TIME + "." + name).visible for name in times) +
            "\nend TimeAgreementData\nend\nend " + DGZ + "\n")
        projected = LeanSourceIndex(projection)
        self.assertEqual([item.kind for item in projected.declarations],
                         ["structure", *(["def"] * 14), "structure", *(["def"] * 13)])
        mutations = [
            (DGZ_EMPIRICAL + "." + name, old, new) for name, old, new in (
                ("empiricalMean", "/ data.sampleCount", "/ (data.sampleCount + 1)"),
                ("AgreementAt", "∀ test,", "∃ test,"),
                ("AgreementAt", "≤ data.tolerance", "< data.tolerance"),
                ("SamplingDomain", "0 < data.sampleCount", "True"),
                ("ConditionedDomainAt", "data.environmentOf configuration ≠ environment",
                 "data.environmentOf configuration = environment"),
                ("ProbabilityDomain", "data.environmentLaw = data.initialLaw.map data.environmentOf", "True"),
                ("BudgetDomain", "data.totalBudget < 1", "data.totalBudget ≤ 1"),
                ("AgreementDisintegration", "data.unconditionalFailure =", "data.unconditionalFailure ≤"),
                ("NonvacuousConditionedAgreement", "∃ environment,", "∀ environment,"),
            )]
        mutations += [
            (DGZ_TIME + "." + name, old, new) for name, old, new in (
                ("CommonInitialLaw", "forall index,", "exists index,"),
                ("Domain", "0 < data.timeCount", "True"),
                ("PerTimeInputs", "forall index,", "exists index,"),
                ("TimewiseFailureBounds", "forall index,", "exists index,"),
                ("anyDisagreement", "exists index,", "forall index,"),
                ("disagreementFraction", "/\n    data.timeCount", ""),
                ("averageBudget", "/ data.timeCount", ""),
                ("MostTimesFailureBounds", "fraction <= data.disagreementFraction", "fraction < data.disagreementFraction"),
                ("MostTimesFailureBounds", "fraction ≠ 0", "True"),
                ("MostTimesFailureBounds", "fraction ≠ ⊤", "True"),
                ("SourceDomainAt", "data.initialLaw = initialBorn", "True"),
                ("SourceDomainAt", "(data.testsAt (data.timeAt index)).referenceLaw environment =\n"
                 "          referenceBornAt (data.timeAt index) environment", "True"),
                ("SourceResultAt", "data.JointFailureBound", "True"),
            )]
        contract = (ROOT / "tests/semantic_review/CheckDGZTimeDefinitions.lean").read_text()
        original_import = "import " + DGZ + "\n"
        self.assertEqual(contract.count(original_import), 1)
        search_path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True, timeout=60).stdout.strip()
        with tempfile.TemporaryDirectory(prefix="physicslogic-dgz-time-definitions-") as temporary:
            path = Path(temporary) / "DGZTimeProjection.lean"
            check = Path(temporary) / "CheckDefinitions.lean"
            check.write_text(contract.replace(original_import, "import DGZTimeProjection\n", 1))
            environment = {**os.environ, "LEAN_PATH": temporary + os.pathsep + search_path}
            for mutation in [None, *mutations]:
                with self.subTest(mutation=mutation or "positive control"):
                    changed = projection
                    if mutation:
                        name, old, new = mutation
                        item = projected.resolve(name)
                        self.assertEqual(item.raw.count(old), 1)
                        changed = projection[:item.start] + item.raw.replace(old, new) + projection[item.stop:]
                    path.write_text(changed)
                    compiled = subprocess.run([self.lean, "--root=" + temporary, "-o", str(path.with_suffix(".olean")), str(path)],
                        cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    self.assertEqual(compiled.returncode, 0, compiled.stdout)
                    checked = subprocess.run([self.lean, str(check)], cwd=ROOT, env=environment, text=True,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    if mutation is None:
                        self.assertEqual(checked.returncode, 0, checked.stdout)
                    else:
                        self.assertNotEqual(checked.returncode, 0, "Changed probability scope passed its literal definition contract")
                        self.assertIn("rfl", checked.stdout)

    def test_dgz_time_graph_exposes_empirical_errors_and_full_paper_specialization(self) -> None:
        report = extract_page(DGZ_TIME_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 13)
        self.assertEqual(len(DGZ_TIME_PAGE.exercises), 8)
        self.assertEqual(report["moduleSources"][DGZ_TIME_CHALLENGES],
                         "tests/semantic_review/DGZTimeAgreementChallenges.lean")
        nodes = {node["name"]: node for node in report["nodes"]}
        empirical_fields = [DGZ_EMPIRICAL + "." + name for name in (
            "sampleCount", "testCount", "sample", "test", "environmentOf", "admissibleEnvironment", "initialLaw",
            "environmentLaw", "conditionedLaw", "referenceLaw", "tolerance", "failureBudget", "totalBudget")]
        time_fields = [DGZ_TIME + "." + name for name in ("timeCount", "timeAt", "testsAt", "initialLaw")]
        self.assertEqual([item["name"] for item in nodes[DGZ_EMPIRICAL]["fields"]], empirical_fields)
        self.assertEqual([item["name"] for item in nodes[DGZ_TIME]["fields"]], time_fields)
        primary_scope = set(report["roots"][0]["declarations"])
        self.assertTrue(set(empirical_fields + time_fields) <= primary_scope)
        self.assertNotIn(DGZ + ".QuantumEquilibriumFramework", primary_scope)
        self.assertEqual([binder["name"] for binder in nodes[DGZ_TIME_PAGE.primary]["statement"]["binders"]
                          if binder["hypothesis"]], ["setup", "inputs"])
        for name in ("joint_failure_bound_iff_explicit_empirical_union", "most_times_bound_iff_explicit_empirical_fraction"):
            readback = nodes[DGZ_TIME + "." + name]
            self.assertFalse(any(binder["hypothesis"] for binder in readback["statement"]["binders"]))
            self.assertIn("∫", readback["type"])
            self.assertIn("sampleCount", readback["type"])
        strict = nodes[DGZ_TIME + ".a_strict_joint_budget_exhibits_one_configuration_passing_every_selected_time"]
        self.assertEqual([binder["name"] for binder in strict["statement"]["binders"] if binder["hypothesis"]],
                         ["domain", "joint", "small"])
        specialization = next(root for root in report["roots"] if root["root"].endswith(
            ".one_initial_born_measure_controls_joint_and_most_selected_times"))
        self.assertIn(DGZ + ".QuantumEquilibriumFramework", specialization["declarations"])
        self.assertIn(DGZ + ".QuantumEquilibriumFramework.timeAgreement", specialization["declarations"])
        self.assertIn(DGZ + ".QuantumEquilibriumFramework.actualBornLawAt", specialization["declarations"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("not a Bohmian flow", render(prepared, DGZ_TIME_PAGE))

    def test_witten_spectral_readbacks_and_controls_reject_weakened_results(self) -> None:
        self.check_independent_contracts(WITTEN_SPECTRAL_PAGE, include_primary=False,
            targets=[WITTEN_REPRESENTATION + ".represents_spectrum_iff_explicit_basis_and_operators",
                WITTEN_TRACE_CONTROLS + ".finite_energy_sublevels_and_positive_pairing_do_not_supply_every_heat_trace",
                WITTEN_TRACE_CONTROLS + ".a_normalized_thermal_parity_expectation_is_not_the_regulated_index"],
            module_alias="WittenSpectralResultMutant")

    def test_charge_vacuum_readback_rejects_weakened_normalized_kernel(self) -> None:
        module = "PhysicsLogic.Framework.SupersymmetricVacuumEnergy"
        page = replace(WITTEN_SPECTRAL_PAGE, module=module, directory=".",
            contract="tests/semantic_review/CheckChargeVacuumReadback.lean", build_modules=(module,))
        self.check_independent_contracts(page, include_primary=False,
            targets=[CHARGE_ENERGY + ".nonvacuous_charge_vacuum_iff_positive_symmetric_normalized_kernel"],
            module_alias="ChargeVacuumReadbackMutant")

    def test_witten_graded_counting_preserves_the_complete_no_breaking_route(self) -> None:
        self.check_isolated_public_theorem_contracts(WITTEN,
            "tests/semantic_review/CheckWittenZeroModeCounting.lean", [
                WITTEN + ".PseudoInvariantMultiplet.the_finite_component_supertrace_is_the_reported_index",
                WITTEN + ".InvariantPairTower.common_even_parity_evaluates_the_finite_supertrace",
                WITTEN + ".PseudoInvariantMultiplet.the_printed_v_grade_disagrees_with_spin_but_preserves_magnitude",
                WITTEN + ".IndexSystem.periodic_graded_sums_determine_reported_branches",
                WITTEN + ".IndexSystem.no_dynamical_supersymmetry_breaking_from_zero_mode_route"],
            "WittenGradedCountingMutant", open_namespaces=(WITTEN,),
            local_context="universe u v w\nvariable {Volume : Type u} {Regime : Type v} {Energy : Type w}\n")

    def test_witten_counting_separates_geometry_reported_grade_and_printed_formula(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/WittenIndex1982.lean").read_text()
        index = LeanSourceIndex(source)
        multiplet = WITTEN + ".PseudoInvariantMultiplet"
        projection = (source[:index.resolve(WITTEN + ".SpatialBoundaryCondition").start] +
            index.resolve(WITTEN + ".pseudoInvariantBranchIndex").visible + "\n" +
            index.resolve(multiplet).visible + "\nnamespace PseudoInvariantMultiplet\n" +
            "\n".join(index.resolve(multiplet + "." + name).visible for name in
                ("RealizesVConstruction", "HasSpinParity", "IndexContribution")) +
            "\nend PseudoInvariantMultiplet\nend " + WITTEN + "\n")
        mutations = [
            (multiplet + ".RealizesVConstruction", "multiplet.twiceSpin = rank",
                "multiplet.twiceSpin = rank ∧ multiplet.fermionSignExponent = rank + 1"),
            (multiplet + ".HasSpinParity", "multiplet.twiceSpin", "multiplet.twiceSpin + 1"),
            (multiplet + ".IndexContribution", "multiplet.fermionSignExponent", "multiplet.twiceSpin"),
            (WITTEN + ".pseudoInvariantBranchIndex", "^ colors", "^ (colors - 1)"),
        ]
        self.check_literal_definition_projection(projection, WITTEN,
            "tests/semantic_review/CheckWittenCountingDefinitions.lean", mutations,
            "WittenCountingDefinitionsMutant")

    def test_witten_periodic_interface_preserves_the_entire_argument(self) -> None:
        self.check_isolated_public_theorem_contracts(WITTEN,
            "tests/semantic_review/CheckWittenPeriodicInterface.lean", [
                WITTEN + ".PeriodicIndexData.source_rank_equation_fixes_any_rank_readout",
                WITTEN + ".PeriodicIndexData.pure_su_scope_derives_the_source_rank_relation",
                WITTEN + ".PeriodicIndexData.source_count_equation_fixes_any_tower_readout",
                WITTEN + ".PeriodicIndexData.classified_physical_dimension_agrees_with_the_candidate_count",
                WITTEN + ".PeriodicIndexData.periodic_zero_mode_data_iff_remaining_source_inputs",
                WITTEN + ".PeriodicIndexData.periodic_calculation_has_color_magnitude",
                WITTEN + ".PeriodicIndexData.periodic_ground_energy_from_zero_mode_route",
                WITTEN + ".PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_zero_mode_route"],
            "WittenPeriodicInterfaceMutant", open_namespaces=(WITTEN,),
            local_context="universe u v w\nvariable {Volume : Type u} {Regime : Type v} {Energy : Type w}\n")

    def test_witten_energy_limit_preserves_the_complete_route_and_real_counterexample(self) -> None:
        self.check_isolated_public_theorem_contracts(WITTEN,
            "tests/semantic_review/CheckWittenEnergyLimitResults.lean", [
                WITTEN + ".PairedSpectralData.a_nonzero_index_supplies_a_zero_energy_label",
                WITTEN + ".PairedSpectralData.nonnegative_pairs_and_a_nonzero_index_attain_the_spectral_minimum",
                WITTEN + ".PeriodicIndexData.spectral_ground_energy_identification_iff_explicit_bounds",
                WITTEN + ".PeriodicIndexData.periodic_ground_energy_from_nonzero_index_and_identified_spectrum",
                WITTEN + ".SpectralTraceCountermodels.a_nonzero_index_of_another_spectrum_does_not_fix_ground_energy",
                WITTEN + ".PeriodicIndexData.cofinal_periodic_energy_limit_iff_explicit_eventual_bounds",
                WITTEN + ".PeriodicIndexData.cofinal_periodic_energy_limit_derives_the_zero_energy_limit_principle",
                WITTEN + ".PeriodicIndexData.periodic_setup_derives_positive_box_volumes",
                WITTEN + ".PeriodicIndexData.matched_energy_limit_iff_canonical_box_limit",
                WITTEN + ".PeriodicIndexData.canonical_box_limit_iff_explicit_eventual_bounds",
                WITTEN + ".PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_zero_modes_and_cofinal_energy_limit",
                WITTEN + ".IndexSystem.ThermodynamicCountermodels.the_actual_volume_family_is_positive_and_cofinal",
                WITTEN + ".IndexSystem.ThermodynamicCountermodels.growing_labels_do_not_make_a_fixed_box_cofinal",
                WITTEN + ".IndexSystem.ThermodynamicCountermodels.every_finite_energy_is_positive_but_the_actual_energy_limit_is_zero",
                WITTEN + ".IndexSystem.ThermodynamicCountermodels.finite_volume_breaking_can_be_restored_at_infinite_volume"],
            "WittenEnergyLimitResultsMutant", open_namespaces=(WITTEN,),
            local_context="universe u v w uLevel\nvariable {Volume : Type u} {Regime : Type v} {Energy : Type w} {Level : Type uLevel}\n")

    def test_witten_energy_limit_definitions_expose_proper_cofinal_total_energy_convergence(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/WittenIndex1982.lean").read_text()
        index = LeanSourceIndex(source)
        projection = source[:index.resolve(WITTEN + ".SpatialBoundaryCondition").start]
        for name in ("SpatialBoundaryCondition", "SpatialSpinBoundaryReadout", "PeriodicCartanGaugeReadout",
                "InvariantPairTower", "PseudoInvariantMultiplet"):
            projection += index.resolve(WITTEN + "." + name).visible + "\n"
        projection += "\nnamespace PeriodicCartanGaugeReadout\n"
        projection += index.resolve(WITTEN + ".PeriodicCartanGaugeReadout.spatialVolume").visible
        projection += "\nend PeriodicCartanGaugeReadout\nuniverse uLevel\n"
        projection += index.resolve(WITTEN + ".PairedSpectralData").visible
        projection += "\nnamespace PairedSpectralData\nvariable {Level : Type uLevel}\n"
        projection += "\n".join(index.resolve(WITTEN + ".PairedSpectralData." + name).visible
            for name in ("Label", "energy"))
        projection += "\nend PairedSpectralData\n"
        for name in ("RegulatedSpectralReadout", "PeriodicIndexData"):
            projection += index.resolve(WITTEN + "." + name).visible + "\n"
        core = WITTEN + ".PeriodicIndexData"
        projection += "\nnamespace PeriodicIndexData\nvariable {Volume : Type u} {Regime : Type v}\n"
        projection += "variable {Energy : Type w}\n"
        projection += "\n".join(index.resolve(core + "." + name).visible for name in (
            "finiteSpatialVolume", "periodicSpatialVolume", "CofinalNormalizedPeriodicGroundEnergyLimit",
            "CofinalPeriodicBoxGroundEnergyLimit", "PeriodicSpectralGroundEnergyIdentification"))
        projection += "\nend PeriodicIndexData\nnamespace IndexSystem.ThermodynamicCountermodels\n"
        projection += "open PhysicsLogic.Paradigm.ThermodynamicLimit\n"
        counter = WITTEN + ".IndexSystem.ThermodynamicCountermodels"
        projection += "\n".join(index.resolve(counter + "." + name).visible
            for name in ("spatialVolume", "fixedUnitBox", "energyAt", "finiteBrokenInfiniteRestored"))
        projection += "\nend IndexSystem.ThermodynamicCountermodels\nend " + WITTEN + "\n"
        limit = core + ".CofinalNormalizedPeriodicGroundEnergyLimit"
        mutations = [(limit, old, new) for old, new in (
            ("system.zeroEnergy = 0", "True"),
            ("largeVolume.NeBot", "True"),
            ("spatialVolume = system.periodicSpatialVolume", "True"),
            ("0 < spatialVolume volume", "0 ≤ spatialVolume volume"),
            ("Filter.Tendsto spatialVolume largeVolume Filter.atTop", "True"),
            ("system.groundStateEnergy (system.periodic volume)",
                "system.groundStateEnergy (system.periodic volume) / spatialVolume volume"),
            ("nhds (system.infiniteVolumeGroundStateEnergyFor .periodic)",
                "nhds (system.infiniteVolumeGroundStateEnergyFor .twisted)"),
        )]
        mutations += [(WITTEN + ".PeriodicCartanGaugeReadout.spatialVolume", "^ 3", "^ 2"),
            (core + ".finiteSpatialVolume", "0 <", "0 ≤"),
            (core + ".periodicSpatialVolume", "system.periodic volume", "system.calculablePeriodic")]
        mutations += [(core + ".PeriodicSpectralGroundEnergyIdentification", old, new) for old, new in (
            ("∀ volume,", "∃ volume,"),
            ("IsGLB", "IsLUB"),
            ("(system.regulatedSpectralReadout (system.periodic volume)).spectrum.energy",
                "(system.regulatedSpectralReadout system.calculablePeriodic).spectrum.energy"),
            ("(system.groundStateEnergy (system.periodic volume))", "(-system.groundStateEnergy (system.periodic volume))"),
        )]
        mutations += [(core + ".CofinalPeriodicBoxGroundEnergyLimit", old, new) for old, new in (
            ("system.zeroEnergy = 0", "True"),
            ("largeVolume.NeBot", "True"),
            ("Filter.Tendsto system.periodicSpatialVolume largeVolume Filter.atTop", "True"),
            ("system.groundStateEnergy (system.periodic volume)",
                "system.groundStateEnergy (system.periodic volume) / system.periodicSpatialVolume volume"),
            ("nhds (system.infiniteVolumeGroundStateEnergyFor .periodic)",
                "nhds (system.infiniteVolumeGroundStateEnergyFor .twisted)"),
        )]
        mutations += [(counter + "." + name, old, new) for name, old, new in (
            ("spatialVolume", "+ 1", "+ 2"),
            ("fixedUnitBox", "boxLength := 1", "boxLength := 2"),
            ("fixedUnitBox", "gaugeTranslatedCoordinate := 2 * Real.pi", "gaugeTranslatedCoordinate := Real.pi"),
            ("energyAt", "1 / spatialVolume stage", "1"),
            ("energyAt", "| none => 0", "| none => 1"),
            ("finiteBrokenInfiniteRestored", "if property then 0 < energyAt none else energyAt none = 0",
                "if property then energyAt none = 0 else 0 < energyAt none"),
            ("finiteBrokenInfiniteRestored", "Filter.Tendsto spatialVolume Filter.atTop Filter.atTop", "True"),
            ("finiteBrokenInfiniteRestored", "(nhds (energyAt description))", "(nhds (energyAt (some 0)))"),
        )]
        self.check_literal_definition_projection(projection, WITTEN,
            "tests/semantic_review/CheckWittenEnergyLimitDefinitions.lean", mutations,
            "WittenEnergyLimitDefinitionsMutant")

    def test_witten_rank_one_projector_preserves_the_complete_physical_route(self) -> None:
        self.check_isolated_public_theorem_contracts(WITTEN,
            "tests/semantic_review/CheckWittenRankOneResults.lean", [
                WITTEN + ".PeriodicIndexData.periodic_rank_one_projector_determines_two_magnitude",
                WITTEN + ".PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_rank_one_projector"],
            "WittenRankOneRouteMutant", open_namespaces=(WITTEN,),
            local_context="universe u v w\nvariable {Volume : Type u} {Regime : Type v} {Energy : Type w}\n")

    def test_witten_actual_cartan_states_preserve_the_complete_general_n_route(self) -> None:
        self.check_isolated_public_theorem_contracts(WITTEN,
            "tests/semantic_review/CheckWittenCartanRoute.lean", [
                WITTEN + ".PeriodicIndexData.physical_cartan_trace_iff_fermionic_trace_identification",
                WITTEN + ".PeriodicIndexData.actual_cartan_state_classification_derives_color_magnitude",
                WITTEN + ".PeriodicIndexData.periodic_spectral_index_is_nonzero",
                WITTEN + ".PeriodicIndexData.periodic_spectral_index_equals_the_calculated_index",
                WITTEN + ".PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_actual_cartan_states",
                WITTEN + ".PeriodicIndexData.actual_cartan_states_give_normalized_periodic_vacua_and_unbroken_limit"],
            "WittenCartanRouteMutant", open_namespaces=(WITTEN,),
            local_context="universe u v w uHilbert\nvariable {Volume : Type u} {Regime : Type v} {Energy : Type w}\n")

    def test_witten_actual_ground_energy_exposes_normalization_and_attainment(self) -> None:
        self.check_isolated_public_theorem_contracts(WITTEN,
            "tests/semantic_review/CheckWittenActualGroundEnergy.lean", [
                WITTEN_REPRESENTATION + ".ground_energy_infimum_iff_explicit_normalized_state_bounds",
                WITTEN_REPRESENTATION + ".an_actual_vacuum_identifies_and_attains_the_ground_energy",
                WITTEN_REPRESENTATION + ".index_magnitude_supplies_an_orthonormal_family_of_actual_vacua"],
            "WittenActualGroundEnergyMutant", open_namespaces=(WITTEN,),
            local_context="universe uLevel uHilbert\nvariable {Level : Type uLevel} {Hilbert : Type uHilbert}\n"
                "  [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert]\n"
                "  {spectrum : PairedSpectralData Level}\n")

    def test_witten_actual_ground_energy_definition_rejects_label_only_or_unnormalized_infima(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/WittenIndex1982.lean").read_text()
        index = LeanSourceIndex(source)
        projection = index.visible[:index.resolve(WITTEN + ".SpatialBoundaryCondition").start]
        projection += "\nnoncomputable section\nuniverse uLevel uHilbert\n"
        projection += index.resolve(WITTEN_SPECTRUM).visible
        projection += "\nnamespace PairedSpectralData\nvariable {Level : Type uLevel}\n"
        projection += index.resolve(WITTEN_SPECTRUM + ".Label").visible
        projection += index.resolve(WITTEN_SPECTRUM + ".energy").visible
        projection += "\nend PairedSpectralData\nopen PhysicsLogic.Framework.SupersymmetricOperator\n"
        projection += index.resolve(WITTEN_REPRESENTATION).visible
        projection += "\nnamespace SpectralOperatorData\n"
        projection += "variable {Level : Type uLevel} {Hilbert : Type uHilbert}\n"
        projection += "  [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert]\n"
        projection += "  {spectrum : PairedSpectralData Level}\n"
        projection += index.resolve(WITTEN_REPRESENTATION + ".GroundEnergyInfimumAt").visible
        projection += "\nend SpectralOperatorData\nend\nend " + WITTEN + "\n"
        name = WITTEN_REPRESENTATION + ".GroundEnergyInfimumAt"
        mutations = [(name, old, new) for old, new in (
            ("IsGLB", "IsLUB"),
            ("NormalizedAt state", "state ≠ 0"),
            ("data.operators.energyData.energy state = energy", "data.operators.energyData.energy state = -energy"),
            ("} value", "} (value + 1)"),
            ("{energy : Real | ∃ state : data.domain, NormalizedAt state ∧\n"
                "    data.operators.energyData.energy state = energy}", "(Set.range spectrum.energy)"),
        )]
        self.check_literal_definition_projection(projection, WITTEN,
            "tests/semantic_review/CheckWittenActualGroundEnergyDefinitions.lean", mutations,
            "WittenActualGroundEnergyDefinitionsMutant")

    def test_witten_cartan_state_results_are_not_supplied_counts_or_grades(self) -> None:
        module = WITTEN + ".CartanFock"
        self.check_isolated_public_theorem_contracts(module,
            "tests/semantic_review/CheckWittenCartanResults.lean", [module + "." + name for name in (
                "constant_profile_obeys_joint_constraint_iff",
                "constant_joint_grading_is_pointwise_exterior_parity",
                "joint_constant_profile_trace_equals_the_fermionic_trace",
                "the_actual_creators_obey_fermionic_statistics", "the_empty_state_has_even_exterior_parity",
                "u_has_even_exterior_parity", "v_has_rank_exterior_parity",
                "number_phase_of_creation_word", "number_phase_of_u_power", "number_phase_of_v_operator",
                "number_phase_at_minus_one_is_exterior_parity",
                "a_nonzero_state_has_at_most_one_creation_number",
                "the_classified_u_states_have_creation_number_twice_the_level",
                "the_classified_v_states_have_creation_number_equal_to_rank",
                "the_nonzero_empty_state_rejects_a_one_fermion_readout",
                "the_state_classification_constructs_an_identified_physical_basis",
                "the_actual_state_classification_determines_the_gauge_fixed_supertrace",
                "ThreeColorDiagnostic.the_frame_spans_the_actual_real_orthonormal_traceless_cartan",
                "ThreeColorDiagnostic.an_actual_weyl_transposition_is_not_a_cartan_label_permutation",
                "ThreeColorDiagnostic.a_nonzero_one_fermion_state_is_not_a_physical_weyl_singlet")],
            "WittenCartanResultsMutant", open_namespaces=("Module", module))

    def test_witten_actual_candidate_independence_is_derived_without_assuming_complete_classification(self) -> None:
        module = WITTEN + ".CartanFock"
        self.check_isolated_public_theorem_contracts(module,
            "tests/semantic_review/CheckWittenStateIndependence.lean", [module + "." + name for name in (
                "spin_component_scaling_of_actual_candidate",
                "actual_candidates_are_independent_iff_each_is_nonzero",
                "source_state_classification_iff_nonzero_candidates_and_complete_span",
                "ThreeColorDiagnostic.counting_the_same_nonzero_gauge_singlet_twice_does_not_give_two_states")],
            "WittenStateIndependenceMutant", open_namespaces=("Module", module))

    def test_witten_actual_operator_algebra_keeps_spin_resolved_products_in_the_complete_route(self) -> None:
        self.check_isolated_public_theorem_contracts(WITTEN + ".CartanFock",
            "tests/semantic_review/CheckWittenActualOperatorResults.lean", [WITTEN + ".CartanFock." + name
                for name in ("source_operator_algebra_derives_candidate_nonvanishing",
                    "source_operator_algebra_reduces_classification_to_complete_span",
                    "a_nonzero_rank_one_v_component_can_have_zero_square")],
            "WittenActualOperatorResultsMutant", open_namespaces=("Module", WITTEN + ".CartanFock"))
        self.check_isolated_public_theorem_contracts(WITTEN,
            "tests/semantic_review/CheckWittenActualOperatorRoute.lean", [
                WITTEN + ".PeriodicIndexData.periodic_zero_mode_data_exposes_actual_operator_products"],
            "WittenActualOperatorRouteMutant", open_namespaces=(WITTEN,),
            local_context="universe u v w\nvariable {Volume : Type u} {Regime : Type v} {Energy : Type w}\n")

    def test_witten_actual_products_replace_label_only_fidelity_boundaries(self) -> None:
        module = WITTEN + ".RankOneCartan"
        self.check_isolated_public_theorem_contracts(module,
            "tests/semantic_review/CheckWittenRankOneProducts.lean", [module + "." + name for name in (
                "the_pair_is_nonzero_but_its_second_power_vanishes",
                "nonzero_components_have_zero_mixed_products",
                "every_three_creator_word_vanishes_in_the_two_mode_sector",
                "v_products_depend_on_both_spin_components")],
            "WittenRankOneProductsMutant", open_namespaces=(module,))
        self.check_isolated_public_theorem_contracts(WITTEN + ".Fidelity",
            "tests/semantic_review/CheckWittenOperatorBoundaries.lean", [
                WITTEN + ".Fidelity.countermodel_matrix_is_realized"],
            "WittenOperatorBoundariesMutant", open_namespaces=(WITTEN, "PhysicsLogic.Logic",
                "PhysicsLogic.Framework.SupersymmetricOperator",
                WITTEN + ".MomentumRotationCountermodels", WITTEN + ".FourChargeOperatorModels"),
            local_context="universe u v w\nvariable {Volume : Type u} {Regime : Type v} {Energy : Type w}\n")
        source = (ROOT / "PhysicsLogic/Papers/WittenIndex1982.lean").read_text()
        for old_name in ("CartanZeroModeMonomial", "CartanZeroModeOperatorReadout"):
            self.assertNotIn(old_name, source)
        archived = (ROOT / "deprecated/paper-controls/Witten1982OperatorSupport.lean").read_text()
        self.assertIn("support : CartanZeroModeMonomial → Option Nat", archived)

    def test_witten_tower_consolidation_is_an_exact_bounded_comparison(self) -> None:
        self.check_isolated_public_theorem_contracts(WITTEN,
            "tests/semantic_review/CheckWittenTowerConsolidation.lean", [
                WITTEN + ".InvariantPairTower." + name for name in (
                    "realizes_pair_powers_iff_the_full_source_constraints",
                    "legacy_readouts_satisfy_the_source_iff_they_match_the_derived_readouts",
                    "classified_u_states_realize_the_derived_fermion_number",
                    "classified_u_states_realize_the_normalized_chiral_charge",
                    "the_derived_successor_agrees_with_actual_u_multiplication",
                    "cartan_pair_powers_have_common_even_parity")],
            "WittenTowerConsolidationMutant", open_namespaces=(WITTEN,))

    def test_witten_tower_definitions_retain_the_domain_and_normalized_charge(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/WittenIndex1982.lean").read_text()
        index = LeanSourceIndex(source)
        tower = WITTEN + ".InvariantPairTower"
        projection = source[:index.resolve(WITTEN + ".SpatialBoundaryCondition").start]
        projection += index.resolve(tower).visible + "\nnamespace InvariantPairTower\n"
        projection += "\n".join(index.resolve(tower + "." + name).visible for name in (
            "pairCreationNextLevel", "fermionNumberAt", "chiralChargeAt", "RealizesCartanPairPowers",
            "HasCartanPairCreationChain", "HasCommonEvenFermionParity", "HasSUChiralChargeSequence"))
        projection += "\nend InvariantPairTower\nend " + WITTEN + "\n"
        mutations = [(tower + "." + name, old, new) for name, old, new in (
            ("pairCreationNextLevel", "level + 1 < tower.stateCount", "level + 1 ≤ tower.stateCount"),
            ("pairCreationNextLevel", "some (level + 1)", "some level"),
            ("fermionNumberAt", ":= 2 * level", ":= level"),
            ("RealizesCartanPairPowers", "tower.stateCount = rank + 1", "tower.stateCount = rank"),
            ("chiralChargeAt", "tower.fermionNumberAt level", "tower.fermionNumberAt level + 1"),
            ("HasCartanPairCreationChain", "level < rank", "level ≤ rank"),
            ("HasCommonEvenFermionParity", "% 2 = 0", "% 2 = 1"),
            ("HasSUChiralChargeSequence", "level < colors", "level ≤ colors"),
        )]
        self.check_literal_definition_projection(projection, WITTEN,
            "tests/semantic_review/CheckWittenTowerDefinitions.lean", mutations,
            "WittenTowerDefinitionsMutant")

    def test_witten_mode_scales_expose_actual_momenta_energy_and_tolerance(self) -> None:
        module = WITTEN + ".PeriodicModes"
        source = (ROOT / (module.replace(".", "/") + ".lean")).read_text()
        index = LeanSourceIndex(source)
        projection = source[:index.resolve(module + ".SpatialWave").start]
        projection += "\n".join(index.resolve(module + "." + name).visible for name in (
            "SpatialWave", "CartanWave", "MomentumExcitation", "spatialMomentum",
            "nonzeroMomentumThreshold", "cartanMomentum", "cartanProfile", "cartanLevel",
            "printedCartanEnergy", "IsSUCartanPeriodBasis", "Spectrum"))
        projection += "\nnamespace Spectrum\n"
        projection += "\n".join(index.resolve(module + ".Spectrum." + name).visible for name in (
            "WeakAt", "HasDiscardedMomentumGap", "RealizesPrintedCartanHamiltonian", "bosonicZeroModeCount"))
        projection += "\nend Spectrum\nend " + module + "\n"
        mutations = [(module + "." + name, old, new) for name, old, new in (
            ("spatialMomentum", "2 * Real.pi / length", "2 * Real.pi / length ^ 2"),
            ("nonzeroMomentumThreshold", "2 * Real.pi", "Real.pi"),
            ("cartanMomentum", "length *", "(1 / length) *"),
            ("cartanMomentum", "basis.transpose⁻¹", "basis⁻¹"),
            ("cartanProfile", "Complex.I *", "-Complex.I *"),
            ("cartanLevel", "mode.2) ^ 2", "mode.2)"),
            ("printedCartanEnergy", "length ^ 3", "length ^ 2"),
            ("printedCartanEnergy", "squaredCoupling /", "(2 * squaredCoupling) /"),
            ("Spectrum.WeakAt", "0 < spectrum.squaredCoupling", "0 ≤ spectrum.squaredCoupling"),
            ("Spectrum.bosonicZeroModeCount", "spectrum.cartanEnergy wave = 0", "spectrum.cartanEnergy wave = 1"),
            ("Spectrum.bosonicZeroModeCount", "spectrum.cartanEnergy wave = 0", "spectrum.cartanEnergy wave ≤ 0"),
            ("Spectrum.WeakAt", "spectrum.relativeTolerance < 1", "spectrum.relativeTolerance ≤ 1"),
            ("Spectrum.WeakAt", "spectrum.squaredCoupling ≤ spectrum.relativeTolerance",
                "spectrum.squaredCoupling ≤ 2 * spectrum.relativeTolerance"),
            ("Spectrum.HasDiscardedMomentumGap", "0 < length", "0 ≤ length"),
            ("Spectrum.HasDiscardedMomentumGap", "spectrum.discarded.Nonempty", "True"),
            ("Spectrum.HasDiscardedMomentumGap", "∀ state ∈ spectrum.discarded,", "∃ state ∈ spectrum.discarded,"),
            ("Spectrum.HasDiscardedMomentumGap", "state.wave ≠ 0", "state.wave = 0"),
            ("Spectrum.HasDiscardedMomentumGap", "nonzeroMomentumThreshold length ≤ state.energy",
                "state.energy ≤ nonzeroMomentumThreshold length"),
            ("Spectrum.RealizesPrintedCartanHamiltonian", "0 < length", "0 ≤ length"),
            ("Spectrum.RealizesPrintedCartanHamiltonian", "∀ wave,", "∃ wave,"),
            ("Spectrum.RealizesPrintedCartanHamiltonian", "spectrum.periodBasis.det ≠ 0", "True"),
            ("Spectrum.RealizesPrintedCartanHamiltonian", "length spectrum.squaredCoupling wave",
                "length (spectrum.squaredCoupling ^ 2) wave"),
            ("IsSUCartanPeriodBasis", "∀ entry : Fin colors,", "∃ entry : Fin colors,"),
            ("IsSUCartanPeriodBasis", "basis.mulVec (fun direction => (integers direction : Real)) = coordinates",
                "basis.mulVec (fun direction => (integers direction : Real)) = 2 • coordinates"),
        )]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckWittenModeDefinitions.lean", mutations,
            "WittenModeDefinitionsMutant")

    def test_witten_classical_reduction_exposes_periodic_su_connections(self) -> None:
        module = WITTEN + ".PeriodicConnections"
        source = (ROOT / (module.replace(".", "/") + ".lean")).read_text()
        index = LeanSourceIndex(source)
        projection = source[:index.resolve(module + ".Point").start]
        projection += "\n".join(index.resolve(module + "." + name).visible for name in (
            "Point", "GaugeMatrix", "Connection", "translate", "directionalDerivative", "curvature",
            "IsFlat", "IsPeriodicSUField", "IsPeriodicSUGauge", "gaugeTransform", "cartanConnection",
            "FlatConnectionsHavePeriodicCartanRepresentatives"))
        projection += "\nend " + module + "\n"
        mutations = [(module + "." + name, old, new) for name, old, new in (
            ("translate", "length •", "(length ^ 2) •"),
            ("directionalDerivative", "Pi.single axis 1", "Pi.single axis 2"),
            ("curvature", "Complex.I •", "(2 * Complex.I) •"),
            ("curvature", "connection second point * connection first point", "connection first point * connection second point"),
            ("IsFlat", "∀ first second point,", "∃ first second point,"),
            ("IsPeriodicSUField", "∀ axis, Differentiable", "∃ axis, Differentiable"),
            ("IsPeriodicSUField", "= connection axis point ∧", "= -connection axis point ∧"),
            ("IsPeriodicSUField", "Matrix.trace (connection axis point) = 0", "Matrix.trace (connection axis point) = 1"),
            ("IsPeriodicSUField", "∀ axis direction point,", "∃ axis direction point,"),
            ("IsPeriodicSUGauge", "(gauge point).det = 1", "(gauge point).det = -1"),
            ("IsPeriodicSUGauge", "∀ direction point,", "∃ direction point,"),
            ("gaugeTransform", "Complex.I •", "-Complex.I •"),
            ("cartanConnection", "(constants axis entry : Complex)", "(2 * constants axis entry : Complex)"),
            ("FlatConnectionsHavePeriodicCartanRepresentatives", "0 < length", "0 ≤ length"),
            ("FlatConnectionsHavePeriodicCartanRepresentatives", "∀ connection : Connection colors,", "∃ connection : Connection colors,"),
            ("FlatConnectionsHavePeriodicCartanRepresentatives", "IsFlat connection →", "True →"),
            ("FlatConnectionsHavePeriodicCartanRepresentatives", "IsPeriodicSUGauge length gauge", "True"),
            ("FlatConnectionsHavePeriodicCartanRepresentatives", "cartanConnection constants", "(0 : Connection colors)"),
        )]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckWittenConnectionDefinitions.lean", mutations, "WittenConnectionDefinitionsMutant")

    def test_witten_classical_connection_results_retain_the_full_color_scope(self) -> None:
        module = WITTEN + ".PeriodicConnections"
        self.check_isolated_public_theorem_contracts(module,
            "tests/semantic_review/CheckWittenConnectionResults.lean", [
                module + ".cartan_connections_are_flat",
                module + ".Diagnostic.periodic_noncommuting_constants_are_not_flat"],
            "WittenConnectionResultsMutant", open_namespaces=(module, module + ".Diagnostic"),
            local_context="open scoped Matrix.Norms.Elementwise\n")
        self.check_isolated_public_theorem_contracts(WITTEN,
            "tests/semantic_review/CheckWittenClassicalColorCount.lean", [
                WITTEN + ".PeriodicIndexData.classical_reduction_uses_the_quantized_source_color_count"],
            "WittenClassicalColorCountMutant", open_namespaces=(WITTEN, WITTEN + ".PeriodicIndexData"),
            local_context="universe u v w\nvariable {Volume : Type u} {Regime : Type v} {Energy : Type w}\n")

    def test_witten_mode_scale_results_reject_an_all_cartan_levels_claim(self) -> None:
        module = WITTEN + ".PeriodicModes"
        self.check_isolated_public_theorem_contracts(module,
            "tests/semantic_review/CheckWittenModeResults.lean", [module + "." + name for name in (
                "printed_cartan_energy_has_the_source_scale",
                "the_zero_fourier_label_has_zero_cartan_energy",
                "a_fixed_cartan_cutoff_has_a_quantitative_scale_bound",
                "Diagnostic.small_coupling_does_not_put_every_cartan_level_below_the_hard_threshold")],
            "WittenModeResultsMutant", open_namespaces=(module,))

    def test_witten_bosonic_mode_results_derive_uniqueness_without_exact_spectrum_identification(self) -> None:
        module = WITTEN + ".PeriodicModes"
        self.check_isolated_public_theorem_contracts(module,
            "tests/semantic_review/CheckWittenBosonicModeResults.lean", [module + "." + name for name in (
                "printed_cartan_energy_vanishes_iff_zero_wave",
                "Spectrum.the_printed_hamiltonian_has_exactly_one_bosonic_zero_mode",
                "Spectrum.the_unique_zero_fourier_mode_has_constant_profile",
                "Diagnostic.positive_box_and_hard_gap_do_not_make_zero_coupling_zero_mode_unique")],
            "WittenBosonicModeResultsMutant", open_namespaces=(module,))

    def test_witten_bosonic_mode_count_is_derived_in_the_complete_reduction(self) -> None:
        self.check_isolated_public_theorem_contracts(WITTEN,
            "tests/semantic_review/CheckWittenBosonicReduction.lean", [
                WITTEN + ".PeriodicIndexData.periodic_reduction_derives_the_bosonic_zero_mode_count"],
            "WittenBosonicReductionMutant", open_namespaces=(WITTEN,),
            local_context="universe u v w\nvariable {Volume : Type u} {Regime : Type v} {Energy : Type w}\n")

    def test_witten_large_field_definitions_expose_one_uniform_source_relative_bound(self) -> None:
        module = WITTEN + ".LargeFieldDeformation"
        source = (ROOT / (module.replace(".", "/") + ".lean")).read_text()
        index = LeanSourceIndex(source)
        projection = source[:index.resolve(module + ".Parameter").start]
        projection += "\n".join(index.resolve(module + "." + name).visible for name in (
            "Parameter", "ParameterPath", "beginning", "ending", "reverseParameter", "reversePath")) + "\n"
        projection += index.resolve(module + ".Readout").visible + "\nnamespace Readout\n"
        projection += "variable {Regime : Type u}\n"
        projection += "\n".join(index.resolve(module + ".Readout." + name).visible for name in (
            "selectedPath", "SharedLargeFieldDomain", "SourcePathAt", "HasSourceLargeFieldOrderBound", "ControlledPathAt"))
        projection += "\nend Readout\nend " + module + "\n"
        mutations = [(module + ".Readout." + name, old, new) for name, old, new in (
            ("SharedLargeFieldDomain", "∀ configuration,", "∃ configuration,"),
            ("SharedLargeFieldDomain", "∀ radius : Real,", "∃ radius : Real,"),
            ("SourcePathAt", "data.path source target 0 = source", "data.path source target 0 = target"),
            ("SourcePathAt", "data.path source target 1 = target", "data.path source target 1 = source"),
            ("SourcePathAt", "∀ configuration,", "∃ configuration,"),
            ("SourcePathAt", "Set.Icc (0 : Real) 1", "Set.Icc (0 : Real) 2"),
            ("HasSourceLargeFieldOrderBound", "∃ coefficient offset radius : Real,", "∀ coefficient offset radius : Real,"),
            ("HasSourceLargeFieldOrderBound", "∀ parameter ∈", "∃ parameter ∈"),
            ("HasSourceLargeFieldOrderBound", "∀ configuration,", "∃ configuration,"),
            ("HasSourceLargeFieldOrderBound", "data.path source target parameter", "data.path target source parameter"),
            ("HasSourceLargeFieldOrderBound", "radius ≤ data.fieldSize configuration", "radius ≤ -data.fieldSize configuration"),
            ("HasSourceLargeFieldOrderBound", "coefficient * |data.energy source configuration|", "coefficient * |data.energy target configuration|"),
            ("HasSourceLargeFieldOrderBound", "coefficient * |data.energy source configuration|", "coefficient * |data.energy source configuration| ^ 2"),
            ("HasSourceLargeFieldOrderBound", "configuration -\n            data.energy source", "configuration +\n            data.energy source"),
            ("ControlledPathAt", "data.SharedLargeFieldDomain", "True"),
            ("ControlledPathAt", "data.SourcePathAt source target", "True"),
            ("ControlledPathAt", "data.HasSourceLargeFieldOrderBound source target", "True"),
        )]
        mutations.extend((module + "." + name, old, new) for name, old, new in (
            ("reverseParameter", "1 - parameter.val", "parameter.val"),
            ("reversePath", "path (reverseParameter parameter)", "path parameter"),
            ("Readout.selectedPath", "data.path source target parameter.val", "data.path target source parameter.val"),
            ("Readout.selectedPath", "data.path source target parameter.val", "data.path source target (1 - parameter.val)"),
        ))
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckWittenLargeFieldDefinitions.lean", mutations, "WittenLargeFieldDefinitionsMutant")

    def test_witten_large_field_readbacks_preserve_the_witness_convention_equivalence(self) -> None:
        module = WITTEN + ".LargeFieldDeformation"
        self.check_isolated_public_theorem_contracts(module,
            "tests/semantic_review/CheckWittenLargeFieldResults.lean", [
                module + ".reversing_a_parameter_twice_is_the_same_parameter",
                module + ".reversing_a_path_twice_is_the_same_path",
                *[module + ".Readout." + name for name in (
                "the_selected_and_reversed_paths_have_the_same_source_endpoints",
                "controlled_path_iff_explicit_parameter_path_and_large_field_bound",
                "source_order_bound_iff_strictly_positive_witnesses")]],
            "WittenLargeFieldResultsMutant", open_namespaces=(module, module + ".Readout"),
            local_context="universe u\nvariable {Regime : Type u}\n")

    def test_witten_large_field_route_retains_the_quantum_boundary_and_actual_kernel_calculation(self) -> None:
        self.check_isolated_public_theorem_contracts(WITTEN,
            "tests/semantic_review/CheckWittenLargeFieldRoute.lean", [
                WITTEN + ".PeriodicIndexData.admissible_deformation_iff_explicit_large_field_path",
                *[WITTEN + ".DeformationCountermodels." + name for name in (
                    "the_source_energy_readout_has_a_shared_unbounded_field_domain",
                    "the_source_energy_readout_has_actual_endpoints_and_pointwise_continuity",
                    "the_quartic_endpoint_violates_every_source_quadratic_order_bound",
                    "removing_the_quartic_term_has_a_uniform_source_order_bound",
                    "source_order_control_and_pointwise_grading_do_not_protect_the_kernel_index")]],
            "WittenLargeFieldRouteMutant", open_namespaces=(WITTEN, WITTEN + ".PeriodicIndexData", WITTEN + ".DeformationCountermodels"),
            local_context="universe u v w\nvariable {Volume : Type u} {Regime : Type v} {Energy : Type w}\n")

    def test_witten_large_field_model_reads_the_same_source_potential_and_parameter(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/WittenIndex1982.lean").read_text()
        index = LeanSourceIndex(source)
        module = WITTEN + ".DeformationCountermodels"
        projection = source[:index.resolve(WITTEN + ".SpatialBoundaryCondition").start]
        projection += index.resolve(WITTEN + ".SpatialBoundaryCondition").visible
        projection += "\nnamespace DeformationCountermodels\n"
        projection += "open PhysicsLogic.Framework.ScalarSupersymmetricZeroMode\nnoncomputable section\n"
        projection += "\n".join(index.resolve(module + "." + name).visible for name in (
            "quantumMechanics", "classicalPotential", "largeFieldReadout"))
        projection += "\nend\nend DeformationCountermodels\nend " + WITTEN + "\n"
        mutations = [(module + "." + name, old, new) for name, old, new in (
            ("quantumMechanics", "planck := 1", "planck := 2"),
            ("quantumMechanics", "mass * position - coupling * position ^ 2", "mass * position - coupling ^ 2 * position ^ 2"),
            ("quantumMechanics", "mass * position ^ 2 / 2", "mass * position ^ 2 / 4"),
            ("classicalPotential", "potential position ^ 2", "potential position ^ 4"),
            ("largeFieldReadout", "fieldSize := fun position => |position|", "fieldSize := fun position => |position| ^ 2"),
            ("largeFieldReadout", "energy := classicalPotential mass", "energy := classicalPotential (2 * mass)"),
            ("largeFieldReadout", "(1 - parameter) * source + parameter * target", "(1 - parameter) * target + parameter * source"),
        )]
        self.check_literal_definition_projection(projection, WITTEN,
            "tests/semantic_review/CheckWittenLargeFieldModelDefinitions.lean", mutations, "WittenLargeFieldModelDefinitionsMutant")

    def test_witten_quantitative_reduction_retains_the_complete_argument(self) -> None:
        self.check_isolated_public_theorem_contracts(WITTEN,
            "tests/semantic_review/CheckWittenModeReduction.lean", [WITTEN + ".PeriodicIndexData." + name
                for name in ("periodic_reduction_iff_explicit_mode_and_box_conditions",
                    "periodic_reduction_separates_a_bounded_cartan_window")],
            "WittenModeReductionMutant", open_namespaces=(WITTEN,),
            local_context="universe u v w\nvariable {Volume : Type u} {Regime : Type v} {Energy : Type w}\n")

    def test_witten_cartan_definitions_expose_actual_states_parity_and_weyl_action(self) -> None:
        module = WITTEN + ".CartanFock"
        source = (ROOT / (module.replace(".", "/") + ".lean")).read_text()
        index = LeanSourceIndex(source)
        projection = source[:index.resolve(module + ".Mode").start]
        projection += "\n".join(index.resolve(module + "." + name).visible for name in (
            "Mode", "OneParticle", "State", "creator", "vacuum", "numberPhase", "spinComponentScaling", "HasCreationNumber",
            "parity", "uOperator", "permutationSign",
            "vOperator", "VacuumCharacter", "vacuumCharacterValue", "componentSpins", "candidate",
            "SymmetricCartanCubic", "cubicOperator", "SourceOperatorAlgebra",
            "IsSUCartanFrame", "weylCartanMatrix", "weylOneParticle", "weyl", "physicalSpace",
            "exterior_parity_commutes_with_the_actual_weyl_action", "physicalGrading",
            "SourceBasisAt", "SourceStateClassification", "SourceNonzeroStateClassification", "candidateParity"))
        projection += "\nend\nend " + module + "\n"
        mutations = [(module + "." + name, old, new) for name, old, new in (
            ("creator", "Pi.single mode 1", "Pi.single mode 2"),
            ("vacuum", ": State rank := 1", ": State rank := 0"),
            ("parity", "-LinearMap.id", "LinearMap.id"),
            ("uOperator", "* creator rank (cartan, 1) -", "* creator rank (cartan, 1) +"),
            ("vOperator", "permutationSign permutation •", "(1 : Complex) •"),
            ("vacuumCharacterValue", "| .pseudoInvariant => permutationSign permutation", "| .pseudoInvariant => 1"),
            ("componentSpins", "cartan.val < component.val", "cartan.val ≤ component.val"),
            ("candidate", "uOperator rank ^ component.val", "uOperator rank ^ (component.val + 1)"),
            ("IsSUCartanFrame", "(∀ row column, (frame row column).im = 0)", "True"),
            ("IsSUCartanFrame", "frame.conjTranspose * frame = 1", "True"),
            ("IsSUCartanFrame", "(∑ entry, diagonal entry) = 0", "(∑ entry, diagonal entry) = 1"),
            ("weylCartanMatrix", "frame (permutation.symm entry) column", "frame entry column"),
            ("weylOneParticle", "row.2 = column.2", "row.2 ≠ column.2"),
            ("SourceStateClassification", "LinearIndependent Complex (candidate (colors - 1) character)", "True"),
            ("SourceStateClassification", "Submodule.span Complex (Set.range (candidate (colors - 1) character))",
                "Submodule.span Complex (Set.range (candidate (colors - 1) .invariant))"),
            ("SourceNonzeroStateClassification", "∀ component,", "∃ component,"),
            ("SourceNonzeroStateClassification", "candidate (colors - 1) character component ≠ 0",
                "candidate (colors - 1) character component = candidate (colors - 1) character component"),
            ("SourceNonzeroStateClassification", "=\n      physicalSpace frame character", "≤\n      physicalSpace frame character"),
            ("spinComponentScaling", "mode.2 = 1", "mode.2 = 0"),
            ("spinComponentScaling", "then scalar else 1", "then scalar ^ 2 else 1"),
            ("candidateParity", "(-1 : Complex) ^ rank", "(-1 : Complex) ^ (rank + 1)"),
            ("numberPhase", "scalar • LinearMap.id", "scalar ^ 2 • LinearMap.id"),
            ("HasCreationNumber", "state ≠ 0", "True"),
            ("HasCreationNumber", "∀ scalar : Complex,", "∃ scalar : Complex,"),
            ("HasCreationNumber", "scalar ^ number", "scalar ^ (number + 1)"),
            ("SymmetricCartanCubic", "coefficient second first third", "coefficient first second third"),
            ("cubicOperator", "creator rank (third, spins 2)", "creator rank (third, spins 1)"),
            ("SourceOperatorAlgebra", "∀ level : Fin (rank + 1),", "∃ level : Fin (rank + 1),"),
            ("SourceOperatorAlgebra", "uOperator rank ^ level.val ≠ 0", "uOperator rank ^ level.val = uOperator rank ^ level.val"),
            ("SourceOperatorAlgebra", "uOperator rank ^ (rank + 1) = 0", "uOperator rank ^ rank = 0"),
            ("SourceOperatorAlgebra", "vOperator rank spins * uOperator rank = 0", "uOperator rank * vOperator rank spins = 0"),
            ("SourceOperatorAlgebra", "vOperator rank firstSpins * vOperator rank secondSpins", "vOperator rank firstSpins * vOperator rank firstSpins"),
            ("SourceOperatorAlgebra", "∃ coefficient : Complex,", "∀ coefficient : Complex,"),
            ("SourceOperatorAlgebra", "coefficient • uOperator rank ^ rank", "(1 : Complex) • uOperator rank ^ rank"),
            ("SourceOperatorAlgebra", "SymmetricCartanCubic coefficient →", "True →"),
        )]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckWittenCartanDefinitions.lean", mutations,
            "WittenCartanDefinitionsMutant")

        joint_projection = source[:index.resolve(module + ".Mode").start]
        joint_projection += "\n".join(index.resolve(module + "." + name).visible for name in (
            "Mode", "OneParticle", "State", "permutationSign", "VacuumCharacter", "vacuumCharacterValue",
            "weylCartanMatrix", "weylOneParticle", "weyl", "physicalSpace",
            "Coordinates", "translatedCoordinates", "weylCoordinates", "jointGaugeProfiles", "constantProfile",
            "constantGaugeProfiles"))
        joint_projection += "\nend\nend " + module + "\n"
        joint_mutations = [(module + "." + name, old, new) for name, old, new in (
            ("translatedCoordinates", "2 * Real.pi / length", "Real.pi / length"),
            ("translatedCoordinates", "basis.mulVec", "basis.transpose.mulVec"),
            ("weylCoordinates", "weylCartanMatrix frame permutation", "weylCartanMatrix frame (Equiv.refl _)"),
            ("jointGaugeProfiles", "profile (translatedCoordinates basis length winding coordinates)", "profile coordinates"),
            ("jointGaugeProfiles", "profile (weylCoordinates frame permutation.symm coordinates)", "profile coordinates"),
            ("constantProfile", "toFun := fun state _ => state\n  map_add' := fun _ _ => rfl\n  map_smul' := fun _ _ => rfl",
                "toFun := fun _ _ => 0\n  map_add' := by intros; ext coordinates; simp\n  map_smul' := by intros; ext coordinates; simp"),
            ("constantGaugeProfiles", "⊓ LinearMap.range (constantProfile (colors - 1))", "⊓ ⊤"),
        )]
        self.check_literal_definition_projection(joint_projection, module,
            "tests/semantic_review/CheckWittenJointGaugeDefinitions.lean", joint_mutations,
            "WittenJointGaugeDefinitionsMutant")

    def test_witten_typed_gauge_definitions_reject_compiled_constraint_changes(self) -> None:
        module = WITTEN + ".CartanFock"
        source = (ROOT / (module.replace(".", "/") + ".lean")).read_text()
        index = LeanSourceIndex(source)
        projection = source[:index.resolve(module + ".Mode").start]
        projection += "\n".join(index.resolve(module + "." + name).visible for name in (
            "Mode", "OneParticle", "State", "permutationSign", "VacuumCharacter", "vacuumCharacterValue",
            "weylCartanMatrix", "weylOneParticle", "weyl", "Coordinates", "translatedCoordinates",
            "weylCoordinates", "GaugeActionReadout"))
        projection += "\nattribute [instance] GaugeActionReadout.gaugeGroup GaugeActionReadout.gaugeTopology\n"
        projection += "attribute [instance] GaugeActionReadout.quantumAddGroup GaugeActionReadout.quantumModule\n"
        projection += "\nnamespace GaugeActionReadout\n"
        projection += "\n".join(index.resolve(module + ".GaugeActionReadout." + name).visible for name in (
            "GaussLawAt", "PeriodicShiftsAt", "WeylRepresentativesConnectedAt",
            "PeriodicPhysicalProfilesAt", "WeylInvariantPhysicalStatesAt", "WeylCartanCovarianceAt"))
        projection += "\nend GaugeActionReadout\nend\nend " + module + "\n"
        mutations = [(module + ".GaugeActionReadout." + name, old, new) for name, old, new in (
            ("GaussLawAt", "Joined 1 transformation →", "True →"),
            ("GaussLawAt", "data.action transformation state = state", "data.action transformation state = -state"),
            ("PeriodicShiftsAt", "Joined 1 (data.periodicShift winding)",
                "Joined (data.periodicShift winding) (data.periodicShift winding)"),
            ("PeriodicShiftsAt", "(-winding)", "winding"),
            ("PeriodicShiftsAt", "translatedCoordinates basis length", "translatedCoordinates basis (2 * length)"),
            ("WeylRepresentativesConnectedAt", "Joined 1 (data.weylRepresentative permutation)",
                "Joined (data.weylRepresentative permutation) (data.weylRepresentative permutation)"),
            ("PeriodicPhysicalProfilesAt", "∀ winding coordinates,", "∃ winding, ∀ coordinates,"),
            ("WeylInvariantPhysicalStatesAt", "data.action (data.weylRepresentative permutation) state = state",
                "data.action (data.weylRepresentative permutation) state = -state"),
            ("WeylCartanCovarianceAt", "permutation.symm", "permutation"),
            ("WeylCartanCovarianceAt", "weyl frame character permutation", "weyl frame character (Equiv.refl _)"),
        )]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckWittenGaugeDefinitions.lean", mutations, "WittenGaugeDefinitionsMutant")

    def test_witten_typed_gauge_results_preserve_the_deductions_and_covariance_boundary(self) -> None:
        module = WITTEN + ".CartanFock"
        self.check_isolated_public_theorem_contracts(module,
            "tests/semantic_review/CheckWittenGaugeResults.lean", [
                module + ".GaugeActionReadout.gauss_law_derives_periodic_physical_profiles",
                module + ".GaugeActionReadout.gauss_law_derives_weyl_invariant_physical_states",
                module + ".GaugeActionReadout.gauss_law_and_cartan_covariance_derive_the_joint_profile_constraint",
                module + ".ThreeColorDiagnostic.nonzero_gauss_invariant_states_do_not_supply_cartan_covariance"],
            "WittenGaugeResultMutant", open_namespaces=(module,),
            local_context="noncomputable section\n")
        self.check_isolated_public_theorem_contracts(WITTEN,
            "tests/semantic_review/CheckWittenGaugeRoute.lean", [
                WITTEN + ".PeriodicIndexData.gauge_shifts_and_gauss_law_derive_periodic_cartan_profiles",
                WITTEN + ".PeriodicIndexData.connected_weyl_representatives_and_gauss_law_derive_physical_invariance",
                WITTEN + ".PeriodicIndexData.gauge_data_iff_the_full_source_inference_contract",
                WITTEN + ".PeriodicIndexData.gauge_data_and_covariance_derive_joint_cartan_profiles"],
            "WittenGaugeRouteMutant", open_namespaces=(WITTEN, WITTEN + ".CartanFock"),
            local_context="noncomputable section\nuniverse u v w\n"
                "variable {Volume : Type u} {Regime : Type v} {Energy : Type w}\n")

    def test_witten_rank_one_definitions_preserve_actual_operators_and_joint_gauge_action(self) -> None:
        module = WITTEN + ".RankOneCartan"
        source = (ROOT / (module.replace(".", "/") + ".lean")).read_text()
        index = LeanSourceIndex(source)
        first = index.resolve(module + ".State")
        projection = source[:first.start]
        projection += "\n".join(index.resolve(module + "." + name).visible for name in (
            "State", "CartanCoordinates", "basisState", "VacuumCharacter", "vacuumSign", "creator", "pairOperator",
            "numberOperator", "occupation", "grading", "weyl", "physicalProjector", "projectedSupertrace",
            "translatedCoordinates", "PeriodicAt", "WeylInvariantAt", "constantProfile", "SourceGaugeStateAt",
            "oddCoordinateProfile"))
        projection += "\nend\nend " + module + "\n"
        mutations = [(module + "." + name, old, new) for name, old, new in (
            ("creator", "0, -1, 0, 0", "0, 1, 0, 0"),
            ("pairOperator", "creator 0 * creator 1 - creator 1 * creator 0",
                "creator 0 * creator 1 + creator 1 * creator 0"),
            ("numberOperator", "creator 0 * (creator 0).conjTranspose",
                "(creator 0).conjTranspose * creator 0"),
            ("occupation", "![0, 1, 1, 2]", "![0, 0, 1, 2]"),
            ("vacuumSign", "| .pseudoInvariant => -1", "| .pseudoInvariant => 1"),
            ("physicalProjector", "1 / 2", "1"),
            ("projectedSupertrace", "grading * physicalProjector character", "grading"),
            ("translatedCoordinates", "2 * Real.pi / length", "Real.pi / length"),
            ("PeriodicAt", "∀ winding coordinates,", "∃ winding, ∀ coordinates,"),
            ("WeylInvariantAt", "profile (-coordinates)", "profile coordinates"),
            ("SourceGaugeStateAt", "WeylInvariantAt character profile", "True"),
        )]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckWittenRankOneDefinitions.lean", mutations,
            "WittenRankOneDefinitionsMutant")

    def test_witten_periodic_definitions_reject_dropped_physical_inputs(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/WittenIndex1982.lean").read_text()
        index = LeanSourceIndex(source)
        projection = source[:index.resolve(WITTEN + ".SpatialBoundaryCondition").start]
        for name in ("SpatialBoundaryCondition", "SpatialSpinBoundaryReadout", "indexFromZeroEnergyCounts", "countsContainZeroEnergyState",
                "PeriodicCartanGaugeReadout",
                "InvariantPairTower", "PseudoInvariantMultiplet"):
            projection += index.resolve(WITTEN + "." + name).visible + "\n"
        for namespace, names in (
                ("SpatialSpinBoundaryReadout", ("Coordinate", "translatedCoordinate", "PhaseBoundaryAt",
                    "PeriodicComponentAt", "PeriodicSpatialSpinsAt")),
                ("PeriodicCartanGaugeReadout", ("gaugePeriod", "HasSourceGaugeTranslation",
                    "IdentifiesPhysicalGaugeOrbit", "RealizesPeriodicGaugeIdentification")),
                ("InvariantPairTower", ("pairCreationNextLevel", "fermionNumberAt", "chiralChargeAt", "RealizesCartanPairPowers")),
                ("PseudoInvariantMultiplet", ("RealizesVConstruction",))):
            projection += "\nnamespace " + namespace + "\n"
            projection += "\n".join(index.resolve(WITTEN + "." + namespace + "." + name).visible
                for name in names)
            projection += "\nend " + namespace + "\n"
        projection += "\nnoncomputable section\nuniverse uLevel\n"
        projection += index.resolve(WITTEN + ".PairedSpectralData").visible
        projection += "\nnamespace PairedSpectralData\nvariable {Level : Type uLevel}\n"
        projection += "\n".join(index.resolve(WITTEN + ".PairedSpectralData." + name).visible for name in (
            "Label", "energy", "parity", "heatWeight", "gradedWeight", "supertrace", "index",
            "PositivePairsAt", "FiniteEnergySublevelsAt", "HeatTraceDefinedAt",
            "AllPositiveBetaTracesDefinedAt", "BetaIndependentRegularizationAt"))
        projection += "\nend PairedSpectralData\n"
        projection += index.resolve(WITTEN + ".RegulatedSpectralReadout").visible + "\n"
        core = WITTEN + ".PeriodicIndexData"
        projection += index.resolve(core).visible + "\nnamespace PeriodicIndexData\n"
        projection += "variable {Volume : Type u} {Regime : Type v} {Energy : Type w}\n"
        projection += "\n".join(index.resolve(core + "." + name).visible for name in (
            "index", "zeroEnergyBosons", "zeroEnergyFermions", "bosonicZeroModeGroundStateCount",
            "finiteSpatialVolume",
            "finiteSpectrumIsDiscrete", "positiveEnergyStatesAreBoseFermiPaired", "gradedTraceDefinesIndex",
            "heatKernelRegularizationIsBetaIndependent",
            "weakCoupling", "flatConnectionsAreCommutingCartanConstants", "nonzeroMomentumModesHaveScaleOneOverL", "zeroModesHaveScaleGSquaredOverL",
            "PeriodicLowEnergyQuantization", "suRank", "invariantPairTower", "HasZeroEnergyState", "InfiniteVolumeSupersymmetryBroken", "PureN1SUTheory",
            "SupersymmetricFiniteVolumeSetup", "IndexRealizedAt", "PositiveEnergyCancellationPrinciple",
            "PeriodicFiniteVolumeIndexSetup", "deformationHasSourceLargeFieldOrderControl", "AdmissibleDeformation", "IndexInvariantUnderAdmissibleDeformation",
            "EveryPeriodicVolumeConnectsToCalculation", "PeriodicWeakCouplingReduction",
            "periodBasisInSUFrame", "periodicGaugeShiftsIdentifyCartanCoordinates",
            "gaussLawRequiresIdentityConnectedGaugeInvariance",
            "weylTransformationsAreIdentityConnectedGaugeTransformations",
            "cartanZeroModesArePeriodicVariables", "physicalStatesAreWeylInvariant",
            "PeriodicCartanGaugeConstraintData", "PeriodicZeroModeCalculationData", "PeriodicZeroModeIndexEvaluation",
            "PeriodicZeroModeFermionicData",
            "PhysicalCartanZeroModeTraceAt",
            "reportedPseudoInvariantBranchIndex", "PeriodicIndexCalculation", "ZeroEnergyStateSetsGroundStateEnergy",
            "PeriodicZeroEnergyLimitPrinciple"))
        projection += "\nend PeriodicIndexData\nend\nend " + WITTEN + "\n"
        mutations = [(core + "." + name, old, new) for name, old, new in (
            ("index", "(system.regulatedSpectralReadout regime).spectrum.index",
                "-(system.regulatedSpectralReadout regime).spectrum.index"),
            ("index", "system.regulatedSpectralReadout regime",
                "system.regulatedSpectralReadout system.calculablePeriodic"),
            ("bosonicZeroModeGroundStateCount", "system.periodicModeSpectrum regime",
                "system.periodicModeSpectrum system.calculablePeriodic"),
            ("bosonicZeroModeGroundStateCount", ".bosonicZeroModeCount", ".bosonicZeroModeCount + 1"),
            ("PeriodicLowEnergyQuantization", "(system.periodicModeSpectrum source).cartanEnergy =\n      (system.periodicModeSpectrum target).cartanEnergy", "True"),
            ("invariantPairTower", "Fin (system.suRank colors + 1)", "Fin (system.suRank colors)"),
            ("invariantPairTower", "Fin (system.suRank colors + 1)", "Fin (system.suRank colors + 2)"),
            ("PeriodicZeroModeFermionicData", "(system.pseudoInvariantMultiplet colors).RealizesVConstruction (system.suRank colors)", "True"),
            ("SupersymmetricFiniteVolumeSetup", "(system.spatialSpinBoundaryReadout regime).PeriodicSpatialSpinsAt", "True"),
            ("SupersymmetricFiniteVolumeSetup", "system.spatialSpinBoundaryReadout regime",
                "system.spatialSpinBoundaryReadout system.calculablePeriodic"),
            ("finiteSpatialVolume", "0 <", "0 ≤"),
            ("finiteSpectrumIsDiscrete", ".spectrum.FiniteEnergySublevelsAt", ".spectrum.PositivePairsAt"),
            ("positiveEnergyStatesAreBoseFermiPaired", ".spectrum.PositivePairsAt", ".spectrum.FiniteEnergySublevelsAt"),
            ("zeroEnergyBosons", ".spectrum.bosonicZeros", ".spectrum.fermionicZeros"),
            ("zeroEnergyFermions", ".spectrum.fermionicZeros", ".spectrum.bosonicZeros"),
            ("zeroEnergyBosons", ".spectrum.bosonicZeros", ".spectrum.bosonicZeros + 1"),
            ("zeroEnergyFermions", ".spectrum.fermionicZeros", ".spectrum.fermionicZeros + 1"),
            ("zeroEnergyBosons", "system.regulatedSpectralReadout regime", "system.regulatedSpectralReadout system.calculablePeriodic"),
            ("zeroEnergyFermions", "system.regulatedSpectralReadout regime", "system.regulatedSpectralReadout system.calculablePeriodic"),
            ("gradedTraceDefinesIndex", "(system.index regime : Real)", "(-system.index regime : Real)"),
            ("gradedTraceDefinesIndex", "0 < (system.regulatedSpectralReadout regime).regulator",
                "0 ≤ (system.regulatedSpectralReadout regime).regulator"),
            ("gradedTraceDefinesIndex", "(system.regulatedSpectralReadout regime).spectrum.AllPositiveBetaTracesDefinedAt",
                "(system.regulatedSpectralReadout regime).spectrum.HeatTraceDefinedAt (system.regulatedSpectralReadout regime).regulator"),
            ("heatKernelRegularizationIsBetaIndependent", "system.regulatedSpectralReadout regime",
                "system.regulatedSpectralReadout system.calculablePeriodic"),
            ("suRank", "colors - 1", "colors"),
            ("suRank", "colors - 1", "colors - 2"),
            ("PureN1SUTheory", "2 ≤ colors", "1 ≤ colors"),
            ("flatConnectionsAreCommutingCartanConstants", "system.periodicZeroModeTheory + 1", "system.periodicZeroModeTheory + 2"),
            ("flatConnectionsAreCommutingCartanConstants", "system.periodicCartanGaugeReadout regime", "system.periodicCartanGaugeReadout system.calculablePeriodic"),
            ("PeriodicFiniteVolumeIndexSetup", "∀ volume,", "∃ volume,"),
            ("deformationHasSourceLargeFieldOrderControl", ".ControlledPathAt source target", ".ControlledPathAt target source"),
            ("AdmissibleDeformation", "system.deformationExcludesStatesEnteringFromInfinity\n        (system.largeFieldDeformationReadout.selectedPath source target)", "True"),
            ("AdmissibleDeformation", "system.deformationExcludesStatesEnteringFromInfinity\n        (LargeFieldDeformation.reversePath\n          (system.largeFieldDeformationReadout.selectedPath source target))", "True"),
            ("PeriodicWeakCouplingReduction", "system.zeroModesHaveScaleGSquaredOverL system.calculablePeriodic", "True"),
            ("PeriodicCartanGaugeConstraintData", "(system.periodicCartanGaugeReadout system.periodicZeroModeTheory).RealizesPeriodicGaugeIdentification", "True"),
            ("PeriodicCartanGaugeConstraintData", "system.gaussLawRequiresIdentityConnectedGaugeInvariance system.periodicZeroModeTheory", "True"),
            ("PeriodicCartanGaugeConstraintData", "system.weylTransformationsAreIdentityConnectedGaugeTransformations system.periodicZeroModeTheory", "True"),
            ("periodicGaugeShiftsIdentifyCartanCoordinates", "system.PureN1SUTheory colors →", "True →"),
            ("gaussLawRequiresIdentityConnectedGaugeInvariance", ".GaussLawAt", ".WeylInvariantPhysicalStatesAt"),
            ("cartanZeroModesArePeriodicVariables", "system.periodicCartanGaugeReadout system.calculablePeriodic", "system.periodicCartanGaugeReadout regime"),
            ("physicalStatesAreWeylInvariant", ".WeylInvariantPhysicalStatesAt", ".GaussLawAt"),
            ("PeriodicZeroModeCalculationData", "CartanFock.SourceOperatorAlgebra (system.suRank colors)", "True"),
            ("PeriodicZeroModeFermionicData", "CartanFock.SourceOperatorAlgebra (system.suRank colors)", "True"),
            ("PeriodicZeroModeIndexEvaluation", "system.PeriodicWeakCouplingReduction →", "True →"),
            ("PeriodicZeroModeIndexEvaluation", "(Finset.range (system.invariantPairTower colors).stateCount)",
                "(Finset.range ((system.invariantPairTower colors).stateCount + 1))"),
            ("ZeroEnergyStateSetsGroundStateEnergy", "system.HasZeroEnergyState regime →", "True →"),
            ("PeriodicZeroEnergyLimitPrinciple", "∀ volume,", "∃ volume,"),
        )]
        self.check_literal_definition_projection(projection, WITTEN,
            "tests/semantic_review/CheckWittenPeriodicDefinitions.lean", mutations,
            "WittenPeriodicDefinitionsMutant")
        trace_mutations = [(core + ".PhysicalCartanZeroModeTraceAt", old, new) for old, new in (
            ("system.PureN1SUTheory colors →", "True →"),
            ("system.PeriodicWeakCouplingReduction →", "True →"),
            ("system.PeriodicCartanGaugeConstraintData →", "True →"),
            ("system.PeriodicZeroModeCalculationData colors →", "True →"),
            ("CartanFock.IsSUCartanFrame frame →", "True →"),
            ("system.index system.calculablePeriodic", "system.index system.calculablePeriodic + 1"),
            ("PeriodicModes.IsSUCartanPeriodBasis frame (system.periodBasisInSUFrame colors rankIdentification)", "True"),
            ("(system.cartanGaugeActionReadout system.periodicZeroModeTheory colors).WeylCartanCovarianceAt\n            frame character", "True"),
        )]
        trace_expression = """LinearMap.trace Complex
              (CartanFock.constantGaugeProfiles (system.periodBasisInSUFrame colors rankIdentification)
                (system.periodicCartanGaugeReadout system.calculablePeriodic).boxLength frame character)
              (CartanFock.constantGaugeGrading (system.periodBasisInSUFrame colors rankIdentification)
                (system.periodicCartanGaugeReadout system.calculablePeriodic).boxLength frame character)"""
        trace_mutations.append((core + ".PhysicalCartanZeroModeTraceAt", trace_expression,
            trace_expression.replace("(system.periodicCartanGaugeReadout system.calculablePeriodic).boxLength", "(1 : Real)")))
        self.check_literal_definition_projection(projection, WITTEN,
            "tests/semantic_review/CheckWittenCartanTraceDefinitions.lean", trace_mutations,
            "WittenCartanTraceDefinitionsMutant")

    def test_witten_spatial_spin_definitions_reject_one_sector_and_wrong_translation(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/WittenIndex1982.lean").read_text()
        index = LeanSourceIndex(source)
        spin = WITTEN + ".SpatialSpinBoundaryReadout"
        projection = source[:index.resolve(WITTEN + ".SpatialBoundaryCondition").start]
        projection += index.resolve(spin).visible + "\nnamespace SpatialSpinBoundaryReadout\n"
        projection += "\n".join(index.resolve(spin + "." + name).visible for name in (
            "Coordinate", "translatedCoordinate", "PhaseBoundaryAt", "PeriodicComponentAt",
            "PeriodicSpatialSpinsAt", "mixedSpatialSpins", "antiperiodicComponent"))
        projection += "\nend SpatialSpinBoundaryReadout\nend " + WITTEN + "\n"
        mutations = [(spin + "." + name, old, new) for name, old, new in (
            ("translatedCoordinate", "Pi.single axis length", "Pi.single axis (-length)"),
            ("translatedCoordinate", "Pi.single axis length", "Pi.single axis (2 * length)"),
            ("translatedCoordinate", "Pi.single axis length", "Pi.single 0 length"),
            ("PhaseBoundaryAt", "phase axis * profile coordinate", "profile coordinate"),
            ("PhaseBoundaryAt", "∀ axis coordinate,", "∃ axis, ∀ coordinate,"),
            ("PeriodicComponentAt", "∀ axis coordinate,", "∃ axis, ∀ coordinate,"),
            ("PeriodicSpatialSpinsAt", "readout.bosonicPhase axis = 1 ∧", "True ∧"),
            ("PeriodicSpatialSpinsAt", "readout.fermionicPhase axis = 1", "True"),
            ("PeriodicSpatialSpinsAt", "readout.bosonicPhase axis = 1", "readout.bosonicPhase axis = -1"),
            ("PeriodicSpatialSpinsAt", "readout.fermionicPhase axis = 1", "readout.fermionicPhase axis = -1"),
            ("mixedSpatialSpins", "if axis = 0 then -1 else 1", "if axis = 0 then 1 else -1"),
            ("antiperiodicComponent", "Real.pi * coordinate 0", "2 * Real.pi * coordinate 0"),
        )]
        self.check_literal_definition_projection(projection, WITTEN,
            "tests/semantic_review/CheckWittenSpatialSpinDefinitions.lean", mutations,
            "WittenSpatialSpinDefinitionsMutant")

    def test_witten_spatial_spin_readbacks_retain_quantum_obligations_and_nonzero_diagnostic(self) -> None:
        self.check_isolated_public_theorem_contracts(WITTEN,
            "tests/semantic_review/CheckWittenSpatialSpinResults.lean", [
                WITTEN + ".SpatialSpinBoundaryReadout.spatial_spin_boundary_iff_periodic_component_domains",
                WITTEN + ".SpatialSpinBoundaryReadout.a_periodic_bosonic_component_does_not_fix_the_fermionic_spatial_spin",
                WITTEN + ".PeriodicIndexData.setup_iff_explicit_spatial_spin_phases_and_quantum_obligations",
                WITTEN + ".PeriodicIndexData.finite_volume_setup_identifies_periodic_spatial_component_domains"],
            "WittenSpatialSpinResultMutant", open_namespaces=(WITTEN, WITTEN + ".SpatialSpinBoundaryReadout"),
            local_context="universe u v w\nvariable {Volume : Type u} {Regime : Type v} {Energy : Type w}\n")

    def test_witten_spectral_consolidation_derives_rather_than_supplies_cancellation(self) -> None:
        self.check_isolated_public_theorem_contracts(WITTEN,
            "tests/semantic_review/CheckWittenCanonicalIndex.lean", [
                WITTEN_SPECTRUM + ".a_convergent_trace_identifies_exactly_the_canonical_index",
                WITTEN + ".PeriodicIndexData.canonical_trace_setup_iff_positive_regulator_and_convergent_heat_weights",
                WITTEN + ".PeriodicIndexData.reported_index_trace_setup_iff_canonical_trace_and_matching_index",
                WITTEN + ".PeriodicIndexData.represented_periodic_setup_iff_boundary_and_convergent_heat_weights"],
            "WittenCanonicalIndexMutant", open_namespaces=(WITTEN, WITTEN + ".PeriodicIndexData"),
            local_context="noncomputable section\nuniverse u v w uLevel uHilbert\n"
                "variable {Volume : Type u} {Regime : Type v} {Energy : Type w} {Level : Type uLevel}\n")
        self.check_isolated_public_theorem_contracts(WITTEN,
            "tests/semantic_review/CheckWittenSpectralConsolidation.lean", [
                WITTEN + ".PeriodicIndexData.the_regulated_spectral_readout_derives_the_cancellation_principle",
                WITTEN + ".PeriodicIndexData.periodic_trace_setup_iff_explicit_spectrum_and_convergent_heat_weights",
                WITTEN_SPECTRUM + ".a_convergent_heat_trace_has_finite_energy_sublevels",
                WITTEN + ".PeriodicIndexData.represented_periodic_setup_iff_boundary_and_trace_identification",
                WITTEN + ".PeriodicIndexData.reported_count_trace_setup_iff_canonical_trace_and_matching_counts"],
            "WittenSpectralConsolidationMutant", open_namespaces=(WITTEN, WITTEN + ".PeriodicIndexData"),
            local_context="universe u v w uLevel uHilbert\nvariable {Volume : Type u} {Regime : Type v} {Energy : Type w}\n"
                "  {Level : Type uLevel}\n")

    def test_witten_spectral_definitions_reject_compiled_trace_and_representation_changes(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/WittenIndex1982.lean").read_text()
        index = LeanSourceIndex(source)
        spectral_names = ("Label", "energy", "parity", "pairWeight", "heatWeight", "gradedWeight", "heatTrace",
            "supertrace", "index", "PositivePairsAt", "FiniteEnergySublevelsAt", "HeatTraceDefinedAt",
            "AllPositiveBetaTracesDefinedAt", "BetaIndependentRegularizationAt", "normalizedThermalParity")
        projection = (source[:index.resolve(WITTEN + ".SpatialBoundaryCondition").start] +
            index.resolve(WITTEN + ".indexFromZeroEnergyCounts").visible +
            "\nnoncomputable section\nuniverse uLevel uHilbert\n" + index.resolve(WITTEN_SPECTRUM).visible +
            "\nnamespace PairedSpectralData\nvariable {Level : Type uLevel}\n" +
            "\n".join(index.resolve(WITTEN_SPECTRUM + "." + name).visible for name in spectral_names) +
            "\nend PairedSpectralData\nopen PhysicsLogic.Framework.SupersymmetricOperator\n" +
            index.resolve(WITTEN_REPRESENTATION).visible +
            "\nnamespace SpectralOperatorData\nvariable {Level : Type uLevel} {Hilbert : Type uHilbert}\n"
            "[NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert]\n"
            "{spectrum : PairedSpectralData Level}\n" +
            index.resolve(WITTEN_REPRESENTATION + ".RepresentsSpectrumAt").visible +
            "\nend SpectralOperatorData\nend\nend " + WITTEN + "\n")
        mutations = [(WITTEN_SPECTRUM + "." + name, old, new) for name, old, new in (
            ("energy", "| .inl _ => 0", "| .inl _ => 1"),
            ("parity", "| .inl (.inr _) => -1", "| .inl (.inr _) => 1"),
            ("parity", "| .inr (.inr _) => -1", "| .inr (.inr _) => 1"),
            ("pairWeight", "-beta *", "beta *"),
            ("heatWeight", "-beta *", "beta *"),
            ("gradedWeight", "data.parity state * ", ""),
            ("heatTrace", "∑' state, data.heatWeight beta state", "2 * ∑' state, data.heatWeight beta state"),
            ("supertrace", "∑' state, data.gradedWeight beta state", "(∑' state, data.gradedWeight beta state) / data.heatTrace beta"),
            ("index", "indexFromZeroEnergyCounts data.bosonicZeros data.fermionicZeros", "Int.ofNat data.bosonicZeros + Int.ofNat data.fermionicZeros"),
            ("PositivePairsAt", "0 < data.pairEnergy level", "0 ≤ data.pairEnergy level"),
            ("FiniteEnergySublevelsAt", "∀ cutoff : Real,", "∃ cutoff : Real,"),
            ("HeatTraceDefinedAt", "0 < beta", "True"),
            ("HeatTraceDefinedAt", "Summable (data.heatWeight beta)", "True"),
            ("AllPositiveBetaTracesDefinedAt", "∀ beta : Real,", "∃ beta : Real,"),
            ("BetaIndependentRegularizationAt", "data.AllPositiveBetaTracesDefinedAt ∧", "True ∧"),
            ("normalizedThermalParity", " / data.heatTrace beta", ""),
        )]
        mutations += [(WITTEN_REPRESENTATION + ".RepresentsSpectrumAt", old, new) for old, new in (
            ("spectrum.PositivePairsAt", "True"),
            ("data.operators.AlgebraAt", "True"),
            ("(∀ label, (data.state label : Hilbert) = data.basis label)", "True"),
            ("(∀ label, data.operators.HasEnergyAt (spectrum.energy label) (data.state label))", "True"),
            ("(spectrum.parity label : Complex) • data.state label", "-(spectrum.parity label : Complex) • data.state label"),
        )]
        self.check_literal_definition_projection(projection, WITTEN,
            "tests/semantic_review/CheckWittenSpectralDefinitions.lean", mutations, "WittenSpectralProjection")

    def test_charge_vacuum_definitions_reject_compiled_normalization_and_kernel_changes(self) -> None:
        module = "PhysicsLogic.Framework.SupersymmetricVacuumEnergy"
        source = (ROOT / "PhysicsLogic/Framework/SupersymmetricVacuumEnergy.lean").read_text()
        index = LeanSourceIndex(source)
        projection = source[:index.resolve(CHARGE_ENERGY + ".NonvacuousUnbrokenChargeVacuumAt").stop] + (
            "\nend ChargeEnergyData\nend\nend SupersymmetricOperator\nend PhysicsLogic.Framework\n")
        mutations = [(CHARGE_ENERGY + "." + name, old, new) for name, old, new in (
            ("hamiltonian", "(data.normalization : Complex) • ", ""),
            ("SymmetricChargesAt", "∀ charge,", "∃ charge,"),
            ("CommonKernelAt", "∀ charge,", "∃ charge,"),
            ("GroundStateAt", "data.energy state ≤ data.energy candidate", "data.energy candidate ≤ data.energy state"),
            ("HasSupersymmetricState", "∃ state,", "∀ state,"),
            ("NonvacuousUnbrokenChargeVacuumAt", "0 < data.normalization", "0 ≤ data.normalization"),
            ("NonvacuousUnbrokenChargeVacuumAt", "NormalizedAt state", "True"),
            ("NonvacuousUnbrokenChargeVacuumAt", "data.CommonKernelAt state", "True"),
        )]
        mutations.append(("PhysicsLogic.Framework.SupersymmetricOperator.NormalizedAt", "‖state‖ = 1", "state ≠ 0"))
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckChargeVacuumDefinitions.lean", mutations, "ChargeVacuumProjection")

    def test_witten_spectral_graph_exposes_trace_domain_and_complete_physical_specialization(self) -> None:
        report = extract_page(WITTEN_SPECTRAL_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 126)
        self.assertEqual(len(WITTEN_SPECTRAL_PAGE.exercises), 17)
        nodes = {node["name"]: node for node in report["nodes"]}
        self.assertEqual(report["primaryRoot"],
            WITTEN + ".PeriodicIndexData.actual_cartan_states_give_normalized_periodic_vacua_and_unbroken_limit")
        primary = set(report["roots"][0]["declarations"])
        endpoint = nodes[report["primaryRoot"]]["statement"]["explicitConclusion"]
        for clause in ("Fin colors", "Orthonormal", "NonvacuousUnbrokenChargeVacuumAt",
                "AttainedGroundEnergyAt", "infiniteVolumeGroundStateEnergyFor"):
            self.assertIn(clause, endpoint)
        self.assertRegex(endpoint, r"∀\s*\(?label\b")
        multiplicity = nodes[WITTEN_REPRESENTATION + ".index_magnitude_supplies_an_orthonormal_family_of_actual_vacua"]
        self.assertEqual([b["name"] for b in multiplicity["statement"]["binders"] if b["hypothesis"]],
            ["represented", "magnitude"])
        for clause in ("Fin count", "Orthonormal", "NonvacuousUnbrokenChargeVacuumAt"):
            self.assertIn(clause, multiplicity["explicitType"])
        self.assertIn(WITTEN_REPRESENTATION + ".index_magnitude_supplies_an_orthonormal_family_of_actual_vacua",
            report["roots"][0]["proofDeclarations"])
        self.assertNotIn(WITTEN + ".IndexSystem", primary)
        self.assertEqual([b["name"] for b in nodes[report["primaryRoot"]]["statement"]["binders"] if b["hypothesis"]],
            ["scope", "reduction", "gaugeData", "calculationData", "cartanFrame", "classification",
             "physicalTraceIdentification", "setup",
             "invariant", "connected", "represented", "groundEnergyIdentification", "convergence"])
        cartan = WITTEN + ".CartanFock"
        for suffix in ("State", "creator", "parity", "uOperator", "vOperator", "IsSUCartanFrame",
                "weylCartanMatrix", "weylOneParticle", "physicalSpace", "physicalGrading",
                "Coordinates", "translatedCoordinates", "weylCoordinates", "jointGaugeProfiles",
                "constantProfile", "constantGaugeProfiles", "constantGaugeGrading",
                "SymmetricCartanCubic", "cubicOperator", "SourceOperatorAlgebra"):
            self.assertIn(cartan + "." + suffix, primary)
        self.assertNotIn(cartan + ".SourceStateClassification", primary)
        self.assertNotIn(cartan + ".SourceNonzeroStateClassification", primary)
        for suffix in ("CartanZeroModeMonomial", "CartanZeroModeOperatorReadout",
                "CartanZeroModeOperatorReadout.RealizesSourceOperatorAlgebra"):
            self.assertNotIn(WITTEN + "." + suffix, primary)
        self.assertNotIn(WITTEN + ".PeriodicIndexData.PeriodicZeroModeIndexEvaluation", primary)
        self.assertNotIn(WITTEN + ".PeriodicIndexData.ZeroEnergyStateSetsGroundStateEnergy", primary)
        for suffix in ("PeriodicFiniteVolumeIndexSetup", "finiteSpectrumIsDiscrete",
                "positiveEnergyStatesAreBoseFermiPaired"):
            self.assertNotIn(WITTEN + ".PeriodicIndexData." + suffix, primary)
        self.assertNotIn(WITTEN_SPECTRUM + ".FiniteEnergySublevelsAt", primary)
        self.assertIn(WITTEN_SPECTRUM + ".PositivePairsAt", primary)
        setup_binder = next(b for b in nodes[report["primaryRoot"]]["statement"]["binders"] if b["name"] == "setup")
        for clause in ("∀", "SupersymmetricFiniteVolumeSetup", "regulator",
                "AllPositiveBetaTracesDefinedAt", "periodic volume"):
            self.assertIn(clause, setup_binder["type"])
        self.assertNotIn("gradedTraceDefinesIndex", setup_binder["type"])
        self.assertNotIn("supertrace", setup_binder["type"])
        for suffix in ("canonical_trace_setup_iff_positive_regulator_and_convergent_heat_weights",
                "represented_periodic_setup_iff_boundary_and_convergent_heat_weights"):
            self.assertIn(WITTEN + ".PeriodicIndexData." + suffix, report["roots"][0]["proofDeclarations"])
        equivalence = nodes[WITTEN + ".PeriodicIndexData.represented_periodic_setup_iff_boundary_and_trace_identification"]
        self.assertEqual([b["name"] for b in equivalence["statement"]["binders"] if b["hypothesis"]], ["represented"])
        self.assertIn("↔", equivalence["type"])
        sublevels = nodes[WITTEN_SPECTRUM + ".a_convergent_heat_trace_has_finite_energy_sublevels"]
        self.assertEqual([b["name"] for b in sublevels["statement"]["binders"] if b["hypothesis"]], ["defined"])
        ground_identification = WITTEN + ".PeriodicIndexData.PeriodicSpectralGroundEnergyIdentification"
        self.assertNotIn(ground_identification, primary)
        for clause in ("∀ (volume", "IsGLB", "Set.range", "regulatedSpectralReadout",
                "spectrum.energy", "groundStateEnergy", "system.periodic volume"):
            self.assertIn(clause, nodes[ground_identification]["body"])
        ground_readable = nodes[WITTEN + ".PeriodicIndexData.spectral_ground_energy_identification_iff_explicit_bounds"]
        self.assertFalse(any(b["hypothesis"] for b in ground_readable["statement"]["binders"]))
        for clause in ("∀ (volume", "∀ (label", "∀ (lower", "spectrum.energy", "groundStateEnergy"):
            self.assertIn(clause, ground_readable["type"])
        actual_infimum = WITTEN_REPRESENTATION + ".GroundEnergyInfimumAt"
        self.assertIn(actual_infimum, primary)
        for clause in ("IsGLB", "∃ state", "NormalizedAt", "energyData.energy", "value"):
            self.assertIn(clause, nodes[actual_infimum]["body"])
        self.assertIn("SpectralOperatorData.domain", nodes[actual_infimum]["explicitBody"])
        actual_readable = nodes[WITTEN_REPRESENTATION + ".ground_energy_infimum_iff_explicit_normalized_state_bounds"]
        self.assertFalse(any(b["hypothesis"] for b in actual_readable["statement"]["binders"]))
        for clause in ("∀ (state", "∀ (lower", "‖state‖ = 1", "energyData.energy"):
            self.assertIn(clause, actual_readable["type"])
        for suffix in ("RepresentsSpectrumAt", "domain", "basis", "state", "operators"):
            self.assertIn(WITTEN_REPRESENTATION + "." + suffix, primary)
        self.assertIn(CHARGE_ENERGY + ".NonvacuousUnbrokenChargeVacuumAt", primary)
        self.assertIn(CHARGE_ENERGY + ".AttainedGroundEnergyAt", primary)
        self.assertIn("LinearIndependent", nodes[cartan + ".SourceStateClassification"]["body"])
        self.assertIn("span", nodes[cartan + ".SourceStateClassification"]["body"])
        classification_binder = next(b for b in nodes[report["primaryRoot"]]["statement"]["binders"]
            if b["name"] == "classification")
        for clause in ("span", "Set.range", "candidate", "physicalSpace"):
            self.assertIn(clause, classification_binder["type"])
        self.assertNotIn("≠ 0", classification_binder["type"])
        for clause in ("candidate", "≠ 0", "span", "physicalSpace"):
            self.assertIn(clause, nodes[cartan + ".SourceNonzeroStateClassification"]["body"])
        equivalence_name = cartan + ".source_state_classification_iff_nonzero_candidates_and_complete_span"
        self.assertIn(equivalence_name, report["roots"][0]["proofDeclarations"])
        self.assertIn(cartan + ".source_operator_algebra_reduces_classification_to_complete_span",
            report["roots"][0]["proofDeclarations"])
        actual_algebra = nodes[cartan + ".SourceOperatorAlgebra"]["body"]
        for clause in ("∀", "∃", "firstSpins", "secondSpins", "coefficient", "uOperator", "vOperator",
                "SymmetricCartanCubic", "cubicOperator", "≠ 0"):
            self.assertIn(clause, actual_algebra)
        self.assertNotIn("support", actual_algebra)
        self.assertIn("= 0", nodes[cartan + ".a_nonzero_rank_one_v_component_can_have_zero_square"]["type"])
        independence = nodes[cartan + ".actual_candidates_are_independent_iff_each_is_nonzero"]
        self.assertFalse(any(b["hypothesis"] for b in independence["statement"]["binders"]))
        for clause in ("LinearIndependent", "candidate", "∀", "≠ 0"):
            self.assertIn(clause, independence["type"])
        self.assertNotIn("SourceStateClassification", independence["type"])
        scaling = nodes[cartan + ".spin_component_scaling_of_actual_candidate"]
        self.assertFalse(any(b["hypothesis"] for b in scaling["statement"]["binders"]))
        self.assertIn("scalar ^", scaling["type"])
        self.assertIn("mode.2 = 1", nodes[cartan + ".spinComponentScaling"]["body"])
        duplicate = nodes[cartan + ".ThreeColorDiagnostic.counting_the_same_nonzero_gauge_singlet_twice_does_not_give_two_states"]
        for clause in ("Fin 2", "vacuum 2", "physicalSpace", "¬LinearIndependent"):
            self.assertIn(clause, duplicate["type"])
        self.assertIn("Equiv.symm permutation", nodes[cartan + ".weylCartanMatrix"]["body"])
        self.assertIn("∀ (permutation : Equiv.Perm (Fin colors))", nodes[cartan + ".physicalSpace"]["body"])
        physical_trace = nodes[WITTEN + ".PeriodicIndexData.PhysicalCartanZeroModeTraceAt"]
        for clause in ("PeriodicWeakCouplingReduction", "PeriodicCartanGaugeConstraintData",
                "PeriodicZeroModeCalculationData", "IsSUCartanFrame", "constantGaugeGrading", "trace",
                "constantGaugeProfiles", "boxLength", "IsSUCartanPeriodBasis", "periodBasisInSUFrame", "rankIdentification"):
            self.assertIn(clause, physical_trace["body"])
        for name in (WITTEN + ".PeriodicIndexData.physical_cartan_trace_iff_fermionic_trace_identification",
                cartan + ".joint_constant_profile_trace_equals_the_fermionic_trace"):
            self.assertIn(name, report["roots"][0]["proofDeclarations"])
        for clause in ("translatedCoordinates", "weylCoordinates", "Equiv.symm permutation", "weyl"):
            self.assertIn(clause, nodes[cartan + ".jointGaugeProfiles"]["body"])
        self.assertIn(".range", nodes[cartan + ".constantGaugeProfiles"]["body"])
        self.assertNotIn("spatialVolume", [b["name"] for b in
            nodes[report["primaryRoot"]]["statement"]["binders"]])
        limit_name = WITTEN + ".PeriodicIndexData.CofinalPeriodicBoxGroundEnergyLimit"
        self.assertIn(limit_name, primary)
        for clause in ("NeBot", "Tendsto", "groundStateEnergy", "periodicSpatialVolume", "periodic"):
            self.assertIn(clause, nodes[limit_name]["body"])
        self.assertIn(WITTEN + ".PeriodicIndexData.periodicSpatialVolume", primary)
        box_volume = WITTEN + ".PeriodicCartanGaugeReadout.spatialVolume"
        self.assertIn(box_volume, primary)
        self.assertIn("boxLength ^ 3", nodes[box_volume]["body"])
        matching_limit = nodes[WITTEN + ".PeriodicIndexData.CofinalNormalizedPeriodicGroundEnergyLimit"]["body"]
        self.assertIn("spatialVolume = system.periodicSpatialVolume", matching_limit)
        consolidated = nodes[WITTEN + ".PeriodicIndexData.matched_energy_limit_iff_canonical_box_limit"]
        self.assertEqual([b["name"] for b in consolidated["statement"]["binders"] if b["hypothesis"]], ["setup"])
        canonical_readable = nodes[WITTEN + ".PeriodicIndexData.canonical_box_limit_iff_explicit_eventual_bounds"]
        for clause in ("boxLength ^ 3", "epsilon", "groundStateEnergy"):
            self.assertIn(clause, canonical_readable["type"])
        readable = nodes[WITTEN + ".PeriodicIndexData.cofinal_periodic_energy_limit_iff_explicit_eventual_bounds"]
        self.assertIn("↔", readable["type"])
        self.assertFalse(any(b["hypothesis"] for b in readable["statement"]["binders"]))
        spectral_name = WITTEN_REPRESENTATION + ".a_nonzero_convergent_supertrace_supplies_an_actual_normalizable_vacuum"
        spectral = set(next(root for root in report["roots"] if root["root"] == spectral_name)["declarations"])
        for context, fields in (
            (WITTEN_SPECTRUM, ["bosonicZeros", "fermionicZeros", "pairEnergy"]),
            (WITTEN_REPRESENTATION, ["domain", "basis", "state", "operators"]),
            (CHARGE_ENERGY, ["normalization", "charge"]),
        ):
            names = [context + "." + name for name in fields]
            self.assertEqual([field["name"] for field in nodes[context]["fields"]], names)
            self.assertTrue(set(names) <= spectral)
        self.assertEqual([b["name"] for b in nodes[spectral_name]["statement"]["binders"] if b["hypothesis"]],
                         ["represented", "defined", "nonzero"])
        for name in (WITTEN_REPRESENTATION + ".represents_spectrum_iff_explicit_basis_and_operators",
                     CHARGE_ENERGY + ".nonvacuous_charge_vacuum_iff_positive_symmetric_normalized_kernel"):
            self.assertIn("↔", nodes[name]["type"])
            self.assertFalse(any(b["hypothesis"] for b in nodes[name]["statement"]["binders"]))
        full = next(root for root in report["roots"] if root["root"].endswith(".four_charge_source_index_establishes_a_full_supersymmetric_vacuum"))
        for name in ("IndexSystem", "JointEnergyMomentumData", "RestSectorData", "NOneRestChargeFamily",
                     "IndexSystem.SelectedRegulatedSpectralIndexAt", "FiniteVolumeRotationData"):
            self.assertIn(WITTEN + "." + name, full["declarations"])
        self.assertEqual(len(nodes[WITTEN + ".IndexSystem"]["fields"]), 37)
        self.assertEqual(nodes[WITTEN + ".IndexSystem"]["fields"][0]["subobject"],
            WITTEN + ".PeriodicIndexData")
        self.assertEqual(len(nodes[WITTEN + ".PeriodicIndexData"]["fields"]), 21)
        modes = WITTEN + ".PeriodicModes"
        self.assertEqual([field["name"] for field in nodes[modes + ".Spectrum"]["fields"]],
            [modes + ".Spectrum." + name for name in (
                "periodBasis", "squaredCoupling", "relativeTolerance", "discarded", "cartanEnergy")])
        core_fields = [field["name"] for field in nodes[WITTEN + ".PeriodicIndexData"]["fields"]]
        index_view = WITTEN + ".PeriodicIndexData.index"
        self.assertNotIn(index_view, core_fields)
        self.assertEqual(nodes[index_view]["kind"], "definition")
        self.assertIn("regulatedSpectralReadout regime", nodes[index_view]["body"])
        self.assertIn("spectrum.index", nodes[index_view]["body"])
        index_report = nodes[WITTEN + ".PeriodicIndexData.reported_index_trace_setup_iff_canonical_trace_and_matching_index"]
        for clause in ("reported", "index regime", "AllPositiveBetaTracesDefinedAt", "supertrace", "↔"):
            self.assertIn(clause, index_report["type"])
        gauge = cartan + ".GaugeActionReadout"
        self.assertIn(WITTEN + ".PeriodicIndexData.cartanGaugeActionReadout", core_fields)
        for suffix in ("periodicGaugeShiftsIdentifyCartanCoordinates", "cartanZeroModesArePeriodicVariables",
                "weylTransformationsAreIdentityConnectedGaugeTransformations",
                "gaussLawRequiresIdentityConnectedGaugeInvariance", "physicalStatesAreWeylInvariant"):
            name = WITTEN + ".PeriodicIndexData." + suffix
            self.assertNotIn(name, core_fields)
            self.assertEqual(nodes[name]["kind"], "definition")
        self.assertEqual([field["name"] for field in nodes[gauge]["fields"]],
            [gauge + "." + name for name in ("Gauge", "gaugeGroup", "gaugeTopology", "QuantumState",
                "quantumAddGroup", "quantumModule", "action", "physicalStates", "cartanProfile",
                "periodicShift", "weylRepresentative")])
        for field in nodes[gauge]["fields"]:
            self.assertIn(field["name"], primary)
        for clause in ("Joined", "physicalStates", "action", "transformation"):
            self.assertIn(clause, nodes[gauge + ".GaussLawAt"]["body"])
        for clause in ("cartanProfile", "weylRepresentative", "weylCoordinates", "Equiv.symm", "weyl"):
            self.assertIn(clause, nodes[gauge + ".WeylCartanCovarianceAt"]["body"])
        for name in (gauge + ".gauss_law_and_cartan_covariance_derive_the_joint_profile_constraint",
                WITTEN + ".PeriodicIndexData.gauge_data_and_covariance_derive_joint_cartan_profiles"):
            self.assertIn(name, report["roots"][0]["proofDeclarations"])
        gauge_data = nodes[WITTEN + ".PeriodicIndexData.PeriodicCartanGaugeConstraintData"]["body"]
        self.assertNotIn("cartanZeroModesArePeriodicVariables", gauge_data)
        self.assertNotIn("physicalStatesAreWeylInvariant", gauge_data)
        self.assertIn("WeylCartanCovarianceAt", physical_trace["body"])
        self.assertIn("jointGaugeProfiles", physical_trace["body"])
        diagnostic = nodes[cartan + ".ThreeColorDiagnostic.nonzero_gauss_invariant_states_do_not_supply_cartan_covariance"]
        for clause in ("GaussLawAt", "PeriodicShiftsAt", "WeylInvariantPhysicalStatesAt",
                "≠ 0", "¬", "WeylCartanCovarianceAt"):
            self.assertIn(clause, diagnostic["type"])
        bosonic_count = WITTEN + ".PeriodicIndexData.bosonicZeroModeGroundStateCount"
        self.assertNotIn(bosonic_count, core_fields)
        self.assertNotIn(WITTEN + ".PeriodicIndexData.cartanZeroModeOperatorReadout", core_fields)
        self.assertEqual(nodes[bosonic_count]["kind"], "definition")
        self.assertIn("periodicModeSpectrum regime", nodes[bosonic_count]["body"])
        self.assertIn("bosonicZeroModeCount", nodes[bosonic_count]["body"])
        mode_count = WITTEN + ".PeriodicModes.Spectrum.bosonicZeroModeCount"
        for clause in ("Nat.card", "cartanEnergy wave = 0"):
            self.assertIn(clause, nodes[mode_count]["body"])
        self.assertIn("Spectrum rank", nodes[mode_count]["type"])
        self.assertIn("CartanWave rank", nodes[modes + ".Spectrum.cartanEnergy"]["type"])
        self.assertIn(modes + ".CartanWave", primary)
        fermionic_data = WITTEN + ".PeriodicIndexData.PeriodicZeroModeFermionicData"
        self.assertIn(fermionic_data, primary)
        self.assertNotIn("bosonicZeroModeGroundStateCount", nodes[fermionic_data]["body"])
        self.assertNotIn("invariantPairTower", nodes[fermionic_data]["body"])
        tower_view = WITTEN + ".PeriodicIndexData.invariantPairTower"
        self.assertNotIn(tower_view, core_fields)
        self.assertEqual(nodes[tower_view]["kind"], "definition")
        self.assertIn("Fintype.card", nodes[tower_view]["body"])
        self.assertIn("Fin (system.suRank colors + 1)", nodes[tower_view]["body"])
        matching_count = nodes[WITTEN + ".PeriodicIndexData.source_count_equation_fixes_any_tower_readout"]
        self.assertIn("↔", matching_count["type"])
        self.assertFalse(any(b["hypothesis"] for b in matching_count["statement"]["binders"]))
        physical_dimension = nodes[WITTEN + ".PeriodicIndexData.classified_physical_dimension_agrees_with_the_candidate_count"]
        self.assertIn("Module.finrank", physical_dimension["type"])
        self.assertEqual([b["name"] for b in physical_dimension["statement"]["binders"] if b["hypothesis"]],
            ["classification"])
        self.assertIn("SourceStateClassification", physical_dimension["type"])
        calculation_binder = next(b for b in nodes[report["primaryRoot"]]["statement"]["binders"] if b["name"] == "calculationData")
        self.assertIn("PeriodicZeroModeFermionicData", calculation_binder["type"])
        derived_count = WITTEN + ".PeriodicIndexData.periodic_reduction_derives_the_bosonic_zero_mode_count"
        self.assertIn(derived_count, report["roots"][0]["proofDeclarations"])
        spin = WITTEN + ".SpatialSpinBoundaryReadout"
        self.assertIn(WITTEN + ".PeriodicIndexData.spatialSpinBoundaryReadout", core_fields)
        self.assertIn(spin + ".PeriodicSpatialSpinsAt", primary)
        self.assertEqual([field["name"] for field in nodes[spin]["fields"]],
            [spin + ".bosonicPhase", spin + ".fermionicPhase"])
        for clause in ("bosonsAndFermionsShareBoundaryCondition", "boundaryConditionPreservesSupersymmetry",
                "spatialSpinBoundaryReadout regime", "PeriodicSpatialSpinsAt"):
            self.assertIn(clause, nodes[WITTEN + ".PeriodicIndexData.SupersymmetricFiniteVolumeSetup"]["body"])
        self.assertIn("Pi.single axis length", nodes[spin + ".translatedCoordinate"]["body"])
        self.assertNotIn("gaugePeriod", nodes[spin + ".translatedCoordinate"]["body"])
        spatial_readable = nodes[WITTEN + ".PeriodicIndexData.setup_iff_explicit_spatial_spin_phases_and_quantum_obligations"]
        for clause in ("∀ (axis : Fin 3)", "bosonicPhase axis = 1", "fermionicPhase axis = 1",
                "boundaryConditionPreservesSupersymmetry", "boxLength"):
            self.assertIn(clause, spatial_readable["type"])
        diagnostic = nodes[spin + ".a_periodic_bosonic_component_does_not_fix_the_fermionic_spatial_spin"]
        self.assertIn("antiperiodicComponent 0 ≠ 0", diagnostic["type"])
        self.assertIn("Complex.exp", nodes[spin + ".antiperiodicComponent"]["body"])
        readout = WITTEN + ".RegulatedSpectralReadout"
        self.assertEqual([field["name"] for field in nodes[readout]["fields"]],
            [readout + "." + name for name in ("Level", "spectrum", "regulator")])
        self.assertIn(WITTEN + ".PeriodicIndexData.regulatedSpectralReadout", core_fields)
        for name, count in (("zeroEnergyBosons", "bosonicZeros"), ("zeroEnergyFermions", "fermionicZeros")):
            full_name = WITTEN + ".PeriodicIndexData." + name
            self.assertNotIn(full_name, core_fields)
            self.assertEqual(nodes[full_name]["kind"], "definition")
            self.assertIn("regulatedSpectralReadout regime", nodes[full_name]["body"])
            self.assertIn("spectrum." + count, nodes[full_name]["body"])
            self.assertNotIn(full_name, primary)
        for suffix in ("finiteSpatialVolume", "finiteSpectrumIsDiscrete", "gradedTraceDefinesIndex",
                "heatKernelRegularizationIsBetaIndependent", "positiveEnergyStatesAreBoseFermiPaired"):
            self.assertNotIn(WITTEN + ".PeriodicIndexData." + suffix, core_fields)
            self.assertEqual(nodes[WITTEN + ".PeriodicIndexData." + suffix]["kind"], "definition")
        matching = nodes[WITTEN + ".PeriodicIndexData.gradedTraceDefinesIndex"]["body"]
        for clause in ("supertrace", "regulator", "AllPositiveBetaTracesDefinedAt"):
            self.assertIn(clause, matching)
        for clause in ("zeroEnergyBosons", "zeroEnergyFermions", "bosonicZeros", "fermionicZeros"):
            self.assertNotIn(clause, matching)
        count_comparison = nodes[WITTEN + ".PeriodicIndexData.reported_count_trace_setup_iff_canonical_trace_and_matching_counts"]
        self.assertFalse(any(b["hypothesis"] for b in count_comparison["statement"]["binders"]))
        for clause in ("reportedBosons", "reportedFermions", "bosonicZeros", "fermionicZeros",
                "gradedTraceDefinesIndex", "AllPositiveBetaTracesDefinedAt", "↔"):
            self.assertIn(clause, count_comparison["type"])
        self.assertNotIn("PositiveEnergyCancellationPrinciple",
            nodes[report["primaryRoot"]]["type"])
        self.assertIn(WITTEN + ".PeriodicIndexData.largeFieldDeformationReadout", core_fields)
        self.assertNotIn(WITTEN + ".PeriodicIndexData.deformationPreservesLargeFieldAsymptotics", core_fields)
        self.assertEqual(nodes[WITTEN + ".PeriodicIndexData.deformationHasSourceLargeFieldOrderControl"]["kind"], "definition")
        large_field = WITTEN + ".LargeFieldDeformation.Readout"
        self.assertEqual([field["name"] for field in nodes[large_field]["fields"]],
            [large_field + "." + name for name in ("Configuration", "fieldSize", "energy", "path")])
        for suffix in ("selectedPath", "SharedLargeFieldDomain", "SourcePathAt", "HasSourceLargeFieldOrderBound", "ControlledPathAt"):
            self.assertIn(large_field + "." + suffix, primary)
        for suffix in ("Parameter", "ParameterPath", "reverseParameter", "reversePath"):
            self.assertIn(WITTEN + ".LargeFieldDeformation." + suffix, primary)
        for clause in ("coefficient", "offset", "radius", "source", "target", "parameter", "fieldSize", "energy"):
            self.assertIn(clause, nodes[large_field + ".HasSourceLargeFieldOrderBound"]["body"])
        admissible = nodes[WITTEN + ".PeriodicIndexData.AdmissibleDeformation"]["body"]
        for clause in ("deformationPreservesSupersymmetry", "deformationHasSourceLargeFieldOrderControl",
                "deformationExcludesStatesEnteringFromInfinity"):
            self.assertIn(clause, admissible)
        self.assertEqual(admissible.count("deformationExcludesStatesEnteringFromInfinity"), 2)
        self.assertIn("reversePath", admissible)
        self.assertNotIn(WITTEN + ".PeriodicIndexData.flatConnectionsAreCommutingCartanConstants", core_fields)
        self.assertEqual(nodes[WITTEN + ".PeriodicIndexData.flatConnectionsAreCommutingCartanConstants"]["kind"], "definition")
        connections = WITTEN + ".PeriodicConnections"
        for suffix in ("Connection", "curvature", "IsFlat", "IsPeriodicSUField", "IsPeriodicSUGauge",
                "gaugeTransform", "cartanConnection", "FlatConnectionsHavePeriodicCartanRepresentatives"):
            self.assertIn(connections + "." + suffix, primary)
        self.assertIn(WITTEN + ".PeriodicIndexData.periodicModeSpectrum", core_fields)
        for suffix in ("weakCoupling", "nonzeroMomentumModesHaveScaleOneOverL", "zeroModesHaveScaleGSquaredOverL"):
            self.assertNotIn(WITTEN + ".PeriodicIndexData." + suffix, core_fields)
            self.assertEqual(nodes[WITTEN + ".PeriodicIndexData." + suffix]["kind"], "definition")
        self.assertIn("Nonempty", nodes[modes + ".Spectrum.HasDiscardedMomentumGap"]["body"])
        self.assertIn("nonzeroMomentumThreshold", nodes[modes + ".Spectrum.HasDiscardedMomentumGap"]["body"])
        self.assertIn("cartanEnergy", nodes[modes + ".Spectrum.RealizesPrintedCartanHamiltonian"]["body"])
        self.assertIn("periodBasis.det ≠ 0", nodes[modes + ".Spectrum.RealizesPrintedCartanHamiltonian"]["body"])
        self.assertIn("basis.transpose⁻¹", nodes[modes + ".cartanMomentum"]["body"])
        lattice = nodes[modes + ".IsSUCartanPeriodBasis"]["body"]
        for clause in ("∀ (coordinates", "∀ (entry", "∃ integer", "↔", "basis.mulVec"):
            self.assertIn(clause, lattice)
        same_box = nodes[WITTEN + ".PeriodicIndexData.PeriodicLowEnergyQuantization"]["body"]
        self.assertIn("source", same_box)
        self.assertIn("target", same_box)
        self.assertIn("boxLength", same_box)
        self.assertIn("periodicModeSpectrum source", same_box)
        self.assertIn("periodicModeSpectrum target", same_box)
        self.assertIn("cartanEnergy", same_box)
        self.assertNotIn(WITTEN + ".PeriodicIndexData.suRank",
            [field["name"] for field in nodes[WITTEN + ".PeriodicIndexData"]["fields"]])
        self.assertEqual(nodes[WITTEN + ".PeriodicIndexData.suRank"]["kind"], "definition")
        self.assertIn("colors - 1", nodes[WITTEN + ".PeriodicIndexData.suRank"]["body"])
        tower = WITTEN + ".InvariantPairTower"
        self.assertEqual([field["name"] for field in nodes[tower]["fields"]],
            [tower + ".stateCount"])
        for suffix in ("pairCreationNextLevel", "fermionNumberAt", "chiralChargeAt"):
            self.assertEqual(nodes[tower + "." + suffix]["kind"], "definition")
        self.assertIn("2 * level", nodes[tower + ".fermionNumberAt"]["body"])
        source_tower = nodes[tower + ".RealizesCartanPairPowers"]["body"]
        self.assertIn("stateCount = rank + 1", source_tower)
        self.assertNotIn("chiralChargeAt", source_tower)
        self.assertIn("fermionNumberAt", nodes[tower + ".chiralChargeAt"]["body"])
        self.assertNotIn("fermionNumberAt", source_tower)
        self.assertNotIn("pairCreationNextLevel", source_tower)
        self.assertIn("state ≠ 0", nodes[cartan + ".HasCreationNumber"]["body"])
        self.assertIn("numberPhase", nodes[cartan + ".HasCreationNumber"]["body"])
        comparison = nodes[tower + ".legacy_readouts_satisfy_the_source_iff_they_match_the_derived_readouts"]
        self.assertIn("↔", comparison["type"])
        self.assertFalse(any(b["hypothesis"] for b in comparison["statement"]["binders"]))
        periodic = next(root for root in report["roots"] if root["root"].endswith(
            ".IndexSystem.no_dynamical_supersymmetry_breaking_from_zero_mode_route"))
        for name in ("IndexSystem", "InvariantPairTower", "PseudoInvariantMultiplet",
                     "IndexSystem.PeriodicZeroModeIndexEvaluation", "IndexSystem.PeriodicZeroEnergyLimitPrinciple"):
            self.assertIn(WITTEN + "." + name, periodic["declarations"])
        endpoint = nodes[periodic["root"]]
        self.assertEqual([b["name"] for b in endpoint["statement"]["binders"] if b["hypothesis"]],
            ["scope", "reduction", "gaugeData", "calculationData", "evaluation", "cancellation", "setup",
             "invariant", "connected", "zeroStateSetsEnergy", "largeVolume"])
        self.assertIn("PeriodicIndexData.PeriodicZeroModeIndexEvaluation",
            nodes[WITTEN + ".IndexSystem.PeriodicZeroModeIndexEvaluation"]["explicitBody"])
        core = next(root for root in report["roots"] if root["root"].endswith(
            ".PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_zero_mode_route"))
        self.assertNotIn(WITTEN + ".IndexSystem", core["declarations"])
        for field in nodes[WITTEN + ".PeriodicIndexData"]["fields"]:
            self.assertIn(field["name"], core["declarations"])
        self.assertLess(len(core["declarations"]), len(periodic["declarations"]))
        self.assertEqual([b["name"] for b in nodes[core["root"]]["statement"]["binders"] if b["hypothesis"]],
            ["scope", "reduction", "gaugeData", "calculationData", "evaluation", "cancellation", "setup",
             "invariant", "connected", "zeroStateSetsEnergy", "largeVolume"])
        self.assertIn("Finset.range", nodes[WITTEN + ".PeriodicIndexData.PeriodicZeroModeIndexEvaluation"]["explicitBody"])
        for suffix in ("TwistedGaugeOrbitReadout", "OrdinaryElectricFluxSector", "TwistedElectricFluxSector"):
            self.assertNotIn(WITTEN + "." + suffix, core["declarations"])
        rank_one = next(root for root in report["roots"] if root["root"].endswith(
            ".PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_rank_one_projector"))
        self.assertNotIn(WITTEN + ".IndexSystem", rank_one["declarations"])
        self.assertIn(WITTEN + ".RankOneCartan.projectedSupertrace", rank_one["declarations"])
        self.assertEqual([b["name"] for b in nodes[rank_one["root"]]["statement"]["binders"] if b["hypothesis"]],
            ["scope", "reduction", "gaugeData", "calculationData", "physicalTraceIdentification",
             "cancellation", "setup", "invariant", "connected", "zeroStateSetsEnergy", "largeVolume"])
        self.assertIn("profile (-coordinates)", nodes[WITTEN + ".RankOneCartan.WeylInvariantAt"]["body"])
        self.assertIn("Fin 3", nodes[WITTEN + ".RankOneCartan.CartanCoordinates"]["body"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertTrue("The primary scope is the complete ordinary periodic SU(N) argument" in
            render(prepared, WITTEN_SPECTRAL_PAGE), "The complete general-N scope notice is missing")
        html = render(prepared, WITTEN_SPECTRAL_PAGE)
        self.assertIn('<details id="review-scope">', html)
        self.assertIn('<details id="review-navigation">', html)
        self.assertLess(html.index('id="specification-view"'), html.index('<section id="detail"'))
        self.assertLess(html.index('<section id="detail"'), html.index('<section id="diagram"'))

    def test_bethe_intensity_results_reject_weakened_identifiability_and_error_bounds(self) -> None:
        page = replace(BETHE_RANGE_PAGE, module=BETHE_INTENSITY,
            contract="tests/semantic_review/CheckBetheIntensityResults.lean", build_modules=(BETHE_INTENSITY,))
        targets = [BETHE_INTENSITY + "." + name for name in (
            "intensity_constraints_were_already_supported_by_signed_records",
            "the_negative_sign_makes_signed_and_squared_constraints_equivalent",
            "the_restricted_intensity_record_determines_the_triplet",
            "same_intensity_records_determine_both_lengths_with_the_coherent_sign",
            "selected_intensity_and_binding_residual_control_the_inferred_range",
            "Countermodels.squared_data_do_not_determine_a_triplet_on_the_channel_sign_branch",
            "Countermodels.choosing_the_negative_decoder_is_not_evidence_for_the_negative_sign",
            "Countermodels.equal_squared_data_and_binding_momentum_can_give_different_positive_ranges")]
        self.check_independent_contracts(page, include_primary=False, targets=targets,
            module_alias="BetheIntensityResultMutant")

    def test_bethe_binding_results_reject_weakened_fixed_constant_and_sign_conclusions(self) -> None:
        page = replace(BETHE_RANGE_PAGE, module=BETHE_BINDING,
            contract="tests/semantic_review/CheckBetheBindingResults.lean", build_modules=(BETHE_BINDING,))
        targets = [BETHE_BINDING + "." + name for name in (
            "the_same_mass_and_hbar_give_the_normalized_binding_invariant",
            "a_local_fixed_mass_binding_law_requires_negative_radius_slope",
            "the_printed_radius_does_not_preserve_the_binding_law_to_first_order",
            "the_printed_and_kinematic_radius_profiles_agree_at_baseline_but_have_opposite_slopes",
            "the_nominal_range_response_distinguishes_the_two_radius_signs")]
        self.check_independent_contracts(page, include_primary=False, targets=targets,
            module_alias="BetheBindingResultMutant")

    def test_bethe_paper_join_rejects_weakened_physical_range_bound(self) -> None:
        self.check_independent_contracts(BETHE_RANGE_PAGE, include_primary=False,
            targets=[BETHE_FRAMEWORK + ".equation_nineteen_and_signed_intensity_bound_the_triplet_range_error"],
            module_alias="BetheRangeIntegrationMutant")

    def test_bethe_intensity_definitions_reject_compiled_record_and_sign_changes(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/Bethe1949/IntensityExtraction.lean").read_text()
        index = LeanSourceIndex(source)
        projection = source[:index.resolve(BETHE_INTENSITY +
            ".the_squared_readout_is_four_times_the_amplitude_squared").start] + "\nend\nend " + BETHE_INTENSITY + "\n"
        mutations = [(BETHE_INTENSITY + "." + name, old, new) for name, old, new in (
            ("parahydrogenIntensity", "3 * lengths.triplet", "1 * lengths.triplet"),
            ("parahydrogenIntensity", "^ 2", "^ 1"),
            ("intensityRecords", "records.mapRecords",
                "({ records with admissible := fun l : Lengths => 0 < l.triplet }).mapRecords"),
            ("intensityRecords", "record.1", "record.2"),
            ("intensityRecords", "4 * record.2 ^ 2", "record.2 ^ 2"),
            ("intensityRecords", "record.2 ^ 2", "record.2"),
            ("intensityRecords", "records.mapRecords",
                "({ records with valueAt := Lengths.singlet }).mapRecords"),
            ("negativeAmplitudeRecords", "coherentAmplitude lengths ≤ 0", "coherentAmplitude lengths ≥ 0"),
            ("negativeAmplitudeRecords", "coherentAmplitude lengths ≤ 0", "True"),
            ("negativeAmplitudeRecords", "{ intensityRecords with", "{ intensityRecords with\n    valueAt := Lengths.singlet"),
            ("negativeBranchTriplet", "-Real.sqrt", "Real.sqrt"),
            ("negativeBranchTriplet", "/ 2", "/ 1"),
        )]
        self.check_literal_definition_projection(projection, BETHE_INTENSITY,
            BETHE_RANGE_PAGE.definition_contract, mutations, "BetheIntensityDefinitionMutant")

    def test_bethe_binding_definitions_reject_compiled_source_and_invariant_changes(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/Bethe1949/BindingSensitivity.lean").read_text()
        index = LeanSourceIndex(source)
        names = ("printedRadius", "kinematicRadius", "normalizedBindingInvariant", "printedTripletRange")
        projection = (source[:index.resolve(BETHE_BINDING + ".printedRadius").start] +
            "\n".join(index.resolve(BETHE_BINDING + "." + name).visible for name in names) +
            "\nend\nend " + BETHE_BINDING + "\n")
        mutations = [(BETHE_BINDING + "." + name, old, new) for name, old, new in (
            ("printedRadius", "1 + change / 2", "1 - change / 2"),
            ("kinematicRadius", "baseline /", "baseline *"),
            ("kinematicRadius", "1 + change", "1 - change"),
            ("normalizedBindingInvariant", "(1 + change) * ", ""),
            ("normalizedBindingInvariant", "^ 2", "^ 1"),
            ("printedTripletRange", "+ 27 / 10", "- 27 / 10"),
            ("printedTripletRange", "+ 5 *", "+ 6 *"),
            ("printedTripletRange", "- 3 / 2", "+ 3 / 2"),
        )]
        self.check_literal_definition_projection(projection, BETHE_BINDING,
            BETHE_RANGE_PAGE.definition_contract, mutations, "BetheBindingDefinitionMutant")

    def test_bethe_graph_exposes_signed_records_range_replacement_and_fixed_constants(self) -> None:
        report = extract_page(BETHE_RANGE_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 17)
        self.assertEqual(len(BETHE_RANGE_PAGE.exercises), 8)
        nodes = {node["name"]: node for node in report["nodes"]}
        primary = set(report["roots"][0]["declarations"])
        self.assertNotIn(BETHE_FRAMEWORK, primary)
        self.assertEqual([b["name"] for b in nodes[BETHE_RANGE_PAGE.primary]["statement"]["binders"] if b["hypothesis"]],
            ["branch", "negative", "bindingPositive", "controlled"])
        self.assertTrue({BJ_THRESHOLD + ".Lengths", BJ_THRESHOLD + ".crossSection",
            BJ_THRESHOLD + ".PhysicalSignBranch", BJ_THRESHOLD + ".coherentAmplitude",
            BETHE_INTENSITY + ".negativeBranchTriplet"} <= primary)
        self.assertEqual([f["name"] for f in nodes[BJ_THRESHOLD + ".Lengths"]["fields"]],
            [BJ_THRESHOLD + ".Lengths.triplet", BJ_THRESHOLD + ".Lengths.singlet"])
        full = next(r for r in report["roots"] if r["root"].startswith(BETHE_FRAMEWORK + "."))
        for name in (BETHE_FRAMEWORK, BETHE_FRAMEWORK + ".energyDependentRangeValue",
                     BETHE_FRAMEWORK + ".BoundStateRadialComparisonAt", BETHE_FRAMEWORK + ".deuteronBoundStateAt"):
            self.assertIn(name, full["declarations"])
        self.assertEqual([b["name"] for b in nodes[full["root"]]["statement"]["binders"] if b["hypothesis"]],
            ["branch", "negative", "lengthIdentification", "radial", "relation", "replacement"])
        for name in ("printedRadius", "kinematicRadius", "normalizedBindingInvariant", "printedTripletRange"):
            self.assertIn(BETHE_BINDING + "." + name, nodes)
        intensity = nodes[BETHE_INTENSITY + ".intensityRecords"]
        self.assertIn("mapRecords", intensity["body"])
        self.assertIn("4 * record.2 ^ 2", intensity["body"])
        self.assertNotIn("admissible :=", intensity["body"])
        self.assertNotIn("valueAt :=", intensity["body"])
        readback = nodes[BETHE_INTENSITY + ".processed_intensity_records_retain_the_original_physical_description"]
        self.assertFalse(any(b["hypothesis"] for b in readback["statement"]["binders"]))
        for fragment in ("PhysicalSignBranch", "parahydrogenIntensity", "Lengths.triplet"):
            self.assertIn(fragment, readback["type"])
        weaker = nodes[BETHE_INTENSITY + ".intensity_constraints_were_already_supported_by_signed_records"]
        self.assertEqual([b["name"] for b in weaker["statement"]["binders"] if b["hypothesis"]],
                         ["branch", "constrained"])
        self.assertIn(RECORD_ACCESS + ".record_processing_cannot_strengthen_realized_constraints", weaker["proofReferences"])
        equivalent = nodes[BETHE_INTENSITY + ".the_negative_sign_makes_signed_and_squared_constraints_equivalent"]
        self.assertEqual([b["name"] for b in equivalent["statement"]["binders"] if b["hypothesis"]], ["negative"])
        self.assertIn("↔", equivalent["type"])
        self.assertIn("records.admissible alternative ∧", equivalent["type"])
        self.assertIn("coherentAmplitude alternative ≤ 0", equivalent["type"])
        self.assertIn(RECORD_ACCESS + ".record_constraints_iff_of_record_fiber_reflection", equivalent["proofReferences"])
        for selected in report["roots"]:
            if selected["root"].startswith(BETHE_INTENSITY + ".") and "intensityRecords" in nodes[selected["root"]]["type"]:
                self.assertIn(RECORD_ACCESS + ".mapRecords", selected["declarations"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(n["review"]["status"] == "pending" for n in prepared["nodes"]))
        html = render(prepared, BETHE_RANGE_PAGE)
        self.assertIn("not nuclear potentials", html)
        self.assertIn("not silently corrected", html)

    def test_determination_definitions_reject_compiled_scope_and_direction_changes(self) -> None:
        module = "PhysicsLogic.Philosophy.Determination"
        source = (ROOT / "PhysicsLogic/Philosophy/Determination.lean").read_text()
        index = LeanSourceIndex(source)
        exact = module + ".DeterminationContext"
        qualified = module + ".EquivalenceQualifiedDeterminationContext"
        projection = (source[:index.resolve(module + ".reduced_determination_has_admissible_full_description").start]
            + source[index.resolve(qualified).start:index.resolve(qualified + ".classification_law_implies_equivalence_laws").start]
            + "\nend EquivalenceQualifiedDeterminationContext\n"
            + index.resolve(exact + ".toEqualityQualifiedContext").visible
            + "\nend " + module + "\n")
        self.assertEqual(len([item for item in LeanSourceIndex(projection).declarations
            if item.kind in {"structure", "def"}]), 13)
        mutations = [
            (exact + ".AdmissibleDomainInhabitedAt", "∃ full,", "∀ full,"),
            (exact + ".ReducedInjectiveOnAdmissibleAt", "context.admissible right condition →", "context.admissible left condition →"),
            (exact + ".ReducedDeterminesFullAt", "context.AdmissibleDomainInhabitedAt condition ∧", "context.AdmissibleDomainInhabitedAt condition ∨"),
            (qualified + ".AdmissibleDomainInhabitedAt", "∃ full,", "∀ full,"),
            (qualified + ".EquivalenceLawsAt", "context.equivalent right left condition", "context.equivalent left right condition"),
            (qualified + ".EquivalenceLawsAt", "context.equivalent first third condition", "context.equivalent first second condition"),
            (qualified + ".ReducedDeterminationLawUpToAt", "context.reduce left = context.reduce right →\n          context.equivalent left right condition",
                "context.equivalent left right condition → context.reduce left = context.reduce right"),
            (qualified + ".EquivalentDescriptionsHaveSameReductionAt", "context.equivalent left right condition →\n          context.reduce left = context.reduce right",
                "context.reduce left = context.reduce right → context.equivalent left right condition"),
            (qualified + ".ReducedClassificationLawUpToAt", "↔", "→"),
            (qualified + ".ReducedClassificationLawUpToAt", "context.admissible right condition →", "context.admissible left condition →"),
            (qualified + ".ReducedDeterminesFullUpToAt", "context.EquivalenceLawsAt condition ∧", "True ∧"),
            (qualified + ".ReducedClassifiesFullUpToAt", "context.AdmissibleDomainInhabitedAt condition ∧", "True ∧"),
            (qualified + ".ReducedClassifiesFullUpToAt", "context.ReducedClassificationLawUpToAt condition", "context.ReducedDeterminationLawUpToAt condition"),
            (exact + ".toEqualityQualifiedContext", "left = right", "context.reduce left = context.reduce right"),
        ]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckDeterminationDefinitions.lean", mutations, "DeterminationDefinitionMutant")

    def test_classification_results_reject_lost_equivalence_and_scope_boundaries(self) -> None:
        module = "PhysicsLogic.Philosophy.Determination"
        page = replace(GUTH_PAGE, module=module, directory=".",
            contract="tests/semantic_review/CheckClassificationResults.lean", build_modules=(module,))
        targets = [module + ".EquivalenceQualifiedDeterminationContext.classification_iff_inhabited_equivalence_and_reduction_law",
            module + ".Countermodels.empty_equivalence_domain_makes_classification_law_vacuous",
            module + ".Countermodels.determination_without_equivalence_soundness_does_not_classify",
            module + ".Countermodels.determination_up_to_equivalence_does_not_imply_exact_identity"]
        self.check_independent_contracts(page, include_primary=False, targets=targets,
            module_alias="ClassificationResultMutant")

    def test_probability_support_definitions_reject_compiled_changes(self) -> None:
        module = "PhysicsLogic.Philosophy.Probability"
        source = (ROOT / "PhysicsLogic/Philosophy/Probability.lean").read_text()
        index = LeanSourceIndex(source)
        declarations = [item for item in index.declarations
            if item.kind in {"structure", "def"} and ".Countermodels." not in item.name]
        self.assertEqual(len(declarations), 13)
        projection = ("set_option autoImplicit false\nnamespace " + module + "\nuniverse u v w\n"
            + "\n".join(item.visible for item in declarations) + "\nend " + module + "\n")
        physical = module + ".PhysicalPossibilityContext"
        classified = module + ".PossibilityContext"
        description = module + ".ProbabilisticDescription"
        mutations = [
            (classified + ".toPhysicalPossibilityContext", "physicallyPossible := context.physicallyPossible",
                "physicallyPossible := fun state outcome => context.stateComplete state ∧ context.physicallyPossible state outcome"),
            (physical + ".withCompleteness", "stateComplete := stateComplete", "stateComplete := fun _ => False"),
            (physical + ".withCompleteness", "physicallyPossible := context.physicallyPossible",
                "physicallyPossible := fun state outcome => stateComplete state ∧ context.physicallyPossible state outcome"),
            (physical + ".PhysicallyBranchesAt", "first ≠ second", "first = second"),
            (physical + ".PhysicallyBranchesAt", "context.physicallyPossible state second", "context.physicallyPossible state first"),
            (classified + ".PhysicallyBranchesAt", "context.toPhysicalPossibilityContext.PhysicallyBranchesAt state",
                "context.stateComplete state ∧ context.toPhysicalPossibilityContext.PhysicallyBranchesAt state"),
            (classified + ".OnticallyBranchesAt", "context.stateComplete state ∧", "context.stateComplete state ∨"),
            (description + ".PredictivelyBranchesAt", "first ≠ second", "first = second"),
            (description + ".PredictivelyBranchesAt", "∃ first second,", "∀ first second,"),
            (description + ".PhysicallySoundFor", "forall state outcome,", "exists state outcome,"),
            (description + ".PhysicallySoundFor", "description.assignsPositiveWeight model state outcome ->\n      possibility.physicallyPossible state outcome",
                "possibility.physicallyPossible state outcome -> description.assignsPositiveWeight model state outcome"),
            (description + ".SoundFor", "description.PhysicallySoundFor possibility.toPhysicalPossibilityContext model",
                "description.PhysicallySoundFor possibility.toPhysicalPossibilityContext model ∧ ∀ state, possibility.stateComplete state"),
            (description + ".CoversPossibilitiesOf", "possibility.physicallyPossible state outcome ->\n      description.assignsPositiveWeight model state outcome",
                "description.assignsPositiveWeight model state outcome -> possibility.physicallyPossible state outcome"),
            (description + ".ExactFor", "↔", "→"),
        ]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckProbabilitySupportDefinitions.lean", mutations, "ProbabilitySupportDefinitionMutant")

    def test_observer_definitions_reject_compiled_role_and_consciousness_changes(self) -> None:
        source = (ROOT / "PhysicsLogic/Philosophy/Observer.lean").read_text()
        index = LeanSourceIndex(source)
        physical = OBSERVER + ".PhysicalObserverRoleContext"
        classified = OBSERVER + ".ObserverRoleContext"
        projection = (source[:index.resolve(physical + ".nonvacuous_physical_observer_scope_exhibits_observer").start]
            + "\nend PhysicalObserverRoleContext\n"
            + source[index.resolve(classified).start:index.resolve(classified + ".NonvacuousAllObserversPhysicalAt").start]
            + index.resolve(classified + ".NonvacuousAllObserversPhysicalAt").visible
            + "\nend " + OBSERVER + "\n")
        mutations = [
            (physical + ".PhysicalObserverAt", "regime ∧", "regime ∨"),
            (physical + ".AllObserversPhysicalAt", "∀ observer,", "∃ observer,"),
            (physical + ".ObserverScopeInhabitedAt", "∃ observer,", "∀ observer,"),
            (physical + ".NonvacuousAllObserversPhysicalAt", "regime ∧", "regime ∨"),
            (classified + ".toPhysicalObserverRoleContext", "physicalSystemAt := context.physicalSystemAt",
                "physicalSystemAt := context.observerSystemAt"),
            (classified + ".toPhysicalObserverRoleContext", "observerSystemAt := context.observerSystemAt",
                "observerSystemAt := context.physicalSystemAt"),
            (classified + ".PhysicalObserverAt", "context.toPhysicalObserverRoleContext.PhysicalObserverAt observer regime",
                "context.toPhysicalObserverRoleContext.PhysicalObserverAt observer regime ∧ context.consciousSystemAt observer regime"),
            (classified + ".AllObserversPhysicalAt", "context.toPhysicalObserverRoleContext.AllObserversPhysicalAt regime",
                "context.toPhysicalObserverRoleContext.AllObserversPhysicalAt regime ∧ ∀ observer, context.consciousSystemAt observer regime"),
            (classified + ".ObserverScopeInhabitedAt", "context.toPhysicalObserverRoleContext.ObserverScopeInhabitedAt regime",
                "∃ observer, context.observerSystemAt observer regime ∧ context.consciousSystemAt observer regime"),
            (classified + ".NonvacuousAllObserversPhysicalAt", ".NonvacuousAllObserversPhysicalAt regime",
                ".AllObserversPhysicalAt regime"),
        ]
        self.check_literal_definition_projection(projection, OBSERVER,
            OBSERVER_PAGE.definition_contract, mutations, "ObserverDefinitionMutant")

    def test_observer_results_reject_weakened_scope_and_record_boundaries(self) -> None:
        page = replace(OBSERVER_PAGE, module=OBSERVER, contract="tests/semantic_review/CheckObserverResults.lean",
            build_modules=(OBSERVER,))
        targets = [OBSERVER_PAGE.primary, OBSERVER + ".physical_observer_predicates_ignore_consciousness_reclassification"]
        targets += [root for exercise in OBSERVER_PAGE.exercises for root in exercise["roots"]
                    if root.startswith(OBSERVER_CONTROLS + ".")]
        self.assertEqual(len(targets), 7)
        self.check_independent_contracts(page, include_primary=False, targets=targets,
            module_alias="ObserverResultMutant")

    def test_everett_observer_results_reject_weakened_physical_and_operational_claims(self) -> None:
        targets = [root for exercise in OBSERVER_PAGE.exercises for root in exercise["roots"]
                   if root.startswith(EVERETT_OBSERVER + ".") and not root.endswith(
                       ".first_shared_relative_record_realizes_operational_observer_bridge")]
        self.assertEqual(len(targets), 7)
        self.check_independent_contracts(OBSERVER_PAGE, include_primary=False, targets=targets,
            module_alias="EverettObserverResultMutant")

    def test_rovelli_observer_results_reject_weakened_reference_and_support_claims(self) -> None:
        targets = [root for exercise in OBSERVER_PAGE.exercises for root in exercise["roots"]
                   if root.startswith(ROVELLI_OBSERVER + ".") and not root.endswith(
                       ".first_shared_relative_record_realizes_operational_observer_bridge")]
        self.assertEqual(len(targets), 6)
        page = replace(OBSERVER_PAGE, module=ROVELLI, build_modules=(ROVELLI,),
            contract="tests/semantic_review/CheckRovelliObserverResults.lean")
        self.check_independent_contracts(page, include_primary=False, targets=targets,
            module_alias="RovelliObserverResultMutant")

    def test_rovelli_observer_definitions_reject_disconnected_reference_and_record_data(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/Rovelli1996.lean").read_text()
        index = LeanSourceIndex(source)
        adapter = ROVELLI_OBSERVER + ".toOperationalObserverContext"
        process = ROVELLI_OBSERVER + ".recordProcess"
        process_at = ROVELLI_OBSERVER + ".recordProcessAt"
        comparison = ROVELLI_OBSERVER + ".comparisonProcess"
        projection = (source[:index.resolve(adapter).start] + index.resolve(adapter).visible
            + "\nend RelationalFramework\nend " + ROVELLI + "\n")
        mutations = [
            (process_at, "objectAmplitudesAt reference framework.initialSystemState",
                "objectAmplitudesAt reference framework.correlatedState"),
            (process_at, "recordMeasurementMapAt reference framework.measurementInteraction",
                "recordMeasurementMapAt reference framework.comparisonInteraction"),
            (process_at, "recordCommunicationMapAt reference framework.comparisonInteraction",
                "recordCommunicationMapAt framework.firstObserver framework.comparisonInteraction"),
            (process, "recordProcessAt framework.secondObserver", "recordProcessAt framework.firstObserver"),
            (process, "recordProcessAt framework.secondObserver", "recordProcessAt framework.comparisonReference"),
            (comparison, "recordProcessAt framework.comparisonReference", "recordProcessAt framework.secondObserver"),
            (adapter, "framework.physicalSystem system", "framework.observerSystem system"),
            (adapter, "framework.recordProcess.MeasurementCalibration ∧", "True ∧"),
            (adapter, "measuredRecordCoefficientsAt framework.secondObserver framework.correlatedState",
                "measuredRecordCoefficientsAt framework.firstObserver framework.correlatedState"),
            (adapter, "measuredRecordCoefficientsAt framework.secondObserver framework.correlatedState",
                "measuredRecordCoefficientsAt framework.comparisonReference framework.correlatedState"),
            (adapter, "measuredRecordCoefficientsAt framework.secondObserver framework.correlatedState",
                "measuredRecordCoefficientsAt framework.secondObserver framework.initialSystemState"),
            (adapter, "framework.measuredRecordCoefficientsAt framework.secondObserver framework.correlatedState",
                "framework.recordProcess.measuredState"),
            (adapter, "framework.recordProcess.measuredState (false, false) ≠ 0", "True"),
            (adapter, "framework.recordProcess.measuredState (true, true) ≠ 0", "True"),
            (adapter, "measuredState (false, false)", "measuredState (true, false)"),
            (adapter, "interaction = framework.measurementInteraction ∧", "True ∧"),
            (adapter, "record = framework.firstRecord ∧\n          framework.alternativeCorrelates",
                "record = framework.secondRecord ∧\n          framework.alternativeCorrelates"),
            (adapter, "framework.recordDefiniteRelativeTo framework.firstRecord\n              framework.firstObserverState",
                "framework.recordDefiniteRelativeTo framework.firstRecord\n              framework.secondObserverState"),
        ]
        self.assertEqual(len(mutations), 18)
        self.check_literal_definition_projection(projection, ROVELLI,
            "tests/semantic_review/CheckRovelliObserverDefinitions.lean", mutations, "RovelliObserverDefinitionMutant")

    def test_frequency_reference_definitions_reject_changed_values_and_access(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/FrequencyReference.lean").read_text())
        projection = ("import PhysicsLogic.Philosophy.Measurement\nimport Mathlib.Tactic\n"
            "set_option autoImplicit false\nnoncomputable section\nnamespace " + FREQUENCY_REFERENCE + "\n"
            "open PhysicsLogic.Philosophy.Measurement\n"
            + index.resolve(FREQUENCY_REFERENCE + ".frequencyRecords").visible + "\n"
            + index.resolve(FREQUENCY_REFERENCE + ".boundedReferenceRecords").visible
            + "\nend " + FREQUENCY_REFERENCE + "\n")
        mutations = [
            (FREQUENCY_REFERENCE + ".frequencyRecords", "0 < configuration.1", "0 ≤ configuration.1"),
            (FREQUENCY_REFERENCE + ".frequencyRecords", "0 < configuration.2", "0 ≤ configuration.2"),
            (FREQUENCY_REFERENCE + ".frequencyRecords", "then (configuration.1 / configuration.2, configuration.2)", "then (configuration.1 / configuration.2, 1)"),
            (FREQUENCY_REFERENCE + ".frequencyRecords", "else (configuration.1 / configuration.2, 0)", "else (configuration.1, 0)"),
            (FREQUENCY_REFERENCE + ".frequencyRecords", "if referenceAccess", "if !referenceAccess"),
            (FREQUENCY_REFERENCE + ".frequencyRecords", "valueAt := Prod.fst", "valueAt := Prod.snd"),
            (FREQUENCY_REFERENCE + ".boundedReferenceRecords", "frequencyRecords.admissible configuration", "True"),
            (FREQUENCY_REFERENCE + ".boundedReferenceRecords", "|configuration.2 - 1|", "|configuration.1 - 1|"),
            (FREQUENCY_REFERENCE + ".boundedReferenceRecords", "≤ referenceError", "< referenceError"),
            (FREQUENCY_REFERENCE + ".boundedReferenceRecords", "≤ referenceError", "≤ referenceError ^ 2"),
        ]
        self.check_literal_definition_projection(projection, "PhysicsLogic.Philosophy.Measurement",
            "tests/semantic_review/CheckFrequencyReferenceDefinitions.lean", mutations,
            "FrequencyReferenceDefinitionMutant", contract_module=FREQUENCY_REFERENCE)

    def test_light_cone_definitions_retain_metric_orientation_and_signal_data(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/LightConePropagation.lean").read_text())
        projection = index.source[:index.resolve(LIGHT_CONE + ".future_cone_iff_time_orientation_and_interval").start]
        projection += "\nend " + LIGHT_CONE + "\n"
        mutations = [(LIGHT_CONE + "." + name, old, new) for name, old, new in (
            ("interval", "displacement.1 ^ 2 -", "displacement.1 ^ 2 +"),
            ("boost", "event.1 - beta * event.2", "event.1 + beta * event.2"),
            ("boost", "event.2 - beta * event.1", "event.2 + beta * event.1"),
            ("cone", "|target.1 - source.1| <", "|target.1 - source.1| ≤"),
            ("cone", "|target.2 - source.2| ≤ target.1 - source.1", "|target.2 - source.2| ≤ |target.1 - source.1|"),
            ("cone", "signalPossible := signals", "signalPossible := fun p q => signals q p"),
            ("light", "0 < target.1 - source.1", "0 ≤ target.1 - source.1"),
            ("light", "∧", "∨"),
            ("light", "|target.2 - source.2| =", "|target.2 - source.2| ≤"),
            ("unrestrictedFuture", "spacelike := (cone light).spacelike", "spacelike := fun p q => p.1 < q.1"),
            ("unrestrictedFuture", "causallyReachable := fun source target => source.1 < target.1",
                "causallyReachable := fun source target => target.1 < source.1"),
            ("unrestrictedFuture", "signalPossible := fun source target => source.1 < target.1",
                "signalPossible := fun source target => target.1 < source.1"),
        )]
        self.check_literal_definition_projection(projection, CAUSAL_LOCALITY,
            LIGHT_CONE_PAGE.definition_contract, mutations, "LightConeDefinitionMutant", contract_module=LIGHT_CONE)

    def test_causal_locality_delegation_preserves_complete_relational_meaning(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Paradigm/CausalLocality.lean").read_text())
        projection = index.source[:index.resolve(CAUSAL_LOCALITY +
            ".propagation_no_superluminal_signalling_iff_selected_signal_exclusion").start]
        projection += "\nend " + CAUSAL_LOCALITY + "\n"
        mutations = [(CAUSAL_LOCALITY + "." + name, old, new) for name, old, new in (
            ("SignallingContext.NoSuperluminalSignalling", "∀ left right,", "∃ left right,"),
            ("SignallingContext.NoSuperluminalSignalling", "¬context.signalPossible left right", "context.signalPossible left right"),
            ("SignallingContext.SpacelikeScopeInhabited", "∃ left right,", "∀ left right,"),
            ("SignallingContext.NonvacuousNoSuperluminalSignalling", "∧", "∨"),
            ("PropagationContext.toSignallingContext", "spacelike := context.spacelike", "spacelike := context.causallyReachable"),
            ("PropagationContext.toSignallingContext", "signalPossible := context.signalPossible", "signalPossible := context.causallyReachable"),
            ("PropagationContext.SpacelikeExcludesCausalReach", "¬context.causallyReachable left right", "context.causallyReachable left right"),
            ("PropagationContext.FinitePropagation", "∀ source target,", "∃ source target,"),
            ("PropagationContext.FinitePropagation", "context.causallyReachable source target", "context.causallyReachable target source"),
            ("PropagationContext.NoSuperluminalSignalling", "context.toSignallingContext.NoSuperluminalSignalling", "context.toSignallingContext.SpacelikeScopeInhabited"),
            ("PropagationContext.SignalScopeInhabited", "∃ source target,", "∀ source target,"),
            ("PropagationContext.SpacelikeScopeInhabited", "context.toSignallingContext.SpacelikeScopeInhabited", "context.SignalScopeInhabited"),
            ("PropagationContext.NonvacuousFinitePropagation", "∧", "∨"),
            ("PropagationContext.NonvacuousSpacelikeExcludesCausalReach", "∧", "∨"),
            ("PropagationContext.NonvacuousNoSuperluminalSignalling", "context.toSignallingContext.NonvacuousNoSuperluminalSignalling", "context.toSignallingContext.NoSuperluminalSignalling"),
        )]
        self.check_literal_definition_projection(projection, CAUSAL_LOCALITY,
            "tests/semantic_review/CheckCausalLocalityDefinitions.lean", mutations, "CausalLocalityDefinitionMutant")

    def test_minkowski_cone_definition_requires_the_same_admissible_boost(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/Minkowski1908.lean").read_text())
        projection = index.source[:index.resolve(MINKOWSKI_CONE +
            ".original_cones_have_real_proper_time_orthogonal_acceleration_and_reversible_spacelike_order").start]
        projection += "\nend OriginalConeProperTimeReadout\nend " + MINKOWSKI + "\n"
        order = "HasOriginalInvariantTimelikeAndReversedSpacelikeOrder"
        separation = "HasOriginalTimelikeNullAndSpacelikeSeparation"
        proper = "HasOriginalProperTimeUnitTangentAndOrthogonalAcceleration"
        mutations = [(MINKOWSKI_CONE + "." + name, old, new) for name, old, new in (
            (order, "0 < readout.lightSpeedValue", "True"),
            (order, "|readout.boostValue| < 1", "True"),
            (order, "0 < readout.boostFactorValue", "True"),
            (order, "readout.boostFactorValue ^ 2 * (1 - readout.boostValue ^ 2) = 1", "True"),
            (order, "readout.futureTimeFirstFrameValue = readout.timelikeTimeSeparationValue", "True"),
            (order, "readout.boostValue * readout.timelikeSpaceSeparationValue", "readout.boostValue * readout.spacelikeSpaceValue"),
            (order, "0 < readout.futureTimeSecondFrameValue", "True"),
            (order, "readout.spacelikeTimeSecondFrameValue < 0", "readout.spacelikeTimeSecondFrameValue > 0"),
            (separation, "0 < readout.futureLightTimeValue", "True"),
            (separation, "readout.futureLightSpaceValue ^ 2 = 0", "readout.futureLightSpaceValue ^ 2 ≥ 0"),
            (separation, "readout.spacelikeSpaceValue ^ 2 < 0", "readout.spacelikeSpaceValue ^ 2 ≤ 0"),
            (proper, "0 < readout.properTimeValue", "True"),
            (proper, "readout.timelikeSpaceSeparationValue / readout.properTimeValue", "readout.timelikeTimeSeparationValue / readout.properTimeValue"),
            (proper, "readout.fourVelocitySpaceValue *\n                readout.fourAccelerationSpaceValue = 0", "readout.fourVelocitySpaceValue *\n                readout.fourAccelerationSpaceValue = 1"),
            ("RetainsOriginalConeProperTimeAccelerationAndOrder", "readout.HasOriginalInvariantTimelikeAndReversedSpacelikeOrder", "True"),
        )]
        self.check_literal_definition_projection(projection, MINKOWSKI,
            "tests/semantic_review/CheckMinkowskiConeDefinitions.lean", mutations, "MinkowskiConeDefinitionMutant")

    def test_light_cone_results_reject_lost_direction_bound_and_signal_exclusion(self) -> None:
        targets = [LIGHT_CONE_PAGE.primary] + [LIGHT_CONE + "." + name for name in (
            "future_cone_iff_time_orientation_and_interval",
            "relation_respecting_signals_can_have_no_finite_numerical_speed_bound",
            "an_orthochronous_boost_preserves_future_order",
            "a_null_interval_does_not_choose_the_light_signal_direction",
            "a_physical_boost_reverses_spacelike_but_not_timelike_order")]
        self.check_independent_contracts(LIGHT_CONE_PAGE, include_primary=True, targets=targets)

    def test_minkowski_cone_results_reject_the_uncalibrated_time_and_boost(self) -> None:
        page = replace(LIGHT_CONE_PAGE, module=MINKOWSKI, directory=".",
            contract="tests/semantic_review/CheckMinkowskiConeResults.lean")
        self.check_independent_contracts(page, include_primary=False, targets=[
            MINKOWSKI + ".Countermodels.positive_time_labels_do_not_identify_the_same_boosted_event",
            MINKOWSKI + ".Countermodels.a_selected_spacelike_reversal_does_not_make_a_boost_admissible"],
            module_alias="MinkowskiConeResultMutant")

    def test_minkowski_coordinates_preserve_all_dimensions_and_oriented_relations(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/Minkowski1908/CausalCoordinates.lean").read_text())
        projection = index.source[:index.resolve(MINKOWSKI_COORDINATES +
            ".future_reach_iff_oriented_nonnegative_interval").start]
        projection += index.resolve(MINKOWSKI_COORDINATES + ".idealLightGeometry").raw
        projection += "\nnamespace Diagnostics\n" + "\n".join(index.resolve(MINKOWSKI_COORDINATES +
            ".Diagnostics." + name).raw for name in ("stationarySignals", "axisOnlySignals"))
        projection += "\nend Diagnostics\nend " + MINKOWSKI_COORDINATES + "\n"
        mutations = [(MINKOWSKI_COORDINATES + "." + name, old, new) for name, old, new in (
            ("Space", "Fin 3", "Fin 4"),
            ("interval", " - dist", " + dist"),
            ("interval", "c ^ 2", "c"),
            ("FutureReach", "target.1 - source.1", "|target.1 - source.1|"),
            ("FutureTimelike", " < ", " ≤ "),
            ("Spacelike", "|target.1 - source.1|", "target.1 - source.1"),
            ("FutureNull", "0 <", "0 ≤"),
            ("FutureNull", "dist source.2 target.2 =", "dist source.2 target.2 ≤"),
            ("FutureNull", "∧", "∨"),
            ("Calibrates", "0 < c", "True"),
            ("Calibrates", "Function.Bijective", "Function.Injective"),
            ("Calibrates", "context.spacelike source target ↔", "context.spacelike source target →"),
            ("Calibrates", "context.causallyReachable source target ↔", "context.causallyReachable source target →"),
            ("Calibrates", "context.signalPossible source target →", "context.signalPossible source target ↔"),
            ("Calibrates", "FutureNull c", "FutureReach c"),
            ("idealLightGeometry", "signalPossible := FutureNull c", "signalPossible := FutureReach c"),
            ("Diagnostics.stationarySignals", "source.1 < target.1", "source.1 ≤ target.1"),
            ("Diagnostics.stationarySignals", "source.2 = target.2", "source.2 ≠ target.2"),
            ("Diagnostics.axisOnlySignals", "spacelike := fun source target => |target.1 - source.1| <",
                "spacelike := fun source target => |target.1 - source.1| ≤"),
            ("Diagnostics.axisOnlySignals", "causallyReachable := fun source target => |target.2 0 - source.2 0| ≤",
                "causallyReachable := fun source target => |target.2 1 - source.2 1| ≤"),
            ("Diagnostics.axisOnlySignals", "0 < target.1 - source.1", "0 ≤ target.1 - source.1"),
        )]
        self.check_literal_definition_projection(projection, MINKOWSKI_COORDINATES,
            "tests/semantic_review/CheckMinkowskiCoordinateDefinitions.lean", mutations,
            "MinkowskiCoordinateDefinitionMutant")

    def test_minkowski_source_calibration_requires_the_actual_chart_and_distinct_endpoints(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/Minkowski1908.lean").read_text())
        namespace = MINKOWSKI + ".SpacetimeContext."
        projection = index.source[:index.resolve(namespace +
            "source_coordinate_calibration_determines_the_same_first_frame_chart").start]
        projection += "\n".join(index.resolve(namespace + name).raw for name in (
            "CausalGeometrySetup", "EstablishedCausalProperTimeGeometry", "CausalProperTimeCalculation"))
        projection += "\nend SpacetimeContext\nend " + MINKOWSKI + "\n"
        calibration = "SourceCoordinateCalibration"
        mutations = [(namespace + name, old, new) for name, old, new in (
            (calibration, "∀ point, ∃ coordinate,", "∀ point, ∀ coordinate,"),
            (calibration, "coordinatesDescribeAt coordinate point context.firstFrame context.relativisticRegime) ∧",
                "coordinatesDescribeAt coordinate point context.secondFrame context.relativisticRegime) ∧"),
            (calibration, "x = (coordinates point).2 0", "x = (coordinates point).2 1"),
            (calibration, "y = (coordinates point).2 1", "y = (coordinates point).2 2"),
            (calibration, "z = (coordinates point).2 2", "z = (coordinates point).2 0"),
            (calibration, "t = (coordinates point).1", "t = -(coordinates point).1"),
            (calibration, "coordinateQuadrupleValueAt coordinate point x y z t ↔",
                "coordinateQuadrupleValueAt coordinate point x y z t →"),
            (calibration, "(coordinates point) (coordinates context.originPoint)",
                "(coordinates context.originPoint) (coordinates point)"),
            (calibration, "insideFutureConeAt point context.futureCone", "insideFutureConeAt point context.pastCone"),
            (calibration, "CausalCoordinates.FutureTimelike context.finiteCParameterValue\n      (coordinates point)",
                "CausalCoordinates.FutureReach context.finiteCParameterValue\n      (coordinates point)"),
            (calibration, "CausalCoordinates.FutureTimelike context.finiteCParameterValue\n      (coordinates context.originPoint)",
                "CausalCoordinates.FutureReach context.finiteCParameterValue\n      (coordinates context.originPoint)"),
            ("HasCausalCoordinateRealization", "context.SourceCoordinateCalibration coordinates", "True"),
            ("HasCausalCoordinateRealization", "coordinates context.finiteCParameterValue", "coordinates 1"),
            ("toLightSignalPropagationContext", "context.outsideBothConesAt left right", "context.outsideBothConesAt right left"),
            ("toLightSignalPropagationContext", "context.causallyReachableAt source target", "context.causallyReachableAt target source"),
            ("toLightSignalPropagationContext", "context.lightSignalPossibleAt source target", "context.lightSignalPossibleAt target source"),
            ("CausalGeometrySetup", "context.lightSignalPossibleAt context.pastLightPoint", "context.lightSignalPossibleAt context.pastPoint"),
            ("CausalGeometrySetup", "context.futureLightPoint context.relativisticRegime", "context.futurePoint context.relativisticRegime"),
            ("CausalGeometrySetup", "context.insidePastConeAt context.pastPoint", "context.insidePastConeAt context.pastLightPoint"),
            ("CausalGeometrySetup", "context.insideFutureConeAt context.futurePoint", "context.insideFutureConeAt context.futureLightPoint"),
            ("EstablishedCausalProperTimeGeometry", "context.HasCausalCoordinateRealization", "True"),
            ("EstablishedCausalProperTimeGeometry", "context.pastPoint", "context.pastLightPoint"),
            ("EstablishedCausalProperTimeGeometry", "context.futurePoint", "context.futureLightPoint"),
            ("EstablishedCausalProperTimeGeometry", "context.finiteCParameterValue", "1"),
            ("CausalProperTimeCalculation", "context.CausalGeometrySetup ->", "context.CausalGeometrySetup /\\"),
        )]
        self.check_literal_definition_projection(projection, MINKOWSKI,
            "tests/semantic_review/CheckMinkowskiSourceCalibrationDefinitions.lean", mutations,
            "MinkowskiSourceCalibrationDefinitionMutant")

    def test_minkowski_coordinate_results_reject_lost_geometry_and_physical_speed(self) -> None:
        page = replace(LIGHT_CONE_PAGE, module=MINKOWSKI_COORDINATES, directory=".",
            contract="tests/semantic_review/CheckMinkowskiCoordinateResults.lean")
        self.check_independent_contracts(page, include_primary=False, targets=[
            MINKOWSKI_COORDINATES + "." + name for name in (
                "future_reach_iff_oriented_nonnegative_interval", "future_timelike_iff_oriented_positive_interval",
                "spacelike_iff_negative_interval", "future_null_iff_oriented_zero_interval",
                "calibrated_signals_cannot_cross_spacelike_separation",
                "every_calibrated_signal_has_positive_time_and_the_actual_light_speed",
                "calibrated_causal_reach_is_antisymmetric", "ideal_geometry_has_nonvacuous_signal_exclusion",
                "strict_interiors_and_null_boundaries_are_jointly_realized",
                "Diagnostics.calibrated_light_geometry_does_not_supply_every_null_signal",
                "Diagnostics.causal_signal_exclusion_does_not_identify_vacuum_light",
                "Diagnostics.a_longitudinal_cone_misses_actual_transverse_separation")],
            module_alias="MinkowskiCoordinateResultMutant")

    def test_minkowski_source_results_reject_uncalibrated_signals_and_conflated_endpoints(self) -> None:
        page = replace(LIGHT_CONE_PAGE, module=MINKOWSKI, directory=".",
            contract="tests/semantic_review/CheckMinkowskiSourceCalibrationResults.lean")
        self.check_independent_contracts(page, include_primary=False, targets=[
            MINKOWSKI + ".SpacetimeContext." + name for name in (
                "coordinate_realization_recovers_the_original_propagation_clauses",
                "the_source_setup_requires_distinct_timelike_and_light_endpoints",
                "source_light_signals_have_the_actual_speed_in_the_unique_first_frame_chart")],
            module_alias="MinkowskiSourceCalibrationResultMutant")

    def test_light_cone_graph_exposes_physical_calibration_and_the_entire_source_readout(self) -> None:
        report = extract_page(LIGHT_CONE_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 35)
        self.assertEqual(len(LIGHT_CONE_PAGE.exercises), 5)
        nodes = {node["name"]: node for node in report["nodes"]}
        self.assertEqual([b["name"] for b in nodes[LIGHT_CONE_PAGE.primary]["statement"]["binders"] if b["hypothesis"]], ["bounded", "spacelike"])
        self.assertEqual([f["name"] for f in nodes[CAUSAL_LOCALITY + ".PropagationContext"]["fields"]],
            [CAUSAL_LOCALITY + ".PropagationContext." + name for name in ("spacelike", "causallyReachable", "signalPossible")])
        self.assertEqual([f["name"] for f in nodes[MINKOWSKI_CONE]["fields"]],
            [MINKOWSKI_CONE + "." + name for name in (
                "lightSpeedValue", "boostValue", "boostFactorValue",
                "timelikeTimeSeparationValue", "timelikeSpaceSeparationValue", "properTimeValue",
                "fourVelocityTimeValue", "fourVelocitySpaceValue",
                "fourAccelerationTimeValue", "fourAccelerationSpaceValue",
                "futureTimeFirstFrameValue", "futureTimeSecondFrameValue",
                "futureLightTimeValue", "futureLightSpaceValue",
                "spacelikeTimeFirstFrameValue", "spacelikeSpaceValue", "spacelikeTimeSecondFrameValue")])
        primary = set(report["roots"][0]["declarations"])
        self.assertIn(LIGHT_CONE + ".Event", primary)
        self.assertNotIn(MINKOWSKI + ".SpacetimeContext", primary)
        source = next(r for r in report["roots"] if r["root"].endswith(".causal_setup_and_geometry_realize_nonvacuous_shared_signal_exclusion"))
        self.assertIn(MINKOWSKI + ".SpacetimeContext", source["declarations"])
        self.assertEqual([b["name"] for b in nodes[source["root"]]["statement"]["binders"] if b["hypothesis"]], ["setup", "geometry"])
        for field in nodes[MINKOWSKI_CONE]["fields"]:
            self.assertIn(field["name"], source["declarations"])
        for name in ("pastPoint", "futurePoint", "pastLightPoint", "futureLightPoint"):
            self.assertIn(MINKOWSKI + ".SpacetimeContext." + name, source["declarations"])
        for name in ("Space", "Event", "Calibrates", "FutureTimelike", "FutureNull", "Spacelike", "FutureReach"):
            self.assertIn(MINKOWSKI_COORDINATES + "." + name, source["declarations"])
        self.assertIn("EuclideanSpace", nodes[MINKOWSKI_COORDINATES + ".Space"]["body"])
        chart = nodes[MINKOWSKI + ".SpacetimeContext.SourceCoordinateCalibration"]["body"]
        for fragment in ("context.firstFrame", "coordinateQuadrupleValueAt", "FutureTimelike", ".2.ofLp 0", ".2.ofLp 1", ".2.ofLp 2"):
            self.assertIn(fragment, chart)
        actual_speed = nodes[MINKOWSKI + ".SpacetimeContext.source_light_signals_have_the_actual_speed_in_the_unique_first_frame_chart"]
        self.assertEqual([b["name"] for b in actual_speed["statement"]["binders"] if b["hypothesis"]], ["realized", "signal"])
        self.assertIn("dist", actual_speed["type"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(n["review"]["status"] == "pending" for n in prepared["nodes"]))
        self.assertIn("not a universal coordinate realization", render(prepared, LIGHT_CONE_PAGE))

    def test_thermal_probe_definitions_retain_actual_states_evolution_and_records(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/ThermalProbeCompleteness.lean").read_text())
        projection = index.source[:index.resolve(THERMAL_PROBE +
            ".the_two_populations_are_strictly_positive_and_normalized").start]
        projection += "\nend\nend " + THERMAL_PROBE + "\n"
        mutations = [(THERMAL_PROBE + "." + name, old, new) for name, old, new in (
            ("energy", "Real.log 2", "Real.log 3"),
            ("ensemble", "inverseTemperature := 1", "inverseTemperature := 2"),
            ("ensemble", "stateMeasure := Measure.count", "stateMeasure := 0"),
            ("gibbs", "2 / 15", "3 / 15"),
            ("alternative", "4 / 15", "3 / 15"),
            ("Admissible", "∀ level", "∃ level"),
            ("Admissible", "0 ≤ population level", "0 < population level"),
            ("Admissible", "population level = 1", "population level ≤ 1"),
            ("density", "population level", "population 0"),
            ("hamiltonian", "energy level", "energy 0"),
            ("propagator", "-Complex.I", "Complex.I"),
            ("propagator", "energy level * time", "energy level + time"),
            ("evolved", "propagator (-time)", "propagator time"),
            ("probe", " ∨", " ∧"),
            ("probe", "then 1 else 0", "then 2 else 0"),
            ("ordered", "density population", "density gibbs"),
            ("reverseOrdered", "evolved (probe edge) time * probe edge", "probe edge * evolved (probe edge) time"),
            ("noise", ") / 2", ") / 1"),
            ("noise", " + reverseOrdered", " - reverseOrdered"),
            ("response", "time < 0", "time > 0"),
            ("response", "Complex.I *", "-Complex.I *"),
            ("response", " - reverseOrdered", " + reverseOrdered"),
            ("forwardLine", "population (lower edge)", "population (upper edge)"),
            ("backwardLine", "population (upper edge)", "population (lower edge)"),
            ("Balanced", "(1 / 2)", "(1 / 3)"),
            ("recordAccess", "admissible := Admissible", "admissible := fun p => p = gibbs"),
            ("recordAccess", "noise population 0", "noise population 1"),
            ("recordAccess", "response population 0", "response population 1"),
            ("recordAccess", "valueAt := id", "valueAt := fun _ => gibbs"),
            ("thermalSlice", "transitionMeasure := Measure.count", "transitionMeasure := 0"),
            ("thermalSlice", "initial := fun _ => 0", "initial := fun _ => 1"),
            ("thermalSlice", "final := fun _ => 1", "final := fun _ => 2"),
            ("thermalSlice", "secondOperator := probe 0", "secondOperator := probe 1"),
        )]
        self.assertEqual(len(mutations), 33)
        self.check_literal_definition_projection(projection, THERMAL_FRAMEWORK,
            THERMAL_PROBE_PAGE.definition_contract, mutations, "ThermalProbeDefinitionMutant",
            contract_module=THERMAL_PROBE)

    def test_thermal_probe_results_reject_lost_state_physics_and_inference_scope(self) -> None:
        # Hermiticity now feeds the calibration theorem; its exact original
        # signature remains checked, and the new leaf theorem is mutated below.
        self.check_independent_contracts(THERMAL_PROBE_PAGE, include_primary=True,
            targets=[THERMAL_PROBE + "." + name for name in (
                "the_propagator_is_unitary",
                "the_alternative_is_not_gibbs_at_any_temperature",
                "the_library_excludes_exact_state_recovery_from_this_probe",
                "the_library_excludes_thermal_certification_from_this_probe",
                "the_next_probe_distinguishes_the_actual_correlations",
                "the_nonthermal_probe_obeys_the_same_spectral_fdt")],
            module_alias="ThermalProbeResultMutant")

    def test_thermal_coherence_definitions_reject_lost_state_and_probe_scope(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/ThermalProbeCompleteness.lean").read_text())
        projection = index.source[:index.resolve(THERMAL_PROBE +
            ".the_two_populations_are_strictly_positive_and_normalized").start]
        projection += "\nend\nend " + THERMAL_PROBE + "\n"
        mutations = [(THERMAL_PROBE + "." + name, old, new) for name, old, new in (
            ("coherent", "Matrix.single 0 2 (1 / 30)", "Matrix.single 0 2 0"),
            ("coherent", "Matrix.single 2 0 (1 / 30)", "Matrix.single 2 0 0"),
            ("coherent", "Matrix.single 0 2", "Matrix.single 0 1"),
            ("stateOrdered", "state *", "density gibbs *"),
            ("stateOrdered", "probe edge * evolved (probe edge) time", "evolved (probe edge) time * probe edge"),
            ("stateReverseOrdered", "state *", "density gibbs *"),
            ("fullProbeAccess", "state.PosSemidef", "state.IsHermitian"),
            ("fullProbeAccess", "Matrix.trace state = 1", "Matrix.trace state = 2"),
            ("fullProbeAccess", "state.PosSemidef ∧ Matrix.trace state = 1",
                "state.PosSemidef ∧ Matrix.trace state = 1 ∧ state * hamiltonian = hamiltonian * state"),
            ("fullProbeAccess", "((stateOrdered state edge time +", "((stateOrdered state 0 time +"),
            ("fullProbeAccess", ") / 2", ") / 1"),
            ("fullProbeAccess", "time < 0", "time > 0"),
            ("fullProbeAccess", "Complex.I *", "-Complex.I *"),
            ("fullProbeAccess", "valueAt := id", "valueAt := fun _ => density gibbs"),
        )]
        self.assertEqual(len(mutations), 14)
        self.check_literal_definition_projection(projection, THERMAL_FRAMEWORK,
            THERMAL_PROBE_PAGE.definition_contract, mutations, "ThermalCoherenceDefinitionMutant",
            contract_module=THERMAL_PROBE)

    def test_thermal_coherence_results_reject_lost_dynamics_and_inference_boundaries(self) -> None:
        # Stationarity and population completeness are intermediate lemmas;
        # the commuting balance result now feeds calibration identification.
        # The nonstationary witness now feeds cross-probe conditional recovery.
        # Their exact types remain in the original contracts; mutate the new
        # recovery leaf separately below.
        page = replace(THERMAL_PROBE_PAGE, contract="tests/semantic_review/CheckThermalCoherence.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[THERMAL_PROBE + "." + name for name in (
                "the_library_excludes_thermal_certification_without_the_diagonal_restriction",
                "a_cross_correlation_detects_the_coherence",
                "a_positive_commuting_state_is_fixed_by_free_evolution")],
            module_alias="ThermalCoherenceResultMutant")

    def test_thermal_record_inference_rejects_lost_calibration_and_conditional_scope(self) -> None:
        # Positivity and decoding lemmas are used downstream. Their exact
        # signatures remain checked; weaken only independent leaf conclusions.
        page = replace(THERMAL_PROBE_PAGE, contract="tests/semantic_review/CheckThermalRecordInference.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[THERMAL_PROBE + "." + name for name in (
                "a_commuting_state_is_gibbs_exactly_when_the_four_readings_match",
                "the_library_certifies_gibbs_conditionally_on_commutation",
                "the_library_cannot_certify_commutation_from_gibbs_records",
                "equal_time_records_do_not_determine_even_stationary_populations")],
            module_alias="ThermalRecordInferenceMutant")

    def test_thermal_probe_graph_exposes_operators_and_observation_quantifiers(self) -> None:
        report = extract_page(THERMAL_PROBE_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 60)
        self.assertEqual(len(THERMAL_PROBE_PAGE.exercises), 12)
        nodes = {node["name"]: node for node in report["nodes"]}
        closure = set(report["roots"][0]["declarations"])
        for name in ("density", "evolved", "propagator", "energy", "probe", "ordered",
                "reverseOrdered", "noise", "response", "recordAccess", "Admissible"):
            self.assertIn(THERMAL_PROBE + "." + name, closure)
        self.assertIn("(density population * probe edge * evolved (probe edge) time).trace",
            nodes[THERMAL_PROBE + ".ordered"]["body"])
        self.assertIn("Complex.exp", nodes[THERMAL_PROBE + ".propagator"]["body"])
        self.assertIn("Matrix.diagonal", nodes[THERMAL_PROBE + ".density"]["body"])
        complete = nodes[THERMAL_PROBE + ".all_resolved_adjacent_balances_and_normalization_determine_gibbs"]
        self.assertEqual([b["name"] for b in complete["statement"]["binders"] if b["hypothesis"]],
            ["normalized", "balances"])
        quantum = nodes[THERMAL_PROBE + ".a_commuting_density_with_all_resolved_balances_is_gibbs"]
        self.assertEqual([b["name"] for b in quantum["statement"]["binders"] if b["hypothesis"]],
            ["positive", "normalized", "commutes", "balances"])
        coherence_root = next(r for r in report["roots"] if r["root"].endswith(
            ".the_library_excludes_thermal_certification_without_the_diagonal_restriction"))
        for name in ("fullProbeAccess", "stateOrdered", "stateReverseOrdered", "probe", "evolved", "propagator"):
            self.assertIn(THERMAL_PROBE + "." + name, coherence_root["declarations"])
        access = nodes[THERMAL_PROBE + ".fullProbeAccess"]
        self.assertIn("Matrix.PosSemidef state", access["body"])
        self.assertIn("Matrix.trace state = 1", access["body"])
        self.assertIn("Fin 3", access["type"])
        self.assertIn("Matrix.single", nodes[THERMAL_PROBE + ".coherent"]["body"])
        self.assertIn("Real.pi", nodes[THERMAL_PROBE + ".the_coherent_state_changes_at_a_positive_time"]["type"])
        self.assertIn("tests/semantic_review/CheckThermalCoherence.lean", source_snapshot(ROOT))
        self.assertIn("tests/semantic_review/CheckThermalRecordInference.lean", source_snapshot(ROOT))
        decoded = nodes[THERMAL_PROBE + ".each_population_pair_is_decoded_from_the_actual_records"]
        self.assertFalse(any(b["hypothesis"] for b in decoded["statement"]["binders"]))
        self.assertIn("Real.pi", decoded["type"])
        calibrated = nodes[THERMAL_PROBE + ".a_commuting_state_is_gibbs_exactly_when_the_four_readings_match"]
        self.assertEqual([b["name"] for b in calibrated["statement"]["binders"] if b["hypothesis"]],
            ["commutes"])
        self.assertIn("↔", calibrated["type"])
        calibration_root = next(r for r in report["roots"] if r["root"] == calibrated["name"])
        self.assertNotIn(THERMAL_PROBE + ".Balanced", calibration_root["declarations"])
        conditional = next(r for r in report["roots"] if r["root"].endswith(
            ".the_library_certifies_gibbs_conditionally_on_commutation"))
        self.assertIn("PhysicsLogic.Philosophy.Measurement.RecordAccessContext.record_constraint_mono",
            conditional["proofDeclarations"])
        self.assertIn("→", nodes[conditional["root"]]["type"])
        absent = next(r for r in report["roots"] if r["root"].endswith(
            ".the_library_cannot_certify_commutation_from_gibbs_records"))
        self.assertIn(THERMAL_PROBE + ".coherent", absent["proofDeclarations"])
        self.assertIn("¬", nodes[absent["root"]]["type"])
        record = "PhysicsLogic.Philosophy.Measurement.RecordAccessContext"
        self.assertEqual([f["name"] for f in nodes[record]["fields"]],
            [record + "." + name for name in ("admissible", "recordAt", "valueAt")])
        entry = nodes[THERMAL_PROBE + ".entryDescription"]
        for fragment in ("selected entry", "Matrix.PosSemidef actual", "Matrix.trace actual = 1",
                         "RecordConstrainsValueAt", "candidate entry.1 entry.2 = actual entry.1 entry.2"):
            self.assertIn(fragment, entry["body"])
        context = DESCRIPTIVE_COMPLETENESS + ".CompletenessContext"
        self.assertEqual([f["name"] for f in nodes[context]["fields"]],
            [context + ".physicallyAdmissible", context + ".representedBy"])
        recovery = nodes[THERMAL_DESCRIPTION + ".completeness_iff_nonempty_entry_scope_and_recovery"]
        self.assertFalse(any(b["hypothesis"] for b in recovery["statement"]["binders"]))
        self.assertIn("∃", recovery["type"])
        scope_root = next(r for r in report["roots"] if r["root"].endswith(
            ".the_same_record_is_complete_for_populations_but_omits_coherence"))
        self.assertIn(THERMAL_PROBE + ".coherent", scope_root["proofDeclarations"])
        self.assertIn(DESCRIPTIVE_COMPLETENESS + ".incompleteness_excludes_completeness",
            scope_root["proofDeclarations"])
        cross = THERMAL_PROBE + ".CrossProbeScope"
        exact = nodes[cross + ".complete_cross_records_agree_exactly_on_even_separation_entries"]
        self.assertFalse(any(b["hypothesis"] for b in exact["statement"]["binders"]))
        self.assertIn("↔", exact["type"])
        self.assertIn("↑initial % 2 = ↑final % 2", exact["type"])
        self.assertIn("state * probe first * evolved (probe second) time", nodes[cross + ".records"]["body"])
        blocks = nodes[cross + ".absence_of_cross_parity_coherence_makes_the_record_complete"]
        self.assertEqual([b["name"] for b in blocks["statement"]["binders"] if b["hypothesis"]],
            ["firstBlocks", "secondBlocks"])
        for fragment in ("Matrix.PosSemidef state", "Matrix.trace state = 1", "recordAt", "valueAt"):
            self.assertIn(fragment, nodes[cross + ".access"]["body"])
        for leaf, api in (("the_conditional_recovery_includes_an_actual_nonstationary_state", "record_constraint_mono"),
                          ("the_library_rejects_full_state_recovery_from_all_cross_records", "ambiguous_record_does_not_determine_a_value")):
            selected = next(r for r in report["roots"] if r["root"] == cross + "." + leaf)
            self.assertIn("PhysicsLogic.Philosophy.Measurement.RecordAccessContext." + api, selected["proofDeclarations"])
        for suffix in ("Definitions", "Results"):
            self.assertIn("tests/semantic_review/CheckThermalCrossProbe" + suffix + ".lean", source_snapshot(ROOT))
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(n["review"]["status"] == "pending" for n in prepared["nodes"]))
        self.assertIn("not full quantum-state tomography", render(prepared, THERMAL_PROBE_PAGE))

    def test_thermal_cross_probe_definitions_retain_operator_order_and_access_scope(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/ThermalProbeCompleteness.lean").read_text())
        cross = THERMAL_PROBE + ".CrossProbeScope"
        projection = index.source[:index.resolve(THERMAL_PROBE +
            ".the_two_populations_are_strictly_positive_and_normalized").start]
        projection += "\nnamespace CrossProbeScope\n" + index.source[index.resolve(cross + ".records").start:
            index.resolve(cross + ".complete_cross_records_agree_exactly_on_even_separation_entries").start]
        projection += "\nend CrossProbeScope\nend\nend " + THERMAL_PROBE + "\n"
        mutations = [(cross + "." + name, old, new) for name, old, new in (
            ("records", "state * probe first", "density gibbs * probe first"),
            ("records", "state * probe first", "state * probe second"),
            ("records", "evolved (probe second) time", "evolved (probe first) time"),
            ("records", "evolved (probe second) time", "evolved (probe second) (-time)"),
            ("records", "probe first * evolved (probe second) time", "evolved (probe second) time * probe first"),
            ("access", "state.PosSemidef", "state.IsHermitian"),
            ("access", "Matrix.trace state = 1", "Matrix.trace state = 2"),
            ("access", "state.PosSemidef ∧ Matrix.trace state = 1",
                "state.PosSemidef ∧ Matrix.trace state = 1 ∧ state * hamiltonian = hamiltonian * state"),
            ("access", "recordAt := fun _ => records", "recordAt := fun _ state _ second => records state 0 second"),
            ("access", "valueAt := id", "valueAt := fun _ => density gibbs"),
            ("hidden", "Matrix.single 0 3 (1 / 60)", "Matrix.single 0 3 0"),
            ("hidden", "Matrix.single 3 0 (1 / 60)", "Matrix.single 3 0 0"),
            ("hidden", "Matrix.single 0 3", "Matrix.single 0 2"),
            ("hidden", "Matrix.single 3 0", "Matrix.single 2 0"),
            ("hidden", "density gibbs", "density alternative"),
            ("outerProbe", "Matrix.single 0 3 1", "Matrix.single 0 3 2"),
            ("outerProbe", "Matrix.single 3 0 1", "Matrix.single 3 0 0"),
        )]
        self.assertEqual(len(mutations), 17)
        self.check_literal_definition_projection(projection, THERMAL_FRAMEWORK,
            "tests/semantic_review/CheckThermalCrossProbeDefinitions.lean", mutations,
            "ThermalCrossProbeDefinitionMutant", contract_module=THERMAL_PROBE)

    def test_thermal_cross_probe_results_retain_information_and_physical_counterexample(self) -> None:
        cross = THERMAL_PROBE + ".CrossProbeScope"
        page = replace(THERMAL_PROBE_PAGE, contract="tests/semantic_review/CheckThermalCrossProbeResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[cross + "." + name for name in (
                "cross_records_retain_more_information_than_all_autocorrelations",
                "the_conditional_recovery_includes_an_actual_nonstationary_state",
                "the_missing_coherence_has_an_independent_hermitian_readout",
                "the_library_rejects_full_state_recovery_from_all_cross_records")],
            module_alias="ThermalCrossProbeResultMutant")

    def test_descriptive_completeness_definitions_retain_scope_and_omission(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Philosophy/DescriptiveCompleteness.lean").read_text())
        projection = index.visible[:index.resolve(DESCRIPTIVE_COMPLETENESS +
            ".not_complete_iff_empty_or_omitted").start] + "\nend " + DESCRIPTIVE_COMPLETENESS + "\n"
        context = DESCRIPTIVE_COMPLETENESS + ".CompletenessContext"
        mutations = [(context + "." + name, old, new) for name, old, new in (
            ("AdmissibleElementsInhabitedAt", "∃ element", "∀ element"),
            ("CoversEveryAdmissibleElementAt", "∀ element", "∃ element"),
            ("CoversEveryAdmissibleElementAt", "context.physicallyAdmissible element regime →", "True →"),
            ("CompleteAt", "context.AdmissibleElementsInhabitedAt regime ∧", "True ∧"),
            ("CompleteAt", "context.CoversEveryAdmissibleElementAt description regime", "True"),
            ("IncompleteAt", "∃ element", "∀ element"),
            ("IncompleteAt", "context.physicallyAdmissible element regime ∧", "True ∧"),
            ("IncompleteAt", "¬context.representedBy", "context.representedBy"),
        )]
        self.check_literal_definition_projection(projection, DESCRIPTIVE_COMPLETENESS,
            "tests/semantic_review/CheckDescriptiveCompletenessDefinitions.lean", mutations,
            "DescriptiveCompletenessDefinitionMutant")

    def test_descriptive_completeness_negation_preserves_empty_domain_alternative(self) -> None:
        page = replace(THERMAL_PROBE_PAGE, module=DESCRIPTIVE_COMPLETENESS, directory=".",
            build_modules=(DESCRIPTIVE_COMPLETENESS,),
            contract="tests/semantic_review/CheckDescriptiveCompletenessResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[DESCRIPTIVE_COMPLETENESS + ".not_complete_iff_empty_or_omitted"],
            module_alias="DescriptiveCompletenessResultMutant")

    def test_thermal_description_definitions_retain_actual_entry_and_record_scope(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/ThermalProbeCompleteness.lean").read_text())
        projection = index.visible[:index.resolve(THERMAL_PROBE +
            ".the_two_populations_are_strictly_positive_and_normalized").start]
        projection += "\nend\nend " + THERMAL_PROBE + "\n"
        mutations = [(THERMAL_PROBE + ".entryDescription", old, new) for old, new in (
            ("selected entry ∧", "True ∧"),
            ("actual.PosSemidef ∧", "actual.IsHermitian ∧"),
            ("Matrix.trace actual = 1", "Matrix.trace actual = 2"),
            ("RecordConstrainsValueAt () record", "RecordConstrainsValueAt () (fullProbeAccess.recordAt () actual)"),
            ("candidate entry.1 entry.2", "candidate entry.1 entry.1"),
            ("candidate entry.1 entry.2", "candidate entry.2 entry.1"),
            ("actual entry.1 entry.2", "actual entry.1 entry.1"),
            ("candidate entry.1 entry.2 = actual entry.1 entry.2", "candidate = actual"),
        )]
        self.check_literal_definition_projection(projection, THERMAL_FRAMEWORK,
            "tests/semantic_review/CheckThermalDescriptionDefinitions.lean", mutations,
            "ThermalDescriptionDefinitionMutant", contract_module=THERMAL_PROBE)

    def test_thermal_description_results_retain_populations_coherence_and_empty_scope(self) -> None:
        page = replace(THERMAL_PROBE_PAGE, contract="tests/semantic_review/CheckThermalDescriptionResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[THERMAL_DESCRIPTION + "." + name for name in (
                "the_same_record_is_complete_for_populations_but_omits_coherence",
                "empty_entry_scope_is_neither_complete_nor_incomplete")],
            module_alias="ThermalDescriptionResultMutant")

    def test_thermal_calibration_definitions_reject_changed_operator_pairing(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/ThermalProbeCompleteness.lean").read_text())
        projection = index.source[:index.resolve(THERMAL_PROBE +
            ".the_two_populations_are_strictly_positive_and_normalized").start]
        projection += "\nnamespace Calibration\n" + index.source[
            index.resolve(THERMAL_CALIBRATION + ".Configuration").start:
            index.resolve(THERMAL_CALIBRATION + ".real_gains_preserve_hermitian_probes").start]
        projection += "\nend Calibration\nend\nend " + THERMAL_PROBE + "\n"
        mutations = [(THERMAL_CALIBRATION + "." + name, old, new) for name, old, new in (
            ("detector", "c.detectorGain", "c.driveGain"),
            ("drive", "c.driveGain", "c.detectorGain"),
            ("records", "c.state * detector c edge", "c.state * drive c edge"),
            ("records", "time * detector c edge", "time * drive c edge"),
            ("records", "c.state * drive c edge", "c.state * detector c edge"),
            ("records", "time * drive c edge", "time * detector c edge"),
            ("records", ")) / 2", ")) / 1"),
            ("records", "time < 0", "time > 0"),
            ("records", "else Complex.I *", "else -Complex.I *"),
            ("records", "time) -", "time) +"),
            ("access", "c.state.PosSemidef", "c.state.IsHermitian"),
            ("access", "Matrix.trace c.state = 1", "Matrix.trace c.state = 2"),
            ("access", "c.state * hamiltonian = hamiltonian * c.state", "c.state = c.state"),
            ("access", "0 < c.detectorGain edge", "0 ≤ c.detectorGain edge"),
            ("access", "0 < c.driveGain edge", "0 ≤ c.driveGain edge"),
            ("access", "recordAt := fun _ => records", "recordAt := fun _ c _ => records c 0"),
            ("access", "valueAt := Configuration.state", "valueAt := fun _ => density gibbs"),
            ("reference", "density gibbs", "density alternative"),
            ("differentPopulation", "27 / 40", "26 / 40"),
            ("alternativeGain", "8 / 9", "7 / 9"),
            ("alternativeGain", "4 / 3", "5 / 3"),
            ("miscalibrated", "density differentPopulation", "density gibbs"),
            ("miscalibrated", "(2 / 3)", "(3 / 2)"),
        )]
        self.assertEqual(len(mutations), 23)
        self.check_literal_definition_projection(projection, THERMAL_FRAMEWORK,
            THERMAL_CALIBRATION_PAGE.definition_contract, mutations, "ThermalCalibrationDefinitionMutant",
            contract_module=THERMAL_PROBE)

    def test_thermal_calibration_results_reject_lost_calibration_or_inference(self) -> None:
        self.check_independent_contracts(THERMAL_CALIBRATION_PAGE, include_primary=False,
            targets=[THERMAL_CALIBRATION + "." + name for name in (
                "real_gains_preserve_hermitian_probes",
                "normalized_commuting_states_are_identified_without_absolute_gain_calibration",
                "every_reference_channel_has_nonzero_noise_and_response",
                "the_library_cannot_recover_the_state_with_uncertain_relative_gains",
                "the_library_cannot_certify_gibbs_with_uncertain_relative_gains")],
            module_alias="ThermalCalibrationResultMutant")

    def test_thermal_calibration_graph_exposes_both_gains_and_conditional_identification(self) -> None:
        report = extract_page(THERMAL_CALIBRATION_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 12)
        self.assertEqual(len(THERMAL_CALIBRATION_PAGE.exercises), 4)
        nodes = {node["name"]: node for node in report["nodes"]}
        configuration = nodes[THERMAL_CALIBRATION + ".Configuration"]
        self.assertEqual([field["name"] for field in configuration["fields"]],
            [THERMAL_CALIBRATION + ".Configuration." + name for name in ("state", "detectorGain", "driveGain")])
        closure = report["roots"][0]["declarations"]
        for name in ("records", "detector", "drive", "access", "reference"):
            self.assertIn(THERMAL_CALIBRATION + "." + name, closure)
        for fragment in ("trace", "drive", "detector", "time < 0"):
            self.assertIn(fragment, nodes[THERMAL_CALIBRATION + ".records"]["body"])
        for fragment in ("PosSemidef", "hamiltonian", "detectorGain", "driveGain"):
            self.assertIn(fragment, nodes[THERMAL_CALIBRATION + ".access"]["body"])
        positive = nodes[THERMAL_CALIBRATION + ".normalized_commuting_states_are_identified_without_absolute_gain_calibration"]
        self.assertEqual([binder["name"] for binder in positive["statement"]["binders"] if binder["hypothesis"]],
            ["positive", "normalized", "commutes", "nonzero", "matched"])
        self.assertIn("↔", positive["type"])
        self.assertIn("miscalibrated", nodes[THERMAL_CALIBRATION +
            ".all_three_complete_records_agree_despite_relative_miscalibration"]["type"])
        self.assertIn(THERMAL_CALIBRATION + ".miscalibrated", report["roots"][0]["proofDeclarations"])
        self.assertIn("PhysicsLogic.Philosophy.Measurement.RecordAccessContext.record_constraint_holds_on_compatible_configuration",
            report["roots"][0]["proofDeclarations"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("not at every possible temperature", render(prepared, THERMAL_CALIBRATION_PAGE))

    def test_finite_sampling_definitions_retain_probability_and_actual_iteration(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Framework/EquilibriumSampling.lean").read_text())
        projection = index.visible[:index.resolve("PhysicsLogic.Framework.EquilibriumSamplingStructuralConstraint").start]
        projection += index.source[index.resolve(FINITE_KERNEL).start:
            index.resolve(FINITE_KERNEL + ".normalized_weights_have_an_actual_positive_state").start]
        projection += "\n" + "\n".join(index.resolve(FINITE_KERNEL + "." + name).visible
            for name in ("evolveSteps", "observableMean", "conditionalMean", "refresh"))
        projection += "\nend\nend FiniteTransitionKernel\nend PhysicsLogic.Framework\n"
        mutations = [(FINITE_KERNEL + "." + name, old, new) for name, old, new in (
            ("evolve", "kernel.transition initial final", "kernel.transition final initial"),
            ("evolve", "weight initial", "weight final"),
            ("StochasticAt", "0 ≤ kernel.transition", "-1 ≤ kernel.transition"),
            ("StochasticAt", "= 1", "= 2"),
            ("NormalizedWeightsAt", "0 ≤ weight state", "-1 ≤ weight state"),
            ("NormalizedWeightsAt", "= 1", "= 2"),
            ("StationaryAt", "∀ state", "∃ state"),
            ("StationaryAt", "kernel.evolve weight state", "weight state"),
            ("DetailedBalanceAt", "weight final *", "weight initial *"),
            ("DetailedBalanceAt", "kernel.transition final initial", "kernel.transition initial final"),
            ("NonvacuousFiniteStationaryUpdateAt", "kernel.StochasticAt ∧", "True ∧"),
            ("NonvacuousFiniteStationaryUpdateAt", "NormalizedWeightsAt weight ∧", "True ∧"),
            ("NonvacuousFiniteStationaryUpdateAt", "kernel.StationaryAt weight ∧", "True ∧"),
            ("NonvacuousFiniteStationaryUpdateAt", "0 < weight initial", "0 ≤ weight initial"),
            ("evolveSteps", "| 0, weight => weight", "| 0, _weight => fun _ => 0"),
            ("evolveSteps", "kernel.evolve (kernel.evolveSteps steps weight)", "kernel.evolve weight"),
            ("observableMean", "weight state * observable state", "(weight state + observable state)"),
            ("conditionalMean", "kernel.transition initial final", "kernel.transition final initial"),
            ("refresh", "(1 - probability)", "probability"),
            ("refresh", "if final = initial", "if final ≠ initial"),
            ("refresh", "probability * target final", "probability * target initial"),
            ("refresh", "probability * target final", "target final"),
        )]
        self.check_literal_definition_projection(projection, SAMPLING_FRAMEWORK,
            "tests/semantic_review/CheckFiniteSamplingDefinitions.lean", mutations, "FiniteSamplingDefinitionMutant")

    def test_finite_sampling_readbacks_retain_stationarity_and_absolute_contraction(self) -> None:
        page = replace(PERIODIC_SAMPLING_PAGE, module=SAMPLING_FRAMEWORK, directory=".",
            contract="tests/semantic_review/CheckFiniteSamplingResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[FINITE_KERNEL + "." + name for name in (
                "nonvacuous_stationary_update_iff_stochastic_normalized_stationary",
                "an_absolutely_contracting_mode_has_zero_asymptotic_mean")],
            module_alias="FiniteSamplingResultMutant")

    def test_periodic_sampling_definitions_retain_transition_and_empirical_observation(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/PeriodicSampling.lean").read_text())
        projection = index.visible[:index.resolve(PERIODIC_SAMPLING +
            ".the_target_is_the_equal_energy_canonical_distribution").start]
        projection += "\nend\nend " + PERIODIC_SAMPLING + "\n"
        mutations = [(PERIODIC_SAMPLING + "." + name, old, new) for name, old, new in (
            ("target", "1 / 2", "1 / 3"),
            ("prepared", "state = initial", "state ≠ initial"),
            ("prepared", "then 1 else 0", "then 1 else 1"),
            ("update", "then 1 - switching", "then switching"),
            ("update", "else switching", "else 1 - switching"),
            ("signal", "else -1", "else 0"),
            ("trajectory", "| 0 => initial", "| 0 => !initial"),
            ("trajectory", "!(trajectory initial steps)", "trajectory initial steps"),
            ("sampleMean", "Finset.range count", "Finset.range (count + 1)"),
            ("sampleMean", "signal (trajectory initial step)", "signal initial"),
            ("sampleMean", "/ count", "/ (count + 1)"),
        )]
        self.check_literal_definition_projection(projection, SAMPLING_FRAMEWORK,
            PERIODIC_SAMPLING_PAGE.definition_contract, mutations, "PeriodicSamplingDefinitionMutant",
            contract_module=PERIODIC_SAMPLING)

    def test_periodic_sampling_results_retain_probability_failure_and_recovery(self) -> None:
        # Iterated normalization is now used by uniform control; its exact
        # signature remains checked, while mutations target terminal results.
        self.check_independent_contracts(PERIODIC_SAMPLING_PAGE, include_primary=False,
            targets=[PERIODIC_SAMPLING + "." + name for name in (
                "all_alternating_sample_averages_converge_despite_failed_distribution_convergence",
                "a_negative_relaxation_mode_still_converges")],
            module_alias="PeriodicSamplingResultMutant")

    def test_periodic_sampling_graph_exposes_complete_laws_and_distinct_limits(self) -> None:
        report = extract_page(PERIODIC_SAMPLING_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 27)
        self.assertEqual(len(PERIODIC_SAMPLING_PAGE.exercises), 7)
        nodes = {node["name"]: node for node in report["nodes"]}
        self.assertEqual([field["name"] for field in nodes[FINITE_KERNEL]["fields"]],
            [FINITE_KERNEL + ".transition"])
        primary = nodes[report["primaryRoot"]]
        self.assertFalse(any(binder["hypothesis"] for binder in primary["statement"]["binders"]))
        for name in ("DetailedBalanceAt", "NonvacuousFiniteStationaryUpdateAt", "evolveSteps"):
            self.assertIn(FINITE_KERNEL + "." + name, report["roots"][0]["declarations"])
        for fragment in ("steps ≤ 1", "¬Tendsto", "target true"):
            self.assertIn(fragment, primary["type"])
        for name in ("target", "prepared", "update", "signal", "trajectory", "sampleMean"):
            self.assertIn(PERIODIC_SAMPLING + "." + name, nodes)
        average = nodes[PERIODIC_SAMPLING + ".all_alternating_sample_averages_converge_despite_failed_distribution_convergence"]
        for fragment in ("0 < tolerance", "∃ cutoff", "0 < cutoff", "cutoff ≤ count", "¬Tendsto"):
            self.assertIn(fragment, average["type"])
        error = nodes[PERIODIC_SAMPLING + ".every_nonempty_sample_has_the_actual_inverse_count_error"]
        self.assertEqual([binder["name"] for binder in error["statement"]["binders"] if binder["hypothesis"]], ["nonempty"])
        self.assertIn("0 < count", error["type"])
        relaxation = nodes[PERIODIC_SAMPLING + ".positive_switching_and_holding_restore_relaxation"]
        self.assertIn("0 < switching ∧ switching < 1", relaxation["type"])
        self.assertIn("|rate| < 1", nodes[FINITE_KERNEL + ".an_absolutely_contracting_mode_has_zero_asymptotic_mean"]["type"])
        context = nodes[SAMPLING_UNIFORM + ".lawComparison"]
        for fragment in ("NormalizedWeightsAt", "value = law state", "|first - second| ≤ error"):
            self.assertIn(fragment, context["body"])
        band = nodes[SAMPLING_UNIFORM + ".a_fixed_positive_gap_gives_one_uniform_relaxation_cutoff"]
        self.assertEqual([binder["type"] for binder in band["statement"]["binders"] if binder["hypothesis"]],
            ["0 < gap", "gap ≤ 1 / 2", "0 < tolerance"])
        for fragment in ("0 < gap", "gap ≤ 1 / 2", "∃ cutoff", "gap ≤ switching", "switching ≤ 1 - gap"):
            self.assertIn(fragment, band["type"])
        for name in ("a_positive_slow_update_has_large_error_at_any_proposed_count",
                "a_near_periodic_update_also_has_large_error_at_any_proposed_count"):
            slow = nodes[SAMPLING_UNIFORM + "." + name]["localStatementContext"]
            self.assertTrue(slow["reconstructionChecked"])
            self.assertEqual([entry["defined"] for entry in slow["entries"]], [False, True])
            self.assertEqual(slow["entries"][1]["name"], "switching")
            self.assertEqual(slow["entries"][1]["valueReferences"]["binders"], [0])
            self.assertIn("8 *", slow["entries"][1]["value"])
            self.assertIn("3 / 8", slow["conclusion"])
        final = nodes[SAMPLING_UNIFORM + ".pointwise_control_does_not_give_a_parameter_independent_burn_in"]
        self.assertIn("¬∃ cutoff", final["type"])
        for contract in (PERIODIC_SAMPLING_PAGE.contract, PERIODIC_SAMPLING_PAGE.definition_contract,
                *PERIODIC_SAMPLING_PAGE.additional_contracts):
            self.assertIn(contract, source_snapshot(ROOT))
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("not either original spatial or gauge algorithm", render(prepared, PERIODIC_SAMPLING_PAGE))

    def test_sampling_uniform_definition_rejects_weakened_probability_readout(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/PeriodicSampling.lean").read_text())
        projection = index.visible[:index.resolve(PERIODIC_SAMPLING +
            ".the_target_is_the_equal_energy_canonical_distribution").start]
        projection += "\nnamespace UniformControl\nopen PhysicsLogic.Paradigm.ScaleAndRegime\n"
        projection += index.resolve(SAMPLING_UNIFORM + ".lawComparison").visible
        projection += "\nend UniformControl\nend\nend " + PERIODIC_SAMPLING + "\n"
        mutations = [(SAMPLING_UNIFORM + ".lawComparison", old, new) for old, new in (
            ("observableIn := fun _ _ => True", "observableIn := fun _ _ => False"),
            ("value = law state", "value = law (!state)"),
            ("value = law state", "value = law true"),
            ("value = law state", "value ≤ law state"),
            ("NormalizedWeightsAt law", "(∑ state, law state) = 1"),
            ("NormalizedWeightsAt law", "∀ state, 0 ≤ law state"),
            ("|first - second| ≤ error", "first - second ≤ error"),
            ("|first - second| ≤ error", "|first - second| ≤ 2 * error"),
        )]
        self.check_literal_definition_projection(projection, SAMPLING_FRAMEWORK,
            "tests/semantic_review/CheckSamplingUniformDefinitions.lean", mutations,
            "SamplingUniformDefinitionMutant", contract_module=PERIODIC_SAMPLING)

    def test_sampling_uniform_results_retain_slow_updates_and_nonuniformity(self) -> None:
        page = replace(PERIODIC_SAMPLING_PAGE, contract="tests/semantic_review/CheckSamplingUniformResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[SAMPLING_UNIFORM + "." + name for name in (
                "a_near_periodic_update_also_has_large_error_at_any_proposed_count",
                "pointwise_control_does_not_give_a_parameter_independent_burn_in")],
            module_alias="SamplingUniformResultMutant")

    def test_sampling_slow_update_local_values_are_part_of_the_exact_contract(self) -> None:
        subprocess.run(["lake", "build", *PERIODIC_SAMPLING_PAGE.build_modules], cwd=ROOT,
            check=True, stdout=sys.stderr)
        search_path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT,
            text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True, timeout=60).stdout.strip()
        source = (ROOT / "tests/consumer/PhysicsLogicConsumer/PeriodicSampling.lean").read_text()
        index = LeanSourceIndex(source)
        declarations = [index.resolve(SAMPLING_UNIFORM + "." + name) for name in (
            "a_positive_slow_update_has_large_error_at_any_proposed_count",
            "a_near_periodic_update_also_has_large_error_at_any_proposed_count",
            "pointwise_control_does_not_give_a_parameter_independent_burn_in")]
        changed = source
        # Slower witnesses still prove the same qualitative obstruction, but
        # their local parameter values must not pass the original exact contract.
        for item in sorted(declarations, key=lambda item: item.start, reverse=True):
            self.assertIn("8 *", item.raw)
            changed = changed[:item.start] + item.raw.replace("8 *", "16 *") + changed[item.stop:]
        contract = ROOT / "tests/semantic_review/CheckSamplingUniformResults.lean"
        alias = "SamplingSlowLocalValueMutant"
        contract_source = contract.read_text().replace("import " + PERIODIC_SAMPLING + "\n",
            "import " + alias + "\n", 1)
        results = compile_mutation_cases(self.lean, [("original", source), ("slower", changed)],
            Path(alias + ".lean"), contract, search_path, timeout=300, contract_source=contract_source)
        for label, compiled, checked in results:
            with self.subTest(label=label):
                self.assertEqual(compiled.returncode, 0, compiled.stdout)
                self.assertEqual(checked.returncode, 0 if label == "original" else 1, checked.stdout)
                if label == "slower":
                    self.assertIn("type mismatch", checked.stdout.lower())

    def test_rejected_move_definitions_retain_events_waiting_and_correction(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/RejectedMoves.lean").read_text())
        projection = index.visible[:index.resolve(REJECTED_MOVES + ".the_actual_boltzmann_acceptance_values").start]
        projection += "\nend\nend " + REJECTED_MOVES + "\n"
        mutations = [(REJECTED_MOVES + "." + name, old, new) for name, old, new in (
            ("energy", "Real.log 2", "Real.log 3"),
            ("target", "then 1 / 3", "then 1 / 2"),
            ("proposal", "then 1 - q", "then q"),
            ("proposal", "after = before", "after ≠ before"),
            ("acceptance", "min 1", "max 1"),
            ("acceptance", "energy before - energy after", "energy after - energy before"),
            ("acceptedMass", "proposal q before after", "proposal q after after"),
            ("acceptedMass", "acceptance before after", "acceptance after before"),
            ("acceptanceRate", "acceptedMass q before after", "acceptedMass q after before"),
            ("attempts", "after = before", "after ≠ before"),
            ("attempts", "1 - acceptanceRate q before", "0"),
            ("attempts", "acceptanceRate q before", "acceptanceRate q after"),
            ("retained", "acceptanceRate q before", "acceptanceRate q after"),
            ("retained", "/ acceptanceRate q before", "/ 1"),
            ("retainedLaw", "target state * acceptanceRate q state /", "target state / acceptanceRate q state /"),
            ("retainedLaw", "∑ state, target state * acceptanceRate q state", "∑ state, target state"),
            ("firstAcceptedBy", "Finset.range count", "Finset.range (count + 1)"),
            ("firstAcceptedBy", "1 - acceptanceRate q before", "acceptanceRate q before"),
            ("firstAcceptedBy", "^ rejected", "^ (rejected + 1)"),
            ("firstAcceptedBy", "acceptedMass q before after", "acceptedMass q after before"),
            ("reweightedLaw", "(retainedLaw q state / acceptanceRate q state)", "(retainedLaw q state * acceptanceRate q state)"),
            ("reweightedLaw", "∑ state, retainedLaw q state / acceptanceRate q state", "∑ state, retainedLaw q state"),
            ("prepared", "then 0 else 1", "then 1 else 0"),
        )]
        self.check_literal_definition_projection(projection, SAMPLING_FRAMEWORK,
            REJECTED_MOVES_PAGE.definition_contract, mutations, "RejectedMoveDefinitionMutant",
            contract_module=REJECTED_MOVES)

    def test_rejected_move_results_retain_physical_conditioning_and_changed_limit(self) -> None:
        self.check_independent_contracts(REJECTED_MOVES_PAGE, include_primary=True,
            targets=[REJECTED_MOVES + "." + name for name in (
                "waiting_through_rejections_gives_the_retained_transition",
                "first_acceptance_and_survival_have_total_probability_one",
                "retained_events_have_the_acceptance_weighted_canonical_law",
                "deleting_rejections_biases_the_high_energy_population",
                "inverse_acceptance_weighting_recovers_the_stationary_canonical_law",
                "accepted_self_proposals_are_not_rejected_moves",
                "deleting_rejections_changes_the_limit_even_when_both_chains_converge")],
            module_alias="RejectedMoveResultMutant")

    def test_rejected_move_graph_exposes_actual_conditioning_and_distinct_clocks(self) -> None:
        report = extract_page(REJECTED_MOVES_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 16)
        self.assertEqual(len(REJECTED_MOVES_PAGE.exercises), 6)
        nodes = {node["name"]: node for node in report["nodes"]}
        for name in ("energy", "target", "proposal", "acceptance", "acceptedMass", "acceptanceRate", "attempts",
                "retained", "retainedLaw", "firstAcceptedBy", "reweightedLaw", "prepared"):
            self.assertIn(REJECTED_MOVES + "." + name, nodes)
        self.assertIn("min 1", nodes[REJECTED_MOVES + ".acceptance"]["body"])
        self.assertIn("energy before - energy after", nodes[REJECTED_MOVES + ".acceptance"]["body"])
        self.assertIn("1 - acceptanceRate q before", nodes[REJECTED_MOVES + ".attempts"]["body"])
        primary = nodes[report["primaryRoot"]]
        self.assertFalse(any(b["hypothesis"] for b in primary["statement"]["binders"]))
        for fragment in ("Tendsto", "1 / 3", "2 / 5"):
            self.assertIn(fragment, primary["type"])
        self.assertIn(FINITE_KERNEL + ".positive_refresh_probability_gives_actual_distribution_convergence",
            report["roots"][0]["proofDeclarations"])
        conditioning = nodes[REJECTED_MOVES + ".retained_events_have_the_acceptance_weighted_canonical_law"]
        self.assertEqual([b["name"] for b in conditioning["statement"]["binders"] if b["hypothesis"]], ["domain"])
        self.assertIn("0 < q ∧ q ≤ 1", conditioning["type"])
        self.assertIn("0 < ∑", conditioning["type"])
        partition = nodes[REJECTED_MOVES + ".first_acceptance_and_survival_have_total_probability_one"]
        for fragment in ("0 ≤", "firstAcceptedBy", "^ count", "= 1"):
            self.assertIn(fragment, partition["type"])
        self.assertIn("2 / 3", nodes[REJECTED_MOVES + ".accepted_self_proposals_are_not_rejected_moves"]["type"])
        correction = nodes[REJECTED_MOVES + ".inverse_acceptance_weighting_recovers_the_stationary_canonical_law"]
        self.assertIn("0 < q ∧ q ≤ 1", correction["type"])
        self.assertIn("reweightedLaw q state = target state", correction["type"])
        for contract in (REJECTED_MOVES_PAGE.contract, REJECTED_MOVES_PAGE.definition_contract,
                *REJECTED_MOVES_PAGE.additional_contracts):
            self.assertIn(contract, source_snapshot(ROOT))
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("not the original rigid-disk simulation", render(prepared, REJECTED_MOVES_PAGE))

    def test_locality_averaging_definitions_reject_changed_response_maps_or_law(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/BellLocality.lean").read_text())
        projection = index.source[:index.resolve(LOCALITY_CONSUMER + ".spin").start]
        projection += "\nnamespace Averaging\n" + index.source[
            index.resolve(LOCALITY_AVERAGING + ".outcomeLaw").start:
            index.resolve(LOCALITY_AVERAGING + ".factorized_responses_have_local_probability_marginals").start]
        projection += "\nend Averaging\nend " + LOCALITY_CONSUMER + "\nend\n"
        mutations = [(LOCALITY_AVERAGING + "." + name, old, new) for name, old, new in (
            ("outcomeLaw", "model.left left right hidden", "model.left right left hidden"),
            ("outcomeLaw", "model.right left right hidden", "model.right right left hidden"),
            ("outcomeLaw", "model.right left right hidden", "model.left left right hidden"),
            ("outcomeLaw", "distribution.map", "(PMF.pure false).map"),
            ("fairCoin", "(1 / 2)", "(0)"),
            ("remotePermutation", "fun _ right hidden => Bool.xor right hidden",
                "fun left _ hidden => Bool.xor left hidden"),
            ("remotePermutation", "fun _ _ hidden => hidden", "fun _ right hidden => Bool.xor right hidden"),
            ("localRealization", "fun _ _ hidden => hidden", "fun _ _ hidden => !hidden"),
            ("localRealization", "Bool.xor right hidden", "hidden"),
        )]
        self.assertEqual(len(mutations), 9)
        self.check_literal_definition_projection(projection, LOCAL_RESPONSE,
            LOCALITY_SUPPORT_PAGE.definition_contract, mutations, "LocalityAveragingDefinitionMutant",
            contract_module=LOCALITY_CONSUMER)

    def test_locality_framework_readbacks_reject_weakened_pointwise_equivalence(self) -> None:
        page = replace(LOCALITY_SUPPORT_PAGE, module=LOCAL_RESPONSE, directory=".",
            contract="tests/semantic_review/CheckLocalitySupportFramework.lean")
        # The first two read-backs are intermediate lemmas of the final
        # equivalence; all three complete signatures are independently checked.
        self.check_independent_contracts(page, include_primary=False,
            targets=[LOCAL_RESPONSE + ".admits_local_factorization_iff_pointwise_no_signalling"],
            module_alias="LocalitySupportFrameworkMutant")

    def test_locality_averaging_results_reject_lost_probability_and_model_distinctions(self) -> None:
        self.check_independent_contracts(LOCALITY_SUPPORT_PAGE, include_primary=False,
            targets=[LOCALITY_AVERAGING + "." + name for name in (
                "factorized_responses_have_local_probability_marginals",
                "both_hidden_values_have_probability_one_half",
                "both_operational_marginals_are_the_same_fair_law",
                "the_joint_law_changes_even_though_both_marginals_do_not",
                "a_common_joint_law_does_not_identify_locality_of_the_response_model")],
            module_alias="LocalityAveragingResultMutant")

    def test_locality_graph_exposes_pointwise_and_averaged_scopes(self) -> None:
        report = extract_page(LOCALITY_SUPPORT_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 13)
        self.assertEqual(len(LOCALITY_SUPPORT_PAGE.exercises), 4)
        nodes = {node["name"]: node for node in report["nodes"]}
        for structure in ("BipartiteResponses", "LocalResponses"):
            self.assertEqual([field["name"] for field in nodes[LOCAL_RESPONSE + "." + structure]["fields"]],
                [LOCAL_RESPONSE + "." + structure + "." + name for name in ("left", "right")])
        closure = report["roots"][0]["declarations"]
        for name in ("outcomeLaw", "fairCoin", "remotePermutation", "localRealization"):
            self.assertIn(LOCALITY_AVERAGING + "." + name, closure)
        self.assertIn(".map", nodes[LOCALITY_AVERAGING + ".outcomeLaw"]["body"])
        self.assertIn("bernoulli", nodes[LOCALITY_AVERAGING + ".fairCoin"]["body"])
        for name in ("deterministic_support_no_signalling_iff_remote_setting_independence",
                     "admits_local_factorization_iff_remote_setting_independence",
                     "admits_local_factorization_iff_pointwise_no_signalling"):
            node = nodes[LOCAL_RESPONSE + "." + name]
            self.assertIn("↔", node["type"])
            self.assertFalse(any(binder["hypothesis"] for binder in node["statement"]["binders"]))
        marginals = nodes[LOCALITY_AVERAGING + ".both_operational_marginals_are_the_same_fair_law"]
        self.assertIn("Prod.fst", marginals["type"])
        self.assertIn("Prod.snd", marginals["type"])
        self.assertIn("¬" + LOCAL_RESPONSE + ".AdmitsLocalFactorization remotePermutation",
            nodes[report["primaryRoot"]]["type"])
        self.assertIn(LOCAL_RESPONSE + ".admits_local_factorization_iff_pointwise_no_signalling",
            report["roots"][0]["proofDeclarations"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("does not violate a Bell inequality", render(prepared, LOCALITY_SUPPORT_PAGE))

    def test_nuclear_amplitude_definitions_reject_wrong_normalization_and_insertion(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Framework/LargeScatteringLengthResummation.lean").read_text())
        names = ("denominator", "reducedAmplitude", "sMatrix", "ElasticUnitaryAt", "OpticalTheoremAt",
            "NonvacuousElasticSWaveAt", "LinearizedOpticalTheoremAt", "opticalDefect", "inverseRangeCorrection",
            "contactDenominator", "contactAmplitude", "contactInsertionAmplitude",
            "phaseApproximationContext", "amplitudeApproximationContext")
        projection = index.source[:index.source.index("namespace PhysicsLogic.Framework\n")]
        projection += "namespace " + ELASTIC_AMPLITUDE + "\nnoncomputable section\nopen PhysicsLogic.Paradigm.ScaleAndRegime\n"
        projection += "\n".join(index.resolve(ELASTIC_AMPLITUDE + "." + name).visible for name in names)
        projection += "\nend\nend " + ELASTIC_AMPLITUDE + "\n"
        mutations = [(ELASTIC_AMPLITUDE + "." + name, old, new) for name, old, new in (
            ("denominator", " - Complex.I", " + Complex.I"),
            ("reducedAmplitude", "(denominator effectiveRangeFunction momentum)⁻¹", "denominator effectiveRangeFunction momentum"),
            ("sMatrix", "2 * Complex.I", "Complex.I"),
            ("ElasticUnitaryAt", "= 1", "= 0"),
            ("OpticalTheoremAt", "momentum * Complex.normSq", "Complex.normSq"),
            ("NonvacuousElasticSWaveAt", "0 < momentum", "0 ≤ momentum"),
            ("LinearizedOpticalTheoremAt", "2 * momentum", "momentum"),
            ("opticalDefect", " - momentum", " + momentum"),
            ("inverseRangeCorrection", "leading ^ 2", "leading"),
            ("contactDenominator", " + Complex.I", " - Complex.I"),
            ("contactAmplitude", "-(coupling : Complex)", "(coupling : Complex)"),
            ("contactInsertionAmplitude", "momentum ^ 2", "momentum ^ 1"),
            ("phaseApproximationContext", "observableIn := fun momentum band => momentum ∈ band",
                "observableIn := fun momentum band => momentum ∉ band"),
            ("phaseApproximationContext", "value = phase momentum", "value = 0"),
            ("phaseApproximationContext", "0 < momentum", "0 ≤ momentum"),
            ("phaseApproximationContext", "|left - right| ≤ error", "|left - right| ≥ error"),
            ("amplitudeApproximationContext", "reducedAmplitude phase momentum", "reducedAmplitude momentum phase"),
            ("amplitudeApproximationContext", "‖left - right‖ ≤ error", "‖left - right‖ ≤ error ^ 2"),
        )]
        self.assertEqual(len(mutations), 18)
        self.check_literal_definition_projection(projection, NUCLEAR_AMPLITUDE_MODULE,
            "tests/semantic_review/CheckNuclearAmplitudeDefinitions.lean", mutations, "NuclearAmplitudeDefinitionMutant")

    def test_elastic_specification_reduction_preserves_the_full_physical_contract(self) -> None:
        self.check_isolated_public_theorem_contracts(NUCLEAR_AMPLITUDE_MODULE,
            "tests/semantic_review/CheckElasticSpecificationReduction.lean",
            [ELASTIC_AMPLITUDE + "." + name for name in (
                "nonvacuous_elastic_s_wave_iff_explicit_amplitude",
                "nonvacuous_elastic_s_wave_iff_amplitude_and_unitarity",
                "nonvacuous_elastic_s_wave_has_unitarity_and_optical_theorem")],
            "ElasticSpecificationReductionMutant")

    def test_elastic_specification_consumers_keep_both_laws_and_the_zero_boundary(self) -> None:
        page = replace(NUCLEAR_TRUNCATION_PAGE,
            contract="tests/semantic_review/CheckElasticSpecificationBoundary.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[NUCLEAR_CONSUMER + "." + name for name in (
                "the_real_phase_formula_supplies_both_unitarity_readouts",
                "zero_contact_is_unitary_but_outside_the_finite_inverse_range_chart")],
            module_alias="ElasticSpecificationBoundaryMutant")

    def test_ksw_pointwise_argument_preserves_the_source_formula_and_existing_client(self) -> None:
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWPointwiseUnitarity.lean",
            [KSW_SOURCE + ".real_contact_bubble_formula_has_unitary_source_normalization"],
            "KSWPointwiseUnitarityMutant")

    def test_ksw_observable_normalization_consumes_the_upstream_formula(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        framework = index.resolve(KSW_SOURCE + ".NuclearScatteringFramework")
        for field in ("formulaNucleonMassRepresentsAt", "formulaSubtractionScaleFamilyRepresentsAt",
                      "formulaMomentumFamilyRepresentsAt", "LoopIntegralValue",
                      "renormalizedLoopIntegralValue", "pdsLoopFormulaValue",
                      "formulaZeroPowerPDSLoopFamilyRepresentsAt",
                      "formulaPDSAmplitudeFamilyRepresentsAt", "pdsAmplitudeFormulaValue",
                      "pionlessPDSFormulaReadout :", "pionlessOnShellEnergyValueAt :"):
            self.assertNotIn(field, framework.visible)
        name = KSW_SOURCE + ".NuclearScatteringFramework.PionlessUnitarityCalculation"
        declaration = index.resolve(name)
        projection = index.source[:declaration.start] + declaration.visible
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        # These preservation proofs are checked independently below. Mutated
        # definitions must compile before their literal contracts reject them.
        preservation = [index.resolve(KSW_SOURCE + "." + suffix) for suffix in (
            "PionlessPDSFormulaReadout.on_shell_energy_iff_nonrelativistic_dispersion",
            "NuclearScatteringFramework.generated_pds_readout_has_nonrelativistic_shell",
            "NuclearScatteringFramework.pds_readout_eq_generated_iff_kinematics_and_shell")]
        for item in sorted(preservation, key=lambda item: item.start, reverse=True):
            projection = projection[:item.start] + projection[item.stop:]
        mutations = [(name, old, new) for old, new in (
                ("framework.EquationSixPDSAmplitudeFormulaAt →", "framework.EquationSixPDSAmplitudeFormulaAt ∧"),
                ("Complex.I *", "-Complex.I *"),
                ("channel scale momentum)⁻¹", "channel scale momentum)"),
                ("channel scale momentum ≠ 0", "channel scale momentum = 0"),
            )]
        interpretation = KSW_SOURCE + ".NuclearScatteringFramework.PionlessPDSFormulaReadoutRepresentsSelectedPhysicsAt"
        readout = KSW_SOURCE + ".NuclearScatteringFramework.pionlessPDSFormulaReadout"
        energy = KSW_SOURCE + ".NuclearScatteringFramework.pionlessOnShellEnergyValueAt"
        mutations += [(energy, old, new) for old, new in (
            ("momentum ^ 2", "momentum ^ 1"),
            ("/ framework.nucleonMassValue", "/ (2 * framework.nucleonMassValue)"),
            ("/ framework.nucleonMassValue", "* framework.nucleonMassValue"),
        )]
        mutations += [(readout, old, new) for old, new in (
            ("nucleonMassValue := framework.nucleonMassValue", "nucleonMassValue := 2 * framework.nucleonMassValue"),
            ("subtractionScaleValueAt := framework.subtractionScaleValueAt", "subtractionScaleValueAt := fun _ => 0"),
            ("momentumValueAt := framework.momentumValue", "momentumValueAt := fun _ => 0"),
            ("centerOfMassEnergyValueAt := framework.pionlessOnShellEnergyValueAt", "centerOfMassEnergyValueAt := fun _ => 0"),
            ("contactPolynomialValueAt := framework.pionlessContactPolynomialValueAt", "contactPolynomialValueAt := fun _ _ _ => 0"),
            ("pdsLoopValueAt := framework.pionlessPDSLoopValueAt", "pdsLoopValueAt := fun _ _ _ _ => 0"),
            ("pdsAmplitudeValueAt := framework.pionlessPDSAmplitudeValueAt", "pdsAmplitudeValueAt := fun _ _ _ => 0"),
        )]
        mutations += [(interpretation, old, new) for old, new in (
            ("framework.formulaOnShellEnergyFamilyRepresentsAt\n      framework.pionlessPDSFormulaReadout.centerOfMassEnergyValueAt", "True"),
            ("framework.formulaContactPolynomialRepresentsAt\n      framework.pionlessPDSFormulaReadout.contactPolynomialValueAt", "True"),
        )]
        loop = KSW_SOURCE + ".NuclearScatteringFramework.pdsLoopIntegralObtained"
        mutations += [(loop, old, new) for old, new in (
            ("pdsLoopValueAt 0", "pdsLoopValueAt 1"),
            ("-((framework.nucleonMassValue", "((framework.nucleonMassValue"),
            ("4 * Real.pi", "2 * Real.pi"),
            ("framework.subtractionScaleValueAt scale", "(0 : Real)"),
        )]
        mutations.append((KSW_SOURCE + ".NuclearScatteringFramework.PDSLoopCalculation",
            "framework.EquationFivePDSLoopFormulaAt", "True"))
        formula = KSW_SOURCE + ".NuclearScatteringFramework.pdsAmplitudeFormulaValue"
        mutations.append((formula, "-framework.pionlessPDSFormulaReadout.contactPolynomialValueAt",
            "framework.pionlessPDSFormulaReadout.contactPolynomialValueAt"))
        obtained = KSW_SOURCE + ".NuclearScatteringFramework.pdsAmplitudeObtained"
        mutations += [(obtained, old, new) for old, new in (
            ("≠ 0 ∧", "= 0 ∧"),
            ("framework.pionlessPDSFormulaReadout.pdsAmplitudeValueAt channel scale momentum",
             "(0 : Complex)"),
        )]
        mutations.append((KSW_SOURCE + ".NuclearScatteringFramework.BubbleResummationCalculation",
            "framework.EquationSixPDSAmplitudeFormulaAt", "True"))
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWObservableMatchingDefinitions.lean",
            mutations, "KSWObservableNormalizationDefinitionMutant")

    def test_ksw_coupled_kinematics_use_the_same_mass_and_momentum(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        namespace = KSW_SOURCE + ".NuclearScatteringFramework"
        fields = index.resolve(namespace).visible
        for removed in ("formulaCoupledNucleonMassRepresentsAt", "formulaCoupledMomentumFamilyRepresentsAt",
                        "coupledSMatrixFormulaReadout :", "CoupledAmplitudeValue :", "CoupledObservableValue :",
                        "formulaCoupledAmplitudeFamilyRepresentsAt", "formulaCoupledObservableFamilyRepresentsAt",
                        "zeroCoupledAmplitudeValue", "zeroCoupledObservableValue",
                        "coupledAmplitudeComponentValueAt :", "coupledObservableValueAt :",
                        "formulaCoupledSMatrixMinusIdentityValueAt :"):
            self.assertNotIn(removed, fields)
        target = namespace + ".coupledSMatrixFormulaReadout"
        first = index.resolve(namespace + ".formulaCoupledSMatrixMinusIdentityValueAt")
        last = index.resolve(namespace + ".LeadingAmplitudeDeterminesPhaseCalculation")
        definitions = [item.visible for item in index.declarations
                       if first.start <= item.start <= last.start and item.kind in {"def", "abbrev"}]
        projection = index.source[:first.start] + "\n".join(definitions)
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        mutations = [(target, old, new) for old, new in (
            ("nucleonMassValue := framework.nucleonMassValue", "nucleonMassValue := 2 * framework.nucleonMassValue"),
            ("momentumValueAt := framework.momentumValue", "momentumValueAt := fun p => -framework.momentumValue p"),
            ("amplitudeComponentValueAt := framework.formulaCoupledAmplitudeValueAt",
             "amplitudeComponentValueAt := framework.formulaCoupledSMatrixMinusIdentityValueAt"),
            ("sMatrixMinusIdentityComponentValueAt := framework.formulaCoupledSMatrixMinusIdentityValueAt",
             "sMatrixMinusIdentityComponentValueAt := framework.formulaCoupledAmplitudeValueAt"),
            ("phaseObservableValueAt := framework.formulaCoupledPhaseObservableValueAt",
             "phaseObservableValueAt := fun c p o n => -framework.formulaCoupledPhaseObservableValueAt c p o n"),
        )]
        mutations += [(first.name, old, new) for old, new in (
            ("Complex.I *", "(-Complex.I) *"),
            ("2 * Real.pi", "4 * Real.pi"),
            ("framework.momentumValue momentum", "(1 : Real)"),
            ("framework.nucleonMassValue", "(1 : Real)"),
            ("channel momentum component order", "channel momentum .sToS order"),
        )]
        mutations += [(namespace + ".LeadingAmplitudeDeterminesPhaseCalculation", old, "True") for old in (
            "framework.DisplayedCoupledSMatrixFormulaAt channel framework.leadingOrder",
            "framework.coupledSMatrixFormulaReadout.ZeroPhaseBranchAt channel framework.leadingOrder",
        )]
        mutations += [(namespace + "." + name, old, old[:-1] + "1") for name, old in (
            ("leadingCoupledAmplitudeOnlySComponent", ".sToD framework.leadingOrder = 0"),
            ("leadingMixingAngleZero", "= 0"), ("leadingDWavePhaseZero", "= 0"))]
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWCoupledKinematics.lean", mutations, "KSWCoupledKinematicsMutant")

    def test_ksw_coupled_normalization_preserves_full_readout_and_source_results(self) -> None:
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWCoupledResults.lean",
            [KSW_SOURCE + ".NuclearScatteringFramework." + name for name in (
                "coupled_readout_eq_generated_iff_normalized",
                "displayed_coupled_formula_iff_phase_matrix",
                "old_coupled_formula_iff_generated_and_normalized",
                "coupled_channel_leading_order_forces_zero_mixing_and_d_wave",
                "coupled_channel_calculation_retains_displayed_s_matrix_formula",
                "coupled_channel_predictions_are_parameter_free_after_s_wave_fit",
                "coupled_channel_calculation_has_nonuniform_observable_order",
                "coupled_calculation_reaches_common_phase_degree_one",
                "coupled_coverage_is_downward_closed",
                "coupled_coverage_successor_iff",
                "coupled_coverage_matches_input_iff_downward_closed",
                "coupled_calculation_leaves_second_degree_coefficients_unavailable")] +
            [KSW_SOURCE + ".CoupledSMatrixFormulaReadout.phase_matrix_first_variation_at_unmixed_background"],
            "KSWCoupledResultMutant", open_namespaces=(KSW_SOURCE,),
            elaboration_options=("backward.isDefEq.respectTransparency false",),
            local_context=(
                "universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit\n"
                "variable {Channel : Type uChannel} {Scale : Type uScale} {Momentum : Type uMomentum}\n"
                "  {Coupling : Type uCoupling} {Term : Type uTerm} {Order : Type uOrder}\n"
                "  {Regime : Type uRegime} {Fit : Type uFit}\n"))

    def test_ksw_coupled_accuracy_is_relative_to_the_leading_phase_degree(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        degree = index.resolve(KSW_SOURCE + ".CoupledObservable.leadingPhaseDegree")
        projection = index.source[:degree.start] + degree.visible + "\nend " + KSW_SOURCE + "\n"
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWCoupledDegree.lean", [(degree.name, old, new) for old, new in (
                (".sWave => 0", ".sWave => 1"),
                (".mixingAngle | .dWave => 1", ".mixingAngle | .dWave => 0"),
                (".mixingAngle | .dWave => 1", ".mixingAngle | .dWave => 2"),
            )], "KSWCoupledDegreeMutant")
        frame = KSW_SOURCE + ".NuclearScatteringFramework."
        first = index.resolve(frame + "subleadingSPhaseCalculated")
        last = index.resolve(frame + "CoupledChannelCalculation")
        definitions = [item.visible for item in index.declarations
                       if first.start <= item.start <= last.start and item.kind in {"def", "abbrev"}]
        projection = index.source[:first.start] + "\n".join(definitions)
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        mutations = [(frame + name, old, new) for name, old, new in (
            ("subleadingSPhaseCalculated", "CoupledObservable.sWave.leadingPhaseDegree + 1",
             "CoupledObservable.sWave.leadingPhaseDegree"),
            ("mixingAndDWaveOnlyLeadingOrder", "channel .mixingAngle CoupledObservable.mixingAngle.leadingPhaseDegree",
             "channel .mixingAngle 0"),
            ("mixingAndDWaveOnlyLeadingOrder", "CoupledObservable.mixingAngle.leadingPhaseDegree + 1",
             "CoupledObservable.mixingAngle.leadingPhaseDegree"),
            ("mixingAndDWaveOnlyLeadingOrder", "channel .dWave CoupledObservable.dWave.leadingPhaseDegree",
             "channel .dWave 0"),
            ("mixingAndDWaveOnlyLeadingOrder", "CoupledObservable.dWave.leadingPhaseDegree + 1",
             "CoupledObservable.dWave.leadingPhaseDegree"),
            ("mixingAndDWaveParameterFreeAtDeclaredOrder", "CoupledObservable.mixingAngle.leadingPhaseDegree", "0"),
            ("mixingAndDWaveParameterFreeAtDeclaredOrder", "CoupledObservable.dWave.leadingPhaseDegree", "0"),
        )]
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWCoupledAccuracy.lean", mutations, "KSWCoupledAccuracyMutant")

    def test_ksw_coupled_calculation_coverage_requires_every_lower_degree(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        frame = KSW_SOURCE + ".NuclearScatteringFramework"
        self.assertNotIn("coupledObservableCalculatedThrough :", index.resolve(frame).visible)
        self.assertIn("coupledPhaseCoefficientAvailable :", index.resolve(frame).visible)
        declaration = index.resolve(frame + ".coupledObservableCalculatedThrough")
        projection = index.source[:declaration.start] + declaration.visible
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWCoupledCoverage.lean", [(declaration.name, old, new) for old, new in (
                ("∀ n,", "∃ n,"),
                ("n <= degree", "n < degree"),
                ("n <= degree", "0 < n ∧ n <= degree"),
                ("channel observable n", "channel observable degree"),
                ("channel observable n", "channel .sWave n"),
            )], "KSWCoupledCoverageMutant")

    def test_ksw_observable_matching_preserves_the_complete_source_route(self) -> None:
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWObservableMatchingResults.lean",
            [KSW_SOURCE + ".PionlessPDSFormulaReadout.on_shell_energy_iff_nonrelativistic_dispersion"] +
            [KSW_SOURCE + ".NuclearScatteringFramework." + name for name in (
                "generated_pds_readout_has_nonrelativistic_shell",
                "pds_readout_eq_generated_iff_kinematics_and_shell",
                "pds_subtraction_yields_loop_integral",
                "bubble_chain_and_loop_yield_full_amplitude",
                "observable_normalization_and_upstream_formula_iff_contact_readout",
                "pds_amplitude_has_unitary_s_wave_form",
                "pionless_observable_matching_constrains_the_bubble_contact",
                "pds_bubble_resummation_yields_pionless_amplitude")],
            "KSWObservableMatchingResultMutant", open_namespaces=(KSW_SOURCE,),
            local_context=(
                "universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit\n"
                "variable {Channel : Type uChannel} {Scale : Type uScale} {Momentum : Type uMomentum}\n"
                "  {Coupling : Type uCoupling} {Term : Type uTerm} {Order : Type uOrder}\n"
                "  {Regime : Type uRegime} {Fit : Type uFit}\n"))

    def test_ksw_contact_counting_preserves_topology_and_derivative_factors(self) -> None:
        module = KSW_SOURCE + ".ContactPowerCounting"
        source = (ROOT / (module.replace(".", "/") + ".lean")).read_text()
        projection = source[:source.index("private theorem enhanced_vertex_sum")]
        projection += "\nend " + module + "\n"
        mutations = [(module + ".momentumOrder", old, new) for old, new in (
            ("2 * (n : Int)", "1 * (n : Int)"),
            ("vertices.length - 1", "vertices.length"),
            ("loopOrder *", "(-loopOrder) *"),
        )]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckKSWContactCountingDefinitions.lean",
            mutations, "KSWContactCountingDefinitionMutant")

    def test_ksw_contact_counting_derives_the_infinite_sector_and_single_insertion(self) -> None:
        module = KSW_SOURCE + ".ContactPowerCounting"
        index = LeanSourceIndex((ROOT / (module.replace(".", "/") + ".lean")).read_text())
        helpers = [index.resolve(module + "." + name) for name in (
            "zero_sum_iff_leading_contacts", "one_sum_iff_single_derivative_contact",
            "augmented_vertex_sum", "first_correction_vertex_sum")]
        self.assertTrue(all(helper is not None for helper in helpers))
        self.check_isolated_public_theorem_contracts(module,
            "tests/semantic_review/CheckKSWContactCountingResults.lean",
            [module + "." + name for name in (
                "leading_bubble_chain_order",
                "unbounded_leading_bubbles_iff_source_orders",
                "first_correction_sector_iff_minimal_contact_orders",
                "minimal_orders_select_leading_bubbles_and_one_derivative_insertion",
                "enhanced_counting_requires_all_leading_bubbles_and_only_one_first_correction",
                "no_finite_loop_cutoff_is_complete_at_leading_order",
                "natural_counting_bounds_loop_count",
                "two_derivative_insertions_are_beyond_the_first_correction",
                "leading_contact_occurrences_unbounded_through_first_correction",
                "derivative_contact_occurrences_bounded_through_first_correction",
                "single_derivative_insertion_has_unbounded_loop_dressing")],
            "KSWContactCountingResultMutant",
            local_context="\n".join(helper.visible for helper in helpers))

    def test_ksw_bubble_requirement_is_selected_diagram_content_not_a_flag(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        framework = KSW_SOURCE + ".NuclearScatteringFramework"
        self.assertNotRegex(index.resolve(framework).visible, r"(?m)^\s+bubbleChainRequired\s*:")
        for field in ("loopHasOrderMomentum", "couplingScalingEstablished", "pionlessLeadingContactOrderAt"):
            self.assertNotRegex(index.resolve(framework).visible, rf"(?m)^\s+{field}\s*:")
        target = framework + ".bubbleChainRequired"
        declaration = index.resolve(target)
        projection = index.source[:declaration.start] + declaration.visible
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWBubbleRequirementDefinitions.lean",
            [(target, old, new) for old, new in (
                ("forall cutoff : Nat, exists loops : Nat", "exists cutoff : Nat, forall loops : Nat"),
                ("cutoff < loops", "loops < cutoff"),
                ("channel scale momentum)", "framework.singletChannel scale momentum)"),
                ("(framework.pionlessBubbleLoopOrderAt scale momentum)", "(0 : Int)"),
                ("List.replicate (loops + 1) 0", "List.replicate (loops + 1) 1"),
                ("= -1", "= 0"),
            )] + [
                (framework + ".pionlessLeadingContactOrderAt", "scale momentum 0", "scale momentum 1"),
                (framework + ".loopHasOrderMomentum", "scale momentum = 1", "scale momentum = 0"),
                (framework + ".couplingScalingEstablished", "forall n,", "exists n,"),
                (framework + ".couplingScalingEstablished", "momentum n =", "momentum 0 ="),
            ], "KSWBubbleRequirementDefinitionMutant")

    def test_ksw_source_orders_derive_the_shared_bubble_requirement(self) -> None:
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWBubbleRequirementResults.lean",
            [KSW_SOURCE + ".NuclearScatteringFramework." + name for name in (
                "bubble_chain_required_iff_source_orders",
                "enhanced_scaling_selects_the_resummed_sector",
                "bubble_chain_realizes_shared_resummation_requirement")],
            "KSWBubbleRequirementResultMutant", open_namespaces=(KSW_SOURCE,),
            local_context=(
                "universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit\n"
                "variable {Channel : Type uChannel} {Scale : Type uScale} {Momentum : Type uMomentum}\n"
                "  {Coupling : Type uCoupling} {Term : Type uTerm} {Order : Type uOrder}\n"
                "  {Regime : Type uRegime} {Fit : Type uFit}\n"))

    def test_ksw_contact_interpretation_keeps_uniform_bounds_and_vertex_counts(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        module = KSW_SOURCE + ".ContactPowerCounting"
        name = module + ".InterpretsContactCountingAt"
        projection = index.source[:index.source.index("namespace " + KSW_SOURCE + "\n")]
        projection += "open PhysicsLogic.Paradigm\nnamespace " + module
        projection += "\nuniverse uTerm uOrder uRegime\n" + index.resolve(name).visible + "\nend " + module + "\n"
        mutations = [(name, old, new) for old, new in (
            ("∀ n q (_ : q <= 0), context.contributesAt", "∀ n q, context.contributesAt"),
            ("∀ n q (_ : q <= 0), context.retainedThrough", "∀ n q, context.retainedThrough"),
            ("q <= 0), context.contributesAt", "q < 0), context.contributesAt"),
            ("q <= 0), context.retainedThrough", "q < 0), context.retainedThrough"),
            ("contributesAt (contact n)", "contributesAt (contact 0)"),
            ("couplingOrder n + 2 * (n : Int) = q", "couplingOrder n + 2 * (n : Int) <= q"),
            ("loopOrder vertices <= q", "loopOrder vertices < q"),
            ("couplingOrder n + 2 * (n : Int) = q", "couplingOrder 0 + 2 * (n : Int) = q"),
            ("couplingOrder n + 2 * (n : Int) = q", "couplingOrder n = q"),
            ("couplingOrder n + 2 * (n : Int) = q", "∃ vertices : List Nat, vertices ≠ [] ∧ n ∈ vertices ∧ momentumOrder couplingOrder loopOrder vertices = q"),
            ("momentumOrder couplingOrder loopOrder vertices <= q", "momentumOrder couplingOrder 0 vertices <= q"),
            ("∀ bound : Nat, ∃ vertices", "∃ bound : Nat, ∃ vertices"),
            ("bound < vertices.count n", "bound < vertices.length - 1"),
            ("vertices.count n <= bound", "vertices.length - 1 <= bound"),
            ("∃ bound : Nat, ∀ vertices : List Nat,", "∀ vertices : List Nat, ∃ bound : Nat,"),
        )]
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWContactInterpretationDefinitions.lean",
            mutations, "KSWContactInterpretationDefinitionMutant")

    def test_ksw_contact_interpretation_derives_the_legacy_treatments(self) -> None:
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWContactInterpretationResults.lean",
            [KSW_SOURCE + ".ContactPowerCounting.diagram_interpretation_derives_mixed_treatments"],
            "KSWContactInterpretationResultMutant", open_namespaces=("PhysicsLogic.Paradigm", KSW_SOURCE))

    def test_ksw_running_window_preserves_equation_eleven_and_its_domain(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        flow = KSW_SOURCE + ".PionlessRGFlow"
        projection = index.source[:index.source.index("namespace " + KSW_SOURCE + "\n")]
        projection += "namespace " + KSW_SOURCE + "\n" + index.resolve(flow).visible
        projection += "\nnamespace PionlessRGFlow\nnoncomputable section\n"
        projection += "\n".join(index.resolve(flow + "." + name).visible for name in
            ("PhysicalAt", "NonpoleAt", "c0Solution", "c2Solution", "EquationElevenAt"))
        projection += "\nend\nend PionlessRGFlow\nend " + KSW_SOURCE + "\n"
        mutations = [(flow + "." + name, old, new) for name, old, new in (
            ("PhysicalAt", "0 < flow.mass", "0 <= flow.mass"),
            ("PhysicalAt", "0 < flow.mass", "0 < flow.mass ∧ flow.inverseScatteringLength ≠ 0"),
            ("NonpoleAt", "-mu +", "mu +"),
            ("c0Solution", "4 * Real.pi", "2 * Real.pi"),
            ("c2Solution", "⁻¹ ^ 2", "⁻¹ ^ 1"),
            ("c2Solution", "flow.effectiveRange", "|flow.effectiveRange|"),
            ("EquationElevenAt", "∀ mu,", "∀ mu : Real, mu = 1 ->"),
        )]
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWRunningWindowDefinitions.lean",
            mutations, "KSWRunningWindowDefinitionMutant")

    def test_ksw_pionless_rg_control_separates_equations_from_nonconstant_samples(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        framework = index.resolve(KSW_SOURCE + ".NuclearScatteringFramework")
        for field in ("scaleWeightedCouplingDerivativeValueAt", "pdsBetaFunctionFormulaValue",
                      "pdsRunningCouplingSolutionValue", "derivativeContact"):
            self.assertNotIn(field, framework.visible)
        for name in ("pionlessExactBetaFunction", "matchesPionlessRunningCouplingSolution",
                     "pionlessRGControlledCoupling", "sampled_couplings_match_the_actual_real_scale_flow"):
            self.assertIsNone(index.resolve(KSW_SOURCE + ".NuclearScatteringFramework." + name))
        target = KSW_SOURCE + ".NuclearScatteringFramework.PionlessRGCalculation"
        declaration = index.resolve(target)
        # Check changed readout definitions independently of their new amplitude
        # consumer; its proof now rejects the cross-EFT mutations itself.
        amplitudes = index.resolve(KSW_SOURCE +
            ".NuclearScatteringFramework.observable_matching_controls_the_first_two_pionless_amplitudes")
        self.assertLess(amplitudes.stop, declaration.start)
        projection = (index.source[:amplitudes.start] +
            index.source[amplitudes.stop:declaration.start] + declaration.visible)
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        mutations = [(target, old, new) for old, new in (
            ("framework.PionlessObservableMatchingAt channel",
             "framework.PionlessObservableMatchingAt channel ∧ framework.runningCoupling framework.c2"),
            ("framework.PionlessObservableMatchingAt channel", "True"),
            ("framework.pionlessAmplitudeScaleIndependent channel momentum", "True"),
        )]
        readout = KSW_SOURCE + ".NuclearScatteringFramework.pionlessContactExpansionReadoutAt"
        mutations.append((KSW_SOURCE + ".NuclearScatteringFramework.pionlessAmplitudeScaleIndependent",
            "channel right momentum", "channel left momentum"))
        mutations += [(readout, old, new) for old, new in (
            ("framework.pionlessCouplingValueAt channel framework.c0 (framework.subtractionScaleValueAt scale)",
             "framework.couplingValueAsReal (framework.pionInclusiveCouplingValueAt framework.c0 scale)"),
            ("framework.pionlessCouplingValueAt channel framework.c2 (framework.subtractionScaleValueAt scale)",
             "framework.couplingValueAsReal (framework.pionInclusiveCouplingValueAt framework.c2 scale)"),
            ("pionlessCouplingValueAt channel framework.c0", "pionlessCouplingValueAt framework.singletChannel framework.c0"),
            ("pionlessCouplingValueAt channel framework.c2", "pionlessCouplingValueAt framework.coupledChannel framework.c2"),
        )]
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWPionlessRGControl.lean",
            mutations, "KSWPionlessRGControlDefinitionMutant")
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWQuotedSinglet.lean",
            [], "KSWQuotedSingletApplication")
        flow = index.resolve(KSW_SOURCE + ".NuclearScatteringFramework.pionlessRGFlow")
        channel_projection = index.source[:flow.start] + flow.visible
        channel_projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        channel_mutations = [(KSW_SOURCE + ".NuclearScatteringFramework.pionlessRGFlow", old, new) for old, new in (
            ("pionlessCouplingValueAt channel framework.c0", "pionlessCouplingValueAt framework.singletChannel framework.c0"),
            ("pionlessCouplingValueAt channel framework.c2", "pionlessCouplingValueAt framework.coupledChannel framework.c2"),
        )]
        self.check_literal_definition_projection(channel_projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWChannelSelection.lean",
            channel_mutations, "KSWChannelSelectionDefinitionMutant")

    def test_ksw_nominal_flow_constructs_the_shared_mass_and_preserves_calibrated_data(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        frame = KSW_SOURCE + ".NuclearScatteringFramework."
        self.assertNotIn("pionInclusiveRetainedFlow :", index.resolve(frame[:-1]).visible)
        flow = index.resolve(frame + "pionInclusiveRetainedFlow")
        projection = index.source[:flow.start] + flow.visible
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        mutations = [(flow.name, old, new) for old, new in (
            ("mass := framework.nucleonMassValue", "mass := framework.pionMassValue"),
            ("axialCoupling := framework.pionAxialCouplingValue", "axialCoupling := framework.pionDecayConstantValue"),
            ("pionDecayConstant := framework.pionDecayConstantValue", "pionDecayConstant := framework.nucleonMassValue"),
            ("c0 := framework.pionInclusiveC0", "c0 := framework.pionInclusiveC2"),
            ("c2 := framework.pionInclusiveC2", "c2 := framework.pionInclusiveD2"),
            ("d2 := framework.pionInclusiveD2", "d2 := framework.pionInclusiveC0"),
        )]
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWPionFlowData.lean", mutations, "KSWPionFlowDataMutant")
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWPionFlowDataResults.lean",
            [frame + "pion_flow_eq_iff_calibrated_data",
             frame + "pion_flow_representation_iff_with_mass_calibration"],
            "KSWPionFlowDataResultMutant", open_namespaces=(KSW_SOURCE,),
            local_context=(
                "universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit\n"
                "variable {Channel : Type uChannel} {Scale : Type uScale} {Momentum : Type uMomentum}\n"
                "  {Coupling : Type uCoupling} {Term : Type uTerm} {Order : Type uOrder}\n"
                "  {Regime : Type uRegime} {Fit : Type uFit}\n"))

    def test_ksw_pion_rg_equations_and_sampled_variation_are_separate(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        framework = KSW_SOURCE + ".NuclearScatteringFramework."
        controlled = framework + "pionInclusiveRGControlledCouplings"
        variation = framework + "SampledPionParameterVariation"
        first = index.resolve(framework + "pionInclusiveRetainedBetaFunction")
        last = index.resolve(variation)
        definitions = [item.visible for item in index.declarations
                       if first.start <= item.start <= last.start and item.kind in {"def", "abbrev"}]
        projection = index.source[:first.start] + "\n".join(definitions)
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        mutations = [(controlled, "framework.pionInclusiveRetainedFlow.PhysicalAt",
            "(framework.pionInclusiveRetainedFlow.PhysicalAt" +
            " ∧ framework.runningCoupling framework." + name + ")") for name in ("c0", "c2", "d2")]
        mutations += [(controlled, "framework.PionInclusiveRetainedFlowRepresentsAt", "True"),
            (controlled, "framework.pionInclusiveRetainedFlow.RetainedBetaEquationsAt mu", "True")]
        mutations += [(controlled, old, new) for old, new in (
            ("(∃ scale, 0 < framework.subtractionScaleValueAt scale)", "True"),
            ("in nhds (framework.subtractionScaleValueAt scale)",
             "in pure (framework.subtractionScaleValueAt scale)"),
            ("∀ scale, 0 < framework.subtractionScaleValueAt scale ->",
             "∃ scale, 0 < framework.subtractionScaleValueAt scale ->"),
        )]
        mutations += [(first.name, old, new) for old, new in (
            ("0 < framework.subtractionScaleValueAt scale", "0 <= framework.subtractionScaleValueAt scale"),
            ("mu * deriv", "deriv"),
            (".beta contact mu", ".beta .c0 mu"),
        )]
        mutations += [(variation, old, new) for old, new in (
            ("0 < framework.subtractionScaleValueAt left", "0 <= framework.subtractionScaleValueAt left"),
            ("0 < framework.subtractionScaleValueAt right", "0 <= framework.subtractionScaleValueAt right"),
            ("≠", "="),
            ("∃ contact : PionInclusiveContact,", "∀ contact : PionInclusiveContact,"),
        )]
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWPionRGDefinitions.lean",
            mutations, "KSWPionRGDefinitionMutant")

    def test_ksw_shared_running_model_keeps_equations_and_actual_variation(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        target = KSW_SOURCE + ".NuclearScatteringFramework.toRenormalizedPredictionContext"
        declaration = index.resolve(target)
        projection = index.source[:declaration.start] + declaration.visible
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        old = "framework.pionInclusiveRGControlledCouplings ∧\n      framework.SampledPionParameterVariation"
        mutations = [(target, old, new) for new in
            ("framework.pionInclusiveRGControlledCouplings", "framework.SampledPionParameterVariation")]
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWPionRGModel.lean", mutations, "KSWPionRGModelMutant")

    def test_ksw_pion_rg_source_and_shared_endpoints_preserve_distinct_assumptions(self) -> None:
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWPionRGResults.lean",
            [KSW_SOURCE + "." + name for name in (
                "PionInclusiveRGFlow.zero_derivative_contact_preserves_the_retained_rg_system",
                "NuclearScatteringFramework.controlled_pion_running_retains_actual_weighted_equations",
                "NuclearScatteringFramework.controlled_pion_running_identifies_sampled_values",
                "NuclearScatteringFramework.pion_rg_control_iff_global_on_positive_scale_coverage",
                "NuclearScatteringFramework.sampled_pion_parameter_variation_realizes_rg_parameter_flow",
                "NuclearScatteringFramework.explicit_pions_expose_pion_inclusive_rg_equations",
                "NuclearScatteringFramework.explicit_pions_retain_the_actual_computed_order_beta_equations",
                "NuclearScatteringFramework.pion_inclusive_rg_control_leaves_physical_amplitude_scale_independent",
                "NuclearScatteringFramework.pion_inclusive_renormalization_realizes_shared_prediction")],
            "KSWPionRGResultMutant", open_namespaces=("PhysicsLogic.Paradigm", KSW_SOURCE),
            declaration_modules=(KSW_SOURCE + ".PionDiagrams",),
            local_context=(
                "universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit\n"
                "variable {Channel : Type uChannel} {Scale : Type uScale} {Momentum : Type uMomentum}\n"
                "  {Coupling : Type uCoupling} {Term : Type uTerm} {Order : Type uOrder}\n"
                "  {Regime : Type uRegime} {Fit : Type uFit}\n"))

    def test_ksw_scale_cancellation_derives_its_residual_not_its_order(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        frame = KSW_SOURCE + ".NuclearScatteringFramework."
        self.assertNotIn("omittedPionAmplitudeCoefficient", index.resolve(frame[:-1]).visible)
        self.assertNotIn("amplitudesAgreeThrough", index.resolve(frame[:-1]).visible)
        self.assertNotIn("subleadingAmplitudeComplete :", index.resolve(frame[:-1]).visible)
        self.assertNotIn("radiationPionsAbsentAtSubleadingOrder :", index.resolve(frame[:-1]).visible)
        self.assertIn("radiationPionAmplitudeCoefficientAt :", index.resolve(frame[:-1]).visible)
        first = index.resolve(frame + "pionAmplitudeScaleExpansion")
        last = index.resolve(frame + "ScaleCancellationCalculation")
        definitions = [first.visible,
                       index.resolve(frame + "subleadingAmplitudeComplete").visible,
                       index.resolve(frame + "PionAmplitudeCoefficientAgreementAt").visible,
                       last.visible]
        radiation_result = index.resolve(frame + "radiation_absence_iff_zero_leading_and_first_coefficients")
        prefix = index.source[:radiation_result.start] + index.source[radiation_result.stop:first.start]
        projection = prefix + "\n".join(definitions)
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWScaleCancellationDefinitions.lean",
            [(first.name, old, new) for old, new in (
                ("momentum) n -", "momentum) n +"),
                ("framework.quarkMassContact channel scale momentum) n",
                 "framework.leadingContact channel scale momentum) n"),
                ("framework.fullAmplitudeValueAt channel scale momentum) n -",
                 "framework.fullAmplitudeValueAt framework.singletChannel scale momentum) n -"),
            )] + [(last.name, old, new) for old, new in (
                ("framework.subleadingAmplitudeComplete channel scale momentum", "True"),
                ("framework.fullAmplitudeScaleIndependent", "framework.pionlessAmplitudeScaleIndependent"),
            )] + [(frame + name, old, new) for name, old, new in (
                ("subleadingAmplitudeComplete", "∀ evaluationScale n,", "∃ evaluationScale n,"),
                ("subleadingAmplitudeComplete", "n ≤ 1", "n ≤ 0"),
                ("subleadingAmplitudeComplete", "framework.fullAmplitudeValueAt channel evaluationScale momentum",
                 "framework.fullAmplitudeValueAt channel _scale momentum"),
                ("subleadingAmplitudeComplete", "framework.quarkMassContact", "framework.leadingContact"),
                ("radiationPionsAbsentAtSubleadingOrder", "∀ scale n,", "∃ scale n,"),
                ("radiationPionsAbsentAtSubleadingOrder", "n ≤ 1", "n ≤ 0"),
                ("radiationPionsAbsentAtSubleadingOrder", "momentum n = 0", "momentum n = 1"),
            )], "KSWScaleCancellationDefinitionMutant")
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWScaleCancellationResults.lean",
            [frame + name for name in (
                "pion_amplitude_scale_expansion_is_complete",
                "pion_amplitude_readout_eq_generated_iff",
                "pion_amplitude_coefficient_agreement_is_derived",
                "quark_mass_counterterm_required_iff_coefficient_witness",
                "subleading_complete_iff_omitted_coefficients_vanish",
                "radiation_absence_iff_zero_leading_and_first_coefficients",
                "scale_cancellation_iff_identified_legacy_contract",
                "pion_inclusive_rg_control_makes_truncated_amplitude_scale_independent_through_computed_order",
                "source_scale_cancellation_retains_the_actual_higher_order_compensation")],
            "KSWScaleCancellationResultMutant", open_namespaces=(KSW_SOURCE,),
            local_context=(
                "universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit\n"
                "variable {Channel : Type uChannel} {Scale : Type uScale} {Momentum : Type uMomentum}\n"
                "  {Coupling : Type uCoupling} {Term : Type uTerm} {Order : Type uOrder}\n"
                "  {Regime : Type uRegime} {Fit : Type uFit}\n"))

    def test_ksw_amplitude_agreement_uses_all_retained_coefficients(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        target = KSW_SOURCE + ".NuclearScatteringFramework.amplitudesAgreeThrough"
        declaration = index.resolve(target)
        projection = index.source[:declaration.start] + declaration.visible
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWAmplitudeAgreement.lean",
            [(target, old, new) for old, new in (
                ("∀ n,", "∃ n,"),
                ("n <= degree", "n < degree"),
                ("n <= degree", "0 < n ∧ n <= degree"),
                ("right n", "left n"),
            )], "KSWAmplitudeAgreementMutant")

    def test_ksw_source_references_use_printed_numbers_not_tex_labels(self) -> None:
        # Checked against original v2 PDF pp. 5-7, not numeric TeX labels.
        note = PION_COUNTERTERM_PAGE.source_note
        for reference in ("printed equation (15), author-TeX label 17",
                          "footnote 3 on p. 6", "beta equations (17)-(18)",
                          "phase expansion (20) on p. 7",
                          "equation (21) gives fitted couplings"):
            self.assertIn(reference, note)
        jet = (ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998/PionAmplitudeJet.lean").read_text()
        self.assertIn("printed equation (15), author-TeX label 17", jet)
        self.assertIn("Printed equation (20)'s readout", jet)
        self.assertNotIn("Equation (21)'s", jet)
        source_map = (ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998/SourceMap.lean").read_text()
        self.assertEqual(source_map.count('arxivPage "6, footnote 3"'), 3)
        self.assertNotIn('arxivPage "6, footnote 4"', source_map)
        self.assertIn('arxivPage "6"\n          "radiation pions do not contribute at this order"',
                      source_map)
        self.assertIn('arxivPage "6" "exclude radiation pions at p^0"', source_map)

    def test_ksw_pion_diagrams_encode_the_printed_formulas_and_domain(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998/PionDiagrams.lean").read_text())
        flow = KSW_SOURCE + ".PionInclusiveRGFlow."
        last = index.resolve(flow + "pionLogCountertermSlope")
        projection = index.source[:last.start] + last.visible
        projection += "\nend\nend PionInclusiveRGFlow\nend " + KSW_SOURCE + "\n"
        mutations = [(flow + name, old, new) for name, old, new in (
            ("pionDiagramDenominator", "1 +", "1 -"),
            ("pionDiagramLeadingAmplitude", "-(flow.c0 mu : Complex)", "(flow.c0 mu : Complex)"),
            ("pionLogPrefactor", "(2 * flow.pionDecayConstant ^ 2)", "(flow.pionDecayConstant ^ 2)"),
            ("twoLoopPionAmplitude", "(1 / 2 : Complex)", "(1 : Complex)"),
            ("twoLoopPionAmplitude", "4 * p ^ 2", "p ^ 2"),
            ("twoLoopPionAmplitude", "/ mu ^ 2", "/ mu"),
            ("twoLoopPionAmplitude", "+ 1)", "+ 0)"),
            ("dressedMassInsertion", "-((d2 * mPi ^ 2 : Real) : Complex)",
             "((d2 * mPi ^ 2 : Real) : Complex)"),
            ("dressedMassInsertion", "d2 * mPi ^ 2", "d2 * mPi"),
            ("pionLogCountertermSlope", "32 * Real.pi ^ 2", "16 * Real.pi ^ 2"),
            ("PionDiagramDomainAt", "0 < mu", "0 <= mu"),
            ("PionDiagramDomainAt", "0 < mPi", "0 <= mPi"),
            ("PionDiagramDomainAt", "0 <= p", "True"),
            ("PionDiagramDomainAt", "flow.pionDiagramDenominator mu p ≠ 0", "True"),
        )]
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWPionDiagramDefinitions.lean",
            mutations, "KSWPionDiagramDefinitionMutant")
        frame = KSW_SOURCE + ".NuclearScatteringFramework."
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWPionDiagramResults.lean",
            [flow + name for name in (
                "real_dressing_cannot_vanish_at_positive_momentum",
                "pion_log_prefactor_is_dressed_mass_slope",
                "pion_log_counterterm_shift_cancels",
                "pion_log_slope_is_the_inhomogeneous_beta",
                "pion_log_kernel_at_positive_scale",
                "two_loop_formula_exposes_log_scale")] +
            [frame + name for name in (
                "explicit_pions_identify_the_mass_counterterm_insertion",
                "explicit_pions_link_logarithm_mass_insertion_and_running")],
            "KSWPionDiagramResultMutant", open_namespaces=(KSW_SOURCE,),
            declaration_modules=(KSW_SOURCE + ".PionDiagrams",),
            local_context=(
                "universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit\n"
                "variable {Channel : Type uChannel} {Scale : Type uScale} {Momentum : Type uMomentum}\n"
                "  {Coupling : Type uCoupling} {Term : Type uTerm} {Order : Type uOrder}\n"
                "  {Regime : Type uRegime} {Fit : Type uFit}\n"))

    def test_ksw_pion_jet_retains_all_graphs_grades_and_domains(self) -> None:
        module = KSW_SOURCE + ".PionAmplitudeJet"
        source = (ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998/PionAmplitudeJet.lean").read_text()
        prefix = module + "."
        mutations = [(prefix + name, old, new) for name, old, new in (
            ("graphII", "2 * jet.couplings.pionDecayConstant ^ 2", "jet.couplings.pionDecayConstant ^ 2"),
            ("graphII", "m ^ 2 / (4 * p ^ 2)", "m ^ 2 / (2 * p ^ 2)"),
            ("graphIII", "Complex.I / 2", "Complex.I"),
            ("graphIII", "m / (2 * p)", "m / p"),
            ("firstCoefficient", "-(jet.firstC0 mu : Complex)", "(jet.firstC0 mu : Complex)"),
            ("firstCoefficient", "jet.couplings.c2 mu * p ^ 2", "jet.couplings.c2 mu * p"),
            ("firstCoefficient", "jet.graphIII m p mu", "0"),
            ("firstCoefficient", "jet.couplings.twoLoopPionAmplitude m mu p", "0"),
            ("firstCoefficient", "(jet.couplings.d2 mu)", "0"),
            ("withoutMassInsertion", "d2 :=", "c2 :="),
            ("withSubleadingContacts", "d2 :=", "c2 :="),
            ("withSubleadingContacts", "firstC0 := fun _ => s", "firstC0 := fun _ => d"),
            ("AdmissibleOn", "0 < p", "0 <= p"),
            ("AdmissibleOn", "0 < m ∧", "0 <= m ∧"),
            ("AdmissibleOn", "0 < mu", "0 <= mu"),
            ("RunsAt", "jet.couplings.mass / (4 * Real.pi) * jet.couplings.c0 mu ^ 2",
             "jet.couplings.beta .c0 mu / mu"),
            ("RunsAt", "jet.couplings.pionLogCountertermSlope mu / mu", "0"),
            ("RunsAt", "HasDerivAt jet.firstC0", "HasDerivAt jet.couplings.c0"),
            ("retainedScatteringReadout", "mass / (4 * Real.pi) * p", "mass / (2 * Real.pi) * p"),
            ("retainedScatteringReadout", "1 + 2 * Complex.I", "1 - 2 * Complex.I"),
            ("retainedScatteringReadout", "coefficients.1", "coefficients.2"),
            ("retainedScatteringReadout", "coefficients.2", "coefficients.1"),
            ("retainedScatteringReadout", "/ leadingS", "/ 1"),
            ("firstPhaseIncrement", "(jet.leadingCoefficient p mu, jet.firstCoefficient m p mu)",
             "(jet.firstCoefficient m p mu, jet.leadingCoefficient p mu)"),
        )]
        self.check_literal_definition_projection(source, module,
            "tests/semantic_review/CheckKSWPionJetDefinitions.lean", mutations, "KSWPionJetDefinitionMutant")

    def test_ksw_pion_jet_derives_scale_cancellation_and_physical_controls(self) -> None:
        self.check_isolated_public_theorem_contracts(KSW_SOURCE + ".PionAmplitudeJetCalculus",
            "tests/semantic_review/CheckKSWPionJetResults.lean",
            [KSW_SOURCE + ".PionAmplitudeJet." + name for name in (
                "subleading_contact_prediction_difference",
                "subleading_contact_prediction_eq_iff_combination_eq",
                "evaluating_current_subleading_contacts_preserves_prediction",
                "admissible_on_iff_regular_domain",
                "retained_rg_cancellation_requires_the_mass_insertion",
                "coefficients_agree_on_connected_scales",
                "mass_insertion_omission_changes_a_retained_prediction",
                "removing_the_mass_insertion_preserves_the_leading_coefficient",
                "first_phase_increment_is_real",
                "retained_scattering_readout_eq_iff",
                "retained_scattering_readout_has_unitary_leading_value",
                "mass_reparametrization_changes_the_prediction_by_the_mass_difference",
                "absorbing_the_mass_insertion_preserves_the_fixed_mass_prediction",
                "absorbed_contact_running_contains_the_mass_source",
                "mass_independent_contacts_do_not_cancel_the_pion_log_at_two_masses",
                "Diagnostics.the_actual_model_needs_the_mass_insertion")] +
            [KSW_SOURCE + ".PionAmplitudeJetCalculus.leading_s_matrix_is_conjugate_ratio"],
            "KSWPionJetResultsMutant", open_namespaces=(KSW_SOURCE, KSW_SOURCE + ".PionAmplitudeJetCalculus"),
            local_context="open scoped ComplexConjugate\n")

    def test_ksw_graded_jet_constructs_shared_constants_and_preserves_the_whole_model(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        frame = KSW_SOURCE + ".NuclearScatteringFramework."
        target = frame + "pionCoefficientJet"
        declaration = index.resolve(target)
        projection = index.source[:declaration.start] + declaration.visible
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWGradedJetData.lean",
            [(target, old, new) for old, new in (
                ("mass := framework.nucleonMassValue", "mass := framework.pionMassValue"),
                ("axialCoupling := framework.pionAxialCouplingValue", "axialCoupling := framework.pionDecayConstantValue"),
                ("pionDecayConstant := framework.pionDecayConstantValue", "pionDecayConstant := framework.nucleonMassValue"),
                ("c0 := c", "c0 := framework.pionInclusiveC0"),
                ("c2 := r", "c2 := d"),
                ("d2 := d", "d2 := r"),
                ("firstC0 := s", "firstC0 := c"),
            )], "KSWGradedJetDataMutant")
        self.assertIn("framework.pionCoefficientJet", index.resolve(frame + "singletFitJet").visible)
        calculation = index.resolve(frame + "PionSubleadingCoefficientCalculationAt").visible
        self.assertIn("(framework.pionCoefficientData channel).CalculationAt momentum", calculation)
        self.assertIn("mass := framework.nucleonMassValue", index.resolve(frame + "pionCoefficientData").visible)
        for obsolete in ("∃ jet", "jet.couplings.mass =", "jet.couplings.axialCoupling =",
                         "jet.couplings.pionDecayConstant ="):
            self.assertNotIn(obsolete, calculation)
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWGradedJetDataResults.lean",
            [frame + "pion_coefficient_jet_eq_iff_calibrated_data"],
            "KSWGradedJetDataResultMutant", open_namespaces=(KSW_SOURCE,),
            local_context=(
                "universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit\n"
                "variable {Channel : Type uChannel} {Scale : Type uScale} {Momentum : Type uMomentum}\n"
                "  {Coupling : Type uCoupling} {Term : Type uTerm} {Order : Type uOrder}\n"
                "  {Regime : Type uRegime} {Fit : Type uFit}\n"))

    def test_ksw_reference_values_replace_the_full_running_contract(self) -> None:
        module = KSW_SOURCE + ".PionAmplitudeJetFlow"
        prefix = KSW_SOURCE + ".PionAmplitudeJet."
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998/PionAmplitudeJetFlow.lean").read_text())
        target = prefix + "fromReferenceValues"
        declaration = index.resolve(target)
        projection = index.source[:declaration.start] + declaration.visible
        projection += "\nend " + KSW_SOURCE + ".PionAmplitudeJet\n"
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckKSWReferenceFlowDefinitions.lean",
            [(target, old, new) for old, new in (
                ("mass := M", "mass := gA"),
                ("M / (4 * Real.pi)", "M / (2 * Real.pi)"),
                ("gA ^ 2 / f ^ 2", "gA / f ^ 2"),
                ("1 - a * c * (mu - reference)", "1 + a * c * (mu - reference)"),
                ("c / z mu", "s / z mu"),
                ("r / z mu ^ 2", "r / z mu"),
                ("d + a ^ 2", "r + a ^ 2"),
                ("a ^ 2 * h * c ^ 2 / 2", "a ^ 2 * h * c ^ 2 / 4"),
                ("Real.log (mu / reference)", "Real.log (mu * reference)"),
                ("(s + h / 2)", "s"),
                ("- h / 2", "+ h / 2"),
            )], "KSWReferenceFlowDefinitionMutant")
        self.check_isolated_public_theorem_contracts(module,
            "tests/semantic_review/CheckKSWReferenceFlowResults.lean",
            [prefix + name for name in (
                "reference_values_are_recovered",
                "reference_values_satisfy_the_graded_running",
                "reference_contact_controls_the_whole_domain",
                "graded_running_is_determined_by_one_scale",
                "graded_running_iff_reference_reconstruction",
                "reference_coefficients_agree_at_any_regular_scale",
                "reference_omission_has_logarithmic_scale_difference",
                "reference_omission_agrees_iff_scales_agree",
                "retained_predictions_eq_of_contact_values",
                "leading_coefficient_eq_iff_contact_eq",
                "Diagnostics.separate_momentum_models_need_not_share_a_leading_contact")],
            "KSWReferenceFlowResultMutant", open_namespaces=(KSW_SOURCE,),
            elaboration_options=("backward.isDefEq.respectTransparency false",),
            local_context="noncomputable section\nopen scoped Topology\nopen " + KSW_SOURCE + ".PionAmplitudeJetCalculus in\n" +
                index.resolve(prefix + "reference_transfer_algebra").visible + "\n" + "\n".join(
                index.resolve(prefix + name).visible for name in (
                    "leading_equality_gives_reference_transfer", "insertion_ratio_derivative")))
        main = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        calculation = main.resolve(KSW_SOURCE + ".NuclearScatteringFramework.PionSubleadingCoefficientCalculationAt").visible
        self.assertIn("(framework.pionCoefficientData channel).CalculationAt momentum", calculation)
        compact = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998/PionCoefficientArgument.lean").read_text())
        self.assertIn("∃ c s r d : Real,", compact.resolve(KSW_SOURCE + ".PionCoefficientData.CalibratedAt").visible)
        self.assertNotIn("Real -> Real", calculation)
        self.assertNotIn(".RunsAt", calculation)
        equivalence = main.resolve(KSW_SOURCE + ".NuclearScatteringFramework.pion_coefficient_calculation_iff_calibrated_jet").visible
        self.assertIn("graded_running_is_determined_by_one_scale", equivalence)
        self.assertIn("reference_values_satisfy_the_graded_running", equivalence)
        self.assertIn("retained_predictions_eq_of_contact_values", equivalence)

    def test_ksw_coefficient_argument_retains_its_complete_scoped_contract(self) -> None:
        module = KSW_SOURCE + ".PionCoefficientArgument"
        prefix = KSW_SOURCE + ".PionCoefficientData."
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998/PionCoefficientArgument.lean").read_text())
        last = index.resolve(prefix + "RequiresMassInsertionAt")
        projection = index.source[:last.start] + last.visible
        projection += "\nend\nend PionCoefficientData\nend " + KSW_SOURCE + "\n"
        mutations = [(prefix + "ReadoutAt", old, new) for old, new in (
            ("∀ scale,", "∃ scale,"),
            ("(data.withMassInsertion scale momentum).1", "(data.withMassInsertion scale momentum).2"),
            ("(data.withoutMassInsertion scale momentum).2", "(data.withoutMassInsertion scale momentum).1"),
            ("jet.withoutMassInsertion.firstCoefficient", "jet.firstCoefficient"),
        )]
        for name in ("CalibratedAt", "CalculationFamily"):
            mutations.extend((prefix + name, old, new) for old, new in (
                ("∃ c s r d : Real,", "∀ c s r d : Real,"),
                ("∃ witness : Scale,", "∀ witness : Scale,"),
                ("fromReferenceValues data.mass", "fromReferenceValues data.pionMass"),
                ("data.axialCoupling data.decayConstant", "data.decayConstant data.axialCoupling"),
                ("(data.scaleValue witness) c s r d", "(data.scaleValue witness) c c r d"),
                ("∀ scale, 1 - data.mass / (4 * Real.pi) * c *\n"
                 "      (data.scaleValue scale - data.scaleValue witness) ≠ 0", "True"),
                ("jet.couplings.axialCoupling ≠ 0", "True"),
                ("c ≠ 0", "True"),
                ("jet.AdmissibleOn data.pionMass (data.momentumValue momentum) (Set.range data.scaleValue)", "True"),
                ("data.ReadoutAt momentum jet", "True"),
            ))
        for name in ("CalculationAt", "CalculationFamily"):
            mutations.extend((prefix + name, old, "True") for old in (
                "IsOpen (Set.range data.scaleValue)", "IsPreconnected (Set.range data.scaleValue)"))
        mutations.append((prefix + "CalculationAt", "data.CalibratedAt momentum", "True"))
        mutations.extend((prefix + "CalculationFamily", old, new) for old, new in (
            ("∀ momentum, data.selectedMomentum momentum ->", "∃ momentum, data.selectedMomentum momentum ∧"),
            ("data.selectedMomentum momentum ->", "True ->"),
        ))
        mutations.extend((prefix + "RequiresMassInsertionAt", old, new) for old, new in (
            ("∀ left right,", "∃ left right,"),
            ("∃ left right,", "∀ left right,"),
            ("data.withMassInsertion left momentum", "data.withoutMassInsertion left momentum"),
            ("momentum ≠", "momentum ="),
        ))
        for component in (1, 2):
            for field, relation in (("withMassInsertion", "="), ("withoutMassInsertion", "≠")):
                mutations.append((prefix + "RequiresMassInsertionAt",
                    f"data.{field} left momentum {relation} data.{field} right momentum",
                    f"(data.{field} left momentum).{component} {relation} (data.{field} right momentum).{component}"))
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckKSWCoefficientArgumentDefinitions.lean", mutations,
            "KSWCoefficientArgumentDefinitionMutant")
        self.check_isolated_public_theorem_contracts(module,
            "tests/semantic_review/CheckKSWCoefficientArgumentResults.lean",
            [prefix + name for name in ("calculation_at_iff_reference_domain",
                                       "calibrated_counterterm_iff_separated_scales", "calculation_has_separated_scales",
                                       "calibrated_scattering_readout_requires_mass_insertion",
                                       "family_specializes_at_momentum", "calculation_requires_mass_insertion",
                                       "calculation_exposes_a_nonzero_insertion",
                                       "counterterm_requirement_iff_scattering_readout",
                                       "calculation_requires_mass_insertion_in_scattering_readout")],
            "KSWCoefficientArgumentResultMutant", open_namespaces=(KSW_SOURCE,),
            local_context="noncomputable section\nvariable {Scale Momentum : Type*}\n")
        self.assertIn("calibrated_counterterm_iff_separated_scales",
                      index.resolve(prefix + "calculation_requires_mass_insertion").visible)
        self.assertIn("calculation_has_separated_scales",
                      index.resolve(prefix + "calculation_requires_mass_insertion").visible)
        calibrated = index.resolve(prefix + "CalibratedAt").visible
        self.assertNotIn("IsOpen", calibrated)
        self.assertNotIn("IsPreconnected", calibrated)
        core = index.resolve(prefix + "calibrated_counterterm_iff_separated_scales").visible
        self.assertIn("reference_coefficients_agree_at_any_regular_scale", core)
        self.assertIn("reference_omission_agrees_iff_scales_agree", core)
        self.assertNotIn("NuclearScatteringFramework", index.source)
        self.assertIn("calibrated_scattering_readout_requires_mass_insertion",
                      index.resolve(prefix + "calculation_requires_mass_insertion_in_scattering_readout").visible)
        observable = index.resolve(prefix + "calibrated_scattering_readout_requires_mass_insertion").visible
        for reused in ("calibrated_counterterm_iff_separated_scales", "counterterm_requirement_iff_scattering_readout",
                       "retained_scattering_readout_has_unitary_leading_value", "first_phase_increment_is_real"):
            self.assertIn(reused, observable)

    def test_ksw_pion_family_uses_one_choice_across_declared_momenta(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        prefix = KSW_SOURCE + ".NuclearScatteringFramework."
        declaration = index.resolve(prefix + "PionSubleadingCoefficientFamily")
        projection = index.source[:declaration.start] + declaration.visible
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        mutations = [(prefix + name, old, new) for name, old, new in (
            ("PionCoefficientReadoutAt", "framework.pionCoefficientData channel", "framework.pionCoefficientData framework.coupledChannel"),
            ("PionSubleadingCoefficientFamily", "channel = framework.singletChannel", "True"),
            ("PionSubleadingCoefficientFamily", "(framework.pionCoefficientData channel).CalculationFamily", "True"),
            ("pionCoefficientData", "mass := framework.nucleonMassValue", "mass := framework.pionMassValue"),
            ("pionCoefficientData", "axialCoupling := framework.pionAxialCouplingValue", "axialCoupling := framework.pionDecayConstantValue"),
            ("pionCoefficientData", "decayConstant := framework.pionDecayConstantValue", "decayConstant := framework.nucleonMassValue"),
            ("pionCoefficientData", "pionMass := framework.pionMassValue", "pionMass := framework.nucleonMassValue"),
            ("pionCoefficientData", "scaleValue := framework.subtractionScaleValueAt", "scaleValue := fun _ => 1"),
            ("pionCoefficientData", "momentumValue := framework.momentumValue", "momentumValue := fun _ => 1"),
            ("pionCoefficientData", "selectedMomentum := framework.pionScaleMomentum", "selectedMomentum := framework.pionlessMomentum"),
            ("pionCoefficientData", "(framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel scale momentum) 0", "(framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel scale momentum) 1"),
            ("pionCoefficientData", "(framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel scale momentum) 1", "(framework.truncatedAmplitudeValueWithoutTermAt framework.quarkMassContact channel scale momentum) 1"),
            ("pionCoefficientData", "(framework.truncatedAmplitudeValueWithoutTermAt framework.quarkMassContact channel scale momentum) 0", "(framework.truncatedAmplitudeValueWithTermAt framework.quarkMassContact channel scale momentum) 0"),
            ("pionCoefficientData", "(framework.truncatedAmplitudeValueWithoutTermAt framework.quarkMassContact channel scale momentum) 1", "(framework.truncatedAmplitudeValueWithoutTermAt framework.leadingContact channel scale momentum) 1"),
        )]
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWPionFamilyDefinitions.lean", mutations, "KSWPionFamilyDefinitionMutant")
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWPionFamilyResults.lean",
            [prefix + name for name in ("pion_coefficient_family_specializes_at_momentum",
                                       "pion_coefficient_family_iff_common_calibrated_jet")],
            "KSWPionFamilyResultMutant", open_namespaces=(KSW_SOURCE,),
            local_context=(
                "universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit\n"
                "variable {Channel : Type uChannel} {Scale : Type uScale} {Momentum : Type uMomentum}\n"
                "  {Coupling : Type uCoupling} {Term : Type uTerm} {Order : Type uOrder}\n"
                "  {Regime : Type uRegime} {Fit : Type uFit}\n"))

    def test_ksw_pion_jet_is_used_by_the_source_counterterm_route(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        target = KSW_SOURCE + ".NuclearScatteringFramework.PionSubleadingCoefficientCalculationAt"
        declaration = index.resolve(target)
        projection = index.source[:declaration.start] + declaration.visible
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        mutations = [(target, old, new) for old, new in (
            ("channel = framework.singletChannel", "channel = framework.coupledChannel"),
            ("(framework.pionCoefficientData channel).CalculationAt momentum", "True"),
        )]
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWPionJetBridge.lean", mutations, "KSWPionJetBridgeMutant")
        calculation = index.resolve(KSW_SOURCE + ".NuclearScatteringFramework.ExplicitPionSubleadingCalculation").visible
        self.assertIn("framework.PionSubleadingCoefficientFamily channel", calculation)
        self.assertNotIn("framework.PionSubleadingCoefficientCalculationAt channel momentum", calculation)
        self.assertNotIn("subleadingAmplitudeScaleIndependentWith", calculation)
        self.assertNotIn("subleadingAmplitudeScaleIndependentWithout", calculation)
        self.assertNotIn("suppressedRelativeTo", calculation)
        endpoint = index.resolve(KSW_SOURCE + ".NuclearScatteringFramework.explicit_pions_complete_subleading_order_only_with_d2_counterterm").visible
        self.assertIn("pion_coefficient_calculation_requires_the_mass_counterterm", endpoint)
        self.assertIn("pion_coefficient_calculation_exposes_a_nonzero_mass_insertion", endpoint)
        self.assertIn("pion_coefficient_family_specializes_at_momentum", endpoint)
        self.assertIn("calculation_requires_mass_insertion", index.resolve(
            KSW_SOURCE + ".NuclearScatteringFramework.pion_coefficient_calculation_requires_the_mass_counterterm").visible)
        self.assertIn("calculation_exposes_a_nonzero_insertion", index.resolve(
            KSW_SOURCE + ".NuclearScatteringFramework.pion_coefficient_calculation_exposes_a_nonzero_mass_insertion").visible)
        coverage = (ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998/Coverage.lean").read_text()
        self.assertIn("context.framework.pion_coefficient_calculation_requires_the_mass_counterterm", coverage)
        self.assertIn("context.framework.pion_coefficient_calculation_exposes_a_nonzero_mass_insertion", coverage)
        self.assertIn("context.framework.pion_coefficient_family_specializes_at_momentum", coverage)
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWPionJetSourceResults.lean",
            [KSW_SOURCE + ".NuclearScatteringFramework." + name for name in (
                "pion_coefficient_calculation_iff_calibrated_jet",
                "pion_coefficient_calculation_iff_explicit_scale_coverage",
                "pion_coefficient_argument_iff_selected_data",
                "singlet_coefficient_argument_preserved_by_same_data",
                "pion_coefficient_calculation_requires_the_mass_counterterm",
                "pion_coefficient_calculation_exposes_a_nonzero_mass_insertion",
                "weinberg_counting_fails_for_declared_resummed_system")],
            "KSWPionJetSourceMutant", open_namespaces=(KSW_SOURCE,),
            local_context=(
                "universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit\n"
                "variable {Channel : Type uChannel} {Scale : Type uScale} {Momentum : Type uMomentum}\n"
                "  {Coupling : Type uCoupling} {Term : Type uTerm} {Order : Type uOrder}\n"
                "  {Regime : Type uRegime} {Fit : Type uFit}\n"))

    def test_ksw_pion_counting_obstruction_has_retained_amplitude_content(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        prefix = KSW_SOURCE + ".NuclearScatteringFramework."
        last = index.resolve(prefix + "ExplicitPionSubleadingCalculation")
        projection = index.source[:last.start] + last.visible
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        mutations = [(prefix + name, old, new) for name, old, new in (
            ("quarkMassCountertermNotSubdominantToOnePionExchange", "∃ evaluationScale", "∀ evaluationScale"),
            ("quarkMassCountertermNotSubdominantToOnePionExchange", "evaluationScale momentum) 1 ≠",
             "evaluationScale momentum) 0 ≠"),
            ("quarkMassCountertermNotSubdominantToOnePionExchange", "framework.truncatedAmplitudeValueWithoutTermAt",
             "framework.truncatedAmplitudeValueWithTermAt"),
            ("quarkMassCountertermNotSubdominantToOnePionExchange",
             "framework.quarkMassCountertermAtSubleadingOrder\n      channel scale momentum", "True"),
            ("weinbergPowerCountingConsistent", "∀ evaluationScale", "∃ evaluationScale"),
            ("weinbergPowerCountingConsistent", "evaluationScale momentum) 1", "evaluationScale momentum) 0"),
            ("weinbergPowerCountingConsistent", "framework.truncatedAmplitudeValueWithoutTermAt",
             "framework.truncatedAmplitudeValueWithTermAt"),
            ("ExplicitPionSubleadingCalculation",
             "framework.PionSubleadingCoefficientFamily channel", "True"),
            ("ExplicitPionSubleadingCalculation",
             "framework.PionSubleadingCoefficientFamily channel",
             "framework.PionSubleadingCoefficientCalculationAt channel momentum"),
        )]
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWPionCountingDefinitions.lean", mutations,
            "KSWPionCountingDefinitionMutant")

    def test_ksw_fit_specs_use_calibrated_coefficients_and_distinct_contact_values(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        frame = KSW_SOURCE + ".NuclearScatteringFramework."
        last = index.resolve(frame + "individualFitValuesNotSeparatelyMeaningfulThrough")
        projection = index.source[:last.start] + last.visible
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        mutations = [(frame + name, old, new) for name, old, new in (
            ("singletFitJet", "framework.singletFitLeadingC0 fit", "framework.singletFitFirstC0 fit"),
            ("singletFitJet", "framework.singletFitC2 fit", "framework.singletFitD2 fit"),
            ("singletFitJet", "framework.singletFitD2 fit", "framework.singletFitC2 fit"),
            ("singletFitJet", "framework.singletFitFirstC0 fit", "framework.singletFitLeadingC0 fit"),
            ("SingletFitCoefficientReadbackAt", "channel = framework.singletChannel", "channel = framework.coupledChannel"),
            ("SingletFitCoefficientReadbackAt", "0 < framework.pionMassValue", "0 <= framework.pionMassValue"),
            ("SingletFitCoefficientReadbackAt", "0 < framework.momentumValue momentum", "True"),
            ("SingletFitCoefficientReadbackAt", "0 < mu", "0 <= mu"),
            ("SingletFitCoefficientReadbackAt", "jet.couplings.PhysicalAt", "True"),
            ("SingletFitCoefficientReadbackAt", "jet.couplings.c0 mu + jet.firstC0 mu", "jet.couplings.c0 mu"),
            ("SingletFitCoefficientReadbackAt", "jet.couplings.d2 mu =", "jet.couplings.c2 mu ="),
            ("SingletFitCoefficientReadbackAt", "∀ q : Momentum", "∃ q : Momentum"),
            ("SingletFitCoefficientReadbackAt", "channel scale q) 1", "channel scale q) 2"),
            ("amplitudeUsesOnlyPionMassCombinationThrough", "∀ s d s' d' : Real", "∃ s d s' d' : Real"),
            ("amplitudeUsesOnlyPionMassCombinationThrough", "order = framework.subleadingOrder", "order = framework.leadingOrder"),
            ("amplitudeUsesOnlyPionMassCombinationThrough", "s + d * framework.pionMassValue ^ 2", "s - d * framework.pionMassValue ^ 2"),
            ("individualFitValuesNotSeparatelyMeaningfulThrough", "∃ s d : Real", "∀ s d : Real"),
            ("individualFitValuesNotSeparatelyMeaningfulThrough", "jet.couplings.c0 mu + s ≠", "jet.couplings.c0 mu + s ="),
            ("individualFitValuesNotSeparatelyMeaningfulThrough", "∀ q : Momentum", "∃ q : Momentum"),
            ("individualFitValuesNotSeparatelyMeaningfulThrough", "framework.SingletFitCoefficientReadbackAt fit channel scale momentum", "True"),
        )]
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWFitDefinitions.lean", mutations, "KSWFitDefinitionMutant")

    def test_ksw_fit_nonidentifiability_is_derived_and_used_by_the_source_route(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        frame = KSW_SOURCE + ".NuclearScatteringFramework."
        record = index.resolve(frame[:-1]).visible
        self.assertNotIn("amplitudeUsesOnlyPionMassCombinationThrough :", record)
        self.assertNotIn("individualFitValuesNotSeparatelyMeaningfulThrough :", record)
        self.assertNotIn("singletFitJet :", record)
        self.assertEqual(index.resolve(frame + "singletFitJet").kind, "def")
        calculation = index.resolve(frame + "SingletFitCalculation").visible
        self.assertIn("SingletFitCoefficientReadbackAt", calculation)
        self.assertNotIn("amplitudeUsesOnlyPionMassCombinationThrough", calculation)
        endpoint = index.resolve(frame + "singlet_fit_retains_c0_d2_combination_scope").visible
        self.assertNotIn("(interpretation :", endpoint)
        self.assertIn("c0_d2_combination_interpretation_is_derived", endpoint)
        coverage = (ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998/Coverage.lean").read_text()
        self.assertNotIn("(combinationInterpretation :", coverage)
        self.assertIn("context.framework.c0_d2_combination_interpretation_is_derived", coverage)
        self.assertIn("context.framework.singlet_fit_readback_derives_the_contact_combination", coverage)
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWFitResults.lean",
            [frame + name for name in (
                "singlet_fit_jet_eq_iff_calibrated_data",
                "singlet_fit_readback_derives_the_contact_combination",
                "c0_d2_combination_interpretation_is_derived",
                "singlet_fit_retains_c0_d2_combination_scope")] + [frame +
                "Countermodels.reported_c0_and_d2_values_with_combination_only_amplitude_do_not_supply_separate_meaning"],
            "KSWFitResultMutant", open_namespaces=(KSW_SOURCE,),
            local_context=(
                "universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit\n"
                "variable {Channel : Type uChannel} {Scale : Type uScale} {Momentum : Type uMomentum}\n"
                "  {Coupling : Type uCoupling} {Term : Type uTerm} {Order : Type uOrder}\n"
                "  {Regime : Type uRegime} {Fit : Type uFit}\n"))

    def test_ksw_fit_fidelity_uses_the_actual_amplitude_not_scalar_flags(self) -> None:
        module = KSW_SOURCE + ".Fidelity"
        source = (ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998/Fidelity.lean").read_text()
        main = (ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text()
        for obsolete in ("CombinationOnlyFitContext", "sameCombinationDifferentCouplings"):
            self.assertNotIn(obsolete, main)
            self.assertNotIn(obsolete, source)
        index = LeanSourceIndex(source)
        target = module + ".countermodelMatrix"
        last = index.resolve(target)
        projection = source[:last.start] + last.visible
        projection += "\nend Fidelity\nend " + KSW_SOURCE + "\n"
        mutations = [(target, old, new) for old, new in (
            ("withSubleadingContacts (-3 / 2) 2", "withSubleadingContacts (-3 / 2) 1"),
            ("reported.couplings.axialCoupling ≠ 0", "True"),
            ("∀ p > 0, reported.leadingCoefficient", "∃ p > 0, reported.leadingCoefficient"),
            ("reported.firstCoefficient 1 p 1 = alternative.firstCoefficient 1 p 1",
             "reported.firstCoefficient 1 p 1 = reported.firstCoefficient 1 p 1"),
            ("reported.couplings.d2 1 = alternative.couplings.d2 1",
             "reported.couplings.d2 1 = reported.couplings.d2 1"),
        )]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckKSWFitFidelity.lean", mutations, "KSWFitFidelityMutant")

    def test_ksw_required_counterterm_can_be_small_relative_to_the_leading_amplitude(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text()
        for obsolete in ("ScaleIndependencePowerCountingContext", "RequiredForScaleIndependence",
                         "def SubdominantTo", "requiredButSubdominant"):
            self.assertNotIn(obsolete, source)
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWRelativeOrderResults.lean",
            [KSW_SOURCE + ".NuclearScatteringFramework.Countermodels."
             "scale_independence_requirement_alone_does_not_fix_relative_power_counting"],
            "KSWRelativeOrderResultMutant", open_namespaces=(KSW_SOURCE,))

    def test_ksw_relative_order_fidelity_uses_actual_scaled_amplitudes(self) -> None:
        module = KSW_SOURCE + ".Fidelity"
        source = (ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998/Fidelity.lean").read_text()
        self.assertNotIn("requiredButSubdominant", source)
        index = LeanSourceIndex(source)
        target = module + ".countermodelMatrix"
        last = index.resolve(target)
        projection = source[:last.start] + last.visible
        projection += "\nend Fidelity\nend " + KSW_SOURCE + "\n"
        mutations = [(target, old, new) for old, new in (
            ("j.AdmissibleOn 1 1 (Set.Ioi 0)", "True"),
            ("∀ mu > 0, j.RunsAt mu", "∃ mu > 0, j.RunsAt mu"),
            ("∃ other > 0, j.withoutMassInsertion.firstCoefficient", "∀ other > 0, j.withoutMassInsertion.firstCoefficient"),
            ("j.leadingCoefficient 1 2 ≠ 0", "True"),
            ("j.firstCoefficient 1 1 2 ≠ j.withoutMassInsertion.firstCoefficient 1 1 2", "True"),
            ("j.leadingCoefficient 1 2 / (Q : Complex)", "j.leadingCoefficient 1 2"),
        )]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckKSWRelativeOrderFidelity.lean", mutations,
            "KSWRelativeOrderFidelityMutant")

    def test_ksw_pion_diagram_bridge_keeps_nominal_values_and_admissible_scales(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        frame = KSW_SOURCE + ".NuclearScatteringFramework."
        self.assertNotIn("logarithmicPionLoopFormulaValueAt", index.resolve(frame[:-1]).visible)
        last = index.resolve(frame + "logarithmicScaleDependenceAtSubleadingOrder")
        projection = index.source[:last.start] + last.visible
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        mutations = [(frame + name, old, new) for name, old, new in (
            ("PionCountertermInsertionAt", "framework.subleadingPionMassInsertionValueAt", "framework.subleadingPionLoopValueAt"),
            ("PionCountertermInsertionAt", "framework.pionInclusiveRetainedFlow.d2", "framework.pionInclusiveRetainedFlow.c2"),
            ("logarithmicScaleDependenceAtSubleadingOrder", "framework.subleadingPionLoopValueAt", "framework.subleadingPionMassInsertionValueAt"),
            ("logarithmicScaleDependenceAtSubleadingOrder", "∃ scale,", "∀ scale,"),
            ("logarithmicScaleDependenceAtSubleadingOrder", "≠", "="),
            ("logarithmicScaleDependenceAtSubleadingOrder", ".pionLogPrefactor", ".twoLoopPionAmplitude"),
            ("logarithmicPionLoopFormulaValueAt", "framework.pionMassValue", "framework.nucleonMassValue"),
        )]
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWPionDiagramBridge.lean", mutations, "KSWPionDiagramBridgeMutant")

    def test_ksw_explicit_log_is_not_a_total_running_graph_variation_claim(self) -> None:
        flow = KSW_SOURCE + ".PionInclusiveRGFlow."
        frame = KSW_SOURCE + ".NuclearScatteringFramework."
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWExplicitLogResults.lean",
            [flow + "pion_log_prefactor_nonzero_iff",
             flow + "explicit_pion_log_response_at_fixed_dressing",
             frame + "former_pion_log_contract_iff_explicit_log_and_graph_variation",
             frame + "explicit_pion_log_has_a_nonzero_fixed_dressing_response"],
            "KSWExplicitLogResultMutant", open_namespaces=(KSW_SOURCE,),
            declaration_modules=(KSW_SOURCE + ".PionDiagrams",),
            local_context=(
                "universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit\n"
                "variable {Channel : Type uChannel} {Scale : Type uScale} {Momentum : Type uMomentum}\n"
                "  {Coupling : Type uCoupling} {Term : Type uTerm} {Order : Type uOrder}\n"
                "  {Regime : Type uRegime} {Fit : Type uFit}\n"))

    def test_ksw_running_window_derives_bounds_and_keeps_boundary_obstructions(self) -> None:
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWRunningWindowResults.lean",
            [KSW_SOURCE + "." + name for name in (
                "PionlessRGFlow.equation_eleven_classifies_nonconstant_couplings",
                "PionlessRGFlow.equation_eleven_iff_first_two_matching_equations",
                "PionlessRGFlow.scale_window_derives_leading_contact_bounds",
                "PionlessRGFlow.scale_window_derives_first_two_contact_bounds",
                "PionlessRGFlow.equation_eleven_derives_normalized_derivative_contact",
                "PionlessRGFlow.equation_eleven_retains_zero_scale_boundary_data",
                "PionlessRGFlow.Countermodels.positive_comparable_scale_can_hit_the_contact_pole",
                "PionlessRGFlow.Countermodels.fixed_scattering_length_does_not_allow_the_window_at_all_momenta",
                "NuclearScatteringFramework.sampled_equation_eleven_formulas_unchanged")],
            "KSWRunningWindowResultMutant", open_namespaces=(KSW_SOURCE,))

    def test_ksw_finite_matching_derives_contact_bounds_without_assigned_exponents(self) -> None:
        module = KSW_SOURCE + ".ContactMatching"
        self.check_isolated_public_theorem_contracts(module,
            "tests/semantic_review/CheckKSWContactMatchingResults.lean",
            [module + "." + name for name in (
                "finite_inverse_amplitude_jet_iff_matching",
                "finite_matching_jet_bounds_normalized_contacts",
                "matching_rescales_to_dimensionless_recurrence",
                "finite_matching_jet_derives_enhanced_contact_bounds",
                "a_fixed_matching_jet_controls_a_nonempty_scale_window",
                "first_two_matching_equations_iff_values",
                "first_two_contacts_do_not_bound_the_next_contact")],
            "KSWContactMatchingResultMutant",
            elaboration_options=("backward.isDefEq.respectTransparency false",))

    def test_ksw_observable_coefficients_require_a_negligible_remainder(self) -> None:
        module = KSW_SOURCE + ".ContactMatching"
        self.check_isolated_public_theorem_contracts(module,
            "tests/semantic_review/CheckKSWObservableCoefficients.lean",
            [module + "." + name for name in (
                "first_two_coefficients_iff_quadratic_limit",
                "negligible_remainder_identifies_observable_coefficients",
                "observable_coefficients_determine_contact_matching",
                "inverse_amplitude_contact_coefficients_iff_germ",
                "inverse_amplitude_identity_fixes_contact_germ",
                "canonical_contact_coefficients_iff_values")],
            "KSWObservableCoefficientsMutant",
            open_namespaces=("Filter", "PhysicsLogic.Framework.EffectiveRangeExpansion"),
            local_context="open scoped Topology\n")

    def test_ksw_observable_rg_preserves_the_same_physical_families(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        self.assertNotIn("minimalSubtractionAt :", index.resolve(KSW_SOURCE + ".NuclearScatteringFramework").visible)
        self.assertNotIn("effectiveRangeExpansionRemainderAt :",
                         index.resolve(KSW_SOURCE + ".NuclearScatteringFramework").visible)
        self.assertNotIn("scaleComparableToMomentum :",
                         index.resolve(KSW_SOURCE + ".NuclearScatteringFramework").visible)
        self.assertIn("pionlessScaleComparisonFactor : Real",
                      index.resolve(KSW_SOURCE + ".NuclearScatteringFramework").visible)
        name = KSW_SOURCE + ".NuclearScatteringFramework.PionlessObservableMatchingAt"
        declaration = index.resolve(name)
        first = index.resolve(KSW_SOURCE + ".NuclearScatteringFramework.scaleComparableToMomentum")
        definitions = [item for item in index.declarations
                       if first.start <= item.start <= declaration.start and item.kind in {"def", "abbrev"}]
        # Alter the specification without invalidating its downstream proof
        # implementations before the independent literal contract is checked.
        projection = index.source[:first.start] + first.visible + "\nopen Filter\n"
        projection += "\n".join(item.visible for item in definitions if item.start != first.start)
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWObservableRGDefinitions.lean",
            [(name, old, new) for old, new in (
                ("framework.momentumValue (sample p) = p", "framework.momentumValue (sample p) = 0"),
                ("∀ mu,", "∀ mu, mu = 0 ->"),
                ("+ mu))", "- mu))"),
                ("fun p => -1 /", "fun p => 1 /"),
                ("(framework.pionlessRGFlow channel).PhysicalAt", "True"),
                ("framework.c2 mu)", "framework.c0 mu)"),
                ("framework.subtractionScaleValueAt scale) =", "0) ="),
            )] + [(KSW_SOURCE + ".NuclearScatteringFramework.scaleComparableToMomentum", old, new)
                  for old, new in (
                      ("1 <= framework.pionlessScaleComparisonFactor", "0 <= framework.pionlessScaleComparisonFactor"),
                      ("0 < framework.momentumValue momentum", "0 <= framework.momentumValue momentum"),
                      ("framework.pionlessScaleComparisonFactor * framework.subtractionScaleValueAt scale",
                       "framework.pionlessScaleComparisonFactor + framework.subtractionScaleValueAt scale"),
                      ("framework.pionlessScaleComparisonFactor * framework.momentumValue momentum",
                       "framework.pionlessScaleComparisonFactor + framework.momentumValue momentum"),
                  )] + [(KSW_SOURCE + ".NuclearScatteringFramework.effectiveRangeDataMatched", old, new)
                  for old, new in (
                      ("framework.scatteringLength channel ≠ 0", "True"),
                      ("framework.momentumValue (sample p) = p", "framework.momentumValue (sample p) = 0"),
                      ("∀ tolerance : Real, 0 < tolerance ->", "∀ tolerance : Real, 1 < tolerance ->"),
                      ("∃ radius : Real, 0 < radius", "∃ radius : Real, 0 <= radius"),
                      ("framework.momentumValue momentum ^ 2", "framework.momentumValue momentum ^ 1"),
                      ("framework.effectiveRange channel / 2|", "framework.effectiveRange channel|"),
                  )] + [(KSW_SOURCE + ".NuclearScatteringFramework.effectiveRangeExpansionRemainderAt",
                         "framework.momentumTimesPhaseShiftCotangentValueAt channel momentum -",
                         "framework.momentumTimesPhaseShiftCotangentValueAt channel momentum +"),
                        (KSW_SOURCE + ".NuclearScatteringFramework.minimalSubtractionAt", "= 0", "= 1")],
            "KSWObservableRGDefinitionMutant")
        # Include the shared fixture's coefficient-based counterterm diagnostic,
        # as well as its pion residual and local RG domain.
        last = index.resolve(KSW_SOURCE + ".NuclearScatteringFramework.quark_mass_counterterm_required_iff_coefficient_witness")
        application = index.source[:last.start] + last.visible
        application += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        self.check_literal_definition_projection(application, KSW_SOURCE,
            "tests/semantic_review/CheckKSWEffectiveRangeMatching.lean", [],
            "KSWEffectiveRangeMatchingApplication")

    def test_ksw_observable_families_derive_the_existing_rg_outputs(self) -> None:
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWObservableRGResults.lean",
            [KSW_SOURCE + "." + name for name in (
                "PionlessRGFlow.observable_family_derives_equation_eleven",
                "NuclearScatteringFramework.scale_comparison_iff_fixed_ratio_bounds",
                "NuclearScatteringFramework.scale_comparison_excludes_minimal_subtraction",
                "NuclearScatteringFramework.effective_range_matching_iff_uniform_remainder",
                "NuclearScatteringFramework.effective_range_matching_identifies_observable_coefficients",
                "NuclearScatteringFramework.effective_range_matching_controls_sampled_remainder",
                "NuclearScatteringFramework.pionless_observable_matching_iff_contact_family",
                "NuclearScatteringFramework.observable_matching_derives_running_values",
                "NuclearScatteringFramework.scale_independence_yields_running_couplings_and_rg_equations",
                "NuclearScatteringFramework.pionless_rg_exposes_derivative_equations_and_running_solutions")],
            "KSWObservableRGResultMutant", open_namespaces=("Filter", KSW_SOURCE),
            local_context=(
                "open scoped Topology\n"
                "universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit\n"
                "variable {Channel : Type uChannel} {Scale : Type uScale} {Momentum : Type uMomentum}\n"
                "  {Coupling : Type uCoupling} {Term : Type uTerm} {Order : Type uOrder}\n"
                "  {Regime : Type uRegime} {Fit : Type uFit}\n"))

    def test_ksw_ms_scope_is_necessary_and_has_an_excluded_momentum(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        namespace = KSW_SOURCE + ".NuclearScatteringFramework"
        self.assertNotIn("minimalSubtractionRangeRestricted :", index.resolve(namespace).visible)
        restriction = index.resolve(namespace + ".minimalSubtractionRangeRestricted")
        calculation = index.resolve(namespace + ".LargeLengthMSRestrictionCalculation")
        projection = index.source[:restriction.start] + restriction.visible + "\n" + calculation.visible
        projection += "\nend NuclearScatteringFramework\nend " + KSW_SOURCE + "\n"
        mutations = [(restriction.name, old, new) for old, new in (
            ("exists momentum,", "forall momentum,"),
            ("Not (framework.ordinaryMSCountingValid channel momentum)",
             "framework.ordinaryMSCountingValid channel momentum"),
            ("framework.pionlessMomentum momentum /\\", "True /\\"),
        )]
        mutations += [(calculation.name, old, new) for old, new in (
            ("framework.ordinaryMSCountingValid channel momentum ->", "framework.ordinaryMSCountingValid channel momentum ↔"),
            ("Not (framework.momentumSmallComparedWithInverseScatteringLength channel momentum)",
             "framework.momentumSmallComparedWithInverseScatteringLength channel momentum"),
            ("exists momentum,", "forall momentum,"),
        )]
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckKSWMSScopeDefinitions.lean", mutations, "KSWMSScopeDefinitionMutant")

    def test_ksw_ms_scope_derives_exclusion_without_importing_its_conclusion(self) -> None:
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWMSScopeResults.lean",
            [KSW_SOURCE + ".NuclearScatteringFramework.natural_and_large_scattering_lengths_have_distinct_ms_scopes"],
            "KSWMSScopeResultMutant", open_namespaces=(KSW_SOURCE,),
            local_context=(
                "universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit\n"
                "variable {Channel : Type uChannel} {Scale : Type uScale} {Momentum : Type uMomentum}\n"
                "  {Coupling : Type uCoupling} {Term : Type uTerm} {Order : Type uOrder}\n"
                "  {Regime : Type uRegime} {Fit : Type uFit}\n"))

    def test_resummation_reduction_definitions_retain_physics_and_selected_derivation(self) -> None:
        module = NUCLEAR_AMPLITUDE_MODULE
        model = "PhysicsLogic.Framework.LargeScatteringLengthResummationCalculationModel."
        ordinary = model + "DirectLargeLengthResummationDerivationalReductionAt"
        sourced = model + "DirectSourceLargeLengthResummationDerivationalReductionAt"
        index = LeanSourceIndex((ROOT / (module.replace(".", "/") + ".lean")).read_text())
        first = index.resolve(ordinary)
        projection = index.source[:first.start] + first.visible + "\n" + index.resolve(sourced).visible
        projection += "\nend LargeScatteringLengthResummationCalculationModel\nend PhysicsLogic.Framework\n"
        mutations = [(name, "model.NonvacuousLargeScatteringLengthResummationAt", "model.LargeLengthSetup")
                     for name in (ordinary, sourced)]
        mutations += [(sourced, "derivationObtains sourceDerivation", replacement) for replacement in
            ("True", "(exists candidate, derivationObtains candidate)",
             "(forall candidate, derivationObtains candidate)")]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckResummationReductionDefinitions.lean",
            mutations, "ResummationReductionDefinitionMutant")

    def test_resummation_reduction_equivalences_recover_the_full_old_contracts(self) -> None:
        model = "PhysicsLogic.Framework.LargeScatteringLengthResummationCalculationModel."
        self.check_isolated_public_theorem_contracts(NUCLEAR_AMPLITUDE_MODULE,
            "tests/semantic_review/CheckResummationReductionEquivalences.lean",
            [model + name for name in ("direct_reduction_iff_full_realization",
                                      "source_reduction_iff_full_realization")],
            "ResummationReductionEquivalenceMutant",
            open_namespaces=("PhysicsLogic.Framework",),
            local_context=(
                "universe uSystem uMomentum uRegime uResummed uTarget uDerivation\n"
                "variable {System : Type uSystem} {Momentum : Type uMomentum} {Regime : Type uRegime}\n"
                "  {ResummedDescription : Type uResummed} {LowEnergyTarget : Type uTarget}\n"))

    def test_ksw_contact_chains_preserve_complex_pds_factors(self) -> None:
        module = KSW_SOURCE + ".ContactChains"
        source = (ROOT / (module.replace(".", "/") + ".lean")).read_text()
        projection = source[:source.index("private theorem amplitude_tree")]
        context = LeanSourceIndex(source).resolve(module + ".firstOrderCountingContext")
        self.assertIsNotNone(context)
        projection += "\n" + context.visible
        projection += "\nend " + module + "\n"
        mutations = [(module + ".amplitude", old, new) for old, new in (
            ("-((vertices.map", "((vertices.map"),
            ("2 * vertices.sum", "vertices.sum"),
            ("vertices.length - 1", "vertices.length"),
            ("(-((mu : Complex)", "(((mu : Complex)"),
            ("+ Complex.I *", "- Complex.I *"),
        )]
        mutations += [(context.name, old, new) for old, new in (
            ("q <= 0 ∧ (n : Int) - 1 = q", "q <= 1 ∧ (n : Int) - 1 = q"),
            ("noLaterThan := fun q s => q <= s", "noLaterThan := fun q s => s <= q"),
            ("n = 1 ∧ m = 0", "n = 0 ∧ m = 1"),
            ("‖correction‖ < ‖leading‖", "‖correction‖ <= ‖leading‖"),
            ("retainedThrough := fun n q => q <= 0", "retainedThrough := fun n q => q <= 1"),
            ("n ∈ vertices", "0 ∈ vertices"),
            ("vertices.sum <= 1 ∧ bound < vertices.count n", "vertices.sum <= 2 ∧ bound < vertices.count n"),
            ("vertices.sum <= 1 -> vertices.count n <= bound", "vertices.sum <= 2 -> vertices.count n <= bound"),
            ("bound < vertices.count n", "bound < vertices.length"),
            ("∃ bound : Nat, ∀ vertices", "∀ bound : Nat, ∀ vertices"),
            ("contributesAt := fun n _ q => n <= last ∧", "contributesAt := fun n _ q =>"),
            ("suppressedRelativeTo := fun _ n m => 1 <= last ∧", "suppressedRelativeTo := fun _ n m =>"),
            ("perturbativeAt := fun n _ => n <= last ∧", "perturbativeAt := fun n _ =>"),
            ("n ∈ vertices ∧ (∀ j, j ∈ vertices -> j <= last) ∧", "n ∈ vertices ∧ (∀ j, j ∈ vertices -> j <= last + 1) ∧"),
            ("vertices ≠ [] ∧ (∀ j, j ∈ vertices -> j <= last) ∧", "vertices ≠ [] ∧ (∀ j, j ∈ vertices -> j <= last + 1) ∧"),
            ("vertices ≠ [] -> (∀ j, j ∈ vertices -> j <= last) ->", "vertices ≠ [] -> (∀ j, j ∈ vertices -> j <= last + 1) ->"),
        )]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckKSWContactChainDefinitions.lean",
            mutations, "KSWContactChainDefinitionMutant")

    def test_ksw_matching_controls_actual_chains_and_nonzero_leading_sector(self) -> None:
        module = KSW_SOURCE + ".ContactChains"
        index = LeanSourceIndex((ROOT / (module.replace(".", "/") + ".lean")).read_text())
        helpers = [index.resolve(module + "." + name)
                   for name in ("amplitude_tree", "amplitude_prepend", "leading_chain_is_geometric_term",
                                "geometric_partial_sum_error")]
        self.assertTrue(all(helper is not None for helper in helpers))
        self.check_isolated_public_theorem_contracts(module,
            "tests/semantic_review/CheckKSWContactChainResults.lean",
            [module + "." + name for name in (
                "chain_evaluation_iff_tree_and_pds_composition",
                "graded_scattering_equation_iff_first_two_terms",
                "graded_chain_is_actual_amplitude_monomial",
                "local_interaction_equations_iff_source_amplitudes",
                "local_equations_iff_quadratic_scattering_residual",
                "matching_bounds_every_retained_chain",
                "leading_matching_bounds_normalized_contact",
                "leading_chain_magnitude",
                "finite_leading_sum_has_exact_error_at_scale",
                "finite_leading_sum_has_exact_error",
                "matching_obstructs_finite_leading_loop_approximation",
                "matching_bounds_leading_chains_on_both_sides",
                "every_finite_loop_cut_misses_a_leading_chain",
                "fixed_matching_window_controls_actual_chains",
                "minimal_subtraction_matching_fixes_loop_series_radius",
                "ms_leading_convergence_does_not_control_an_uncontrolled_shape_term",
                "observable_matching_separates_loop_and_derivative_expansions",
                "first_order_counting_context_characterization",
                "first_order_treatment_contract_iff_numerical_suppression",
                "matching_derives_first_order_treatment_and_amplitudes",
                "matching_and_local_equations_control_the_pionless_expansion")],
            "KSWContactChainResultMutant",
            open_namespaces=(KSW_SOURCE, ELASTIC_AMPLITUDE),
            elaboration_options=("backward.isDefEq.respectTransparency false",),
            local_context="\n".join(helper.visible for helper in helpers))

        comparable_helpers = [index.resolve(module + "." + name) for name in (
            "chain_norm", "normalized_product", "product_bound",
            "comparable_scale_matching_bounds_chain",
            "comparable_scale_matching_bounds_leading_chain_below")]
        self.assertTrue(all(helper is not None for helper in comparable_helpers))
        self.check_isolated_public_theorem_contracts(module,
            "tests/semantic_review/CheckKSWComparableScales.lean",
            [module + "." + name for name in ("normalized_chain_magnitude_at_scale",
                "normalized_chain_magnitude", "comparable_matching_window_controls_actual_chains")],
            "KSWComparableScaleMutant",
            open_namespaces=(KSW_SOURCE,),
            elaboration_options=("backward.isDefEq.respectTransparency false",),
            local_context="\n".join(helper.visible for helper in comparable_helpers))

    def test_ksw_matching_controls_the_resummed_relative_correction(self) -> None:
        self.check_isolated_public_theorem_contracts(NUCLEAR_AMPLITUDE_MODULE,
            "tests/semantic_review/CheckKSWMatchedAmplitudeResults.lean",
            [ELASTIC_AMPLITUDE + "." + name for name in (
                "matched_contacts_recover_the_two_effective_range_terms",
                "matched_contacts_bound_the_relative_range_insertion")],
            "KSWMatchedAmplitudeResultMutant",
            elaboration_options=("backward.isDefEq.respectTransparency false",))

    def test_ksw_source_readout_uses_the_matched_relative_bound(self) -> None:
        helper = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text()).resolve(
            KSW_SOURCE + ".PionlessRGFlow.controlled_window_has_nonpole_and_large_loop_ratio")
        self.assertIsNotNone(helper)
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWControlledWindow.lean",
            [KSW_SOURCE + ".PionlessRGFlow.observable_matching_realizes_a_controlled_resummation_window"],
            "KSWControlledWindowMutant",
            open_namespaces=(KSW_SOURCE, "Filter"),
            elaboration_options=("backward.isDefEq.respectTransparency false",),
            local_context=helper.visible)
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWUnitaryFirstOrder.lean",
            [KSW_SOURCE + ".PionlessRGFlow.observable_matching_controls_the_complete_first_order_argument"],
            "KSWUnitaryFirstOrderMutant",
            open_namespaces=(KSW_SOURCE, "Filter"),
            elaboration_options=("backward.isDefEq.respectTransparency false",))
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWCanonicalFirstOrder.lean",
            [KSW_SOURCE + ".PionlessRGFlow.observable_matching_controls_the_complete_first_order_argument"],
            "KSWCanonicalFirstOrderMutant",
            open_namespaces=(KSW_SOURCE, "Filter"),
            elaboration_options=("backward.isDefEq.respectTransparency false",))
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckKSWCompleteFirstOrder.lean",
            [KSW_SOURCE + ".PionlessRGFlow.observable_matching_controls_the_complete_first_order_argument"],
            "KSWCompleteFirstOrderMutant",
            open_namespaces=(KSW_SOURCE, "Filter"),
            elaboration_options=("backward.isDefEq.respectTransparency false",))
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckNuclearSourceExpansionResults.lean",
            [KSW_SOURCE + ".PionlessRGFlow.running_values_control_resummed_terms",
             KSW_SOURCE + ".PionlessRGFlow.matched_running_values_control_resummation_and_first_correction",
             KSW_SOURCE + ".PionlessRGFlow.observable_family_controls_running_and_resummed_terms",
             KSW_SOURCE + ".NuclearScatteringFramework.observable_matching_controls_the_first_two_pionless_amplitudes"],
            "KSWSourceMatchingResultMutant",
            open_namespaces=(KSW_SOURCE, "PhysicsLogic.Framework"),
            elaboration_options=("backward.isDefEq.respectTransparency false",),
            local_context=(
                "universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit\n"
                "variable {Channel : Type uChannel} {Scale : Type uScale} {Momentum : Type uMomentum}\n"
                "  {Coupling : Type uCoupling} {Term : Type uTerm} {Order : Type uOrder}\n"
                "  {Regime : Type uRegime} {Fit : Type uFit}\n"))

    def test_ksw_normalization_boundary_retains_the_same_bubble_amplitude(self) -> None:
        page = replace(NUCLEAR_TRUNCATION_PAGE,
            contract="tests/semantic_review/CheckKSWNormalizationBoundary.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[NUCLEAR_CONSUMER + ".the_bubble_amplitude_needs_the_source_s_matrix_normalization"],
            module_alias="KSWNormalizationBoundaryMutant")

    def test_nuclear_consumer_definitions_reject_changed_hierarchy_and_running(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/NuclearScattering.lean").read_text())
        data = NUCLEAR_CONSUMER + ".LowEnergyData"
        projection = index.source[:index.resolve(data + ".running_contact_changes_with_scale").start]
        projection += "\nend LowEnergyData\n" + index.resolve(NUCLEAR_CONSUMER + ".nuclearData").raw
        projection += "\nend\nend " + NUCLEAR_CONSUMER + "\n"
        mutations = [(data + "." + name, old, new) for name, old, new in (
            ("AdmissibleScaleAt", "0 < data.momentum", "0 ≤ data.momentum"),
            ("AdmissibleScaleAt", "data.inverseScatteringLength - scale ≠ 0", "data.inverseScatteringLength ≠ 0"),
            ("LowEnergyHierarchyAt", "|data.effectiveRange|", "data.effectiveRange"),
            ("LowEnergyHierarchyAt", "data.momentum * data.referenceShortDistanceLength ≤ 1 / 16",
                "data.momentum * data.referenceShortDistanceLength ≤ 1 / 8"),
            ("runningContact", "data.inverseScatteringLength - scale", "data.inverseScatteringLength + scale"),
            ("derivativeInsertion", "(data.runningContact scale) ^ 2", "(data.runningContact scale) ^ 1"),
            ("derivativeInsertion", "data.momentum ^ 2", "data.momentum ^ 1"),
            ("leading", "scale data.momentum", "data.momentum scale"),
            ("correction", "(data.derivativeInsertion scale)", "(0)"),
            ("resummedDerivativeContact", " + data.derivativeInsertion", " - data.derivativeInsertion"),
        )]
        mutations.append((NUCLEAR_CONSUMER + ".nuclearData", "referenceShortDistanceLength := 1 / 16",
            "referenceShortDistanceLength := 1 / 8"))
        self.assertEqual(len(mutations), 11)
        self.check_literal_definition_projection(projection, NUCLEAR_AMPLITUDE_MODULE,
            NUCLEAR_TRUNCATION_PAGE.definition_contract, mutations, "NuclearConsumerDefinitionMutant",
            contract_module=NUCLEAR_CONSUMER)

    def test_effective_range_contract_rejects_lost_actual_uniform_control(self) -> None:
        module = "PhysicsLogic.Framework.LowEnergyEffectiveRangeReduction"
        namespace = "PhysicsLogic.Framework.EffectiveRangeExpansion"
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Framework/LowEnergyEffectiveRangeReduction.lean").read_text())
        projection = index.source[:index.resolve(namespace + ".approach").start]
        projection += "\n".join(index.resolve(namespace + "." + name).visible for name in (
            "approach", "HasQuarticError", "HasFirstTwoCoefficients", "twoParameterPhaseFunction",
            "NonvacuousEffectiveRangeExpansionAt"))
        projection += "\nend\nend EffectiveRangeExpansion\nend PhysicsLogic.Framework\n"
        mutations = [(namespace + "." + name, old, new) for name, old, new in (
            ("approach", "Set.Ioi 0", "Set.Iio 0"),
            ("HasFirstTwoCoefficients", "phase momentum - constant", "phase momentum + constant"),
            ("HasFirstTwoCoefficients", "momentum ^ 2", "momentum ^ 1"),
            ("HasFirstTwoCoefficients", "𝓝 quadratic", "𝓝 constant"),
            ("HasQuarticError", "0 < radius", "0 ≤ radius"),
            ("HasQuarticError", "∀ momentum", "∃ momentum"),
            ("HasQuarticError", "0 < momentum", "0 ≤ momentum"),
            ("HasQuarticError", "momentum < radius", "momentum ≤ radius"),
            ("HasQuarticError", "momentum ^ 4", "momentum ^ 2"),
            ("twoParameterPhaseFunction", "effectiveRange / 2", "effectiveRange"),
            ("NonvacuousEffectiveRangeExpansionAt", "HasQuarticError phase",
                "HasQuarticError (twoParameterPhaseFunction inverseLength effectiveRange)"),
            ("NonvacuousEffectiveRangeExpansionAt",
                "HasQuarticError phase (twoParameterPhaseFunction inverseLength effectiveRange)",
                "HasFirstTwoCoefficients phase (-inverseLength) (effectiveRange / 2)"),
        )]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckEffectiveRangeContractDefinitions.lean", mutations,
            "EffectiveRangeContractDefinitionMutant")

    def test_effective_range_reduction_preserves_all_old_outputs_and_boundary(self) -> None:
        module = "PhysicsLogic.Framework.LowEnergyEffectiveRangeReduction"
        namespace = "PhysicsLogic.Framework.EffectiveRangeExpansion"
        self.check_isolated_public_theorem_contracts(module,
            "tests/semantic_review/CheckEffectiveRangeContractResults.lean",
            [namespace + ".nonvacuous_expansion_iff_control_and_actual_coefficients",
             namespace + ".the_actual_effective_range_coefficients_are_unique",
             namespace + ".Countermodels.exact_first_coefficients_do_not_give_quartic_control",
             namespace + ".HasFirstTwoCoefficients.constant_limit",
             namespace + ".first_two_coefficients_iff_explicit_limits"],
            "EffectiveRangeContractResultMutant", open_namespaces=("Filter", namespace),
            local_context="open scoped Topology\n")

    def test_nuclear_source_definitions_reject_changed_single_insertion_formula(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/KaplanSavageWise1998.lean").read_text())
        projection = index.source[:index.source.index("namespace " + KSW_SOURCE + "\n")]
        projection += "namespace " + KSW_SOURCE + "\n" + index.resolve(KSW_INSERTION).visible
        projection += "\nnamespace PionlessContactExpansionReadout\nopen PhysicsLogic.Framework\nnoncomputable section\n"
        projection += "\n".join(index.resolve(KSW_INSERTION + "." + name).visible for name in
            ("scaledLeadingCoupling", "scaledInsertion", "bubbleDenominator",
             "leadingReducedAmplitude", "correctionReducedAmplitude", "EquationThirteenAt"))
        projection += "\nend\nend PionlessContactExpansionReadout\nend " + KSW_SOURCE + "\n"
        mutations = [(KSW_INSERTION + "." + name, old, new) for name, old, new in (
            ("scaledLeadingCoupling", "4 * Real.pi", "2 * Real.pi"),
            ("scaledLeadingCoupling", "readout.leadingCoupling", "readout.derivativeCoupling"),
            ("scaledInsertion", "4 * Real.pi", "2 * Real.pi"),
            ("scaledInsertion", "readout.momentum ^ 2", "readout.momentum ^ 1"),
            ("bubbleDenominator", "readout.subtractionScale readout.momentum", "readout.momentum readout.subtractionScale"),
            ("leadingReducedAmplitude", "4 * Real.pi", "2 * Real.pi"),
            ("correctionReducedAmplitude", "4 * Real.pi", "2 * Real.pi"),
            ("EquationThirteenAt", "0 < readout.mass", "0 ≤ readout.mass"),
            ("EquationThirteenAt", "0 ≤ readout.momentum", "0 < readout.momentum"),
            ("EquationThirteenAt", "result + interaction *", "result - interaction *"),
            ("EquationThirteenAt", "+ Complex.I *", "- Complex.I *"),
            ("EquationThirteenAt", "PowerSeries.X * PowerSeries.C (readout.scaledInsertion",
                "PowerSeries.X ^ 2 * PowerSeries.C (readout.scaledInsertion"),
            ("EquationThirteenAt", "PowerSeries.X * PowerSeries.C readout.correctionReducedAmplitude",
                "PowerSeries.X ^ 2 * PowerSeries.C readout.correctionReducedAmplitude"),
            ("EquationThirteenAt", "n <= 1", "n <= 0"),
            ("EquationThirteenAt", "result + interaction) = 0", "result - interaction) = 0"),
        )]
        self.assertEqual(len(mutations), 15)
        self.check_literal_definition_projection(projection, KSW_SOURCE,
            "tests/semantic_review/CheckNuclearSourceExpansionDefinitions.lean", mutations, "NuclearSourceDefinitionMutant")

    def test_nuclear_source_normalization_preserves_the_complete_old_contract(self) -> None:
        self.check_isolated_public_theorem_contracts(KSW_SOURCE,
            "tests/semantic_review/CheckNuclearSourceExpansionResults.lean",
            [KSW_INSERTION + ".equation_thirteen_iff_source_terms",
             KSW_INSERTION + ".equation_thirteen_iff_local_interaction_equations",
             KSW_INSERTION + ".equation_thirteen_iff_graded_scattering_equation",
             KSW_INSERTION + ".equation_thirteen_iff_reduced_source_terms",
             KSW_INSERTION + ".equation_thirteen_iff_first_order_scattering_equation"],
            "NuclearSourceNormalizationMutant", open_namespaces=("PhysicsLogic.Framework", KSW_SOURCE),
            elaboration_options=("backward.isDefEq.respectTransparency false",))

    def test_ksw_source_certificate_retains_first_order_interaction_content(self) -> None:
        self.check_isolated_public_theorem_contracts(KSW_SOURCE + ".Fidelity",
            "tests/semantic_review/CheckKSWSourceFirstOrderResults.lean",
            [KSW_SOURCE + ".SemanticContext.certified_mixed_expansion_retains_actual_terms_and_perturbative_unitarity",
             KSW_SOURCE + ".SemanticContext.certified_routes_control_the_same_pionless_amplitudes"],
            "KSWSourceFirstOrderMutant", open_namespaces=(KSW_SOURCE,),
            elaboration_options=("backward.isDefEq.respectTransparency false",),
            local_context="universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit\n")

    def test_nuclear_framework_contracts_reject_lost_relative_error_bounds(self) -> None:
        self.check_isolated_public_theorem_contracts(NUCLEAR_AMPLITUDE_MODULE,
            "tests/semantic_review/CheckNuclearAmplitudeBounds.lean",
            [ELASTIC_AMPLITUDE + ".real_inverse_range_insertion_has_relative_bound",
             ELASTIC_AMPLITUDE + ".real_inverse_range_shift_has_relative_quadratic_error"],
            "NuclearAmplitudeResultMutant")

    def test_nuclear_source_contract_rejects_lost_quadratic_optical_defect(self) -> None:
        page = replace(NUCLEAR_TRUNCATION_PAGE, module=KSW_SOURCE, directory=".",
            contract="tests/semantic_review/CheckNuclearSourceExpansionResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[KSW_INSERTION + ".equation_thirteen_truncation_has_quadratic_optical_defect"],
            module_alias="NuclearSourceResultMutant")

    def test_nuclear_consumer_contracts_reject_lost_control_and_uncontrolled_remainder(self) -> None:
        self.check_independent_contracts(NUCLEAR_TRUNCATION_PAGE, include_primary=False,
            targets=[NUCLEAR_TRUNCATION + "." + name for name in (
                "the_single_insertion_has_a_small_relative_norm",
                "a_physical_phase_remainder_needs_its_own_error_budget",
                "two_low_energy_coefficients_and_unitarity_do_not_bound_the_omitted_terms")],
            module_alias="NuclearTruncationResultMutant")

    def test_predictive_readout_definitions_reject_changed_scope_and_prediction_images(self) -> None:
        source = (ROOT / "PhysicsLogic/Philosophy/Representation.lean").read_text()
        index = LeanSourceIndex(source)
        names = ["ObservableSector", "PredictionContext", "PredictionContext.ActivePredictionSectorAt",
                 "PredictionContext.CommonPredictionSectorAt", "PredictionContext.SamePredictionsAt",
                 "PredictionContext.EmpiricallyEquivalent", "PredictionContext.Approximates", "PredictionContext.mapValues"]
        projection = (source[:index.resolve(PREDICTION_CORE + ".ObservableSector").start]
            + "\n".join(index.resolve(PREDICTION_CORE + "." + name).visible for name in names)
            + "\nend " + PREDICTION_CORE + "\n")
        mutations = [
            ("ActivePredictionSectorAt", "∃ observable value", "∀ observable value"),
            ("ActivePredictionSectorAt", "sector observable ∧", "True ∧"),
            ("ActivePredictionSectorAt", "context.observableIn observable regime ∧", "True ∧"),
            ("ActivePredictionSectorAt", "context.predicts description observable value",
                "(fun (_ : Value) => True) value"),
            ("CommonPredictionSectorAt", "∃ observable value", "∀ observable value"),
            ("CommonPredictionSectorAt", "context.predicts right observable value", "context.predicts left observable value"),
            ("SamePredictionsAt", "sector observable →", "True →"),
            ("SamePredictionsAt", "context.observableIn observable regime →", "True →"),
            ("SamePredictionsAt", "context.predicts right observable value", "context.predicts left observable value"),
            ("EmpiricallyEquivalent", "context.CommonPredictionSectorAt left right regime sector", "True"),
            ("EmpiricallyEquivalent", "context.SamePredictionsAt left right regime sector", "True"),
            ("Approximates", "sector observable →", "True →"),
            ("Approximates", "context.observableIn observable regime →", "True →"),
            ("Approximates", "context.predicts target observable targetValue", "context.predicts approximate observable targetValue"),
            ("Approximates", "∃ approximateValue", "∀ approximateValue"),
            ("Approximates", "context.predicts approximate observable approximateValue", "context.predicts target observable approximateValue"),
            ("Approximates", "accuracy approximateValue targetValue", "accuracy targetValue approximateValue"),
            ("mapValues", "observableIn := context.observableIn", "observableIn := fun _ _ => True"),
            ("mapValues", "∃ value", "∀ value"),
            ("mapValues", "context.predicts description observable value", "(fun (_ : Value) => True) value"),
            ("mapValues", "output = readout observable value", "True"),
        ]
        self.check_literal_definition_projection(projection, PREDICTION_CORE,
            "tests/semantic_review/CheckPredictiveReadoutDefinitions.lean",
            [(PREDICTION_CORE + ".PredictionContext." + name, old, new) for name, old, new in mutations],
            "PredictiveReadoutDefinitionMutant")

    def test_predictive_readout_reflection_rejects_a_weakened_result(self) -> None:
        page = replace(NUCLEAR_TRUNCATION_PAGE, module=PREDICTION_CORE, directory=".",
            build_modules=(PREDICTION_CORE,), contract="tests/semantic_review/CheckPredictiveReadoutResults.lean")
        self.check_independent_contracts(page, include_primary=False, targets=[
            PREDICTION_CORE + ".active_prediction_sector_iff_value_readout",
            PREDICTION_CORE + ".empirical_equivalence_iff_readout_equivalence_of_separating_predictions"],
            module_alias="PredictiveReadoutResultMutant")

    def test_scattering_readout_contracts_reject_weakened_equivalence_and_ambiguity(self) -> None:
        page = replace(NUCLEAR_TRUNCATION_PAGE, contract="tests/semantic_review/CheckScatteringReadouts.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[NUCLEAR_READOUT + "." + name for name in (
                "complex_amplitude_equivalence_preserves_the_effective_range_function",
                "a_nonnegative_branch_makes_cross_section_agreement_reflective",
                "elastic_cross_section_equivalence_does_not_determine_complex_amplitudes",
                "active_totalized_readouts_do_not_establish_physical_validity")],
            module_alias="ScatteringReadoutResultMutant")

    def test_controlled_approximation_definitions_retain_validity_activity_and_direction(self) -> None:
        source = (ROOT / "PhysicsLogic/Paradigm/ScaleAndRegime.lean").read_text()
        index = LeanSourceIndex(source)
        names = ("ValidityContext", "ApproximationContext", "ApproximationContext.ActiveTargetSectorAt",
                 "ApproximationContext.ControlledApproximation", "ApproximationContext.mapValues")
        projection = ("import PhysicsLogic.Philosophy.Representation\nset_option autoImplicit false\n"
            + "namespace " + APPROXIMATION_CORE + "\nopen PhysicsLogic.Philosophy.Representation\n"
            + "universe u v w x y z uOutputAccuracy\n"
            + "\n".join(index.resolve(APPROXIMATION_CORE + "." + name).visible for name in names)
            + "\nend " + APPROXIMATION_CORE + "\n")
        mutations = [(APPROXIMATION_CORE + ".ApproximationContext." + name, old, new) for name, old, new in (
            ("ActiveTargetSectorAt", "context.predictions.ActivePredictionSectorAt target regime sector", "True"),
            ("ActiveTargetSectorAt", "target regime sector", "target regime (fun _ => True)"),
            ("ActiveTargetSectorAt", "context.predictions.ActivePredictionSectorAt",
                "({ context.predictions with observableIn := fun _ _ => True }).ActivePredictionSectorAt"),
            ("ActiveTargetSectorAt", "context.predictions.ActivePredictionSectorAt",
                "({ context.predictions with predicts := fun _ _ (_ : Value) => True }).ActivePredictionSectorAt"),
            ("ControlledApproximation", "context.validity.validAt approximate regime", "True"),
            ("ControlledApproximation", "context.validity.validAt target regime", "True"),
            ("ControlledApproximation", "context.ActiveTargetSectorAt target regime sector", "True"),
            ("ControlledApproximation", "context.ActiveTargetSectorAt target regime sector",
                "context.ActiveTargetSectorAt approximate regime sector"),
            ("ControlledApproximation", "approximate target regime sector accuracy",
                "target approximate regime sector accuracy"),
            ("mapValues", "validity := context.validity", "validity := { validAt := fun _ _ => True }"),
            ("mapValues", "agreesWithin := outputAgreesWithin",
                "agreesWithin := fun accuracy left right => outputAgreesWithin accuracy right left"),
        )]
        self.assertEqual(len(mutations), 11)
        self.check_literal_definition_projection(projection, APPROXIMATION_CORE,
            "tests/semantic_review/CheckControlledApproximationDefinitions.lean", mutations,
            "ControlledApproximationDefinitionMutant")

    def test_controlled_approximation_readback_rejects_a_weakened_match_contract(self) -> None:
        page = replace(NUCLEAR_TRUNCATION_PAGE, module=APPROXIMATION_CORE, directory=".",
            build_modules=(APPROXIMATION_CORE,), contract="tests/semantic_review/CheckControlledApproximationReadback.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[APPROXIMATION_CORE + ".controlled_approximation_iff_explicit_prediction_matches"],
            module_alias="ControlledApproximationReadbackMutant")

    def test_scattering_approximation_readbacks_reject_lost_domain_and_uniform_error(self) -> None:
        self.check_isolated_public_theorem_contracts(NUCLEAR_AMPLITUDE_MODULE,
            "tests/semantic_review/CheckScatteringApproximationReadbacks.lean",
            [ELASTIC_AMPLITUDE + ".controlled_" + mode +
                "_approximation_iff_nonempty_sector_and_uniform_error" for mode in ("phase", "amplitude")],
            "ScatteringApproximationReadbackMutant", open_namespaces=(APPROXIMATION_CORE,))

    def test_scattering_inverse_bounds_reject_lost_conditioning_and_error_scale(self) -> None:
        self.check_isolated_public_theorem_contracts(NUCLEAR_AMPLITUDE_MODULE,
            "tests/semantic_review/CheckScatteringInverseBounds.lean",
            [ELASTIC_AMPLITUDE + "." + name for name in (
                "amplitude_distance_recovers_phase_distance",
                "controlled_amplitude_error_bounds_phase_error",
                "controlled_amplitude_approximation_recovers_the_phase")],
            "ScatteringInverseBoundsMutant", open_namespaces=(APPROXIMATION_CORE,))

    def test_scattering_inverse_controls_reject_weakened_recovery_and_obstruction(self) -> None:
        page = replace(NUCLEAR_TRUNCATION_PAGE, contract="tests/semantic_review/CheckScatteringInverseRecovery.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[NUCLEAR_STABILITY + "." + name for name in (
                "exact_unitarity_and_a_positive_momentum_floor_do_not_control_inverse_recovery",
                "bounded_phase_values_on_a_fixed_band_allow_stable_inverse_recovery")],
            module_alias="ScatteringInverseRecoveryMutant")

    def test_scattering_convergence_preserves_cutoff_order_and_threshold_obstruction(self) -> None:
        page = replace(NUCLEAR_TRUNCATION_PAGE, contract="tests/semantic_review/CheckScatteringReadoutConvergence.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[NUCLEAR_STABILITY + "." + name for name in (
                "inverse_amplitude_functions_converge_uniformly_on_the_positive_band",
                "uniform_phase_control_and_unitarity_do_not_give_uniform_amplitude_control",
                "a_positive_momentum_floor_restores_uniform_amplitude_convergence",
                "every_fixed_positive_momentum_has_amplitude_convergence")],
            module_alias="ScatteringReadoutConvergenceMutant")

    def test_nuclear_graph_exposes_source_insertion_and_separate_physical_remainder(self) -> None:
        report = extract_page(NUCLEAR_TRUNCATION_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 131)
        self.assertEqual(len(NUCLEAR_TRUNCATION_PAGE.exercises), 19)
        nodes = {node["name"]: node for node in report["nodes"]}
        counting = KSW_SOURCE + ".ContactPowerCounting"
        chains = KSW_SOURCE + ".ContactChains"
        comparable_name = chains + ".comparable_matching_window_controls_actual_chains"
        normalized_name = chains + ".normalized_chain_magnitude_at_scale"
        composed_name = KSW_SOURCE + ".SemanticContext.certified_routes_control_the_same_pionless_amplitudes"
        values_name = KSW_SOURCE + ".PionlessRGFlow.running_values_control_resummed_terms"
        resummation_name = KSW_SOURCE + ".PionlessRGFlow.matched_running_values_control_resummation_and_first_correction"
        roots = {root["root"]: root for root in report["roots"]}
        comparison = KSW_SOURCE + ".NuclearScatteringFramework.scaleComparableToMomentum"
        for suffix in ("scale_comparison_iff_fixed_ratio_bounds", "scale_comparison_excludes_minimal_subtraction"):
            name = KSW_SOURCE + ".NuclearScatteringFramework." + suffix
            self.assertIn(name, roots)
            self.assertIn(comparison, roots[name]["declarations"])
        for fragment in ("pionlessScaleComparisonFactor", "momentumValue", "subtractionScaleValueAt", "≤", "0 <"):
            self.assertIn(fragment, nodes[comparison]["body"])
        generated_name = chains + ".matching_derives_first_order_treatment_and_amplitudes"
        meaning_name = chains + ".first_order_counting_context_characterization"
        readback_name = chains + ".first_order_treatment_contract_iff_numerical_suppression"
        numeric_name = chains + ".matching_and_local_equations_control_the_pionless_expansion"
        context_name = chains + ".firstOrderCountingContext"
        self.assertIn(generated_name, roots)
        self.assertIn(meaning_name, roots)
        self.assertIn(readback_name, roots)
        self.assertIn(context_name, roots[generated_name]["declarations"])
        self.assertIn(meaning_name, roots[generated_name]["proofDeclarations"])
        for fragment in ("HasResummedLeadingSector", "UniformlyPerturbativeThrough",
                         "TreatmentsAreSeparatedAt", "NonvacuousSoundAt", "bound * p < cutoff"):
            self.assertIn(fragment, nodes[generated_name]["type"])
        for fragment in ("InterpretsContactCountingAt", "couplingOrder", "loopOrder"):
            self.assertNotIn(fragment, nodes[generated_name]["type"])
        self.assertIn(numeric_name, roots[generated_name]["proofDeclarations"])
        self.assertIn(readback_name, roots[generated_name]["proofDeclarations"])
        self.assertNotIn(context_name, roots[numeric_name]["proofDeclarations"])
        for fragment in ("↔", "bound * p < cutoff", "‖correction‖ < ‖leading‖", "1 ≤ last"):
            self.assertIn(fragment, nodes[readback_name]["type"])
        self.assertIn("n ≤ last", nodes[meaning_name]["type"])
        canonical_name = KSW_SOURCE + ".ContactMatching.canonical_contact_coefficients_iff_values"
        self.assertIn(canonical_name, roots)
        canonical = nodes[canonical_name]
        self.assertEqual([b["name"] for b in canonical["statement"]["binders"] if b["hypothesis"]],
                         ["observable", "nonpole"])
        for fragment in ("↔", "-1 / (phase q + mu)", "inverseLength - mu ≠ 0",
                         "g0 = 1 / (inverseLength - mu)",
                         "g1 = rangeCoefficient / (inverseLength - mu) ^ 2"):
            self.assertIn(fragment, canonical["type"])
        for suffix in ("first_two_matching_equations_iff_values",
                       "observable_coefficients_determine_contact_matching"):
            self.assertIn(KSW_SOURCE + ".ContactMatching." + suffix,
                          roots[canonical_name]["proofDeclarations"])
        self.assertEqual(set(roots[comparable_name]["declarations"]),
            {comparable_name, chains + ".amplitude"})
        self.assertEqual(set(roots[normalized_name]["declarations"]),
            {normalized_name, chains + ".amplitude"})
        comparable = nodes[comparable_name]
        self.assertEqual([b["name"] for b in comparable["statement"]["binders"] if b["hypothesis"]],
            ["cutoffPositive", "windowFeasible", "ratioBelowOne", "boundNonnegative",
             "comparability", "natural", "leading", "matching"])
        for fragment in ("∀ (mu p : ℝ)", "p ≤ c * mu", "mu ≤ c * p", "g mu",
                         "c + 1", "c / (1 - rho)", "c * (1 + rho)", "loopCut + 2"):
            self.assertIn(fragment, comparable["type"])
        for fragment in ("couplingOrder", "loopOrder", "InterpretsContactCountingAt",
                         "NuclearScatteringFramework", "couplingScalingEstablished"):
            self.assertNotIn(fragment, comparable["type"])
        self.assertIn(normalized_name, roots[comparable_name]["proofDeclarations"])
        self.assertIn(KSW_SOURCE + ".ContactMatching.finite_matching_jet_derives_enhanced_contact_bounds",
            roots[comparable_name]["proofDeclarations"])
        self.assertIn("mu / p", nodes[normalized_name]["type"])
        self.assertIn(composed_name, roots)
        self.assertIn(values_name, roots)
        self.assertIn(resummation_name, roots)
        core = nodes[resummation_name]
        self.assertEqual([b["name"] for b in core["statement"]["binders"] if b["hypothesis"]],
            ["values", "positive", "positiveScale", "cutoffPositive", "ratioBelowOne", "window",
             "naturalRange", "localEquations"])
        self.assertEqual(set(roots[resummation_name]["declarations"]),
            (set(roots[values_name]["declarations"]) - {values_name}) | {resummation_name})
        self.assertIn(resummation_name, roots[composed_name]["proofDeclarations"])
        composed = nodes[composed_name]
        self.assertEqual([b["name"] for b in composed["statement"]["binders"] if b["hypothesis"]],
            ["running", "interactions", "sameChannel", "positive", "positiveScale",
             "cutoffPositive", "ratioBelowOne", "window", "naturalRange"])
        self.assertIn(values_name, roots[composed_name]["proofDeclarations"])
        self.assertIn(chains + ".finite_leading_sum_has_exact_error_at_scale",
            roots[composed_name]["proofDeclarations"])
        self.assertIn(KSW_SOURCE + ".NuclearScatteringFramework", roots[composed_name]["declarations"])
        complete_name = KSW_SOURCE + ".PionlessRGFlow.observable_matching_controls_the_complete_first_order_argument"
        window_name = KSW_SOURCE + ".PionlessRGFlow.observable_matching_realizes_a_controlled_resummation_window"
        self.assertEqual(report["primaryRoot"], window_name)
        complete = nodes[complete_name]
        self.assertEqual([b["name"] for b in complete["statement"]["binders"] if b["hypothesis"]],
            ["physical", "observable", "couplings", "positive",
             "cutoffPositive", "naturalRange"])
        self.assertNotIn("contact", [b["name"] for b in complete["statement"]["binders"]])
        canonical = next(b for b in complete["statement"]["binders"] if b["name"] == "couplings")
        self.assertIn("-1 / (phase q + mu)", canonical["type"])
        flow_name = KSW_SOURCE + ".PionlessRGFlow"
        self.assertEqual(set(roots[complete_name]["declarations"]),
            {complete_name, flow_name} | {flow_name + "." + name for name in
                ("mk", "mass", "inverseScatteringLength", "effectiveRange", "c0", "c2")})
        self.assertEqual(len(nodes[KSW_SOURCE + ".PionlessRGFlow"]["fields"]), 5)
        for fragment in ("HasDerivAt", "Complex.normSq", "correction.im", "star leading",
                         "∀ (t : ℝ)", "loopSum", "1 + rho", "1 - rho"):
            self.assertIn(fragment, complete["type"])
        for fragment in ("EquationElevenAt", "HasFirstTwoCoefficients", "InterpretsContactCountingAt",
                         "couplingScalingEstablished", "PowerSeries", "pionlessContactOrderAt"):
            self.assertNotIn(fragment, complete["type"])
        former_name = KSW_SOURCE + ".PionlessRGFlow.observable_family_controls_running_and_resummed_terms"
        self.assertIn(complete_name, roots[former_name]["proofDeclarations"])
        self.assertIn(KSW_SOURCE + ".PionlessRGFlow.observable_family_derives_equation_eleven",
            roots[complete_name]["proofDeclarations"])
        self.assertIn(ELASTIC_AMPLITUDE + ".first_order_truncation_has_quadratic_optical_defect",
            roots[complete_name]["proofDeclarations"])
        window = nodes[window_name]
        self.assertEqual([b["name"] for b in window["statement"]["binders"] if b["hypothesis"]],
            ["physical", "observable", "couplings", "cutoffPositive", "naturalRange",
             "ratioPositive", "comparability", "loopWindow", "precisionPositive",
             "precisionBelowOne", "scaleSeparation"])
        self.assertEqual(set(roots[window_name]["declarations"]),
            (set(roots[complete_name]["declarations"]) - {complete_name}) | {window_name})
        for fragment in ("rho ^ 2 + 2 * c * rho ≤ 1", "epsilon < 1", "bound + 1",
                         "∃ p mu", "p ≤ c * mu", "mu ≤ c * p", "∃! pair",
                         "‖correction‖ < epsilon * ‖leading‖", "‖correction‖ < ‖leading‖",
                         "‖leading‖ ≤ ‖loopSum - leading‖", "HasDerivAt", "Complex.normSq"):
            self.assertIn(fragment, window["type"])
        self.assertIn(complete_name, roots[window_name]["proofDeclarations"])
        for fragment in ("couplingScalingEstablished", "InterpretsContactCountingAt",
                         "NuclearScatteringFramework", "firstOrderCountingContext", "PowerSeries"):
            self.assertNotIn(fragment, window["type"])
        compact = nodes[chains + ".observable_matching_separates_loop_and_derivative_expansions"]
        self.assertEqual(compact["name"], chains + ".observable_matching_separates_loop_and_derivative_expansions")
        self.assertEqual([b["name"] for b in compact["statement"]["binders"] if b["hypothesis"]],
            ["positive", "belowCutoff", "window", "ratioBelowOne", "observable", "couplings",
             "inverseAmplitude", "natural", "localEquations"])
        compact_scope = next(root for root in report["roots"] if root["root"] == compact["name"])
        self.assertEqual(set(compact_scope["declarations"]), {compact["name"],
            "PhysicsLogic.Framework.EffectiveRangeExpansion.approach"})
        self.assertIn("PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients.constant_limit",
            compact_scope["proofDeclarations"])
        coefficient = "PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients"
        self.assertEqual(nodes[coefficient]["body"].count("Tendsto"), 1)
        self.assertIn(coefficient + ".constant_limit", roots)
        self.assertIn("PhysicsLogic.Framework.EffectiveRangeExpansion.first_two_coefficients_iff_explicit_limits", roots)
        for binder_name in ("observable", "couplings"):
            binder = next(b for b in compact["statement"]["binders"] if b["name"] == binder_name)
            self.assertIn("Tendsto", binder["type"])
            self.assertNotIn("HasFirstTwoCoefficients", binder["type"])
        for fragment in ("PowerSeries", "List", "higherInverseAmplitudeJet", "last"):
            self.assertNotIn(fragment, compact["type"])
        for fragment in ("loopCut + 1", "1 + rho ≤", "bound * p < cutoff", "↑parameter ^ 2",
                         "msCoupling", "inverseLength * msCoupling = 1", "p / |inverseLength|"):
            self.assertIn(fragment, compact["type"])
        self.assertNotIn(KSW_SOURCE + ".ContactMatching.finite_inverse_amplitude_jet_iff_matching",
            compact_scope["proofDeclarations"])
        self.assertIn(chains + ".minimal_subtraction_matching_fixes_loop_series_radius",
            compact_scope["proofDeclarations"])
        main = nodes[chains + ".matching_and_local_equations_control_the_pionless_expansion"]
        self.assertEqual([b["name"] for b in main["statement"]["binders"] if b["hypothesis"]],
            ["firstCorrectionRetained", "positive", "belowCutoff", "window",
             "ratioBelowOne", "observable", "couplings", "inverseAmplitude",
             "higherInverseAmplitudeJet", "natural", "localEquations"])
        characterization = nodes[chains + ".chain_evaluation_iff_tree_and_pds_composition"]
        for fragment in ("vertices ≠ []", "evaluate [n]", "tail ≠ []", "evaluate (n :: tail)",
                         "Complex.I", "2 * n"):
            self.assertIn(fragment, characterization["type"])
        closure = [name for group in meaning_groups(report, main["name"])
                   for name in group["declarations"]]
        self.assertEqual(set(closure), {main["name"], chains + ".amplitude",
            "PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients",
            "PhysicsLogic.Framework.EffectiveRangeExpansion.approach"})
        for fragment in ("bound * p < cutoff", "correctionAmplitude", "Complex.I", "vertices.sum"):
            self.assertIn(fragment, main["type"])
        self.assertIn("vertices.length - 1", nodes[chains + ".amplitude"]["body"])
        primary_scope = next(root for root in report["roots"] if root["root"] == main["name"])
        self.assertIn(compact["name"], primary_scope["proofDeclarations"])
        self.assertIn("∀ (parameter : ℝ)", main["type"])
        self.assertIn("↑parameter ^ 2", main["type"])
        self.assertIn("PowerSeries.coeff", main["type"])
        self.assertIn(KSW_SOURCE + ".ContactMatching.finite_inverse_amplitude_jet_iff_matching",
            primary_scope["proofDeclarations"])
        self.assertIn(KSW_SOURCE + ".ContactMatching.observable_coefficients_determine_contact_matching",
            primary_scope["proofDeclarations"])
        for fragment in ("2 ≤ n", "phase", "contact", "HasFirstTwoCoefficients"):
            self.assertIn(fragment, main["type"])
        inverse_jet = nodes[KSW_SOURCE + ".ContactMatching.finite_inverse_amplitude_jet_iff_matching"]
        for fragment in ("∀ n ≤ last", "∀ n < last", "PowerSeries.coeff", "PowerSeries.mk",
                         "PowerSeries.X", "j + 1", "↔"):
            self.assertIn(fragment, inverse_jet["type"])
        self.assertIn(ELASTIC_AMPLITUDE + ".matched_contacts_bound_the_relative_range_insertion",
            primary_scope["proofDeclarations"])
        for name in ("chain_evaluation_iff_tree_and_pds_composition",
                     "local_interaction_equations_iff_source_amplitudes",
                     "local_equations_iff_quadratic_scattering_residual",
                     "finite_leading_sum_has_exact_error",
                     "matching_obstructs_finite_leading_loop_approximation"):
            self.assertIn(chains + "." + name, primary_scope["proofDeclarations"])
        self.assertIn("1 + rho ≤", main["type"])
        self.assertIn("loopCut + 1", main["type"])
        self.assertNotIn(chains + ".every_finite_loop_cut_misses_a_leading_chain",
            primary_scope["proofDeclarations"])
        first_order = nodes[KSW_INSERTION + ".equation_thirteen_iff_first_order_scattering_equation"]
        self.assertIn("↔", first_order["type"])
        self.assertIn("∀ (parameter : ℝ)", first_order["type"])
        certified = KSW_SOURCE + ".SemanticContext.certified_mixed_expansion_retains_actual_terms_and_perturbative_unitarity"
        self.assertIn("∀ (parameter : ℝ)", nodes[certified]["type"])
        self.assertIn(first_order["name"],
            next(root for root in report["roots"] if root["root"] == certified)["proofDeclarations"])
        self.assertIn("vertices.length - 1", nodes[counting + ".momentumOrder"]["body"])
        self.assertIn("cutoff", main["type"])
        self.assertIn("List.replicate", main["type"])
        framework = KSW_SOURCE + ".NuclearScatteringFramework"
        fields = {field["name"].rsplit(".", 1)[-1] for field in nodes[framework]["fields"]}
        self.assertEqual(len(fields), 78)
        self.assertIn("radiationPionAmplitudeCoefficientAt", fields)
        self.assertFalse({"subleadingAmplitudeComplete", "radiationPionsAbsentAtSubleadingOrder"} & fields)
        self.assertNotIn("pionInclusiveRetainedFlow", fields)
        self.assertTrue({"pionAxialCouplingValue", "pionDecayConstantValue",
                         "pionInclusiveC0", "pionInclusiveC2", "pionInclusiveD2"} <= fields)
        self.assertNotIn("singletFitJet", fields)
        self.assertTrue({"singletFitLeadingC0", "singletFitFirstC0", "singletFitC2", "singletFitD2"} <= fields)
        self.assertFalse({"amplitudeUsesOnlyPionMassCombinationThrough",
                          "individualFitValuesNotSeparatelyMeaningfulThrough"} & fields)
        self.assertNotIn("formulaCoupledSMatrixMinusIdentityValueAt", fields)
        self.assertFalse({"BetaFunctionValue", "pionInclusiveBetaFunctionFormulaValue",
                          "pionInclusiveRetainedDerivativeValueAt", "betaFunctionValueAsReal"} & fields)
        self.assertNotIn("omittedPionAmplitudeCoefficient", fields)
        self.assertNotIn("pionlessPDSFormulaReadout", fields)
        self.assertNotIn("pionlessOnShellEnergyValueAt", fields)
        self.assertEqual(nodes[framework + ".pionlessOnShellEnergyValueAt"]["kind"], "definition")
        self.assertIn("framework.momentumValue momentum ^ 2 / framework.nucleonMassValue",
                      nodes[framework + ".pionlessOnShellEnergyValueAt"]["body"])
        self.assertTrue({"pionlessContactPolynomialValueAt",
                         "pionlessPDSLoopValueAt", "pionlessPDSAmplitudeValueAt"} <= fields)
        constructed = nodes[framework + ".pionlessPDSFormulaReadout"]
        for field in ("nucleonMassValue", "subtractionScaleValueAt", "momentumValue",
                      "pionlessOnShellEnergyValueAt", "pionlessContactPolynomialValueAt",
                      "pionlessPDSLoopValueAt", "pionlessPDSAmplitudeValueAt"):
            self.assertIn("framework." + field, constructed["body"])
        selected = nodes[framework + ".PionlessPDSFormulaReadoutRepresentsSelectedPhysicsAt"]
        for field in ("formulaOnShellEnergyFamilyRepresentsAt", "formulaContactPolynomialRepresentsAt"):
            self.assertIn(field, selected["body"])
        for removed in ("nucleonMassValue =", "subtractionScaleValueAt =", "momentumValueAt ="):
            self.assertNotIn(removed, selected["body"])
        for name in ("pionlessRGFlow", "pionlessContactExpansionReadoutAt"):
            for coupling in ("c0", "c2"):
                self.assertIn("pionlessCouplingValueAt channel framework." + coupling,
                    nodes[framework + "." + name]["body"])
        requirement = nodes[framework + ".bubbleChainRequired"]
        for fragment in ("∀ (cutoff", "∃ loops", "cutoff < loops", "pionlessLeadingContactOrderAt",
                         "pionlessBubbleLoopOrderAt", "scale momentum", "List.replicate"):
            self.assertIn(fragment, requirement["body"])
        shared_requirement = next(root for root in report["roots"]
            if root["root"] == framework + ".bubble_chain_realizes_shared_resummation_requirement")
        self.assertIn(counting + ".unbounded_leading_bubbles_iff_source_orders",
            shared_requirement["proofDeclarations"])
        shared_statement = nodes[shared_requirement["root"]]["statement"]
        self.assertEqual([b["name"] for b in shared_statement["binders"] if b["hypothesis"]],
            ["bubbleOrders"])
        bridge = nodes[counting + ".diagram_interpretation_derives_mixed_treatments"]
        self.assertEqual([b["name"] for b in bridge["statement"]["binders"] if b["hypothesis"]],
            ["contactOrders", "loopScaling", "interpretation"])
        contact_orders = next(b for b in bridge["statement"]["binders"] if b["name"] == "contactOrders")
        for fragment in ("couplingOrder 0 = -1", "couplingOrder 1 = -2", "1 ≤ couplingOrder n + 2 * ↑n"):
            self.assertIn(fragment, contact_orders["type"])
        self.assertNotIn("-(↑n + 1)", contact_orders["type"])
        self.assertIn(counting + ".first_correction_sector_iff_minimal_contact_orders", roots)
        self.assertIn(counting + ".minimal_orders_select_leading_bubbles_and_one_derivative_insertion",
            roots[bridge["name"]]["proofDeclarations"])
        interpretation = nodes[counting + ".InterpretsContactCountingAt"]
        self.assertIn("momentumOrder couplingOrder loopOrder", interpretation["body"])
        self.assertIn("couplingOrder n + 2 * ↑n = q", interpretation["body"])
        self.assertNotIn("momentumOrder couplingOrder loopOrder vertices = q", interpretation["body"])
        self.assertEqual(interpretation["body"].count("q ≤ 0"), 2)
        scaling = nodes[KSW_SOURCE + ".NuclearScatteringFramework.couplingScalingEstablished"]
        self.assertIn("pionlessContactOrderAt channel scale momentum n", scaling["body"])
        self.assertIn(KSW_SOURCE + ".NuclearScatteringFramework.enhanced_scaling_selects_the_resummed_sector", roots)
        self.assertIn("bound < List.count n vertices", interpretation["body"])
        self.assertIn("List.count n vertices ≤ bound", interpretation["body"])
        self.assertNotIn("List.length", interpretation["body"])
        matching = nodes[KSW_SOURCE + ".ContactMatching.finite_matching_jet_derives_enhanced_contact_bounds"]
        matching_hypotheses = [b["name"] for b in matching["statement"]["binders"] if b["hypothesis"]]
        for name in ("muPositive", "cutoffPositive", "belowCutoff", "inverseLengthWindow",
                     "ratioBelowOne", "boundNonnegative", "leading", "matching", "natural"):
            self.assertIn(name, matching_hypotheses)
        for fragment in ("n < last", "j ≤ last", "2 * j - 1", "mu ^ (n + 1)"):
            self.assertIn(fragment, matching["type"])
        self.assertEqual([name for group in meaning_groups(report, matching["name"])
                          for name in group["declarations"]], [matching["name"]])
        family = nodes[KSW_SOURCE + ".ContactMatching.a_fixed_matching_jet_controls_a_nonempty_scale_window"]
        self.assertEqual([b["name"] for b in family["statement"]["binders"] if b["hypothesis"]],
            ["cutoffPositive", "windowFeasible", "ratioBelowOne", "boundNonnegative",
             "natural", "leading", "matching"])
        self.assertIn("∃ mu", family["type"])
        flow = KSW_SOURCE + ".PionlessRGFlow"
        compact = nodes[flow + ".observable_family_controls_running_and_resummed_terms"]
        compact_scope = next(root for root in report["roots"] if root["root"] == compact["name"])
        self.assertEqual(len(compact_scope["declarations"]), 19)
        self.assertIn(flow, compact_scope["declarations"])
        for name in compact_scope["declarations"] + compact_scope["proofDeclarations"]:
            self.assertNotIn("NuclearScatteringFramework", name)
        for fragment in ("ExactBetaDerivativesAt", "leading correction"):
            self.assertIn(fragment, compact["type"])
        coefficient_route = nodes[flow + ".observable_family_derives_equation_eleven"]
        self.assertEqual([b["name"] for b in coefficient_route["statement"]["binders"] if b["hypothesis"]],
            ["physical", "observable", "couplings", "inverseAmplitude"])
        self.assertIn(KSW_SOURCE + ".ContactMatching.observable_coefficients_determine_contact_matching",
            coefficient_route["proofReferences"])
        observable_families = nodes[KSW_SOURCE + ".NuclearScatteringFramework.PionlessObservableMatchingAt"]
        self.assertIn("HasFirstTwoCoefficients", observable_families["body"])
        self.assertNotIn("effectiveRangeExpansionRemainderAt", observable_families["body"])
        self.assertNotIn("scatteringLength", observable_families["body"])
        self.assertNotIn("+ mu ≠ 0", observable_families["body"])
        contact_equivalence = nodes[KSW_SOURCE + ".NuclearScatteringFramework.pionless_observable_matching_iff_contact_family"]
        self.assertIn("effectiveRangeDataMatched channel", contact_equivalence["type"])
        range_matching = nodes[KSW_SOURCE + ".NuclearScatteringFramework.effectiveRangeDataMatched"]
        self.assertIn("∀ (tolerance : ℝ)", range_matching["body"])
        self.assertIn("∃ radius", range_matching["body"])
        self.assertIn("∃ sample", range_matching["body"])
        self.assertIn("∀ (momentum : Momentum)", range_matching["body"])
        self.assertNotIn("EquationElevenAt", observable_families["body"])
        self.assertNotIn("∃ contact", observable_families["body"])
        self.assertIn("-1 /", observable_families["body"])
        source_rg = nodes[KSW_SOURCE + ".NuclearScatteringFramework.observable_matching_derives_running_values"]
        self.assertIn(coefficient_route["name"], source_rg["proofReferences"])
        self.assertIn(KSW_SOURCE + ".NuclearScatteringFramework.pionless_observable_matching_iff_contact_family",
            source_rg["proofReferences"])
        running = nodes[flow + ".equation_eleven_classifies_nonconstant_couplings"]
        self.assertEqual([b["name"] for b in running["statement"]["binders"] if b["hypothesis"]],
            ["solution"])
        for fragment in ("flow.c0 left ≠ flow.c0 right", "flow.c2 left ≠ flow.c2 right",
                         "flow.effectiveRange ≠ 0", "flow.NonpoleAt left", "flow.NonpoleAt right"):
            self.assertIn(fragment, running["type"])
        window = nodes[flow + ".scale_window_derives_first_two_contact_bounds"]
        self.assertEqual([b["name"] for b in window["statement"]["binders"] if b["hypothesis"]],
            ["solution", "positive", "ratioBelowOne", "window"])
        leading_window = nodes[flow + ".scale_window_derives_leading_contact_bounds"]
        self.assertEqual([b["name"] for b in leading_window["statement"]["binders"] if b["hypothesis"]],
            ["solution", "positive", "ratioBelowOne", "window"])
        self.assertIn(chains + ".leading_matching_bounds_normalized_contact",
            leading_window["proofReferences"])
        self.assertIn(flow + ".equation_eleven_iff_first_two_matching_equations",
            leading_window["proofReferences"])
        self.assertEqual([f["name"] for f in nodes[flow]["fields"]],
            [flow + "." + name for name in ("mass", "inverseScatteringLength", "effectiveRange", "c0", "c2")])
        self.assertIn("|flow.inverseScatteringLength|", window["type"])
        self.assertIn("|flow.effectiveRange|", window["type"])
        for name in ("PhysicalAt", "NonpoleAt", "c0Solution", "c2Solution", "EquationElevenAt"):
            self.assertIn(flow + "." + name, nodes)
        pointwise = nodes[KSW_SOURCE + ".real_contact_bubble_formula_has_unitary_source_normalization"]
        self.assertEqual(pointwise["name"],
            KSW_SOURCE + ".real_contact_bubble_formula_has_unitary_source_normalization")
        self.assertEqual([b["name"] for b in pointwise["statement"]["binders"] if b["hypothesis"]],
            ["_positiveMass", "_nonnegativeMomentum", "realContact", "nonpole", "formula"])
        self.assertEqual([name for group in meaning_groups(report, pointwise["name"])
                          for name in group["declarations"]], [pointwise["name"]])
        for fragment in ("contact.im = 0", "Complex.I * amplitude", "4 * Real.pi", "2 * Real.pi"):
            self.assertIn(fragment, pointwise["type"])
        pds = KSW_SOURCE + ".PionlessPDSFormulaReadout"
        adapter = nodes[pds + ".equation_six_with_real_contact_proves_elastic_unitarity"]
        self.assertIn(pointwise["name"], adapter["proofReferences"])
        self.assertEqual([field["name"] for field in nodes[pds]["fields"]],
            [pds + "." + name for name in ("nucleonMassValue", "subtractionScaleValueAt",
                "momentumValueAt", "centerOfMassEnergyValueAt", "contactPolynomialValueAt",
                "pdsLoopValueAt", "pdsAmplitudeValueAt")])
        normalization = nodes[NUCLEAR_CONSUMER + ".the_bubble_amplitude_needs_the_source_s_matrix_normalization"]
        self.assertIn("1 / 2", normalization["type"])
        compact = nodes[ELASTIC_AMPLITUDE + ".NonvacuousElasticSWaveAt"]
        self.assertIn("0 < momentum", compact["body"])
        self.assertIn("amplitude =", compact["body"])
        self.assertNotIn("ElasticUnitaryAt", compact["body"])
        explicit = nodes[ELASTIC_AMPLITUDE + ".nonvacuous_elastic_s_wave_iff_explicit_amplitude"]
        self.assertIn("Complex.I", explicit["type"])
        self.assertFalse(any(b["hypothesis"] for b in explicit["statement"]["binders"]))
        preservation = nodes[ELASTIC_AMPLITUDE + ".nonvacuous_elastic_s_wave_iff_amplitude_and_unitarity"]
        self.assertIn("↔", preservation["type"])
        self.assertIn("ElasticUnitaryAt momentum amplitude", preservation["type"])
        boundary = nodes[NUCLEAR_CONSUMER + ".zero_contact_is_unitary_but_outside_the_finite_inverse_range_chart"]
        self.assertIn("¬∃", boundary["type"])
        self.assertIn("contactAmplitude 0 scale momentum = 0", boundary["type"])
        self.assertEqual([field["name"] for field in nodes[KSW_INSERTION]["fields"]],
            [KSW_INSERTION + "." + name for name in ("mass", "momentum", "subtractionScale",
                "leadingCoupling", "derivativeCoupling", "leadingAmplitude", "derivativeInsertionAmplitude")])
        source_formula = nodes[KSW_INSERTION + ".EquationThirteenAt"]
        for name in ("contactAmplitude", "contactInsertionAmplitude", "bubbleDenominator"):
            self.assertNotIn(name, source_formula["body"])
        for fragment in ("PowerSeries.C readout.leadingReducedAmplitude",
                         "PowerSeries.C readout.correctionReducedAmplitude",
                         "scaledInsertion", "Complex.I", "n ≤ 1", "result + interaction"):
            self.assertIn(fragment, source_formula["body"])
        readback = nodes[KSW_INSERTION + ".equation_thirteen_iff_source_terms"]
        self.assertFalse(any(b["hypothesis"] for b in readback["statement"]["binders"]))
        for fragment in ("↔", "0 < readout.mass", "0 ≤ readout.momentum",
                         "readout.bubbleDenominator ≠ 0", "readout.bubbleDenominator ^ 2"):
            self.assertIn(fragment, readback["type"])
        self.assertEqual(len(nodes[NUCLEAR_CONSUMER + ".LowEnergyData"]["fields"]), 4)
        remainder = NUCLEAR_TRUNCATION + ".a_physical_phase_remainder_needs_its_own_error_budget"
        primary = nodes[remainder]
        self.assertEqual([b["name"] for b in primary["statement"]["binders"] if b["hypothesis"]],
            ["hierarchy", "admissible", "phaseControl"])
        self.assertIn("phaseError / data.momentum ^ 2", primary["type"])
        self.assertIn(ELASTIC_AMPLITUDE + ".real_inverse_range_shift_has_relative_quadratic_error",
            next(root for root in report["roots"] if root["root"] == remainder)["proofDeclarations"])
        diagnostic = nodes[NUCLEAR_TRUNCATION + ".two_low_energy_coefficients_and_unitarity_do_not_bound_the_omitted_terms"]
        self.assertIn("33 *", diagnostic["localStatementContext"]["entries"][0]["value"])
        self.assertIn("momentum ^ 4", diagnostic["localStatementContext"]["entries"][0]["value"])
        comparison = nodes[PREDICTION_CORE + ".empirical_equivalence_iff_readout_equivalence_of_separating_predictions"]
        self.assertEqual([b["name"] for b in comparison["statement"]["binders"] if b["hypothesis"]], ["separates"])
        self.assertIn("context.predicts left observable leftValue", comparison["type"])
        self.assertIn("context.predicts right observable rightValue", comparison["type"])
        self.assertEqual([field["name"] for field in nodes[PREDICTION_CORE + ".PredictionContext"]["fields"]],
            [PREDICTION_CORE + ".PredictionContext." + name for name in ("observableIn", "predicts")])
        branch = nodes[NUCLEAR_READOUT + ".a_nonnegative_branch_makes_cross_section_agreement_reflective"]
        self.assertEqual([b["name"] for b in branch["statement"]["binders"] if b["hypothesis"]], ["branch"])
        counterexample = nodes[NUCLEAR_READOUT + ".elastic_cross_section_equivalence_does_not_determine_complex_amplitudes"]
        self.assertEqual([entry["name"] for entry in counterexample["localStatementContext"]["entries"]],
            ["left", "right", "band", "sector", "readout"])
        contract = nodes[APPROXIMATION_CORE + ".controlled_approximation_iff_explicit_prediction_matches"]
        for fragment in ("validAt approximate regime", "validAt target regime", "∃ observable targetValue",
                         "∀ (targetValue", "∃ approximateValue", "agreesWithin accuracy approximateValue targetValue"):
            self.assertIn(fragment, " ".join(contract["type"].split()))
        shared = PREDICTION_CORE + ".PredictionContext.ActivePredictionSectorAt"
        adapter = nodes[APPROXIMATION_CORE + ".ApproximationContext.ActiveTargetSectorAt"]
        self.assertIn(shared, adapter["dependencies"])
        self.assertIn("context.predictions.ActivePredictionSectorAt", adapter["body"])
        self.assertNotIn("∃", adapter["body"])
        activity = nodes[PREDICTION_CORE + ".active_prediction_sector_iff_value_readout"]
        self.assertFalse(any(b["hypothesis"] for b in activity["statement"]["binders"]))
        self.assertIn("↔", activity["type"])
        three = nodes[NUCLEAR_READOUT + ".all_three_readouts_have_the_same_active_momentum_sector"]
        self.assertFalse(any(b["hypothesis"] for b in three["statement"]["binders"]))
        self.assertIn("sector momentum ∧ momentum ∈ band", three["type"])
        self.assertIn(activity["name"], three["proofReferences"])
        boundary = nodes[NUCLEAR_READOUT + ".active_totalized_readouts_do_not_establish_physical_validity"]
        self.assertEqual([e["name"] for e in boundary["localStatementContext"]["entries"]],
            ["phase", "band", "sector"])
        self.assertEqual(boundary["localStatementContext"]["entries"][1]["value"], "{0}")
        self.assertIn("¬phaseApproximationContext.validity.validAt", boundary["type"])
        self.assertIn("¬amplitudeApproximationContext.validity.validAt", boundary["type"])
        for mode in ("phase", "amplitude"):
            node = nodes[ELASTIC_AMPLITUDE + ".controlled_" + mode +
                "_approximation_iff_nonempty_sector_and_uniform_error"]
            for fragment in ("0 < momentum", "∃ momentum", "sector momentum", "momentum ∈ band", "≤ error"):
                self.assertIn(fragment, " ".join(node["type"].split()))
            self.assertIn(contract["name"], node["proofReferences"])
        converges = nodes[NUCLEAR_STABILITY + ".inverse_amplitude_functions_converge_uniformly_on_the_positive_band"]
        self.assertIn("∃ cutoff", converges["type"])
        self.assertIn("Set.Ioc 0 1", converges["type"])
        failed = nodes[NUCLEAR_STABILITY + ".uniform_phase_control_and_unitarity_do_not_give_uniform_amplitude_control"]
        self.assertEqual([b["name"] for b in failed["statement"]["binders"] if b["hypothesis"]],
            ["positive", "atMostOne"])
        for fragment in ("phaseApproximationContext.ControlledApproximation", "NonvacuousElasticSWaveAt",
                         "¬amplitudeApproximationContext.ControlledApproximation", "1 / 4"):
            self.assertIn(fragment, failed["type"])
        moving = nodes[NUCLEAR_STABILITY + ".the_moving_momentum_exposes_the_amplitude_error"]
        self.assertIn("1 / (2 * shift)", moving["type"])
        self.assertIn(moving["name"], failed["proofReferences"])
        floor = nodes[NUCLEAR_STABILITY + ".a_positive_momentum_floor_restores_uniform_amplitude_convergence"]
        self.assertIn("Set.Icc floor 1", floor["type"])
        self.assertIn(ELASTIC_AMPLITUDE + ".controlled_phase_error_bounds_amplitude_error", floor["proofReferences"])
        inverse = nodes[ELASTIC_AMPLITUDE + ".controlled_amplitude_approximation_recovers_the_phase"]
        self.assertEqual([b["name"] for b in inverse["statement"]["binders"] if b["hypothesis"]],
            ["controlled", "lowerPositive", "conditioned"])
        for fragment in ("sector momentum", "momentum ∈ band", "lowerAmplitude", "error / lowerAmplitude ^ 2"):
            self.assertIn(fragment, inverse["type"])
        positive_inverse = nodes[NUCLEAR_STABILITY + ".bounded_phase_values_on_a_fixed_band_allow_stable_inverse_recovery"]
        self.assertEqual([b["name"] for b in positive_inverse["statement"]["binders"] if b["hypothesis"]],
            ["controlled", "bounded"])
        self.assertIn("9 * error", positive_inverse["type"])
        self.assertIn(inverse["name"], positive_inverse["proofReferences"])
        obstruction = nodes[NUCLEAR_STABILITY + ".exact_unitarity_and_a_positive_momentum_floor_do_not_control_inverse_recovery"]
        for fragment in ("∀ (tolerance", "∃ large", "Set.Icc 1 2", "NonvacuousElasticSWaveAt",
                         "¬phaseApproximationContext.ControlledApproximation"):
            self.assertIn(fragment, obstruction["type"])
        self.assertIn(NUCLEAR_STABILITY + ".large_phase_values_have_small_amplitude_separation", obstruction["proofReferences"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("not a realization by a finite-range nuclear potential", render(prepared, NUCLEAR_TRUNCATION_PAGE))
        self.assertIn("not a physical zero-momentum scattering result", render(prepared, NUCLEAR_TRUNCATION_PAGE))
        self.assertEqual(NUCLEAR_TRUNCATION_PAGE.source_link,
            "../papers/KaplanSavageWise1998.html#physics-audit")
        self.assertEqual(prepared["interpretationContext"]["source_file"],
            "docs/papers/KaplanSavageWise1998.html")
        # The physical assessment is part of the versioned interpretation,
        # not a review approval inferred from the exact Lean contract.
        changed_sources = dict(prepared["sourceFiles"])
        changed_sources[prepared["interpretationContext"]["source_file"]] = "f" * 64
        self.assertNotEqual(review_fingerprint(prepared, main["name"], changed_sources),
            review_fingerprint(prepared, main["name"], prepared["sourceFiles"]))

    def test_phase_mixing_definitions_retain_populations_and_the_reversal_protocol(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/PlasmaPhysics.lean").read_text())
        names = ["velocityProfile", "mode", "phaseSpaceDensity", "neutralPair", "fixedIonProbe"]
        projection = (index.source[:index.resolve(PLASMA_CONSUMER + ".velocityProfile").start]
            + "\n".join(index.resolve(PLASMA_CONSUMER + "." + name).raw for name in names)
            + "\nend " + PLASMA_CONSUMER + "\nnamespace " + PHASE_RECOVERY + "\n"
            + "open PhysicsLogicConsumer.PlasmaPhysics PhysicsLogic.Framework.ElectrostaticKinetic\n"
            + index.resolve(PHASE_RECOVERY + ".afterVelocityReversal").raw
            + "\n" + index.resolve(PHASE_RECOVERY + ".reversedPair").raw
            + "\nend " + PHASE_RECOVERY + "\n")
        mutations = [(PLASMA_CONSUMER + "." + name, old, new) for name, old, new in (
            ("velocityProfile", "-Real.pi", "Real.pi"),
            ("mode", "(2 * Real.pi)", "Real.pi"),
            ("phaseSpaceDensity", "(1 / 2 : Real)", "(0 : Real)"),
            ("phaseSpaceDensity", "position - velocity * time", "position + velocity * time"),
            ("neutralPair", "if species = 0 then -1 else 1", "if species = 0 then -1 else -1"),
            ("neutralPair", "else 1, 1", "else 1, 0"),
            ("neutralPair", "density := fun _ => phaseSpaceDensity", "density := fun _ => fun _ _ _ => 0"),
            ("neutralPair", "potential := fun _ _ => 0", "potential := fun _ x => x"),
            ("fixedIonProbe", "⟨-1, 1⟩", "⟨0, 1⟩"),
            ("fixedIonProbe", "distribution := mode", "distribution := fun _ _ => 0"),
        )]
        mutations += [(PHASE_RECOVERY + "." + name, old, new) for name, old, new in (
            ("afterVelocityReversal", "(-velocity)", "velocity"),
            ("afterVelocityReversal", "position - velocity * elapsed", "position + velocity * elapsed"),
            ("afterVelocityReversal", "phaseSpaceDensity turn", "phaseSpaceDensity 0"),
            ("reversedPair", "particle := neutralPair.particle", "particle := fun _ => ⟨1, 1⟩"),
            ("reversedPair", "afterVelocityReversal turn", "fun _ => afterVelocityReversal turn 0"),
            ("reversedPair", "potential := fun _ _ => 0", "potential := fun _ x => x"),
            ("reversedPair", "fixedChargeDensity := fun _ => 0", "fixedChargeDensity := fun _ => 1"),
        )]
        self.assertEqual(len(mutations), 17)
        self.check_literal_definition_projection(projection, KINETIC_FRAMEWORK,
            "tests/semantic_review/CheckPhaseMixingDefinitions.lean", mutations,
            "PhaseMixingDefinitionMutant", contract_module=PLASMA_CONSUMER)

    def test_kinetic_definitions_retain_derivatives_integrability_and_charge_closure(self) -> None:
        source = (ROOT / "PhysicsLogic/Framework/CollisionlessKineticPoisson.lean").read_text()
        index = LeanSourceIndex(source)
        names = ["Distribution", "Potential", "Species", "Species.Physical", "residual", "RegularAt",
                 "CollisionlessAt", "fourierPhase", "freeStreamingAmplitude", "FinitePlasma"]
        projection = (source[:source.index("/-!")]
            + "\nnoncomputable section\nnamespace " + KINETIC_MEANING
            + "\nopen MeasureTheory\nopen scoped BigOperators\n"
            + "\n".join(index.resolve(KINETIC_MEANING + "." + name).raw for name in names)
            + "\nnamespace FinitePlasma\nvariable {SpeciesIndex : Type*} [Fintype SpeciesIndex]\n"
            + "\n".join(index.resolve(KINETIC_MEANING + ".FinitePlasma." + name).raw
                for name in ["chargeDensity", "PoissonAt", "NonvacuousVlasovPoissonAt"])
            + "\nend FinitePlasma\nend " + KINETIC_MEANING + "\n")
        mutations = [(KINETIC_MEANING + "." + name, old, new) for name, old, new in (
            ("Species.Physical", "0 < particle.mass", "0 <= particle.mass"),
            ("residual", "particle.charge / particle.mass", "particle.mass / particle.charge"),
            ("residual", "position -", "position +"),
            ("RegularAt", "DifferentiableAt Real (density time position) velocity", "True"),
            ("CollisionlessAt", "particle.Physical", "True"),
            ("CollisionlessAt", "RegularAt density potential time position velocity", "True"),
            ("CollisionlessAt", "residual particle density potential time position velocity = 0", "True"),
            ("fourierPhase", "Complex.I *", "-Complex.I *"),
            ("freeStreamingAmplitude", "(-waveNumber * velocity)", "(waveNumber * velocity)"),
            ("freeStreamingAmplitude", "* initial velocity", "* initial 0"),
            ("FinitePlasma.chargeDensity", "model.fixedChargeDensity position +", "model.fixedChargeDensity position -"),
            ("FinitePlasma.chargeDensity", "(model.particle species).charge", "(model.particle species).mass"),
            ("FinitePlasma.PoissonAt", "-4 * Real.pi", "4 * Real.pi"),
            ("FinitePlasma.PoissonAt", "DifferentiableAt Real (deriv (model.potential time)) position", "True"),
            ("FinitePlasma.NonvacuousVlasovPoissonAt", "0 < model.density", "0 <= model.density"),
            ("FinitePlasma.NonvacuousVlasovPoissonAt", "∀ species,", "∃ species,"),
            ("FinitePlasma.NonvacuousVlasovPoissonAt", "Integrable (model.density species time position)", "True"),
            ("FinitePlasma.NonvacuousVlasovPoissonAt", "∀ velocity, 0 <=", "∃ velocity, 0 <="),
            ("FinitePlasma.NonvacuousVlasovPoissonAt", "model.PoissonAt time position", "True"),
        )]
        self.assertEqual(len(mutations), 19)
        self.check_literal_definition_projection(projection, KINETIC_FRAMEWORK,
            "tests/semantic_review/CheckKineticMeaningDefinitions.lean", mutations,
            "KineticMeaningDefinitionMutant")

    def test_landau_phase_definitions_retain_the_actual_remainder_and_positive_rate(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/LandauDamping1946.lean").read_text()
        index = LeanSourceIndex(source)
        projection = (source[:source.index("/-!")]
            + "\nnoncomputable section\nnamespace " + LANDAU_PHASE
            + "\nopen PhysicsLogic.Framework Filter\nopen scoped Topology\n"
            + index.resolve(LANDAU_PHASE + ".ExponentialEnvelope").raw + "\n"
            + index.resolve(LANDAU_PHASE + ".AsymptoticPhase").raw
            + "\nend " + LANDAU_PHASE + "\n")
        mutations = [(LANDAU_PHASE + "." + name, old, new) for name, old, new in (
            ("ExponentialEnvelope", "0 < decrement", "0 <= decrement"),
            ("ExponentialEnvelope", "0 <= bound", "True"),
            ("ExponentialEnvelope", "-decrement * time", "decrement * time"),
            ("AsymptoticPhase", "signal time -", "signal time +"),
            ("AsymptoticPhase", "(-frequency)", "frequency"),
            ("AsymptoticPhase", "* coefficient", "* (0 : Complex)"),
            ("AsymptoticPhase", "(nhds 0)", "(nhds 1)"),
        )]
        self.check_literal_definition_projection(projection, LANDAU,
            "tests/semantic_review/CheckLandauPhaseDefinitions.lean", mutations,
            "LandauPhaseDefinitionMutant")

    def test_phase_mixing_results_reject_lost_recovery_and_physical_scope(self) -> None:
        self.check_independent_contracts(PHASE_RECOVERY_PAGE, include_primary=True,
            targets=[PHASE_RECOVERY_PAGE.primary, PHASE_RECOVERY + ".the_library_refocuses_the_velocity_mode",
                PLASMA_CONSUMER + ".fixed_ion_probe_fails_poisson",
                PLASMA_CONSUMER + ".self_consistent_phase_mixing_is_not_microscopic_decay"],
            module_alias="PhaseMixingResultMutant")

    def test_streaming_reversal_results_retain_the_actual_velocity_reflection(self) -> None:
        page = replace(PHASE_RECOVERY_PAGE, module=KINETIC_FRAMEWORK, directory=".",
            build_modules=(KINETIC_FRAMEWORK,), contract="tests/semantic_review/CheckStreamingReversalResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[KINETIC_MEANING + ".velocity_reversal_and_forward_streaming_recover_reflected_initial"],
            module_alias="StreamingReversalResultMutant")

    def test_landau_marginal_result_retains_nondecay_under_its_actual_source_hypothesis(self) -> None:
        page = replace(PHASE_RECOVERY_PAGE, module=LANDAU, directory=".",
            contract="tests/semantic_review/CheckLandauPhaseResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[LANDAU + ".PlasmaFramework.velocity_pole_result_retains_actual_marginal_nondecay"],
            module_alias="LandauPhaseResultMutant")

    def test_phase_mixing_graph_exposes_recovery_quantifiers_and_separate_source_inputs(self) -> None:
        report = extract_page(PHASE_RECOVERY_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 14)
        self.assertEqual(len(PHASE_RECOVERY_PAGE.exercises), 4)
        nodes = {node["name"]: node for node in report["nodes"]}
        main = nodes[PHASE_RECOVERY_PAGE.primary]
        self.assertEqual([b["name"] for b in main["statement"]["binders"] if b["hypothesis"]], ["positive"])
        for fragment in ("∃ turn", "0 < turn", "∀ (position", "afterVelocityReversal turn turn", "1 / 2"):
            self.assertIn(fragment, main["type"])
        self.assertIn("position - velocity * elapsed", nodes[PHASE_RECOVERY + ".afterVelocityReversal"]["body"])
        self.assertIn("(-velocity)", nodes[PHASE_RECOVERY + ".afterVelocityReversal"]["body"])
        self.assertEqual([f["name"].rsplit(".", 1)[-1] for f in nodes[KINETIC_MEANING + ".FinitePlasma"]["fields"]],
            ["particle", "density", "potential", "fixedChargeDensity"])
        source = nodes[LANDAU + ".PlasmaFramework.collective_field_damping_coexists_with_undamped_velocity_distribution"]
        self.assertEqual([b["name"] for b in source["statement"]["binders"] if b["hypothesis"]],
            ["damping", "distribution"])
        phase = nodes[LANDAU_PHASE + ".nonzero_asymptotic_coefficient_prevents_decay"]
        self.assertEqual([b["name"] for b in phase["statement"]["binders"] if b["hypothesis"]],
            ["asymptotic", "nonzero"])
        self.assertIn(LANDAU + ".PlasmaFramework.VelocityPoleAsymptoticsAt", nodes)
        self.assertIn(KINETIC_MEANING + ".FinitePlasma.NonvacuousVlasovPoissonAt", nodes)
        primary = set(report["roots"][0]["declarations"])
        self.assertFalse(any(name.startswith(LANDAU + ".") for name in primary))
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(n["review"]["status"] == "pending" for n in prepared["nodes"]))
        self.assertIn("not Landau's fixed-ion", PHASE_RECOVERY_PAGE.scope)

    def test_unitary_influence_definitions_retain_the_same_physical_experiment(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/UnitaryInfluence.lean").read_text())
        projection = index.source[:index.resolve(UNITARY_INFLUENCE + ".the_initial_vector_is_normalized").start]
        projection += "\nend " + UNITARY_INFLUENCE + "\n"
        mutations = [(UNITARY_INFLUENCE + "." + name, old, new) for name, old, new in (
            ("flipMatrix", "!![0, 1; 1, 0]", "!![1, 0; 0, -1]"),
            ("yMatrix", "!![0, -Complex.I; Complex.I, 0]", "!![0, 1; 1, 0]"),
            ("operationMatrix", "flipMatrix ⊗ₖ 1", "1 ⊗ₖ flipMatrix"),
            ("readoutMatrix", "1 ⊗ₖ yMatrix", "yMatrix ⊗ₖ 1"),
            ("hamiltonianMatrix", "state = (1, 1)", "state = (1, 0)"),
            ("hamiltonianMatrix", "then 1 else 0", "then 2 else 0"),
            ("readout", "toOp readoutMatrix", "toOp (readoutMatrix + readoutMatrix)"),
            ("inputVector", "Real.sqrt (1 / 2)", "Real.sqrt (1 / 4)"),
            ("inputVector", "state.1 = first", "state.2 = first"),
            ("initial", "inputVector 0", "inputVector 1"),
            ("dynamics", "⟨hamiltonian, hamiltonian_is_selfadjoint⟩", "(0 : selfAdjoint Op)"),
            ("unitaryMatrix", "Complex.I * time", "-Complex.I * time"),
            ("before", "evolve dynamics time readout", "evolve dynamics (-time) readout"),
            ("after", "((operation : Op) initial)", "initial"),
            ("after", "evolve dynamics time readout", "evolve dynamics time (toOp operationMatrix)"),
        )]
        self.check_literal_definition_projection(projection, STATE_FRAMEWORK,
            "tests/semantic_review/CheckUnitaryInfluenceDefinitions.lean", mutations,
            "UnitaryInfluenceDefinitionMutant", contract_module=UNITARY_INFLUENCE)

    def test_unitary_influence_results_reject_lost_preparation_and_nonzero_signal(self) -> None:
        self.check_independent_contracts(UNITARY_INFLUENCE_PAGE, include_primary=True,
            targets=[UNITARY_INFLUENCE_PAGE.primary,
                UNITARY_INFLUENCE + ".the_library_preserves_the_prepared_state",
                UNITARY_INFLUENCE + ".the_library_excludes_an_immediate_change"],
            module_alias="UnitaryInfluenceResultMutant")

    def test_unitary_readout_framework_results_retain_the_operational_claims(self) -> None:
        commutator = replace(UNITARY_INFLUENCE_PAGE, module=COMMUTATOR_FRAMEWORK, directory=".",
            build_modules=(COMMUTATOR_FRAMEWORK,), contract="tests/semantic_review/CheckUnitaryReadoutResults.lean")
        self.check_independent_contracts(commutator, include_primary=False,
            targets=[QUANTUM_COMMUTATOR + ".a_commuting_unitary_preserves_the_observable"],
            module_alias="UnitaryCommutatorResultMutant")
        vector = replace(UNITARY_INFLUENCE_PAGE, module=STATE_FRAMEWORK, directory=".",
            contract="tests/semantic_review/CheckUnitaryVectorReadoutResults.lean")
        self.check_independent_contracts(vector, include_primary=False,
            targets=[GROUND_SECTOR + ".normalized_vector_intervention_bound",
                GROUND_SECTOR + ".a_unitary_preserves_vector_state_normalization"],
            module_alias="UnitaryVectorResultMutant")

    def test_unitary_influence_graph_exposes_preparation_and_candidate_front_quantifiers(self) -> None:
        report = extract_page(UNITARY_INFLUENCE_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 14)
        self.assertEqual(len(UNITARY_INFLUENCE_PAGE.exercises), 3)
        nodes = {node["name"]: node for node in report["nodes"]}
        main = nodes[UNITARY_INFLUENCE_PAGE.primary]
        for fragment in ("∀ (epsilon velocity : ℝ)", "∃ time", "velocity * time < 1", "after time ≠ before time"):
            self.assertIn(fragment, main["type"])
        self.assertIn("hamiltonianTimeEvolution", nodes[UNITARY_INFLUENCE + ".dynamics"]["body"])
        self.assertIn("Matrix.kronecker", nodes[UNITARY_INFLUENCE + ".operationMatrix"]["body"])
        self.assertIn("vectorState", nodes[UNITARY_INFLUENCE + ".after"]["body"])
        generic = nodes[QUANTUM_COMMUTATOR + ".commutator_bound_controls_unitary_readout"]
        self.assertEqual([b["name"] for b in generic["statement"]["binders"] if b["hypothesis"]],
            ["estimate", "contracting"])
        vector = nodes[GROUND_SECTOR + ".normalized_vector_intervention_bound"]
        self.assertEqual([b["name"] for b in vector["statement"]["binders"]
            if b["hypothesis"] and b["binding"] == "explicit"],
            ["normalized", "estimate"])
        self.assertEqual([b["type"] for b in vector["statement"]["binders"]
            if b["hypothesis"] and b["binding"] == "instance"], ["CompleteSpace Hilbert"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("not an infinite-lattice Lieb-Robinson theorem", UNITARY_INFLUENCE_PAGE.scope)
        source = (ROOT / "tests/consumer/PhysicsLogicConsumer/UnitaryInfluence.lean").read_text()
        self.assertNotIn("import PhysicsLogic.Papers", source)
        self.assertNotIn("QuantumCommutator.TwoSpin", source)

    def test_state_positivity_definition_rejects_nonphysical_weakenings(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Framework/SpectralGapClustering.lean").read_text())
        projection = (index.source[:index.resolve(CORRELATION_FUNCTIONAL + ".normalized_positive_iff_real_nonnegative").start]
            + index.resolve(CORRELATION_FUNCTIONAL + ".WeakStarLimitAt").raw
            + "\nend ProjectedCorrelationFunctional\nend CorrelationFunctionals\nend QuantumGroundSector"
            + "\nend GroundSectorOperatorSemantics\nend PhysicsLogic.Framework\n")
        name = CORRELATION_FUNCTIONAL + ".NormalizedPositiveAt"
        mutations = [
            (name, "state.expectation 1 = 1", "state.expectation 1 = 0"),
            (name, "0 ≤ state.expectation (star observable * observable)",
                "0 ≤ (state.expectation (star observable * observable)).re"),
            (name, "∀ observable : Algebra,", "∀ observable : Algebra, observable = 1 ->"),
            (name, "0 ≤ state.expectation (star observable * observable)",
                "state.expectation (star observable * observable) ≤ 0"),
            (name, "star observable * observable", "observable * observable"),
        ]
        self.check_literal_definition_projection(projection, STATE_FRAMEWORK,
            "tests/semantic_review/CheckStatePositivityDefinitions.lean", mutations,
            "StatePositivityDefinitionMutant")

    def test_state_positivity_consumer_definitions_retain_actual_functionals(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/StatePositivity.lean").read_text())
        projection = index.visible[:index.resolve(STATE_POSITIVITY + ".distorted_readout").start] + "\nend " + STATE_POSITIVITY + "\n"
        mutations = [(STATE_POSITIVITY + "." + name, old, new) for name, old, new in (
            ("distorted", "(1 / 2 + Complex.I)", "(1 / 2 + 2 * Complex.I)"),
            ("distorted", "(1 / 2 - Complex.I)", "(1 / 2 + Complex.I)"),
            ("distorted", "ContinuousLinearMap.fst Complex Complex Complex", "ContinuousLinearMap.snd Complex Complex Complex"),
            ("mixture", "expectation := (1 / 2 : Complex)", "expectation := (1 / 3 : Complex)"),
            ("mixture", "ContinuousLinearMap.snd Complex Complex Complex", "ContinuousLinearMap.fst Complex Complex Complex"),
            ("yes", "(1, 0)", "(0, 1)"),
            ("yes", "(1, 0)", "(1, 1)"),
        )]
        self.check_literal_definition_projection(projection, STATE_FRAMEWORK,
            "tests/semantic_review/CheckStatePositivityConsumerDefinitions.lean", mutations,
            "StatePositivityConsumerDefinitionMutant", contract_module=STATE_POSITIVITY)

    def test_state_positivity_results_reject_weakened_obstruction_and_control(self) -> None:
        self.check_independent_contracts(STATE_POSITIVITY_PAGE, include_primary=True,
            targets=[STATE_POSITIVITY_PAGE.primary,
                STATE_POSITIVITY + ".the_library_bounds_every_projection_probability"],
            module_alias="StatePositivityResultMutant")

    def test_state_positivity_framework_results_retain_reality_and_probability_bounds(self) -> None:
        page = replace(STATE_POSITIVITY_PAGE, module=STATE_FRAMEWORK, directory=".",
            contract="tests/semantic_review/CheckStatePositivityResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[CORRELATION_FUNCTIONAL + ".normalized_positive_iff_real_nonnegative",
                CORRELATION_FUNCTIONAL + ".projection_expectation_is_real_probability"],
            module_alias="StatePositivityFrameworkResultMutant")

    def test_state_positivity_graph_exposes_reality_order_and_limit_scope(self) -> None:
        report = extract_page(STATE_POSITIVITY_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 20)
        self.assertEqual(len(STATE_POSITIVITY_PAGE.exercises), 5)
        nodes = {node["name"]: node for node in report["nodes"]}
        self.assertEqual(len(nodes[CORRELATION_FUNCTIONAL]["fields"]), 2)
        self.assertIn("Complex.I", nodes[STATE_POSITIVITY + ".distorted"]["body"])
        self.assertIn("ContinuousLinearMap.fst", nodes[STATE_POSITIVITY + ".distorted"]["body"])
        characterization = nodes[CORRELATION_FUNCTIONAL + ".normalized_positive_iff_real_nonnegative"]
        self.assertIn(".im = 0", characterization["type"])
        self.assertIn(".re", characterization["type"])
        probability = nodes[CORRELATION_FUNCTIONAL + ".projection_expectation_is_real_probability"]
        self.assertIn("IsStarProjection", probability["type"])
        self.assertIn(".re ≤ 1", probability["type"])
        limit = nodes[CORRELATION_FUNCTIONAL + ".weak_star_limit_preserves_normalized_positivity"]
        self.assertIn("NeBot", limit["type"])
        self.assertIn("∀", limit["type"])
        self.assertNotIn("import PhysicsLogic.Papers", (ROOT / "tests/consumer/PhysicsLogicConsumer/StatePositivity.lean").read_text())
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("not the auxiliary ground term", STATE_POSITIVITY_PAGE.scope)
        sharp = STATE_POSITIVITY + ".SharpMeasurement"
        availability = "PhysicsLogic.Philosophy.Observability.ObservableAvailabilityContext"
        self.assertEqual(len(nodes[availability]["fields"]), 1)
        joint = nodes[sharp + ".JointMeasurementAt"]["body"]
        self.assertIn("PosSemidef", joint)
        self.assertIn("joint true true + joint true false = left", joint)
        self.assertIn("joint false true + joint false false = 1 - left", joint)
        self.assertIn("joint true true + joint false true = right", joint)
        self.assertIn("joint true false + joint false false = 1 - right", joint)
        unsharp = nodes[sharp + ".half_strength_unsharp_measurements_admit_a_joint"]
        self.assertIn("1 / 2", unsharp["type"])
        self.assertIn("1 / 4", unsharp["type"])
        self.assertFalse(any(b["hypothesis"] for b in unsharp["statement"]["binders"]))
        self.assertIn("not laboratory implementation", STATE_POSITIVITY_PAGE.scope)

    def test_availability_definitions_retain_nonempty_universal_scope(self) -> None:
        module = "PhysicsLogic.Philosophy.Observability"
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Philosophy/Observability.lean").read_text())
        context = module + ".ObservableAvailabilityContext"
        names = [context, context + ".AvailableSectorAt", context + ".NonvacuousAvailableSectorAt"]
        projection = ("set_option autoImplicit false\nnamespace " + module + "\nuniverse u v w\n"
            + "\n".join(index.resolve(name).visible for name in names) + "\nend " + module + "\n")
        mutations = [
            (context + ".AvailableSectorAt", "∀ quantity,", "∃ quantity,"),
            (context + ".AvailableSectorAt", "sector quantity →", "True →"),
            (context + ".AvailableSectorAt", "context.availableOn quantity system regime", "True"),
            (context + ".NonvacuousAvailableSectorAt", "(∃ quantity, sector quantity)", "True"),
            (context + ".NonvacuousAvailableSectorAt", "∃ quantity,", "∀ quantity,"),
            (context + ".NonvacuousAvailableSectorAt", " ∧", " ∨"),
            (context + ".NonvacuousAvailableSectorAt", "context.AvailableSectorAt system regime sector", "True"),
        ]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckAvailabilityDefinitions.lean", mutations, "AvailabilityDefinitionMutant")

    def test_availability_readback_retains_the_full_old_meaning(self) -> None:
        module = "PhysicsLogic.Philosophy.Observability"
        page = replace(STATE_POSITIVITY_PAGE, module=module, directory=".", build_modules=(module,),
            contract="tests/semantic_review/CheckAvailabilityResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[module + ".nonvacuous_availability_iff_inhabited_and_available"],
            module_alias="AvailabilityResultMutant")

    def test_sharp_measurement_definitions_retain_positive_exact_marginals(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/StatePositivity.lean").read_text())
        sharp = STATE_POSITIVITY + ".SharpMeasurement"
        projection = (index.visible[:index.resolve(STATE_POSITIVITY + ".distorted_readout").start]
            + "\nnamespace SharpMeasurement\nopen PhysicsLogic.Philosophy.Observability\nopen scoped Matrix\n"
            + index.visible[index.resolve(sharp + ".Effect").start:index.resolve(sharp + ".both_effects_are_sharp").start]
            + "\nend SharpMeasurement\nend " + STATE_POSITIVITY + "\n")
        mutations = [(sharp + "." + name, old, new) for name, old, new in (
            ("zYes", "!![1, 0; 0, 0]", "!![0, 0; 0, 1]"),
            ("xYes", "!![1 / 2, 1 / 2; 1 / 2, 1 / 2]", "!![1 / 2, -1 / 2; -1 / 2, 1 / 2]"),
            ("BinaryMeasurementAt", "yesEffect.PosSemidef", "True"),
            ("BinaryMeasurementAt", "(1 - yesEffect).PosSemidef", "True"),
            ("BinaryMeasurementAt", "1 - yesEffect", "2 - yesEffect"),
            ("JointMeasurementAt", "∀ a b,", "∃ a b,"),
            ("JointMeasurementAt", "∀ a b, (joint a b).PosSemidef", "∀ (_a _b : Bool), True"),
            ("JointMeasurementAt", "joint true true + joint true false = left", "joint true true + joint false true = left"),
            ("JointMeasurementAt", "joint false true + joint false false = 1 - left", "joint false true + joint false false = left"),
            ("JointMeasurementAt", "joint true true + joint false true = right", "joint true true + joint true false = right"),
            ("JointMeasurementAt", "joint true false + joint false false = 1 - right", "joint true false + joint false false = right"),
            ("availability", "BinaryMeasurementAt effect", "BinaryMeasurementAt zYes"),
        )]
        self.check_literal_definition_projection(projection, STATE_FRAMEWORK,
            "tests/semantic_review/CheckSharpMeasurementDefinitions.lean", mutations,
            "SharpMeasurementDefinitionMutant", contract_module=STATE_POSITIVITY)

    def test_sharp_measurement_results_retain_obstruction_and_joint_controls(self) -> None:
        sharp = STATE_POSITIVITY + ".SharpMeasurement"
        page = replace(STATE_POSITIVITY_PAGE, contract="tests/semantic_review/CheckSharpMeasurementResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[sharp + "." + name for name in (
                "individual_access_iff_two_positive_binary_measurements",
                "individual_availability_does_not_supply_a_joint_measurement",
                "repeating_one_sharp_measurement_admits_a_joint",
                "half_strength_unsharp_measurements_admit_a_joint")],
            module_alias="SharpMeasurementResultMutant")

    def test_work_sampling_tail_definitions_reject_changed_laws_and_estimators(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/WorkSamplingTail.lean").read_text())
        projection = index.visible[:index.resolve(WORK_TAIL + ".actual_controlled_work").start] + "\nend " + WORK_TAIL + "\n"
        mutations = [(WORK_TAIL + "." + name, old, new) for name, old, new in (
            ("initial", "⟨1,", "⟨2,"),
            ("initial", "Real.log 999999", "Real.log 99"),
            ("finalState", "then 20", "then 2"),
            ("finalState", "initial.energy excited -", "initial.energy excited +"),
            ("work", "finalState.energy state - initial.energy state", "initial.energy state - finalState.energy state"),
            ("freeEnergy", "finalState.freeEnergy - initial.freeEnergy", "initial.freeEnergy - finalState.freeEnergy"),
            ("referenceMean", "Real.exp (-work state)", "Real.exp (work state)"),
            ("sampleMean", "/ count", "/ (count + 1)"),
            ("sampleFreeEnergy", "-Real.log", "Real.log"),
            ("sampleLaw", "Measure.pi (fun _ : Fin count => law)", "Measure.dirac (fun _ : Fin count => false)"),
            ("failureEvent", "referenceMean / 4", "referenceMean / 2"),
            ("failureEvent", "sampleMean sample - referenceMean", "sampleMean sample + referenceMean"),
        )]
        self.check_literal_definition_projection(projection, "PhysicsLogic.Framework.NonequilibriumWorkIdentity",
            "tests/semantic_review/CheckWorkSamplingTailDefinitions.lean", mutations, "WorkSamplingTailDefinitionMutant",
            contract_module=WORK_TAIL)

    def test_jarzynski_sampling_definitions_retain_domains_and_quantifier_order(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/Jarzynski1997.lean").read_text())
        first = WORK_SAMPLING + ".a_nonempty_sample_has_a_strictly_positive_exponential_mean"
        projection = (index.visible[:index.resolve(first).start]
            + "\nend FiniteWorkSamplingPlan\nend FiniteSampling\nend " + JARZYNSKI + "\n")
        mutations = [(WORK_SAMPLING + "." + name, old, new) for name, old, new in (
            ("exponentialMean", "/ count", "/ (count + 1)"),
            ("freeEnergyEstimate", "-(beta⁻¹)", "-beta"),
            ("IndependentRepetitions", "∀ count,", "∀ count, count = 0 ->"),
            ("SamplingDomain", "0 < beta", "0 ≤ beta"),
            ("SamplingDomain", "(∀ count, IsProbabilityMeasure (plan.sampleLaw count))", "True"),
            ("SamplingDomain", "plan.relativeTolerance < 1", "plan.relativeTolerance ≤ 1"),
            ("ReliableAtCount", "0 < count ∧", ""),
            ("ExponentialMeanConsistent", "firstCount ≤ count", "count ≤ firstCount"),
        )]
        self.check_literal_definition_projection(projection, JARZYNSKI,
            "tests/semantic_review/CheckJarzynskiSamplingDefinitions.lean", mutations, "JarzynskiSamplingDefinitionMutant")

    def test_work_sampling_tail_results_reject_weakened_physical_obstructions(self) -> None:
        self.check_independent_contracts(WORK_TAIL_PAGE, include_primary=True,
            targets=[WORK_TAIL_PAGE.primary,
                WORK_TAIL + ".a_millionth_of_the_initial_mass_supplies_more_than_half_the_exponential_mean",
                WORK_TAIL + ".every_repetition_law_is_normalized"], module_alias="WorkSamplingTailResultMutant")

    def test_work_sampling_tail_graph_exposes_one_law_and_the_actual_sampling_scope(self) -> None:
        report = extract_page(WORK_TAIL_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 10)
        self.assertEqual(len(WORK_TAIL_PAGE.exercises), 3)
        nodes = {node["name"]: node for node in report["nodes"]}
        result = nodes[WORK_TAIL_PAGE.primary]
        for fragment in ("variance work law < 1 / 1000", "0 < count", "count ≤ 1000", "999 / 1000", "Real.log 2"):
            self.assertIn(fragment, result["type"])
        self.assertIn("MeasureTheory.Measure.pi", nodes[WORK_TAIL + ".sampleLaw"]["body"])
        self.assertIn("Real.log 999999", nodes[WORK_TAIL + ".initial"]["body"])
        self.assertIn("then 20", nodes[WORK_TAIL + ".finalState"]["body"])
        consistency = nodes[WORK_SAMPLING + ".finite_second_moment_and_independent_repetition_supply_consistency"]
        self.assertEqual([b["name"] for b in consistency["statement"]["binders"] if b["hypothesis"]],
            ["normalized", "independent", "square"])
        square = next(b for b in consistency["statement"]["binders"] if b["name"] == "square")
        self.assertIn("Real.exp", square["type"])
        self.assertIn("MemLp", square["type"])
        self.assertEqual(len(nodes[WORK_SAMPLING]["fields"]), 10)
        self.assertNotIn("import PhysicsLogic.Papers", (ROOT / "tests/consumer/PhysicsLogicConsumer/WorkSamplingTail.lean").read_text())
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("not all estimators", WORK_TAIL_PAGE.scope)

    def test_hughes_nuclear_setup_rejects_missing_or_misassigned_references(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/HughesRobinsonBeltranLopez1960.lean").read_text())
        reference = HUGHES_FRAMEWORK + ".ReferenceInsensitiveAt"
        projection = (index.visible[:index.resolve(reference).start]
            + "\n".join(index.resolve(HUGHES_FRAMEWORK + "." + name).visible for name in (
                "ReferenceInsensitiveAt", "DistinctGalacticOrientations", "SiderealOrientationChange", "NuclearScanSetup"))
            + "\nend HughesFramework\nend " + HUGHES + "\n")
        name = HUGHES_FRAMEWORK + ".NuclearScanSetup"
        atomichron = ("    framework.ReferenceInsensitiveAt\n"
            "      framework.atomichronFrequency framework.selectedRegime /\\\n")
        mutations = [
            (name, atomichron, ""),
            (name, "framework.atomichronFrequency", "framework.protonReferenceFrequency"),
            (name, "    framework.ReferenceInsensitiveAt\n      framework.protonReferenceFrequency framework.selectedRegime /\\\n", ""),
            (name, "framework.SiderealOrientationChange", "True"),
            (name, "framework.magneticFieldStabilizedByAt\n      framework.protonReferenceFrequency", "framework.magneticFieldStabilizedByAt\n      framework.atomichronFrequency"),
            (name, "framework.transitionScannedOverAt framework.lithiumTransition", "framework.transitionScannedOverAt framework.chlorineTransition"),
            (reference, "orientation regime = 0", "orientation regime = 1"),
            (reference, "reference orientation regime", "reference orientation framework.selectedRegime"),
            (reference, "reference orientation regime", "framework.atomichronFrequency orientation regime"),
            (reference, "forall orientation,\n    framework.referenceAnisotropyFrequencyShiftAt reference orientation regime = 0",
                "framework.referenceAnisotropyFrequencyShiftAt reference framework.nearGalacticOrientation regime = 0"),
        ]
        self.check_literal_definition_projection(projection, HUGHES,
            "tests/semantic_review/CheckHughesReferenceDefinitions.lean", mutations, "HughesReferenceDefinitionMutant")

    def test_frequency_reference_results_reject_weakened_physical_claims(self) -> None:
        self.check_independent_contracts(FREQUENCY_REFERENCE_PAGE, include_primary=True,
            targets=[FREQUENCY_REFERENCE + "." + name for name in (
                "a_common_scale_change_is_invisible_to_the_ratio",
                "the_library_rejects_frequency_determination_from_a_ratio",
                "the_library_recovers_frequency_with_independent_reference_access",
                "an_exact_null_ratio_does_not_bound_the_signal",
                "finite_reference_control_bounds_every_compatible_frequency",
                "finite_allowances_can_saturate_without_exact_stability")],
            module_alias="FrequencyReferenceResultMutant")

    def test_hughes_spin_definitions_reject_changed_quantum_numbers_and_gaps(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/HughesRobinsonBeltranLopez1960.lean").read_text())
        projection = ("import Mathlib.Tactic\nset_option autoImplicit false\nnoncomputable section\nnamespace "
            + HUGHES_SPIN + "\n"
            + index.resolve(HUGHES_SPIN + ".levelEnergy").visible + "\n"
            + index.resolve(HUGHES_SPIN + ".adjacentFrequency").visible + "\nend " + HUGHES_SPIN + "\n")
        energy = HUGHES_SPIN + ".levelEnergy"
        gap = HUGHES_SPIN + ".adjacentFrequency"
        mutations = [
            (energy, "(twiceSpin : Real) / 2", "(twiceSpin : Real) / 3"),
            (energy, "(level.val : Real) - j", "j - (level.val : Real)"),
            (energy, "larmor * m", "larmor * m ^ 2"),
            (energy, "3 * m ^ 2", "2 * m ^ 2"),
            (energy, "m ^ 2", "m ^ 1"),
            (energy, "j * (j + 1)", "j * (j - 1)"),
            (gap, "line.succ -", "line.succ +"),
            (gap, "line.succ -", "line.castSucc -"),
        ]
        self.check_literal_definition_projection(projection, HUGHES,
            "tests/semantic_review/CheckHughesSpinDefinitions.lean", mutations, "HughesSpinDefinitionMutant")

    def test_hughes_spin_results_reject_weakened_reference_and_scope_claims(self) -> None:
        page = replace(FREQUENCY_REFERENCE_PAGE, module=HUGHES, directory=".",
            contract="tests/semantic_review/CheckHughesSpinResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[HUGHES_SPIN + "." + name for name in (
                "nonzero_rank_two_response_separates_all_three_gaps",
                "one_unsplit_configuration_does_not_supply_global_isotropy",
                "rank_two_insensitivity_does_not_stabilize_the_larmor_frequency")]
                + [HUGHES_FRAMEWORK + ".rank_two_spin_half_response_supplies_proton_reference_control"],
            module_alias="HughesSpinResultMutant")

    def test_hughes_reference_result_rejects_weakened_source_requirement(self) -> None:
        page = replace(FREQUENCY_REFERENCE_PAGE, module=HUGHES, directory=".",
            contract="tests/semantic_review/CheckHughesReferenceResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[HUGHES_FRAMEWORK + ".nuclear_scan_requires_both_frequency_reference_controls"],
            module_alias="HughesReferenceResultMutant")

    def test_hughes_reference_adapter_rejects_lost_numeric_controls(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/HughesRobinsonBeltranLopez1960.lean").read_text())
        name = HUGHES_FRAMEWORK + ".toControlledResonanceModelTestContext"
        projection = index.visible[:index.resolve(name).stop] + "\nend HughesFramework\nend " + HUGHES + "\n"
        mutations = [
            (name, "                reference regime /\\\n", "                framework.protonReferenceFrequency regime /\\\n"),
            (name, "                  framework.protonReferenceFrequency regime /\\\n", "                  reference regime /\\\n"),
            (name, "framework.magneticFieldStabilizedByAt\n                  framework.protonReferenceFrequency regime",
                "framework.magneticFieldStabilizedByAt\n                  reference regime"),
        ]
        self.check_literal_definition_projection(projection, HUGHES,
            "tests/semantic_review/CheckHughesReferenceResults.lean", mutations, "HughesReferenceAdapterMutant")

    def test_frequency_reference_graph_retains_error_product_and_source_obligations(self) -> None:
        report = extract_page(FREQUENCY_REFERENCE_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 15)
        self.assertEqual(len(FREQUENCY_REFERENCE_PAGE.exercises), 4)
        nodes = {node["name"]: node for node in report["nodes"]}
        result = nodes[FREQUENCY_REFERENCE_PAGE.primary]
        self.assertIn("ratioError * referenceError", result["type"])
        self.assertEqual([b["name"] for b in result["statement"]["binders"] if b["hypothesis"]],
            ["ratioNonnegative", "realized", "ratioBound"])
        setup = nodes[HUGHES_FRAMEWORK + ".NuclearScanSetup"]
        self.assertIn("ReferenceInsensitiveAt", setup["body"])
        self.assertIn("atomichronFrequency", setup["body"])
        self.assertIn("protonReferenceFrequency", setup["body"])
        self.assertIn(HUGHES_FRAMEWORK, nodes)
        fields = [field["name"] for field in nodes[HUGHES_FRAMEWORK]["fields"]]
        self.assertIn(HUGHES_FRAMEWORK + ".referenceAnisotropyFrequencyShiftAt", fields)
        self.assertNotIn(HUGHES_FRAMEWORK + ".atomichronInsensitiveToSelectedAnisotropyAt", fields)
        self.assertNotIn(HUGHES_FRAMEWORK + ".protonReferenceInsensitiveToSelectedAnisotropyAt", fields)
        control = nodes[HUGHES_FRAMEWORK + ".rank_two_spin_half_response_supplies_proton_reference_control"]
        self.assertEqual([b["name"] for b in control["statement"]["binders"] if b["hypothesis"]],
            ["positiveLarmor", "response"])
        self.assertIn("6 * |q|", nodes[HUGHES_SPIN + ".all_three_gaps_are_positive_iff"]["type"])
        orientation = nodes[HUGHES_SPIN + ".one_unsplit_configuration_does_not_supply_global_isotropy"]["type"]
        self.assertIn("fun cosine => (3 * cosine ^ 2 - 1) / 2", orientation)
        self.assertIn("0 < √(1 / 3)", orientation)
        self.assertIn("√(1 / 3) < 1", orientation)
        self.assertIn("response √(1 / 3)", orientation)
        self.assertIn("response 1", orientation)
        self.assertNotIn("import PhysicsLogic.Papers", (ROOT / "tests/consumer/PhysicsLogicConsumer/FrequencyReference.lean").read_text())
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        html = render(prepared, FREQUENCY_REFERENCE_PAGE)
        self.assertIn("not the instrument&#x27;s nominal label", html)
        self.assertIn("detailed physical realization remains open", html)

    def test_local_invariance_definitions_reject_unmatched_frames_and_empty_comparisons(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Paradigm/EquivalencePrinciples.lean").read_text())
        transfer = EQUIVALENCE + ".local_lorentz_and_position_invariance_transfer_between_available_frames"
        projection = index.visible[:index.resolve(transfer).start] + "\nend " + EQUIVALENCE + "\n"
        position = index.resolve(LOCAL_CONTEXT + ".LocalPositionInvariance").raw.split(": Prop :=\n", 1)[1].strip()
        unmatched = (position.replace("secondPlace frame,", "secondPlace firstFrame secondFrame,")
            .replace("frame firstPlace", "firstFrame firstPlace").replace("frame secondPlace", "secondFrame secondPlace"))
        scope = index.resolve(LOCAL_CONTEXT + ".LocalPositionComparisonScope").raw.split(": Prop :=\n", 1)[1].strip()
        unmatched_scope = (scope.replace("secondPlace frame,", "secondPlace firstFrame secondFrame,")
            .replace("frame firstPlace", "firstFrame firstPlace").replace("frame secondPlace", "secondFrame secondPlace"))
        mutations = [
            (LOCAL_CONTEXT + ".LocalPositionInvariance", position, unmatched),
            (LOCAL_CONTEXT + ".LocalPositionComparisonScope", scope, unmatched_scope),
            (LOCAL_CONTEXT + ".LocalPositionInvariance", "context.nongravitationalExperiment experiment ->", "True ->"),
            (LOCAL_CONTEXT + ".LocalPositionInvariance", "context.localAt experiment secondPlace ->", "True ->"),
            (LOCAL_CONTEXT + ".LocalPositionInvariance", "context.freelyFallingFrameAt frame secondPlace ->", "context.freelyFallingFrameAt frame firstPlace ->"),
            (LOCAL_CONTEXT + ".LocalPositionInvariance", "context.experimentResult experiment frame secondPlace", "context.experimentResult experiment frame firstPlace"),
            (LOCAL_CONTEXT + ".LocalPositionComparisonScope", "firstPlace ≠ secondPlace", "True"),
            (LOCAL_CONTEXT + ".LocalPositionComparisonScope", "context.localAt experiment secondPlace", "True"),
            (LOCAL_CONTEXT + ".LocalPositionComparisonScope", "context.freelyFallingFrameAt frame secondPlace", "context.freelyFallingFrameAt frame firstPlace"),
            (LOCAL_CONTEXT + ".LocalLorentzInvariance", "context.relativelyUniformAt firstFrame secondFrame place ->", "True ->"),
            (LOCAL_CONTEXT + ".LocalLorentzInvariance", "context.freelyFallingFrameAt secondFrame place ->", "True ->"),
            (LOCAL_CONTEXT + ".LocalLorentzInvariance", "context.experimentResult experiment secondFrame place", "context.experimentResult experiment firstFrame place"),
            (LOCAL_CONTEXT + ".LocalLorentzComparisonScope", "firstFrame ≠ secondFrame", "True"),
            (LOCAL_CONTEXT + ".NonvacuousLocalLorentzInvariance", "context.LocalLorentzComparisonScope", "True"),
            (LOCAL_CONTEXT + ".NonvacuousLocalPositionInvariance", "context.LocalPositionComparisonScope", "True"),
        ]
        self.check_literal_definition_projection(projection, EQUIVALENCE,
            "tests/semantic_review/CheckLocalInvarianceDefinitions.lean", mutations, "LocalInvarianceDefinitionMutant")

    def test_local_invariance_consumer_definitions_reject_changed_response_or_availability(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/LocalInvariance.lean").read_text())
        projection = ("import " + EQUIVALENCE + "\nimport Mathlib.Tactic\nset_option autoImplicit false\n"
            "noncomputable section\nnamespace " + LOCAL_INVARIANCE + "\nopen " + EQUIVALENCE + "\n"
            + index.resolve(LOCAL_INVARIANCE + ".response").visible + "\n"
            + index.resolve(LOCAL_INVARIANCE + ".disconnected").visible + "\n"
            + index.resolve(LOCAL_INVARIANCE + ".unmatched").visible + "\nend " + LOCAL_INVARIANCE + "\n")
        mutations = [
            (LOCAL_INVARIANCE + ".response", "orientation * frame ^ 2", "orientation * frame"),
            (LOCAL_INVARIANCE + ".response", "position * place", "position * frame"),
            (LOCAL_INVARIANCE + ".response", "1 + orientation", "2 + orientation"),
            (LOCAL_INVARIANCE + ".response", "localAt := fun _ place => 0 <= place /\\ place <= 1", "localAt := fun _ place => 0 < place /\\ place <= 1"),
            (LOCAL_INVARIANCE + ".response", "(0 <= frame /\\ frame <= 1)", "(0 < frame /\\ frame <= 1)"),
            (LOCAL_INVARIANCE + ".response", "(0 <= second /\\ second <= 1)", "(0 <= second /\\ second < 1)"),
            (LOCAL_INVARIANCE + ".disconnected", "frame.1 = decide (place = 2)", "frame.2 = decide (place = 2)"),
            (LOCAL_INVARIANCE + ".disconnected", "first.1 = second.1", "first.1 = second.2"),
            (LOCAL_INVARIANCE + ".disconnected", "then 2 else 1", "then 1 else 2"),
            (LOCAL_INVARIANCE + ".unmatched", "frame = place", "frame = !place"),
            (LOCAL_INVARIANCE + ".unmatched", "first = second", "first = !second"),
            (LOCAL_INVARIANCE + ".unmatched", "then 2 else 1", "then 1 else 2"),
        ]
        self.check_literal_definition_projection(projection, EQUIVALENCE,
            "tests/semantic_review/CheckLocalInvarianceConsumerDefinitions.lean", mutations,
            "LocalInvarianceConsumerDefinitionMutant", contract_module=LOCAL_INVARIANCE)

    def test_local_invariance_transfer_rejects_a_weakened_result(self) -> None:
        page = replace(LOCAL_INVARIANCE_PAGE, module=EQUIVALENCE, directory=".",
            contract="tests/semantic_review/CheckLocalInvarianceTransfer.lean")
        self.check_independent_contracts(page, include_primary=True, targets=[page.primary],
            module_alias="LocalInvarianceTransferMutant")

    def test_local_invariance_diagnostics_reject_weakened_independence_and_scope_claims(self) -> None:
        self.check_independent_contracts(LOCAL_INVARIANCE_PAGE, include_primary=False, targets=[
            LOCAL_INVARIANCE + "." + name for name in (
                "both_nonvacuous_clauses_iff_both_sensitivities_vanish",
                "position_invariance_does_not_supply_lorentz_invariance",
                "lorentz_invariance_does_not_supply_position_invariance",
                "the_library_transfers_the_calibrated_response",
                "scoped_invariances_do_not_compare_disconnected_laboratories",
                "occupied_locations_need_not_supply_a_matched_position_comparison")],
            module_alias="LocalInvarianceResultMutant")

    def test_local_invariance_graph_exposes_fixed_configuration_and_transfer_bridge(self) -> None:
        report = extract_page(LOCAL_INVARIANCE_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 11)
        self.assertEqual(len(LOCAL_INVARIANCE_PAGE.exercises), 3)
        nodes = {node["name"]: node for node in report["nodes"]}
        diagnostic = nodes[LOCAL_INVARIANCE + ".position_invariance_does_not_supply_lorentz_invariance"]
        self.assertIn("(response 1 0)", diagnostic["type"])
        self.assertNotIn(LOCAL_INVARIANCE + ".response", diagnostic["type"])
        self.assertIn(LOCAL_INVARIANCE + ".response", diagnostic["explicitType"])
        self.assertEqual([field["name"] for field in nodes[LOCAL_CONTEXT]["fields"]],
            [LOCAL_CONTEXT + "." + name for name in ("nongravitationalExperiment", "localAt",
                "freelyFallingFrameAt", "relativelyUniformAt", "experimentResult")])
        transfer = nodes[LOCAL_INVARIANCE_PAGE.primary]
        self.assertEqual([b["name"] for b in transfer["statement"]["binders"] if b["hypothesis"]],
            ["lorentz", "position", "nongrav", "firstLocal", "secondLocal", "firstFalling", "bridgeFalling", "secondFalling", "uniform"])
        self.assertNotIn("import PhysicsLogic.Papers", (ROOT / "tests/consumer/PhysicsLogicConsumer/LocalInvariance.lean").read_text())
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        html = render(prepared, LOCAL_INVARIANCE_PAGE)
        self.assertIn("not tangent frames canonically identified", html)
        self.assertIn("not a counterexample to Schiff", html)

    def test_hubble_calibration_definitions_reject_changed_physical_readouts(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/Hubble1929.lean").read_text())
        projection = ("import PhysicsLogic.Framework.NebularDistanceVelocityCalibration\n"
            "import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic\n"
            "set_option autoImplicit false\nnoncomputable section\nnamespace " + HUBBLE + "\nuniverse u\n"
            + index.resolve(HUBBLE + ".SolarReflexReadout").visible + "\nnamespace SolarReflexReadout\n"
            + index.resolve(HUBBLE + ".SolarReflexReadout.atDirection").visible + "\nend SolarReflexReadout\n"
            + index.resolve(HUBBLE_RADIAL).visible + "\nnamespace RadialVelocityReadout\n"
            + "\n".join(index.resolve(HUBBLE_RADIAL + "." + name).visible
                for name in ("corrected", "peculiar", "EquationOfConditionAt"))
            + "\nend RadialVelocityReadout\nnamespace DistanceScaleCalibration\n"
            + index.resolve(HUBBLE_CALIBRATION + ".Data").visible + "\nvariable {Object : Type u}\n"
            "open PhysicsLogic.Framework\nopen scoped BigOperators\n"
            + "\n".join(index.resolve(HUBBLE_CALIBRATION + ".Data." + name).visible
                for name in ("radialReadout", "rescaleDistance", "PhysicalFitOn", "sharedRadialData", "weightedResidualLoss"))
            + "\nnamespace Countermodels\n"
            + index.resolve(HUBBLE_CALIBRATION + ".Countermodels.control").visible
            + "\nend Countermodels\n"
            + "\nend DistanceScaleCalibration\nnamespace NebularRelationFramework.Countermodels\n"
            + index.resolve(HUBBLE + ".NebularRelationFramework.Countermodels.ngc278TableTwoReadout").visible
            + "\nend NebularRelationFramework.Countermodels\nend " + HUBBLE + "\n")
        mutations = [
            (HUBBLE + ".SolarReflexReadout.atDirection", "solar.x * Real.cos rightAscension", "solar.x * Real.sin rightAscension"),
            (HUBBLE + ".SolarReflexReadout.atDirection", "solar.z * Real.sin declination", "solar.z * Real.cos declination"),
            (HUBBLE_RADIAL + ".corrected", "data.observed - data.solarReflex", "data.observed + data.solarReflex"),
            (HUBBLE_RADIAL + ".peculiar", "data.corrected - data.distanceEffect", "data.corrected + data.distanceEffect"),
            (HUBBLE_RADIAL + ".EquationOfConditionAt", "+ residual", "- residual"),
            (HUBBLE_CALIBRATION + ".Data", "distance : Object -> Real\n  observedVelocity : Object -> Real", "observedVelocity : Object -> Real\n  distance : Object -> Real"),
            (HUBBLE_CALIBRATION + ".Data.radialReadout", "data.coefficient * data.distance object", "data.coefficient + data.distance object"),
            (HUBBLE_CALIBRATION + ".Data.radialReadout", "(data.declination object)", "(data.rightAscension object)"),
            (HUBBLE_CALIBRATION + ".Data.rescaleDistance", "scale * data.distance object", "scale + data.distance object"),
            (HUBBLE_CALIBRATION + ".Data.rescaleDistance", "data.coefficient / scale", "data.coefficient * scale"),
            (HUBBLE_CALIBRATION + ".Data.PhysicalFitOn", "sample.Finite", "True"),
            (HUBBLE_CALIBRATION + ".Data.PhysicalFitOn", "sample.Nonempty", "True"),
            (HUBBLE_CALIBRATION + ".Data.PhysicalFitOn", "0 < data.coefficient", "0 ≤ data.coefficient"),
            (HUBBLE_CALIBRATION + ".Data.PhysicalFitOn", "0 < tolerance", "0 ≤ tolerance"),
            (HUBBLE_CALIBRATION + ".Data.PhysicalFitOn", "0 < data.distance object", "0 ≤ data.distance object"),
            (HUBBLE_CALIBRATION + ".Data.PhysicalFitOn", "≤ tolerance", "≥ tolerance"),
            (HUBBLE_CALIBRATION + ".Data.PhysicalFitOn", "∀ object ∈ sample,", "∀ object,"),
            (HUBBLE_CALIBRATION + ".Data.weightedResidualLoss", "^ 2", "^ 1"),
            (HUBBLE_CALIBRATION + ".Data.weightedResidualLoss", "weight object *", "(1 : Real) *"),
            (HUBBLE_CALIBRATION + ".Data.sharedRadialData", "(data.declination object)", "(data.rightAscension object)"),
            (HUBBLE + ".NebularRelationFramework.Countermodels.ngc278TableTwoReadout", "-110", "110"),
        ]
        mutations += [(HUBBLE_CALIBRATION + ".Countermodels.control", old, new) for old, new in (
            ("then 1 else 2", "then 1 else 3"), ("then 700 else 1050", "then 701 else 1050"),
            ("rightAscension _ := 0", "rightAscension _ := 1"), ("declination _ := 0", "declination _ := 1"),
            ("⟨100, 0, 0⟩", "⟨101, 0, 0⟩"), ("⟨100, 0, 0⟩", "⟨100, 1, 0⟩"),
            ("⟨100, 0, 0⟩", "⟨100, 0, 1⟩"), ("coefficient := 500", "coefficient := 501"),
        )]
        self.assertEqual(len(mutations), 29)
        self.check_literal_definition_projection(projection, HUBBLE,
            "tests/semantic_review/CheckHubbleCalibrationDefinitions.lean", mutations, "HubbleCalibrationDefinitionMutant")

    def test_nebular_calibration_definitions_reject_changed_data_or_domain(self) -> None:
        framework = "PhysicsLogic.Framework.NebularDistanceVelocityCalibration"
        core = LeanSourceIndex((ROOT / (framework.replace(".", "/") + ".lean")).read_text())
        consumer = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/NebularCalibration.lean").read_text())
        projection = (core.visible[:core.resolve(NEBULAR_DATA + ".distance_and_reciprocal_coefficient_preserve_the_radial_product").start]
            + "\nend\nend NebularRadialData\nend PhysicsLogic.Framework\nnoncomputable section\nnamespace "
            + NEBULAR_CONSUMER + "\nopen PhysicsLogic.Framework\n"
            + consumer.resolve(NEBULAR_CONSUMER + ".data").visible + "\n"
            + consumer.resolve(NEBULAR_CONSUMER + ".weight").visible + "\nend " + NEBULAR_CONSUMER + "\n")
        mutations = [
            (NEBULAR_DATA + ".correctedVelocity", "- data.solarReflex", "+ data.solarReflex"),
            (NEBULAR_DATA + ".residual", "- data.coefficient", "+ data.coefficient"),
            (NEBULAR_DATA + ".fixedWeightLoss", "^ 2", "^ 1"),
            (NEBULAR_DATA + ".PositiveFiniteDistances", "sample.Nonempty", "True"),
            (NEBULAR_DATA + ".PositiveFiniteDistances", "0 < data.distance", "0 ≤ data.distance"),
            (NEBULAR_DATA + ".rescaleDistance", "scale * data.distance object", "scale + data.distance object"),
            (NEBULAR_DATA + ".rescaleDistance", "data.coefficient / scale", "data.coefficient * scale"),
            (NEBULAR_DATA + ".shiftReference", "data.solarReflex object - offset object", "data.solarReflex object"),
            (NEBULAR_DATA + ".NonvacuousScaleComparisonAt", "data.PositiveFiniteDistances sample", "True"),
            (NEBULAR_DATA + ".NonvacuousScaleComparisonAt", "0 < scale", "0 ≤ scale"),
            (NEBULAR_DATA + ".NonvacuousScaleComparisonAt", "(data.rescaleDistance scale).PositiveFiniteDistances sample", "True"),
            (NEBULAR_DATA + ".NonvacuousScaleComparisonAt", "(data.rescaleDistance scale).correctedVelocity object = data.correctedVelocity object", "True"),
            (NEBULAR_DATA + ".NonvacuousScaleComparisonAt", "(data.rescaleDistance scale).residual object = data.residual object", "True"),
            (NEBULAR_CONSUMER + ".data", "then 1 else if object = 1 then 3 else 4", "then 2 else if object = 1 then 3 else 4"),
            (NEBULAR_CONSUMER + ".data", "then 11", "then 12"),
            (NEBULAR_CONSUMER + ".data", "then -3", "then 3"),
            (NEBULAR_CONSUMER + ".data", "coefficient := 7", "coefficient := 8"),
            (NEBULAR_CONSUMER + ".weight", "then 2 else 4", "then 2 else 3"),
        ]
        self.check_literal_definition_projection(projection, framework,
            "tests/semantic_review/CheckNebularCalibrationDefinitions.lean", mutations,
            "NebularCalibrationDefinitionMutant", contract_module=NEBULAR_CONSUMER)

    def test_hubble_calibration_results_reject_weakened_physical_claims(self) -> None:
        page = replace(HUBBLE_CALIBRATION_PAGE, module=HUBBLE, directory=".",
            contract="tests/semantic_review/CheckHubbleCalibrationResults.lean")
        self.check_independent_contracts(page, include_primary=False, targets=[
            HUBBLE_CALIBRATION + ".a_positive_recalibration_preserves_the_finite_fit_but_changes_its_coefficient",
            HUBBLE_CALIBRATION + ".a_subdistance_anchor_error_bounds_the_calibrated_coefficient",
            HUBBLE + ".NebularRelationFramework.Countermodels.table_two_velocity_distance_uses_subtraction_of_the_solar_reflex",
            HUBBLE + ".NebularRelationFramework.de_sitter_scope_realizes_tentative_epistemic_status",
        ], module_alias="HubbleCalibrationResultMutant")

    def test_nebular_calibration_results_reject_weakened_independent_controls(self) -> None:
        targets = [root for exercise in HUBBLE_CALIBRATION_PAGE.exercises for root in exercise["roots"]
                   if root.startswith(NEBULAR_CONSUMER + ".") and
                   not root.startswith(NEBULAR_CONSUMER + ".EvidenceComparison.")]
        self.assertEqual(len(targets), 8)
        self.check_independent_contracts(HUBBLE_CALIBRATION_PAGE, include_primary=False,
            targets=targets, module_alias="NebularCalibrationResultMutant")

    def test_hubble_joint_inference_rejects_lost_geometry_and_residual_information(self) -> None:
        page = replace(HUBBLE_CALIBRATION_PAGE, module=HUBBLE, directory=".",
            contract="tests/semantic_review/CheckHubbleJointInference.lean")
        self.check_independent_contracts(page, include_primary=False, targets=[
            HUBBLE_CALIBRATION + ".an_antipodal_pair_identifies_the_coefficient_even_when_the_solar_solution_changes",
            HUBBLE_CALIBRATION + ".a_same_direction_pair_at_distinct_distances_decodes_the_coefficient",
            HUBBLE_CALIBRATION + ".Countermodels.distinct_directions_and_exact_distances_can_retain_a_joint_fit_ambiguity",
            HUBBLE_CALIBRATION + ".Countermodels.bounded_antipodal_residuals_do_not_identify_an_exact_coefficient",
        ], module_alias="HubbleJointInferenceMutant")

    def test_realization_definitions_retain_distinct_realizers_and_selected_support(self) -> None:
        base = LeanSourceIndex((ROOT / "PhysicsLogic/Paradigm/ReductionAndEmergence.lean").read_text())
        positions = LeanSourceIndex((ROOT / "PhysicsLogic/Paradigm/ReductionAndOntologyPositions.lean").read_text())
        projection = ("set_option autoImplicit false\nnamespace " + REALIZATION + "\nuniverse u v w\n"
            + "\n".join(base.resolve(REALIZATION + "." + name).visible for name in (
                "RealizationContext", "RealizationContext.MultipleRealization", "RealizationContext.UniqueMicroRecovery",
                "RealizationContext.DerivationBridge", "RealizationContext.AllRealizersSupport", "RealizationContext.RobustlyRealized"))
            + "\nend " + REALIZATION + "\nnamespace " + REDUCTION_POSITIONS + "\nopen " + REALIZATION
            + "\nuniverse uMicro uMacro uBehavior\nvariable {Microdescription : Type uMicro} {Macrodescription : Type uMacro} {Behavior : Type uBehavior}\n"
            + "\n".join(positions.resolve(REDUCTION_POSITIONS + "." + name).visible
                for name in ("DerivationalReductionAt", "StrictMicroreductionAt", "AutonomousEmergenceAt"))
            + "\nend " + REDUCTION_POSITIONS + "\n")
        mutations = [(REALIZATION + ".RealizationContext." + name, old, new) for name, old, new in (
            ("MultipleRealization", "first ≠ second", "first = second"),
            ("MultipleRealization", "context.realizes second macroDescription", "context.realizes first macroDescription"),
            ("UniqueMicroRecovery", "∃ micro,", "∀ micro,"),
            ("UniqueMicroRecovery", "context.realizes candidate macroDescription →", "True →"),
            ("DerivationBridge", "context.realizes micro macroDescription →", "True →"),
            ("DerivationBridge", "context.microSupports micro behavior →", "True →"),
            ("AllRealizersSupport", "context.realizes micro macroDescription →", "True →"),
            ("AllRealizersSupport", "∀ micro,", "∃ micro,"),
            ("RobustlyRealized", "(∃ micro, context.realizes micro macroDescription)", "True"),
            ("RobustlyRealized", "context.macroExhibits macroDescription behavior", "True"),
            ("RobustlyRealized", "context.AllRealizersSupport macroDescription behavior", "True"),
        )] + [(REDUCTION_POSITIONS + "." + name, old, new) for name, old, new in (
            ("DerivationalReductionAt", "context.DerivationBridge", "True"),
            ("DerivationalReductionAt", "(∃ micro, context.realizes micro macroDescription)", "True"),
            ("StrictMicroreductionAt", "context.UniqueMicroRecovery macroDescription", "True"),
            ("AutonomousEmergenceAt", "context.MultipleRealization macroDescription", "True"),
            ("AutonomousEmergenceAt", "context.RobustlyRealized macroDescription behavior", "True"),
        )]
        self.check_literal_definition_projection(projection, REDUCTION_POSITIONS,
            "tests/semantic_review/CheckRealizationDefinitions.lean", mutations, "RealizationDefinitionMutant")

    def test_selected_behavior_readback_retains_exhibition_and_all_realizers(self) -> None:
        page = replace(SELECTED_AUTONOMY_PAGE, module=REDUCTION_POSITIONS, directory=".",
            build_modules=(REDUCTION_POSITIONS,), contract="tests/semantic_review/CheckRealizationResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[REDUCTION_POSITIONS + ".autonomous_emergence_iff_distinct_realizers_and_supported_behavior"],
            module_alias="RealizationResultMutant")

    def test_realizer_prediction_definitions_retain_the_actual_time_and_same_initial_state(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/StatMech.lean").read_text())
        projection = ("import " + REDUCTION_POSITIONS + "\nimport PhysicsLogic.Framework.MemoryKernelReduction\nimport Mathlib.Tactic\nnoncomputable section\n"
            + "namespace " + INITIAL_ENSEMBLE + "\nopen PhysicsLogic.Framework.FiniteResidualCovariance\n"
            + index.resolve(INITIAL_ENSEMBLE + ".propagator").visible + "\nend " + INITIAL_ENSEMBLE
            + "\nnamespace " + STATE_SUFFICIENCY + "\n"
            + "\n".join(index.resolve(STATE_SUFFICIENCY + "." + name).visible for name in ("update", "retainedState", "position"))
            + "\nend " + STATE_SUFFICIENCY + "\nnamespace " + REALIZER_PREDICTION + "\nopen " + STATE_SUFFICIENCY + " " + REALIZATION + "\n"
            + index.resolve(REALIZER_PREDICTION + ".predictionRealization").visible + "\nend " + REALIZER_PREDICTION + "\n")
        mutations = [(INITIAL_ENSEMBLE + ".propagator", "0, 0, 1]", "0, 0, 2]"),
            (INITIAL_ENSEMBLE + ".propagator", "-Real.sin time", "Real.sin time"),
            (STATE_SUFFICIENCY + ".update", "-Real.sin time * state 0", "Real.sin time * state 0"),
            (STATE_SUFFICIENCY + ".update", "Real.sin time * state 1", "Real.sin time * state 0"),
            (STATE_SUFFICIENCY + ".retainedState", "![initial 0, initial 1]", "![initial 0, initial 2]"),
            (STATE_SUFFICIENCY + ".position", "initial 0", "initial 1"),
        ] + [(REALIZER_PREDICTION + ".predictionRealization", old, new) for old, new in (
            ("realizes := fun initial present => readout (retainedState 0 initial) = present",
             "realizes := fun initial present => readout (retainedState 1 initial) = present"),
            ("microSupports := fun initial behavior =>\n    readout (retainedState behavior.1 initial) = behavior.2",
             "microSupports := fun initial behavior =>\n    readout (retainedState 0 initial) = behavior.2"),
            ("microSupports := fun initial behavior =>\n    readout (retainedState behavior.1 initial) = behavior.2",
             "microSupports := fun initial behavior =>\n    readout (retainedState behavior.1 initial) = readout (retainedState 0 initial)"),
            ("∃ initial, readout (retainedState 0 initial) = present ∧\n      readout (retainedState behavior.1 initial) = behavior.2",
             "(∃ initial, readout (retainedState 0 initial) = present) ∧\n      ∃ initial, readout (retainedState behavior.1 initial) = behavior.2"),
            ("∃ initial, readout (retainedState 0 initial) = present ∧", "∀ initial, readout (retainedState 0 initial) = present ∧"),
        )]
        self.check_literal_definition_projection(projection, "PhysicsLogic.Framework.MemoryKernelReduction",
            SELECTED_AUTONOMY_PAGE.definition_contract, mutations, "RealizerPredictionDefinitionMutant",
            contract_module=STATMECH_MODULE)

    def test_effective_state_closure_retains_time_scope_and_one_common_update(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Framework/StochasticStatePrediction.lean").read_text())
        projection = ("import Mathlib.Tactic\nnamespace " + STATE_PREDICTION + "\n"
            + "variable {Sample State Index : Type*} [Preorder Index] [MeasurableSpace State]\n"
            + index.resolve(STATE_PREDICTION + ".MeasurableStateClosureOn").visible + "\nend " + STATE_PREDICTION + "\n")
        mutations = [(STATE_PREDICTION + ".MeasurableStateClosureOn", old, new) for old, new in (
            ("current ∈ domain", "current ∈ (Set.univ : Set Index)"),
            ("future ∈ domain", "future ∈ (Set.univ : Set Index)"),
            ("current ≤ future", "future ≤ current"),
            ("∃ update : State -> State", "∀ update : State -> State"),
            ("Measurable update ∧", "True ∧"),
            ("∀ initial,", "∃ initial,"),
            ("process future initial = update (process current initial)", "process current initial = update (process future initial)"),
        )]
        self.check_literal_definition_projection(projection, "PhysicsLogic.Framework.StochasticStatePrediction",
            "tests/semantic_review/CheckStateClosureDefinitions.lean", mutations, "StateClosureDefinitionMutant")

    def test_selected_autonomy_results_retain_closed_pair_and_nonclosed_scalar(self) -> None:
        self.check_independent_contracts(SELECTED_AUTONOMY_PAGE, include_primary=True,
            targets=[SELECTED_AUTONOMY_PAGE.primary] + [REALIZER_PREDICTION + "." + name for name in (
                "the_retained_pair_is_the_actual_full_propagator_readout",
                "a_closed_pair_description_does_not_uniquely_recover_the_full_initial_state",
                "the_pair_prediction_is_both_derivationally_reduced_and_robust")],
            module_alias="RealizerPredictionResultMutant")

    def test_selected_autonomy_graph_exposes_the_behavior_and_time_scope(self) -> None:
        report = extract_page(SELECTED_AUTONOMY_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 13)
        self.assertEqual(len(SELECTED_AUTONOMY_PAGE.exercises), 4)
        nodes = {node["name"]: node for node in report["nodes"]}
        context = REALIZATION + ".RealizationContext"
        self.assertEqual([field["name"] for field in nodes[context]["fields"]],
            [context + "." + name for name in ("realizes", "microSupports", "macroExhibits")])
        readback = nodes[REDUCTION_POSITIONS + ".autonomous_emergence_iff_distinct_realizers_and_supported_behavior"]
        for fragment in ("first ≠ second", "macroExhibits", "microSupports"):
            self.assertIn(fragment, readback["type"])
        scalar = nodes[REALIZER_PREDICTION + ".a_robust_scalar_prediction_requires_the_missing_momentum_coefficient_to_vanish"]
        self.assertIn("Real.sin time = 0", scalar["type"])
        self.assertIn("future = Real.cos time * present", scalar["type"])
        primary = nodes[SELECTED_AUTONOMY_PAGE.primary]
        self.assertFalse(any(b["hypothesis"] for b in primary["statement"]["binders"]))
        self.assertTrue({STATE_PREDICTION + ".MeasurableStateClosureOn", REALIZER_PREDICTION + ".predictionRealization",
            STATE_SUFFICIENCY + ".retainedState", STATE_SUFFICIENCY + ".update"} <= set(report["roots"][0]["declarations"]))
        actual = nodes[REALIZER_PREDICTION + ".selected_robust_prediction_iff_every_compatible_initial_state_agrees"]
        self.assertIn(REDUCTION_POSITIONS + ".autonomous_emergence_iff_distinct_realizers_and_supported_behavior", actual["proofReferences"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("not calculations or claims attributed to either paper", render(prepared, SELECTED_AUTONOMY_PAGE))

    def test_covariance_definitions_separate_constraint_and_interpretation(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Philosophy/Covariance.lean").read_text())
        projection = index.visible[:index.resolve(COVARIANCE + ".same_physical_situation_iff_equal_decoded_situations").start]
        projection += "\nend " + COVARIANCE + "\n"
        mutations = [(COVARIANCE + "." + name, old, new) for name, old, new in (
            ("RedescriptionContext.ScopeInhabited", "exists transformation first second,", "forall transformation first second,"),
            ("RedescriptionContext.ScopeInhabited", "context.admissibleReexpression transformation /\\", "True /\\"),
            ("RedescriptionContext.ScopeInhabited", "context.reexpresses transformation first second", "context.reexpresses transformation second first"),
            ("LawCovarianceContext.LawCovariant", "context.admissibleReexpression transformation ->", "True ->"),
            ("LawCovarianceContext.LawCovariant", "context.reexpresses transformation first second ->", "True ->"),
            ("LawCovarianceContext.LawCovariant", "context.lawSatisfied law second", "context.lawSatisfied law first"),
            ("LawCovarianceContext.NonvacuousLawCovariant", "context.LawCovariant law", "True"),
            ("LawCovarianceContext.NonvacuousLawCovariant", "context.ReexpressionScopeInhabited", "True"),
            ("PhysicalRedescriptionContext.SamePhysicalSituation", "exists situation,", "forall situation,"),
            ("PhysicalRedescriptionContext.SamePhysicalSituation", "context.represents second situation", "context.represents first situation"),
            ("PhysicalRedescriptionContext.InterpretationBridge", "context.reexpresses transformation first second ->", "True ->"),
            ("PhysicalRedescriptionContext.InterpretationBridge", "context.SamePhysicalSituation first second", "context.SamePhysicalSituation first first"),
        )]
        self.check_literal_definition_projection(projection, COVARIANCE,
            "tests/semantic_review/CheckCovarianceDefinitions.lean", mutations, "CovarianceDefinitionMutant")

    def test_covariance_decoding_result_requires_the_full_representation_premise(self) -> None:
        page = replace(SPACETIME_REDESCRIPTION_PAGE, module=COVARIANCE, directory=".",
            build_modules=(COVARIANCE,), contract="tests/semantic_review/CheckCovarianceResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[COVARIANCE + ".same_physical_situation_iff_equal_decoded_situations"],
            module_alias="CovarianceDecodingResultMutant")

    def test_spacetime_redescription_definitions_retain_actual_chart_maps(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/LightConePropagation.lean").read_text())
        projection = ("import " + COVARIANCE + "\nimport Mathlib.Tactic\nnoncomputable section\n"
            + "namespace " + LIGHT_CONE + "\n"
            + "\n".join(index.resolve(LIGHT_CONE + "." + name).visible for name in ("Event", "interval", "boost"))
            + "\nnamespace Redescription\nopen " + COVARIANCE + "\n"
            + "\n".join(index.resolve(SPACETIME_REDESCRIPTION + "." + name).visible
                for name in ("Description", "coordinates", "decodedEvent", "comparison", "intervalCovariance", "eventInterpretation"))
            + "\nend Redescription\nend " + LIGHT_CONE + "\n")
        mutations = [(SPACETIME_REDESCRIPTION + "." + name, old, new) for name, old, new in (
            ("coordinates", "(3 / 5)", "(-3 / 5)"),
            ("coordinates", "(5 / 4)", "(4 / 5)"),
            ("coordinates", "if chart then", "if !chart then"),
            ("decodedEvent", "(-3 / 5)", "(3 / 5)"),
            ("decodedEvent", "if description.chart then", "if !description.chart then"),
            ("comparison", "fun _ => True", "fun _ => False"),
            ("comparison", "first.chart = false", "first.chart = targetChart"),
            ("comparison", "second.chart = targetChart", "second.chart = false"),
            ("comparison", "second.coordinate = boost (3 / 5) (5 / 4) first.coordinate", "second.coordinate = first.coordinate"),
            ("intervalCovariance", "comparison targetChart", "comparison false"),
            ("intervalCovariance", "interval description.coordinate = squaredInterval", "interval description.coordinate = 0"),
            ("eventInterpretation", "comparison targetChart", "comparison false"),
            ("eventInterpretation", "coordinates description.chart event", "coordinates targetChart event"),
            ("eventInterpretation", "coordinates description.chart event", "description.coordinate"),
        )]
        self.check_literal_definition_projection(projection, COVARIANCE,
            SPACETIME_REDESCRIPTION_PAGE.definition_contract, mutations, "SpacetimeRedescriptionDefinitionMutant",
            contract_module=LIGHT_CONE)

    def test_spacetime_redescription_results_retain_passive_identity_and_active_failure(self) -> None:
        self.check_independent_contracts(SPACETIME_REDESCRIPTION_PAGE, include_primary=True,
            targets=[SPACETIME_REDESCRIPTION_PAGE.primary,
                SPACETIME_REDESCRIPTION + ".a_passive_boost_describes_the_same_event_with_different_coordinates"],
            module_alias="SpacetimeRedescriptionResultMutant")

    def test_spacetime_redescription_graph_exposes_interpretation_separately_from_covariance(self) -> None:
        report = extract_page(SPACETIME_REDESCRIPTION_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 11)
        self.assertEqual(len(SPACETIME_REDESCRIPTION_PAGE.exercises), 3)
        nodes = {node["name"]: node for node in report["nodes"]}
        description = SPACETIME_REDESCRIPTION + ".Description"
        self.assertEqual([field["name"] for field in nodes[description]["fields"]],
            [description + ".chart", description + ".coordinate"])
        readback = nodes[COVARIANCE + ".same_physical_situation_iff_equal_decoded_situations"]
        self.assertEqual([b["name"] for b in readback["statement"]["binders"] if b["hypothesis"]],
            ["representsExactly"])
        self.assertIn("decode description = situation", readback["type"])
        self.assertIn(COVARIANCE + ".same_physical_situation_iff_equal_decoded_situations",
            nodes[SPACETIME_REDESCRIPTION + ".same_event_iff_equal_decoded_coordinates"]["proofReferences"])
        active = next(root for root in report["roots"] if root["root"].endswith(
            "an_active_boost_preserves_the_future_interval_but_moves_the_event"))
        self.assertTrue({SPACETIME_REDESCRIPTION + ".comparison", SPACETIME_REDESCRIPTION + ".eventInterpretation",
            SPACETIME_REDESCRIPTION + ".intervalCovariance", LIGHT_CONE + ".boost", LIGHT_CONE + ".interval"}
            <= set(active["declarations"]))
        self.assertFalse(any(b["hypothesis"] for b in nodes[active["root"]]["statement"]["binders"]))
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        html = render(prepared, SPACETIME_REDESCRIPTION_PAGE)
        self.assertIn("not a full dynamical theory", html)
        self.assertIn("not a theorem or numerical example attributed to Minkowski", html)

    def test_gauge_value_definitions_retain_representation_and_orbit_scope(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Philosophy/SymmetryAndGauge.lean").read_text())
        projection = index.visible[:index.resolve(GAUGE_CORE + ".physical_value_at_iff_one_attained_value").start]
        projection += "\nend " + GAUGE_CORE + "\n"
        context = GAUGE_CORE + ".RepresentationContext"
        mutations = [(context + "." + name, old, new) for name, old, new in (
            ("RedundancyIdentifiesPhysicalState", "context.represents second physical", "context.represents first physical"),
            ("InvariantQuantity", "context.relatedByRedundancy first second →", "True →"),
            ("InvariantQuantity", "context.valueAt quantity second", "context.valueAt quantity first"),
            ("HasRepresentation", "∃ mathematical physical,", "∀ mathematical physical,"),
            ("HasRepresentativeAt", "∃ mathematical,", "∀ mathematical,"),
            ("RepresentativeValueAgreement", "context.represents second physical →", "True →"),
            ("RepresentativeValueAgreementAt", "context.represents second physical →", "True →"),
            ("ValueIsPhysical", "context.HasRepresentation ∧", "True ∧"),
            ("ValueIsPhysical", "context.RepresentativeValueAgreement quantity", "True"),
            ("ValueIsPhysicalAt", "context.HasRepresentativeAt physical ∧", "True ∧"),
            ("ValueIsPhysicalAt", "context.RepresentativeValueAgreementAt quantity physical", "True"),
            ("RepresentativesShareRedundancyOrbit", "context.represents first physical →", "True →"),
            ("RepresentativesShareRedundancyOrbitAt", "context.represents first physical →", "True →"),
            ("RepresentativesShareRedundancyOrbitAt", "context.relatedByRedundancy first second", "context.relatedByRedundancy first first"),
        )]
        self.check_literal_definition_projection(projection, GAUGE_CORE,
            "tests/semantic_review/CheckGaugeValueDefinitions.lean", mutations, "GaugeValueDefinitionMutant")

    def test_gauge_value_readback_retains_attainment_and_all_representatives(self) -> None:
        page = replace(GAUGE_CURRENT_PAGE, module=GAUGE_CORE, directory=".", build_modules=(GAUGE_CORE,),
            contract="tests/semantic_review/CheckGaugeValueResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[GAUGE_CORE + ".physical_value_at_iff_one_attained_value"], module_alias="GaugeValueResultMutant")

    def test_spatial_gauge_definitions_retain_actual_curl_and_current(self) -> None:
        source = ROOT / "tests/consumer/PhysicsLogicConsumer/CondensedMatter/SpatialScreening.lean"
        index = LeanSourceIndex(source.read_text())
        projection = ("import " + TRANSVERSE_RESPONSE + "\nimport " + GAUGE_CORE + "\n"
            + "open PhysicsLogic.Framework.SpatialCurrentResponse PhysicsLogic.Philosophy.SymmetryAndGauge\n"
            + "namespace " + SPATIAL_CONSUMER + "\nnoncomputable section\n"
            + "\n".join(index.resolve(SPATIAL_CONSUMER + "." + name).visible
                for name in ("kernel", "direction", "probe", "otherProbe"))
            + "\nnamespace GaugeValues\n"
            + "\n".join(index.resolve(GAUGE_VALUES + "." + name).visible
                for name in ("magneticAmplitude", "representation", "partialKernel"))
            + "\nend GaugeValues\nend\nend " + SPATIAL_CONSUMER + "\n")
        mutations = [(SPATIAL_CONSUMER + "." + name, old, new) for name, old, new in (
            ("kernel", "(-3 / 2 : Complex)", "(-2 / 2 : Complex)"),
            ("kernel", "0, 0, -5", "0, 0, -4"),
            ("direction", "![1, 1, 0]", "![1, 0, 0]"),
            ("probe", "-(1 + Complex.I)", "(1 + Complex.I)"),
            ("otherProbe", "2 * Complex.I", "3 * Complex.I"),
            ("GaugeValues.magneticAmplitude", "![Complex.I * potential 2", "![potential 2"),
            ("GaugeValues.magneticAmplitude", "-Complex.I * potential 2", "Complex.I * potential 2"),
            ("GaugeValues.magneticAmplitude", "potential 1 - potential 0", "potential 1 + potential 0"),
            ("GaugeValues.magneticAmplitude", "Complex.I * (potential 1 - potential 0)", "potential 1 - potential 0"),
            ("GaugeValues.representation", "magneticAmplitude potential = field", "magneticAmplitude potential = 0"),
            ("GaugeValues.representation", "∃ gaugeAmplitude : Complex,", "∀ gaugeAmplitude : Complex,"),
            ("GaugeValues.representation", "gaugeAmplitude • complexWavevector direction", "(0 : Complex) • complexWavevector direction"),
            ("GaugeValues.representation", "response.mulVec potential", "potential"),
            ("GaugeValues.partialKernel", "(-5 : Complex)", "(-4 : Complex)"),
        )]
        self.check_literal_definition_projection(projection, TRANSVERSE_RESPONSE,
            "tests/semantic_review/CheckSpatialGaugeDefinitions.lean", mutations,
            "SpatialGaugeDefinitionMutant", contract_module=SPATIAL_CONSUMER)

    def test_spatial_gauge_results_retain_nonempty_values_and_inverse_boundary(self) -> None:
        self.check_independent_contracts(GAUGE_CURRENT_PAGE, include_primary=False,
            targets=[GAUGE_VALUES + "." + name for name in (
                "every_transverse_field_has_one_attained_current",
                "a_longitudinal_field_has_no_representative_or_physical_current",
                "the_full_response_distinguishes_exactly_the_magnetic_fields",
                "a_gauge_independent_nonzero_response_need_not_distinguish_magnetic_fields")],
            module_alias="SpatialGaugeResultMutant")

    def test_gauge_current_graph_exposes_field_orbits_and_response_ambiguity(self) -> None:
        report = extract_page(GAUGE_CURRENT_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 14)
        self.assertEqual(len(GAUGE_CURRENT_PAGE.exercises), 3)
        nodes = {node["name"]: node for node in report["nodes"]}
        context = GAUGE_CORE + ".RepresentationContext"
        self.assertEqual([field["name"] for field in nodes[context]["fields"]],
            [context + "." + name for name in ("represents", "relatedByRedundancy", "valueAt")])
        self.assertIn("Complex.I", nodes[GAUGE_VALUES + ".magneticAmplitude"]["body"])
        for fragment in ("magneticAmplitude", "gaugeAmplitude", "complexWavevector", "Matrix.mulVec response potential"):
            self.assertIn(fragment, nodes[GAUGE_VALUES + ".representation"]["body"])
        result = nodes[GAUGE_CURRENT_PAGE.primary]
        self.assertEqual([b["name"] for b in result["statement"]["binders"] if b["hypothesis"]],
            ["ward", "transverse"])
        self.assertIn(GAUGE_CORE + ".physical_value_at_iff_one_attained_value", result["proofReferences"])
        self.assertIn("∃ current", result["type"])
        self.assertIn("∀ (potential", result["type"])
        ambiguity = nodes[GAUGE_VALUES + ".a_gauge_independent_nonzero_response_need_not_distinguish_magnetic_fields"]
        self.assertFalse(any(b["hypothesis"] for b in ambiguity["statement"]["binders"]))
        self.assertIn("Matrix.mulVec partialKernel otherProbe ≠ 0", " ".join(ambiguity["type"].split()))
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        html = render(prepared, GAUGE_CURRENT_PAGE)
        self.assertIn("negative-wavevector reality condition", html)
        self.assertIn("not formulas or material predictions attributed to Nambu", html)

    def test_hubble_calibration_graph_separates_radial_fit_and_source_interpretation(self) -> None:
        report = extract_page(HUBBLE_CALIBRATION_PAGE)
        validate_report(report)
        self.assertEqual(report["displayOpenNamespaces"], list(HUBBLE_CALIBRATION_PAGE.display_open_namespaces))
        self.assertEqual(len(report["roots"]), 34)
        self.assertEqual(len(HUBBLE_CALIBRATION_PAGE.exercises), 9)
        nodes = {node["name"]: node for node in report["nodes"]}
        for name, fields in [(HUBBLE_CALIBRATION + ".Data", ["distance", "observedVelocity", "rightAscension", "declination", "solar", "coefficient"]),
                             (HUBBLE + ".SolarReflexReadout", ["x", "y", "z"]),
                             (HUBBLE_RADIAL, ["observed", "solarReflex", "distanceEffect"]),
                             (NEBULAR_DATA, ["distance", "observedVelocity", "solarReflex", "coefficient"])]:
            self.assertEqual([field["name"] for field in nodes[name]["fields"]], [name + "." + field for field in fields])
        self.assertNotIn(HUBBLE + ".NebularRelationFramework", report["roots"][0]["declarations"])
        self.assertIn(HUBBLE + ".NebularRelationFramework", report["roots"][-1]["declarations"])
        bound = nodes[HUBBLE_CALIBRATION + ".a_subdistance_anchor_error_bounds_the_calibrated_coefficient"]
        self.assertEqual([b["name"] for b in bound["statement"]["binders"] if b["hypothesis"]],
            ["coefficientNonnegative", "distancePositive", "resolved", "anchor"])
        self.assertIn("error < data.distance object", bound["type"])
        joint = nodes[HUBBLE_CALIBRATION + ".an_antipodal_pair_with_bounded_residuals_bounds_the_coefficient"]
        self.assertEqual([b["name"] for b in joint["statement"]["binders"] if b["hypothesis"]],
            ["rightAscension", "declination", "distanceSum", "firstResidual", "secondResidual"])
        self.assertIn("errorFirst + errorSecond", joint["type"])
        ambiguity = nodes[HUBBLE_CALIBRATION + ".an_exact_distance_scale_does_not_remove_a_joint_solar_coefficient_degeneracy"]
        self.assertEqual([b["name"] for b in ambiguity["statement"]["binders"] if b["hypothesis"]],
            ["fit", "positiveShift", "distanceFollowsProjection"])
        self.assertIn("Real.cos", ambiguity["type"])
        self.assertIn("alternative.distance = data.distance", ambiguity["type"])
        self.assertIn("tests/semantic_review/CheckHubbleJointInference.lean", source_snapshot(ROOT))
        self.assertNotIn("import PhysicsLogic.Papers", (ROOT / "tests/consumer/PhysicsLogicConsumer/NebularCalibration.lean").read_text())
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        html = render(prepared, HUBBLE_CALIBRATION_PAGE)
        self.assertIn("not a refit of the historical catalog", html)
        self.assertIn("not quoted probable errors", html)
        evidence = "PhysicsLogic.Philosophy.Evidence.ModelEvidenceContext"
        self.assertEqual([field["name"] for field in nodes[evidence]["fields"]],
            [evidence + "." + name for name in ("accessible", "obtains", "supportsModel")])
        law = nodes[evidence + ".SupportAgreementLaw"]["body"]
        self.assertIn("context.accessible", law)
        self.assertIn("context.obtains", law)
        self.assertIn("context.supportsModel", law)
        diagnostic = NEBULAR_CONSUMER + ".EvidenceComparison"
        body = nodes[diagnostic + ".evidence"]["body"]
        for fragment in ("100", "10", "anchorObtained = true", "distance = 1", "0 < scale", "≤ 3", "data.solarReflex"):
            self.assertIn(fragment, " ".join(body.split()))
        before = nodes[diagnostic + ".radial_records_underdetermine_the_two_positive_scales"]
        after = nodes[diagnostic + ".the_library_excludes_underdetermination_after_the_anchor_is_obtained"]
        self.assertIn("1 2 false", before["type"])
        self.assertIn("1 2 true", after["type"])
        self.assertIn("evidence.EmpiricallyUnderdetermined", before["type"])
        self.assertNotIn(diagnostic, before["type"])
        self.assertIn(diagnostic + ".evidence", before["explicitType"])
        self.assertFalse(any(b["hypothesis"] for b in before["statement"]["binders"]))
        self.assertFalse(any(b["hypothesis"] for b in after["statement"]["binders"]))

    def test_evidence_definitions_retain_obtainment_and_shared_support(self) -> None:
        module = "PhysicsLogic.Philosophy.Evidence"
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Philosophy/Evidence.lean").read_text())
        projection = index.visible[:index.resolve(module + ".shared_support_iff_two_obtained_supports").start] + "\nend " + module + "\n"
        context = module + ".ModelEvidenceContext"
        mutations = [(context + "." + name, old, new) for name, old, new in (
            ("SupportsModel", "context.accessible evidence regime", "True"),
            ("SupportsModel", "context.obtains evidence regime", "True"),
            ("SupportsModel", "context.supportsModel evidence model regime", "True"),
            ("ObtainedEvidenceExistsAt", "exists evidence,", "forall evidence,"),
            ("ObtainedEvidenceExistsAt", "context.obtains evidence regime", "True"),
            ("SharedSupportingEvidenceExistsAt", "exists evidence,", "forall evidence,"),
            ("SharedSupportingEvidenceExistsAt", "context.accessible evidence regime", "True"),
            ("SharedSupportingEvidenceExistsAt", "context.obtains evidence regime", "True"),
            ("SharedSupportingEvidenceExistsAt", "context.supportsModel evidence right regime", "context.supportsModel evidence left regime"),
            ("SupportAgreementLaw", "context.accessible evidence regime ->", "True ->"),
            ("SupportAgreementLaw", "context.obtains evidence regime ->", "True ->"),
            ("SupportAgreementLaw", "<->", "->"),
            ("EmpiricallyUnderdetermined", "left ≠ right", "True"),
            ("EmpiricallyUnderdetermined", "context.SharedSupportingEvidenceExistsAt left right regime", "True"),
            ("EmpiricallyUnderdetermined", "context.SupportAgreementLaw left right regime", "True"),
            ("Discriminates", "Not (context.SupportsModel evidence right regime)", "True"),
            ("Discriminates", "Not (context.SupportsModel evidence left regime)", "True"),
        )]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckEvidenceSupportDefinitions.lean", mutations, "EvidenceSupportDefinitionMutant")

    def test_evidence_readbacks_preserve_full_support_and_scope(self) -> None:
        module = "PhysicsLogic.Philosophy.Evidence"
        page = replace(HUBBLE_CALIBRATION_PAGE, module=module, directory=".", build_modules=(module,),
            contract="tests/semantic_review/CheckEvidenceSupportResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[module + ".shared_support_iff_two_obtained_supports",
                     module + ".empirical_underdetermination_iff_explicit_obtained_support"],
            module_alias="EvidenceSupportResultMutant")

    def test_calibration_evidence_definitions_retain_actual_records_and_tests(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/NebularCalibration.lean").read_text())
        diagnostic = NEBULAR_CONSUMER + ".EvidenceComparison"
        projection = (index.visible[:index.resolve(NEBULAR_CONSUMER + ".the_selected_data_have_positive_distances").start]
            + "\nnamespace EvidenceComparison\nopen PhysicsLogic.Philosophy.Evidence\n"
            + index.resolve(diagnostic + ".Record").visible + "\n"
            + index.resolve(diagnostic + ".evidence").visible
            + "\nend EvidenceComparison\nend " + NEBULAR_CONSUMER + "\nend\n")
        mutations = [(diagnostic + ".evidence", old, new) for old, new in (
            ("|observation.2| ≤ 100", "|observation.2| ≤ 10"),
            ("0 < distance ∧ distance ≤ 10", "0 ≤ distance ∧ distance ≤ 10"),
            ("distance ≤ 10", "distance ≤ 5"),
            ("observation.2 = data.observedVelocity observation.1", "observation.2 = data.solarReflex observation.1"),
            ("anchorObtained = true", "anchorObtained = false"),
            ("distance = 1", "distance = 2"),
            ("0 < scale", "0 ≤ scale"),
            ("| ≤ 3", "| ≤ 4"),
            ("observation.2 - data.solarReflex", "observation.2 + data.solarReflex"),
            (".coefficient *", ".coefficient +"),
            (".distance 0 = distance", ".distance 1 = distance"),
        )]
        self.check_literal_definition_projection(projection, "PhysicsLogic.Framework.NebularDistanceVelocityCalibration",
            "tests/semantic_review/CheckCalibrationEvidenceDefinitions.lean", mutations,
            "CalibrationEvidenceDefinitionMutant", contract_module=NEBULAR_CONSUMER)

    def test_calibration_evidence_results_retain_obtainment_boundary(self) -> None:
        diagnostic = NEBULAR_CONSUMER + ".EvidenceComparison"
        page = replace(HUBBLE_CALIBRATION_PAGE, contract="tests/semantic_review/CheckCalibrationEvidenceResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[diagnostic + "." + name for name in (
                "radial_records_underdetermine_the_two_positive_scales",
                "an_accessible_unobtained_anchor_is_not_discriminating_evidence",
                "the_library_excludes_underdetermination_after_the_anchor_is_obtained",
                "changing_obtainment_preserves_support_and_access_relations")],
            module_alias="CalibrationEvidenceResultMutant")

    def test_coarse_graining_core_definitions_reject_changed_prediction_and_closure_meaning(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Framework/CoarseGrainedScaling.lean").read_text())
        projection = ("import Mathlib.MeasureTheory.Integral.Bochner.Basic\n"
            "import Mathlib.MeasureTheory.Measure.Typeclasses.Probability\n"
            "set_option autoImplicit false\nnamespace PhysicsLogic.Framework.StatisticalCoarseGraining\n"
            "open MeasureTheory\nuniverse uStatMicro uStatRetained uStatFurther uStatParameter\n"
            + index.resolve(COARSE_DATA).visible + "\nnamespace Data\n"
            "variable {Micro : Type uStatMicro} {Retained : Type uStatRetained}\n"
            "  {Further : Type uStatFurther} {Parameter : Type uStatParameter}\n"
            "  [MeasurableSpace Micro] [MeasurableSpace Retained] [MeasurableSpace Further]\n"
            + "\n".join(index.resolve(COARSE_DATA + "." + name).visible for name in
                ("retainedLaw", "RetainedObservableAt", "ClosedInModelFamilyAt", "NonvacuousRetainedPredictionAt", "followedBy"))
            + "\nend Data\nend PhysicsLogic.Framework.StatisticalCoarseGraining\n")
        mutations = [
            ("retainedLaw", "data.microscopicLaw.map data.retain", "0"),
            ("RetainedObservableAt", "Measurable observable ∧", "True ∧"),
            ("RetainedObservableAt", "microscopic = observable ∘ data.retain", "True"),
            ("RetainedObservableAt", "∃ observable", "∀ observable"),
            ("ClosedInModelFamilyAt", "∃ parameter", "∀ parameter"),
            ("ClosedInModelFamilyAt", "∃ parameter, family parameter = data.retainedLaw", "∃ parameter : Parameter, True"),
            ("NonvacuousRetainedPredictionAt", "IsProbabilityMeasure data.microscopicLaw", "True"),
            ("NonvacuousRetainedPredictionAt", "Measurable data.retain", "True"),
            ("NonvacuousRetainedPredictionAt", "Measurable observable", "True"),
            ("NonvacuousRetainedPredictionAt", "IsProbabilityMeasure (data.retainedLaw.map observable)", "True"),
            ("NonvacuousRetainedPredictionAt", "data.retainedLaw.map observable = data.microscopicLaw.map (observable ∘ data.retain)", "True"),
            ("followedBy", "microscopicLaw := data.microscopicLaw", "microscopicLaw := 0"),
        ]
        self.check_literal_definition_projection(projection, COARSE_FRAMEWORK,
            "tests/semantic_review/CheckCoarseGrainingDefinitions.lean",
            [(COARSE_DATA + "." + name, old, new) for name, old, new in mutations], "CoarseCoreDefinitionMutant")

    def test_coarse_graining_consumer_definitions_reject_changed_spin_laws_and_maps(self) -> None:
        source = (ROOT / "tests/consumer/PhysicsLogicConsumer/CoarseGraining.lean").read_text()
        index = LeanSourceIndex(source)
        names = ["Outer", "Micro", "spin", "coordinate", "magnetization", "fourSpin", "star",
                 "reducedWeight", "reducedProbability", "reducedEnergy", "reducedWeightFormula",
                 "pairwiseEnergy", "IsPairwiseEnergy", "fourSpinCoefficient", "reduction", "nullHiddenControl",
                 "doubledMagnetization", "PairwiseModel", "PairwiseModel.canonical", "pairwiseLawFamily"]
        markov = ["transition", "ferromagneticPairEnergy", "antiferromagneticPairEnergy", "iteratedTransition", "correlation", "blockTwo", "conditionalMiddleProbability"]
        projection = (source[:index.resolve(COARSE_CONSUMER + ".Outer").start]
            + "\n".join(index.resolve(COARSE_CONSUMER + "." + name).visible for name in names)
            + "\nnamespace MarkovDecimation\nopen PhysicsLogic.Framework.ObservableScaleTransport\n"
            + "\n".join(index.resolve(COARSE_DECIMATION + "." + name).visible for name in markov)
            + "\nnamespace LimitingRegime\nopen Filter PhysicsLogic.Paradigm.OrderedLimits\n"
            + "\n".join(index.resolve(COARSE_LIMIT + "." + name).visible
                for name in ("alignmentApproach", "limitFamily"))
            + "\nend LimitingRegime\n"
            + "\nend MarkovDecimation\nend " + COARSE_CONSUMER + "\n")
        mutations = [
            ("spin", "then 1 else -1", "then 1 else 0"),
            ("coordinate", "spin configuration.2.2.2", "spin configuration.2.2.1"),
            ("magnetization", "∑ site", "∏ site"),
            ("fourSpin", "∏ site", "∑ site"),
            ("star", "beta := 1", "beta := 2"),
            ("star", "-(Real.log 2 / 2)", "(Real.log 2 / 2)"),
            ("star", "spin configuration.1", "spin configuration.2.1"),
            ("reducedWeight", "∑ hidden, star.boltzmannWeight (hidden, configuration)", "star.boltzmannWeight (true, configuration)"),
            ("reducedProbability", "∑ hidden, star.probability (hidden, configuration)", "star.probability (true, configuration)"),
            ("reducedEnergy", "-Real.log", "Real.log"),
            ("reducedWeightFormula", "17 / 4", "17 / 5"),
            ("reducedWeightFormula", "5 / 2", "5 / 3"),
            ("reducedWeightFormula", "else 2", "else 3"),
            ("reducedWeightFormula", "configuration.1 = configuration.2.1 ∧", "configuration.1 = configuration.2.1 ∨"),
            ("pairwiseEnergy", "coordinate configuration right", "coordinate configuration left"),
            ("IsPairwiseEnergy", "∃ constant field coupling", "∀ constant field coupling"),
            ("fourSpinCoefficient", "/ 16", "/ 8"),
            ("fourSpinCoefficient", "fourSpin configuration", "magnetization configuration"),
            ("reduction", "retain := Prod.snd", "retain := fun configuration => (configuration.1, configuration.2.2)"),
            ("nullHiddenControl", "Measure.dirac true", "Measure.dirac false"),
            ("doubledMagnetization", "mulLeft₀ 2", "mulLeft₀ 3"),
            ("PairwiseModel.canonical", "beta := 1", "beta := 2"),
            ("pairwiseLawFamily", "model.canonical.law", "0"),
            ("MarkovDecimation.transition", "/ 2", "/ 3"),
            ("MarkovDecimation.transition", "spin target", "spin source"),
            ("MarkovDecimation.ferromagneticPairEnergy", "source = target", "source ≠ target"),
            ("MarkovDecimation.antiferromagneticPairEnergy", "Real.log 3", "Real.log 2"),
            ("MarkovDecimation.iteratedTransition", "then 1 else 0", "then 0 else 1"),
            ("MarkovDecimation.iteratedTransition", "transition bond middle target", "transition bond source target"),
            ("MarkovDecimation.correlation", "(1 / 2 : Real)", "(1 / 3 : Real)"),
            ("MarkovDecimation.blockTwo", "2 * retainedDistance", "4 * retainedDistance"),
            ("MarkovDecimation.blockTwo", "distance / 2", "distance / 4"),
            ("MarkovDecimation.blockTwo", "prefactor := 1", "prefactor := 2"),
            ("MarkovDecimation.conditionalMiddleProbability", "transition bond middle target", "transition bond source target"),
            ("MarkovDecimation.conditionalMiddleProbability", "transition bond source middle", "transition (bond ^ 2) source middle"),
            ("MarkovDecimation.conditionalMiddleProbability", "transition (bond ^ 2) source target", "transition bond source target"),
            ("MarkovDecimation.conditionalMiddleProbability", "transition (bond ^ 2) source target", "transition (bond ^ 4) source target"),
            ("MarkovDecimation.conditionalMiddleProbability", "transition (bond ^ 2) source target", "1"),
            ("MarkovDecimation.conditionalMiddleProbability", "/\n    transition", "*\n    transition"),
            ("MarkovDecimation.LimitingRegime.alignmentApproach", "(index + 1)", "index"),
            ("MarkovDecimation.LimitingRegime.alignmentApproach", "1 / 2", "1 / 3"),
            ("MarkovDecimation.LimitingRegime.limitFamily", "2 ^ steps", "steps"),
            ("MarkovDecimation.LimitingRegime.limitFamily", "alignmentApproach index", "alignmentApproach steps"),
            ("MarkovDecimation.LimitingRegime.limitFamily", "firstApproach := atTop", "firstApproach := pure 0"),
            ("MarkovDecimation.LimitingRegime.limitFamily", "secondApproach := atTop", "secondApproach := pure 0"),
        ]
        self.check_literal_definition_projection(projection, COARSE_FRAMEWORK,
            "tests/semantic_review/CheckCoarseGrainingConsumerDefinitions.lean",
            [(COARSE_CONSUMER + "." + name, old, new) for name, old, new in mutations],
            "CoarseConsumerDefinitionMutant", contract_module=COARSE_CONSUMER)

    def test_coarse_graining_core_results_reject_weakened_input_and_recovery_claims(self) -> None:
        page = replace(COARSE_REVIEW_PAGE, module=COARSE_FRAMEWORK, directory=".",
            contract="tests/semantic_review/CheckCoarseGrainingCoreResults.lean")
        self.check_independent_contracts(page, include_primary=False, targets=[
            COARSE_DATA + ".nonvacuous_retained_predictions_iff_normalized_measurable_projection",
            COARSE_DATA + ".non_null_fiber_values_obstruct_almost_sure_observable_reconstruction",
        ], module_alias="CoarseCoreResultMutant")

    def test_coarse_graining_consumer_results_reject_weakened_physical_distinctions(self) -> None:
        targets = ["computed_coarse_graining_preserves_predictions_but_not_pairwise_model_closure",
                   "the_library_matches_the_computed_microscopic_pair_mean",
                   "the_star_energy_contains_only_hidden_outer_pair_interactions",
                   "positive_probability_hidden_spins_cannot_be_reconstructed_almost_surely",
                   "a_null_fiber_disagreement_blocks_only_pointwise_recovery",
                   "preserved_reexpressed_laws_do_not_fix_unreexpressed_observable_values",
                   "MarkovDecimation.the_first_even_separation_need_not_survive_a_second_decimation",
                   "MarkovDecimation.equal_decimated_Ising_laws_do_not_reconstruct_the_nearest_neighbor_correlation"]
        self.check_independent_contracts(COARSE_REVIEW_PAGE, include_primary=False,
            targets=[COARSE_CONSUMER + "." + name for name in targets], module_alias="CoarseConsumerResultMutant")

    def test_coarse_graining_graph_exposes_laws_closure_and_information_scope(self) -> None:
        report = extract_page(COARSE_REVIEW_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 31)
        self.assertEqual(len(COARSE_REVIEW_PAGE.exercises), 10)
        nodes = {node["name"]: node for node in report["nodes"]}
        for name, fields in [(COARSE_DATA, ["microscopicLaw", "retain"]),
                             ("PhysicsLogic.Framework.FiniteCanonicalData", ["beta", "energy"]),
                             (COARSE_CONSUMER + ".PairwiseModel", ["constant", "field", "coupling"]),
                             ("PhysicsLogic.Framework.ObservableScaleTransport.Data", ["domain", "argument", "prefactor"])]:
            self.assertEqual([field["name"] for field in nodes[name]["fields"]], [name + "." + field for field in fields])
        recovery = nodes[COARSE_DATA + ".non_null_fiber_values_obstruct_almost_sure_observable_reconstruction"]
        self.assertEqual([binder["name"] for binder in recovery["statement"]["binders"] if binder["hypothesis"]],
            ["leftNonNull", "rightNonNull", "sameRetainedState", "differentValues"])
        self.assertIn("=ᵐ", recovery["type"])
        stochastic = nodes[COARSE_DECIMATION + ".the_actual_spin_transition_is_stochastic"]
        self.assertEqual([binder["name"] for binder in stochastic["statement"]["binders"] if binder["hypothesis"]],
            ["lower", "upper"])
        for name in ["conditioning_on_supported_endpoints_gives_a_probability_distribution",
                     "the_conditional_model_restores_all_three_spin_predictions"]:
            self.assertEqual([binder["name"] for binder in nodes[COARSE_DECIMATION + "." + name]["statement"]["binders"]
                              if binder["hypothesis"]], ["lower", "upper", "supported"])
        self.assertIn("transition (bond ^ 2)", nodes[COARSE_DECIMATION + ".conditionalMiddleProbability"]["body"])
        conditional_scope = next(item for item in report["roots"] if item["root"] ==
            COARSE_DECIMATION + ".conditional_prediction_does_not_recover_the_actual_eliminated_spin")
        self.assertIn(COARSE_DECIMATION + ".transition", conditional_scope["declarations"])
        self.assertIn(COARSE_DECIMATION + ".conditionalMiddleProbability", conditional_scope["declarations"])
        uniform = nodes[COARSE_LIMIT + ".a_fixed_bond_margin_supplies_a_uniform_decimation_cutoff"]
        uniform_hypotheses = [binder for binder in uniform["statement"]["binders"] if binder["hypothesis"]]
        self.assertEqual(len(uniform_hypotheses), 3)
        self.assertEqual([binder["name"] for binder in uniform_hypotheses[:2]],
            ["nonnegative", "belowOne"])
        self.assertEqual(uniform_hypotheses[2]["type"], "epsilon > 0")
        self.assertIn("|bond| ≤ radius", uniform["type"])
        self.assertIn("cutoff ≤ steps", uniform["type"])
        weights = nodes[COARSE_LIMIT + ".strict_bonds_are_normalized_Ising_transition_weights"]
        weight_entries = weights["localStatementContext"]["entries"]
        self.assertEqual([entry["name"] for entry in weight_entries], ["bond", "strict", "energy"])
        self.assertEqual([entry["defined"] for entry in weight_entries], [False, False, True])
        self.assertEqual(weight_entries[2]["valueReferences"]["binders"], [0])
        limit_scope = next(item for item in report["roots"] if item["root"] ==
            COARSE_LIMIT + ".the_library_excludes_interchanging_decimation_and_alignment")
        self.assertIn(COARSE_LIMIT + ".limitFamily", limit_scope["declarations"])
        self.assertIn("PhysicsLogic.Paradigm.OrderedLimits.ObservableLimitFamily.actual_noncommutation_excludes_commutation",
            limit_scope["proofDeclarations"])
        self.assertIn(COARSE_CONSUMER + ".pairwiseLawFamily", report["roots"][0]["declarations"])
        self.assertNotIn("PhysicsLogic.Framework.CoarseGrainedScalingContext", report["roots"][0]["declarations"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        html = render(prepared, COARSE_REVIEW_PAGE)
        self.assertIn("not Kadanoff&#x27;s critical lattice", html)
        self.assertIn("not conditional probability prediction", html)
        self.assertIn("not the impossibility of a spin-relabeling equivalence", html)

    def test_conditional_decimation_rejects_weakened_reconstruction_and_recovery_claims(self) -> None:
        page = replace(COARSE_REVIEW_PAGE, contract="tests/semantic_review/CheckConditionalDecimation.lean")
        self.check_independent_contracts(page, include_primary=False, targets=[
            COARSE_DECIMATION + ".the_conditional_model_restores_all_three_spin_predictions",
            COARSE_DECIMATION + ".equal_decimated_laws_do_not_identify_the_conditional_model",
            COARSE_DECIMATION + ".conditional_prediction_does_not_recover_the_actual_eliminated_spin",
            COARSE_DECIMATION + ".zero_mass_endpoints_do_not_define_a_normalized_conditional_law",
        ], module_alias="ConditionalDecimationResultMutant")

    def test_decimation_limits_reject_weakened_normalization_uniformity_and_order_claims(self) -> None:
        page = replace(COARSE_REVIEW_PAGE, contract="tests/semantic_review/CheckDecimationLimits.lean")
        self.check_independent_contracts(page, include_primary=False, targets=[
            COARSE_LIMIT + ".strict_bonds_are_normalized_Ising_transition_weights",
            COARSE_LIMIT + ".a_fixed_bond_margin_supplies_a_uniform_decimation_cutoff",
            COARSE_LIMIT + ".no_uniform_cutoff_exists_over_all_strict_bonds",
            COARSE_LIMIT + ".the_library_excludes_interchanging_decimation_and_alignment",
        ], module_alias="DecimationLimitResultMutant")

    def test_onsager_definitions_reject_changed_variation_force_or_boundary_meaning(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/Onsager1931.lean").read_text()
        index = LeanSourceIndex(source)
        data = ONSAGER_FUNCTIONAL + ".Data"
        control = ONSAGER_FUNCTIONAL + ".Countermodels"
        projection = (index.visible[:index.resolve(data + ".the_finite_pairing_retains_the_resistance_and_temperature").start]
            + "\nend Data\nnamespace Countermodels\n"
            + "\n".join(index.resolve(control + "." + name).visible
                for name in ["reciprocal", "physical", "skew", "skewPhysical", "degenerate", "degeneratePhysical"])
            + "\nend Countermodels\nend DissipationFunctional\n"
            + index.visible[index.resolve(ONSAGER + ".HeatPosition").start:
                index.resolve(ONSAGER_SPATIAL + ".the_inverse_temperature_gradient_has_its_actual_derivative").start]
            + "\nend HeatDissipationReadout\nend\nend " + ONSAGER + "\n")
        mutations = [
            (data + ".ReciprocalAt", "data.resistancePairing second first", "data.resistancePairing first second"),
            (data + ".dissipation", "/ 2", "/ 1"),
            (data + ".functional", "- data.dissipation flow", "+ data.dissipation flow"),
            (data + ".NonnegativeDissipationAt", "0 ≤", "0 <"),
            (data + ".StrictDissipationAt", "0 <", "0 ≤"),
            (data + ".ConstitutiveAt", "data.resistancePairing variation physical", "data.resistancePairing physical variation"),
            (data + ".MaximumAt", "≤", "≥"),
            (data + ".UniqueMaximumAt", "data.functional trial <", "data.functional trial ≤"),
            (data + ".NonvacuousDissipationMaximumAt", "data.UniqueMaximumAt physical", "True"),
            (data + ".ofResistance", "resistancePairing := temperature⁻¹", "resistancePairing := temperature"),
            (data + ".ofResistance", "entropySupply := temperature⁻¹", "entropySupply := temperature"),
            (control + ".reciprocal", "ofResistance 2", "ofResistance 1"),
            (control + ".reciprocal", "!![2, 1; 1, 2]", "!![2, 0; 0, 2]"),
            (control + ".reciprocal", "![4, 5]", "![4, 4]"),
            (control + ".physical", "![1, 2]", "![2, 1]"),
            (control + ".skew", "!![1, 1; -1, 1]", "!![1, 1; 1, 1]"),
            (control + ".skew", "![1, -1]", "![1, 1]"),
            (control + ".skewPhysical", "![1, 0]", "![0, 1]"),
            (control + ".degenerate", "!![2, 0; 0, 0]", "!![2, 0; 0, 2]"),
            (control + ".degenerate", "![2, 0]", "![2, 1]"),
            (control + ".degeneratePhysical", "![1, 0]", "![0, 1]"),
            (ONSAGER_SPATIAL + ".inverseTemperatureGradientAt", ")⁻¹) 0", ")) 0"),
            (ONSAGER_SPATIAL + ".inverseTemperatureGradientAt", "Pi.single axis (1 : Real)", "Pi.single axis (2 : Real)"),
            (ONSAGER_SPATIAL + ".divergenceAt", "HeatPosition)) axis", "HeatPosition)) 0"),
            (ONSAGER_SPATIAL + ".normalFluxAt", "readout.outwardNormalAt position axis", "-readout.outwardNormalAt position axis"),
            (ONSAGER_SPATIAL + ".systemEntropyRate", "-readout.divergenceAt", "readout.divergenceAt"),
            (ONSAGER_SPATIAL + ".systemEntropyRate", "∂readout.volumeMeasure", "∂readout.boundaryMeasure"),
            (ONSAGER_SPATIAL + ".boundaryEntropyRate", "∂readout.boundaryMeasure", "∂readout.volumeMeasure"),
            (ONSAGER_SPATIAL + ".resistancePairingDensityAt",
             "readout.resistanceValueAt position firstAxis secondAxis", "readout.resistanceValueAt position secondAxis firstAxis"),
            (ONSAGER_SPATIAL + ".resistancePairingDensityAt",
             "/ readout.temperatureValueAt position", "/ (readout.temperatureValueAt position) ^ 2"),
            (ONSAGER_SPATIAL + ".entropySupplyDensityAt",
             "readout.inverseTemperatureGradientAt position axis", "-readout.inverseTemperatureGradientAt position axis"),
            (ONSAGER_SPATIAL + ".PositiveTemperatureAt", "0 <", "0 ≤"),
            (ONSAGER_SPATIAL + ".DifferentiabilityDomainAt",
             "DifferentiableAt Real (fun step : Real =>\n      readout.temperatureValueAt (position + step • (Pi.single axis (1 : Real) : HeatPosition))) 0",
             "True"),
            (ONSAGER_SPATIAL + ".IntegralDomainAt",
             "Integrable (readout.entropySupplyDensityAt flow) readout.volumeMeasure", "True"),
            (ONSAGER_SPATIAL + ".InverseConductivityAt",
             "readout.resistanceValueAt position * readout.conductivityValueAt position = 1", "True"),
            (ONSAGER_SPATIAL + ".ReciprocalConductivityAt", ").transpose =", ") ="),
            (ONSAGER_SPATIAL + ".ReciprocalResistanceAt", ").transpose =", ") ="),
            (ONSAGER_SPATIAL + ".PairingIntegralCalculationAt", "∂readout.volumeMeasure", "∂readout.boundaryMeasure"),
            (ONSAGER_SPATIAL + ".EntropyIntegralCalculationAt", "∂readout.volumeMeasure", "∂readout.boundaryMeasure"),
            (ONSAGER_SPATIAL + ".GreenEntropyBalanceAt", "+ readout.boundaryEntropyRate", "- readout.boundaryEntropyRate"),
            (ONSAGER_SPATIAL + ".PointwiseConstitutiveAt",
             "/ readout.temperatureValueAt position", "/ (readout.temperatureValueAt position) ^ 2"),
            (ONSAGER_SPATIAL + ".IsolatedAt", "∂readout.boundaryMeasure", "∂readout.volumeMeasure"),
            (ONSAGER_SPATIAL + ".StationaryAt", "∂readout.volumeMeasure", "∂readout.boundaryMeasure"),
            (ONSAGER_SPATIAL + ".PrescribedNormalFluxAt", "[readout.boundaryMeasure]", "[readout.volumeMeasure]"),
            (ONSAGER_SPATIAL + ".CompatibleNormalFluxAt", "= 0", "= 1"),
            (ONSAGER_SPATIAL + ".StationaryPowerConstraintAt",
             "2 * readout.functionalData.dissipation flow", "1 * readout.functionalData.dissipation flow"),
        ]
        self.check_literal_definition_projection(projection, ONSAGER,
            "tests/semantic_review/CheckOnsagerVariationalDefinitions.lean", mutations, "OnsagerVariationDefinitionMutant")

    def test_onsager_results_reject_weakened_normalization_and_counterexamples(self) -> None:
        control = ONSAGER_FUNCTIONAL + ".Countermodels"
        self.check_independent_contracts(ONSAGER_VARIATION_PAGE, include_primary=False, targets=[
            ONSAGER_SPATIAL + ".the_constitutive_relation_uses_onsagers_normalized_temperature_force",
            control + ".a_positive_dissipating_physical_flow_need_not_have_a_unique_maximum",
            control + ".positive_dissipation_and_a_constitutive_flow_do_not_supply_a_variational_maximum",
            control + ".replacing_the_linear_entropy_supply_by_twice_dissipation_changes_the_extremum",
            control + ".the_variational_maximum_is_not_an_unconstrained_entropy_maximum",
        ], module_alias="OnsagerVariationResultMutant")

    def test_onsager_graph_exposes_actual_functionals_and_trial_restrictions(self) -> None:
        report = extract_page(ONSAGER_VARIATION_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 16)
        self.assertEqual(len(ONSAGER_VARIATION_PAGE.exercises), 6)
        nodes = {node["name"]: node for node in report["nodes"]}
        data = ONSAGER_FUNCTIONAL + ".Data"
        self.assertEqual([field["name"] for field in nodes[data]["fields"]],
            [data + ".resistancePairing", data + ".entropySupply"])
        self.assertEqual([field["name"] for field in nodes[ONSAGER_SPATIAL]["fields"]],
            [ONSAGER_SPATIAL + "." + name for name in ["functionalData", "volumeMeasure", "boundaryMeasure",
                "temperatureValueAt", "conductivityValueAt", "resistanceValueAt", "flowValueAt", "outwardNormalAt"]])
        primary = nodes[ONSAGER_VARIATION_PAGE.primary]
        self.assertEqual([b["name"] for b in primary["statement"]["binders"] if b["hypothesis"]],
            ["reciprocal", "strict", "active", "constitutive"])
        normalized = nodes[ONSAGER_SPATIAL + ".the_constitutive_relation_uses_onsagers_normalized_temperature_force"]
        self.assertEqual([b["name"] for b in normalized["statement"]["binders"] if b["hypothesis"]],
            ["positive", "regular"])
        self.assertIn("↔", normalized["type"])
        inverse = nodes[ONSAGER_SPATIAL + ".inverse_reciprocal_conductivity_has_reciprocal_resistance"]
        self.assertEqual([b["name"] for b in inverse["statement"]["binders"] if b["hypothesis"]],
            ["inverse", "reciprocal"])
        boundary = nodes[ONSAGER_SPATIAL + ".prescribed_normal_flux_gives_least_dissipation_among_stationary_trials"]
        self.assertEqual([b["name"] for b in boundary["statement"]["binders"] if b["hypothesis"]],
            ["balance", "physicalStationary", "physicalBoundary", "maximum", "trialStationary", "trialBoundary"])
        meanings = set(report["roots"][0]["declarations"])
        self.assertTrue({data + ".functional", data + ".dissipation", data + ".ConstitutiveAt",
            data + ".StrictDissipationAt", data + ".MaximumAt", data + ".UniqueMaximumAt"} <= meanings)
        self.assertNotIn(ONSAGER + ".Framework", meanings)
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        html = render(prepared, ONSAGER_VARIATION_PAGE)
        self.assertIn("not a derivation of microscopic reversibility", html)
        self.assertIn("not source measurements or complete continuum realizations", html)

    def test_boundary_field_definitions_reject_changed_operators_and_missing_balances(self) -> None:
        source = (ROOT / "PhysicsLogic/Framework/ThinViscousBoundaryLayerReduction.lean").read_text()
        index = LeanSourceIndex(source)
        data = BOUNDARY_FIELDS + ".Data"
        # Do not attach the omitted structure's doc comment to the new namespace.
        projection = (index.visible[:index.resolve("PhysicsLogic.Framework.FullViscousFlowDescription").start]
            + "\nnamespace BoundaryLayerFieldReduction\nnoncomputable section\n"
            + source[index.resolve(BOUNDARY_FIELDS + ".ScalarField").start:
                index.resolve(data + ".full_and_retained_residuals_differ_by_actual_discarded_terms").start]
            + "\nend Data\nend\nend BoundaryLayerFieldReduction\nend PhysicsLogic.Framework\n")
        mutations = [
            (BOUNDARY_FIELDS + ".dt", "field time' x y", "field time x time'"),
            (BOUNDARY_FIELDS + ".dx", "field time x' y", "field x' time y"),
            (BOUNDARY_FIELDS + ".dy", "field time x y'", "field time y' x"),
            (BOUNDARY_FIELDS + ".dxx", "dx (dx field)", "dx (dy field)"),
            (BOUNDARY_FIELDS + ".dyy", "dy (dy field)", "dy (dx field)"),
            (BOUNDARY_FIELDS + ".FieldRegularAt", "DifferentiableAt Real (fun time' => field time' x y) time", "True"),
            (data + ".RegularAt", "DifferentiableAt Real (data.outerPressure time) x", "True"),
            (data + ".tangentialAcceleration", "dt data.tangential time x y +", "0 +"),
            (data + ".normalAcceleration", "data.tangential time x y * dx data.normal", "data.normal time x y * dx data.normal"),
            (data + ".fullTangentialResidual", "(dxx data.tangential time x y + dyy data.tangential time x y)", "dyy data.tangential time x y"),
            (data + ".fullNormalResidual", "+ dy data.pressure", "- dy data.pressure"),
            (data + ".continuityResidual", "dy data.normal time x y", "dx data.normal time x y"),
            (data + ".retainedTangentialResidual", "deriv (data.outerPressure time) x", "dx data.pressure time x y"),
            (data + ".steadyTangentialResidual", "data.tangential time x y * dx data.tangential", "data.tangential time x y * dy data.tangential"),
            (data + ".FullPlanarFlowAt", "0 < data.density", "0 ≤ data.density"),
            (data + ".FullPlanarFlowAt", "0 < data.viscosity", "0 ≤ data.viscosity"),
            (data + ".FullPlanarFlowAt", "data.fullNormalResidual time x y = 0", "True"),
            (data + ".FullPlanarFlowAt", "data.continuityResidual time x y = 0", "True"),
            (data + ".NonvacuousControlledReductionAt", "dyy data.tangential time x y", "dy data.tangential time x y"),
            (data + ".NonvacuousControlledReductionAt",
             "|data.retainedTangentialResidual time x y| ≤ error",
             "|data.retainedTangentialResidual time x y| < error"),
        ]
        self.check_literal_definition_projection(projection, BOUNDARY_FRAMEWORK,
            "tests/semantic_review/CheckBoundaryFieldDefinitions.lean", mutations, "BoundaryFieldDefinitionMutant")

    def test_impermeable_layer_definitions_reject_changed_forcing_or_scales(self) -> None:
        source = (ROOT / "tests/consumer/PhysicsLogicConsumer/ImpermeableLayer.lean").read_text()
        index = LeanSourceIndex(source)
        projection = (source[:index.resolve(IMPERMEABLE_LAYER + ".velocity_has_actual_time_derivative").start]
            + "\nend\nend " + IMPERMEABLE_LAYER + "\n")
        mutations = [
            (IMPERMEABLE_LAYER + ".velocity", "Real.exp (-y / epsilon)", "Real.exp (y / epsilon)"),
            (IMPERMEABLE_LAYER + ".velocity", "time - y / epsilon", "time + y / epsilon"),
            (IMPERMEABLE_LAYER + ".velocity", "Real.cos", "Real.sin"),
            (IMPERMEABLE_LAYER + ".gradient", "- Real.cos", "+ Real.cos"),
            (IMPERMEABLE_LAYER + ".layer", "density := 1", "density := 2"),
            (IMPERMEABLE_LAYER + ".layer", "viscosity := epsilon ^ 2 / 2", "viscosity := epsilon ^ 2"),
            (IMPERMEABLE_LAYER + ".layer", "viscosity := epsilon ^ 2 / 2", "viscosity := epsilon / 2"),
            (IMPERMEABLE_LAYER + ".layer", "velocity epsilon time y", "velocity epsilon y time"),
            (IMPERMEABLE_LAYER + ".layer", "normal := fun _time _x _y => 0", "normal := fun _time _x _y => -epsilon"),
            (IMPERMEABLE_LAYER + ".layer", "pressure := fun _time _x _y => 0", "pressure := fun _time x _y => x"),
            (IMPERMEABLE_LAYER + ".layer", "outerPressure := fun _time _x => 0", "outerPressure := fun _time x => x"),
            (IMPERMEABLE_LAYER + ".layer", "outerTangential := fun _time _x => 0", "outerTangential := fun time _x => Real.cos time"),
        ]
        self.check_literal_definition_projection(projection, BOUNDARY_FRAMEWORK,
            "tests/semantic_review/CheckImpermeableLayerDefinitions.lean", mutations,
            "ImpermeableLayerDefinitionMutant", contract_module=IMPERMEABLE_LAYER)

    def test_impermeable_layer_results_reject_weakened_limit_and_balance_claims(self) -> None:
        self.check_independent_contracts(IMPERMEABLE_LAYER_PAGE, include_primary=True, targets=[
            IMPERMEABLE_LAYER_PAGE.primary,
            IMPERMEABLE_LAYER + ".the_actual_outer_boundary_condition_holds",
            IMPERMEABLE_LAYER + ".the_actual_flow_is_time_periodic",
            IMPERMEABLE_LAYER + ".outer_velocity_is_recovered_uniformly_away_from_wall",
            IMPERMEABLE_LAYER + ".library_recognizes_actual_inner_viscous_balance",
            IMPERMEABLE_LAYER + ".deleting_time_acceleration_breaks_the_inner_balance",
            IMPERMEABLE_LAYER + ".wall_shear_vanishes_while_inner_viscous_acceleration_remains",
        ], module_alias="ImpermeableLayerResultMutant")

    def test_impermeable_layer_graph_exposes_fixed_boundary_and_limit_domains(self) -> None:
        report = extract_page(IMPERMEABLE_LAYER_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 13)
        self.assertEqual(len(IMPERMEABLE_LAYER_PAGE.exercises), 6)
        nodes = {node["name"]: node for node in report["nodes"]}
        data = BOUNDARY_FIELDS + ".Data"
        self.assertEqual([field["name"] for field in nodes[data]["fields"]],
            [data + "." + name for name in ["density", "viscosity", "tangential", "normal",
                "pressure", "outerPressure", "outerTangential"]])
        self.assertEqual(nodes[IMPERMEABLE_LAYER_PAGE.primary]["statement"]["binders"], [])
        meanings = set(report["roots"][0]["declarations"])
        self.assertTrue({IMPERMEABLE_LAYER + ".velocity", IMPERMEABLE_LAYER + ".layer",
            data + ".FullPlanarFlowAt", data + ".RegularAt", BOUNDARY_FIELDS + ".FieldRegularAt",
            data + ".fullNormalResidual", data + ".continuityResidual", BOUNDARY_FIELDS + ".dt",
            BOUNDARY_FIELDS + ".dx", BOUNDARY_FIELDS + ".dy", BOUNDARY_FIELDS + ".dxx",
            BOUNDARY_FIELDS + ".dyy"} <= meanings)
        away = nodes[IMPERMEABLE_LAYER + ".outer_velocity_is_recovered_uniformly_away_from_wall"]
        self.assertEqual([binder["name"] for binder in away["statement"]["binders"] if binder["hypothesis"]], ["away"])
        self.assertIn("Ici", away["type"])
        self.assertIn("Ioi", nodes[IMPERMEABLE_LAYER_PAGE.primary]["type"])
        self.assertIn(IMPERMEABLE_LAYER + ".gradient", nodes)
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        html = render(prepared, IMPERMEABLE_LAYER_PAGE)
        self.assertIn("not a fixed-initial-data inviscid-limit theorem", html)
        self.assertIn("explicitly fails the steady balance", html)

    def test_cosmic_inference_definitions_reject_changed_quantifiers_and_support(self) -> None:
        source = (ROOT / "PhysicsLogic/Paradigm/CosmologicalInference.lean").read_text()
        index = LeanSourceIndex(source)
        context = COSMIC_INFERENCE + ".EnsembleSamplingContext"
        variation = context + ".SamplingVariationAt"
        recovery = context + ".RecoversEnsembleTargetFromEveryRealization"
        separated = COSMIC_INFERENCE + ".Countermodels.separatedReadingModels"
        projection = (source[:index.resolve(COSMIC_INFERENCE +
            ".sampling_variation_excludes_exact_recovery_from_every_realization").start]
            + "\nnamespace Countermodels\n" + index.resolve(separated).visible
            + "\nend Countermodels\nend " + COSMIC_INFERENCE + "\n")
        mutations = [
            (variation, "context.possibleUnder first model", "True"),
            (variation, "context.possibleUnder second model", "context.possibleUnder first model"),
            (variation, "context.observableIn observable first", "True"),
            (variation, "context.observableIn observable second", "context.observableIn observable first"),
            (variation, "context.estimateFrom first observable ≠", "context.estimateFrom first observable ="),
            (recovery, "context.possibleUnder realization model", "True"),
            (recovery, "context.observableIn observable realization", "True"),
            (recovery, "context.ensembleTarget model observable", "context.estimateFrom realization observable"),
            (separated, "reading = 4 ∨ reading = 6 else", "reading = 0 ∨ reading = 6 else"),
            (separated, "reading = 2 ∨ reading = 4 ∨ reading = 6", "reading = 2 ∨ reading = 8 ∨ reading = 6"),
            (separated, "estimateFrom reading _ := reading", "estimateFrom reading _ := reading + 1"),
            (separated, "if upper then 5 else 1", "if upper then 1 else 5"),
        ]
        self.check_literal_definition_projection(projection, COSMIC_INFERENCE,
            "tests/semantic_review/CheckCosmicInferenceDefinitions.lean", mutations, "CosmicInferenceDefinitionMutant")

    def test_cosmic_sampling_definitions_reject_changed_numeric_experiment(self) -> None:
        source = (ROOT / "tests/consumer/PhysicsLogicConsumer/CosmicVariance.lean").read_text()
        index = LeanSourceIndex(source)
        projection = (source[:index.resolve(COSMIC_SAMPLING + ".full_sky_mode_count_pos").start]
            + "\nnamespace InferenceQuantifiers\nlocal instance : MeasurableSpace (Fin 2) := ⊤\n"
            + "\n".join(index.resolve(COSMIC_QUANTIFIERS + "." + name).visible
                for name in ["fairLaw", "fairMeasure", "target", "reading", "decode"])
            + "\nend InferenceQuantifiers\nend " + COSMIC_SAMPLING + "\n")
        law = index.resolve(COSMIC_QUANTIFIERS + ".fairLaw").visible.split(":=", 1)[1].strip()
        mutations = [
            (COSMIC_QUANTIFIERS + ".fairLaw", law, "PMF.pure 0"),
            (COSMIC_QUANTIFIERS + ".fairMeasure", "fairLaw.toMeasure", "Measure.dirac 0"),
            (COSMIC_QUANTIFIERS + ".target", "if upper then 10 else 2", "if upper then 2 else 10"),
            (COSMIC_QUANTIFIERS + ".reading", "target upper +", "target false +"),
            (COSMIC_QUANTIFIERS + ".reading", "if state = 0 then -1 else 1", "if state = 0 then 0 else 1"),
            (COSMIC_QUANTIFIERS + ".decode", "observed < 6", "observed < 3"),
            (COSMIC_QUANTIFIERS + ".decode", "then 2 else 10", "then 10 else 2"),
        ]
        # The consumer is compiled independently below; build only its public framework imports here.
        self.check_literal_definition_projection(projection,
            "PhysicsLogic.Framework.PowerSpectrumSamplingVariance",
            "tests/semantic_review/CheckCosmicSamplingDefinitions.lean", mutations,
            "CosmicSamplingDefinitionMutant", contract_module=COSMIC_SAMPLING)

    def test_cosmic_inference_results_reject_weakened_decoder_claims(self) -> None:
        page = replace(COSMIC_INFERENCE_PAGE, module=COSMIC_INFERENCE, directory=".",
            contract="tests/semantic_review/CheckCosmicInferenceResults.lean")
        self.check_independent_contracts(page, include_primary=False, targets=[
            COSMIC_INFERENCE + ".each_fixed_model_admits_a_constant_exact_rule",
            COSMIC_INFERENCE + ".shared_realization_excludes_uniform_exact_decoder",
            COSMIC_INFERENCE + ".Countermodels.varying_estimates_can_admit_a_uniform_exact_decoder",
            COSMIC_INFERENCE + ".Countermodels.separated_readings_do_not_have_cross_model_overlap",
        ], module_alias="CosmicInferenceResultMutant")

    def test_cosmic_sampling_results_reject_weakened_physical_and_probability_claims(self) -> None:
        self.check_independent_contracts(COSMIC_INFERENCE_PAGE, include_primary=False, targets=[
            COSMIC_SAMPLING + ".noise_free_cosmic_variance_is_nonvacuous",
            COSMIC_SAMPLING + ".matching_moments_do_not_identify_gaussian_law",
            COSMIC_QUANTIFIERS + ".positive_unbiased_sampling_variance_does_not_exclude_exact_decoding",
            COSMIC_QUANTIFIERS + ".positive_gaussian_laws_exclude_a_common_almost_sure_exact_decoder",
            COSMIC_QUANTIFIERS + ".zero_power_boundary_allows_almost_sure_exact_decoding",
        ], module_alias="CosmicSamplingResultMutant")

    def test_cosmic_inference_graph_exposes_estimator_and_model_quantifiers(self) -> None:
        report = extract_page(COSMIC_INFERENCE_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 11)
        self.assertEqual(len(COSMIC_INFERENCE_PAGE.exercises), 5)
        nodes = {node["name"]: node for node in report["nodes"]}
        context = COSMIC_INFERENCE + ".EnsembleSamplingContext"
        self.assertEqual([field["name"] for field in nodes[context]["fields"]],
            [context + "." + name for name in ["possibleUnder", "observableIn", "estimateFrom", "ensembleTarget"]])
        primary = nodes[COSMIC_INFERENCE_PAGE.primary]
        self.assertIn("calculateMoments", [binder["name"] for binder in primary["statement"]["binders"]])
        overlap = nodes[COSMIC_INFERENCE + ".shared_realization_excludes_uniform_exact_decoder"]
        self.assertEqual([binder["name"] for binder in overlap["statement"]["binders"] if binder["hypothesis"]],
            ["firstPossible", "secondPossible", "accessible", "different"])
        gaussian = nodes[COSMIC_QUANTIFIERS + ".positive_gaussian_laws_exclude_a_common_almost_sure_exact_decoder"]
        self.assertEqual([binder["name"] for binder in gaussian["statement"]["binders"] if binder["hypothesis"]],
            ["firstPositive", "secondPositive", "different"])
        self.assertIn("∀ᵐ", gaussian["type"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        html = render(prepared, COSMIC_INFERENCE_PAGE)
        self.assertIn("not a full-sky optimality theorem", html)
        self.assertIn("does not by itself quantify over alternative estimators", html)

    def test_observer_graph_exposes_roles_without_unused_consciousness_in_everett(self) -> None:
        report = extract_page(OBSERVER_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 22)
        self.assertEqual(len(OBSERVER_PAGE.exercises), 8)
        nodes = {node["name"]: node for node in report["nodes"]}
        for context, names in (
            (OBSERVER + ".PhysicalObserverRoleContext", ["physicalSystemAt", "observerSystemAt"]),
            (OBSERVER + ".ObserverRoleContext", ["physicalSystemAt", "observerSystemAt", "consciousSystemAt"]),
            (OBSERVER + ".OperationalObserverContext", ["physicalSystemAt", "interactsWithAt",
                "informationProducedByAt", "informationAvailableToAboutAt"]),
        ):
            self.assertEqual([field["name"] for field in nodes[context]["fields"]],
                [context + "." + name for name in names])
        self.assertNotIn(EVERETT_OBSERVER + ".consciousSystem",
            [field["name"] for field in nodes[EVERETT_OBSERVER]["fields"]])
        self.assertIn("PhysicalObserverRoleContext", nodes[EVERETT_OBSERVER + ".observerRoleContext"]["type"])
        operational = nodes[EVERETT_OBSERVER + ".correlated_memory_record_realizes_operational_observer_role"]
        self.assertEqual([binder["name"] for binder in operational["statement"]["binders"] if binder["hypothesis"]],
            ["externalSetup", "measurementSetup", "calculation", "interpretation", "realization"])
        self.assertNotIn(EVERETT_OBSERVER, report["roots"][0]["declarations"])
        everett_role = next(item for item in report["roots"] if item["root"] == operational["name"])
        self.assertIn(EVERETT_OBSERVER, everett_role["declarations"])
        rovelli_role = nodes[ROVELLI_OBSERVER + ".physical_correlation_realizes_operational_observer_role"]
        self.assertEqual([b["name"] for b in rovelli_role["statement"]["binders"] if b["hypothesis"]],
            ["measurementSetup", "calculation", "interpretation", "observerSetup",
             "recordCalibration", "stateCoordinates", "firstSupported"])
        adapter = nodes[ROVELLI_OBSERVER + ".toOperationalObserverContext"]["body"]
        for term in ("MeasurementCalibration", "measuredRecordCoefficientsAt", "secondObserver",
                     "correlatedState", "measuredState", "false, false", "true, true"):
            self.assertIn(term, adapter)
        self.assertIn("secondObserver", nodes[ROVELLI_OBSERVER + ".recordProcess"]["body"])
        self.assertNotIn(ROVELLI_OBSERVER + ".comparisonProcess", nodes)
        supported = nodes[ROVELLI_OBSERVER + ".operational_observer_exposes_a_supported_pointer_in_the_selected_description"]
        for term in ("measuredRecordCoefficientsAt", "secondObserver", "RecordDeterminesValueAt"):
            self.assertIn(term, supported["type"])
        unchanged = nodes[ROVELLI_OBSERVER + ".unselected_state_coordinates_do_not_change_the_operational_role"]
        self.assertEqual([b["name"] for b in unchanged["statement"]["binders"] if b["hypothesis"]], ["sameSelected"])
        self.assertIn("measuredRecordCoefficientsAt := coordinates", unchanged["type"])
        self.assertEqual(rovelli_role["module"], ROVELLI)
        self.assertIn("tests/semantic_review/CheckRovelliObserverDefinitions.lean", source_snapshot(ROOT))
        self.assertIn("tests/semantic_review/CheckRovelliObserverResults.lean", source_snapshot(ROOT))
        self.assertIn("tests/semantic_review/CheckEverettRecordDefinitions.lean", source_snapshot(ROOT))
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        html = render(prepared, OBSERVER_PAGE)
        self.assertIn("neither declares observers unconscious", html)
        self.assertIn("not physical models of machines", html)
        self.assertIn("not a normalized physical preparation", html)

    def test_everett_record_definitions_reject_disconnected_coefficient_models(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/Everett1957.lean").read_text()
        index = LeanSourceIndex(source)
        inputs = EVERETT_OBSERVER + ".FirstCoherentRecordRealizationInputs"
        adapter = EVERETT_OBSERVER + ".toOperationalObserverContext"
        process = EVERETT_OBSERVER + ".recordProcess"
        projection = (source[:index.resolve(inputs).start] + index.resolve(inputs).visible
            + "\n" + index.resolve(adapter).visible
            + "\nend RelativeStateFramework\nend " + EVERETT + "\n")
        mutations = [
            (inputs, "framework.recordProcess.MeasurementCalibration ∧", "True ∧"),
            (inputs, "framework.recordProcess.inputAmplitude false ≠ 0", "True"),
            (inputs, "measuredRecordCoefficientsAt framework.correlatedMeasurementState",
                "measuredRecordCoefficientsAt framework.initialCompositeState"),
            (adapter, "framework.recordProcess.MeasurementCalibration ∧", "True ∧"),
            (adapter, "framework.measuredRecordCoefficientsAt framework.correlatedMeasurementState",
                "framework.recordProcess.measuredState"),
            (adapter, "framework.recordProcess.measuredState (false, false) ≠ 0", "True"),
            (adapter, "framework.recordProcess.measuredState (true, true) ≠ 0", "True"),
            (adapter, "measuredState (false, false)", "measuredState (true, false)"),
            (adapter, "interaction = framework.measurementInteraction ∧", "True ∧"),
            (adapter, "record = framework.firstRecord ∧\n          framework.branchCorrelates",
                "record = framework.secondRecord ∧\n          framework.branchCorrelates"),
            (process, "objectAmplitudesAt framework.initialObjectState",
                "objectAmplitudesAt framework.initialCompositeState"),
            (process, "recordMeasurementMapAt framework.measurementInteraction",
                "recordMeasurementMapAt framework.repeatInteraction"),
        ]
        self.check_literal_definition_projection(projection, EVERETT,
            "tests/semantic_review/CheckEverettRecordDefinitions.lean", mutations, "EverettRecordDefinitionMutant")

    def test_observer_additional_definition_contracts_are_compiler_enforced(self) -> None:
        with tempfile.TemporaryDirectory(prefix="physicslogic-extra-contract-") as temporary:
            contract = Path(temporary) / "RejectedContract.lean"
            contract.write_text("example : False := by trivial\n")
            page = replace(OBSERVER_PAGE, additional_contracts=(*OBSERVER_PAGE.additional_contracts, str(contract)))
            with self.assertRaisesRegex(ValueError, "Lean review extraction or contract check failed"):
                extract_page(page)

    def test_representation_readback_rejects_weakened_soundness(self) -> None:
        page = replace(REPRESENTATION_PAGE, module=REPRESENTATION, directory=".",
            contract="tests/semantic_review/CheckRepresentationReadback.lean", build_modules=(REPRESENTATION,))
        self.check_independent_contracts(page, include_primary=True,
            targets=[REPRESENTATION_PAGE.primary,
                REPRESENTATION + ".assignment_soundness_iff_explicit_assignments",
                REPRESENTATION + ".established_value_iff_explicit_assignment_and_physical_value"],
            module_alias="RepresentationReadbackMutant")

    def test_reference_correction_contracts_reject_weakened_results(self) -> None:
        targets = [name for exercise in REPRESENTATION_PAGE.exercises for name in exercise["roots"]
                   if name.startswith(REFERENCE_MODULE + ".") and
                   not name.startswith(REFERENCE_MODULE + ".ExactTemperatureInformation.") and
                   not name.startswith(RECORD_PROCESSING + ".") and
                   not name.endswith("representation_faithful_iff_decoder_correct")]
        self.assertEqual(len(targets), 9)
        self.check_independent_contracts(REPRESENTATION_PAGE, include_primary=False, targets=targets)

    def test_bounded_thermometer_definitions_retain_the_complete_admissible_domain(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/MeasurementRecords.lean").read_text())
        name = REFERENCE_MODULE + ".biasedThermometers"
        projection = ("import PhysicsLogic.Philosophy.Measurement\nimport Mathlib.Tactic\n"
            "open PhysicsLogic.Philosophy.Measurement\nnoncomputable section\nnamespace "
            + REFERENCE_MODULE + "\n" + index.resolve(name).visible + "\nend " + REFERENCE_MODULE + "\n")
        mutations = [(name, old, new) for old, new in (
            ("0 ≤ configuration.1", "0 < configuration.1"),
            ("0 ≤ configuration.1", "True"),
            ("|configuration.2| ≤ 1", "configuration.2 ≤ 1"),
            ("|configuration.2| ≤ 1", "|configuration.2| ≤ 2"),
            ("∧", "∨"),
            ("configuration.1 + configuration.2", "configuration.1 - configuration.2"),
            ("valueAt := Prod.fst", "valueAt := Prod.snd"),
        )]
        self.check_literal_definition_projection(projection, "PhysicsLogic.Philosophy.Measurement",
            "tests/semantic_review/CheckBoundedThermometerDefinitions.lean", mutations,
            "BoundedThermometerDefinitionMutant", contract_module=REFERENCE_MODULE)

    def test_exact_temperature_results_retain_boundary_and_all_estimator_scope(self) -> None:
        page = replace(REPRESENTATION_PAGE, contract="tests/semantic_review/CheckExactTemperatureInformation.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[REFERENCE_MODULE + ".ExactTemperatureInformation." + name for name in (
                "exact_temperature_iff_lowest_possible_reading",
                "the_display_is_the_only_estimate_with_unit_worst_case_error",
                "no_estimate_has_a_uniform_error_below_the_bias_bound")],
            module_alias="ExactTemperatureResultMutant")

    def test_record_refinement_readbacks_reject_weakened_results(self) -> None:
        page = replace(REPRESENTATION_PAGE, module="PhysicsLogic.Philosophy.Measurement", directory=".",
            contract="tests/semantic_review/CheckRecordRefinementReadback.lean",
            build_modules=("PhysicsLogic.Philosophy.Measurement",))
        self.check_independent_contracts(page, include_primary=False,
            targets=[RECORD_ACCESS + ".records_refine_iff_fiber_inclusion",
                     RECORD_ACCESS + ".records_refine_iff_coarse_record_decoder"],
            module_alias="RecordRefinementReadbackMutant")

    def test_record_access_definitions_reject_compiled_semantic_changes(self) -> None:
        module = "PhysicsLogic.Philosophy.Measurement"
        source = (ROOT / "PhysicsLogic/Philosophy/Measurement.lean").read_text()
        index = LeanSourceIndex(source)
        projection = ("set_option autoImplicit false\nnamespace " + module + "\n" +
            source[source.index("universe uConfiguration"):index.resolve(
                RECORD_ACCESS + ".determined_record_value_is_unique").start] +
            "\nend RecordAccessContext\nend " + module + "\n")
        self.assertEqual([item.kind for item in LeanSourceIndex(projection).declarations],
                         ["structure", *(["def"] * 6)])
        fiber = "context.RecordFiberAt observer record configuration"
        mutations = [
            ("mapRecords", "admissible := context.admissible", "admissible := fun _ => True"),
            ("mapRecords", "admissible := context.admissible", "admissible := fun _ => False"),
            ("RecordFiberAt", "context.admissible configuration", "True"),
            ("RecordFiberAt", "context.recordAt observer configuration = record", "True"),
            ("RecordConstrainsValueAt", "(∃ configuration, " + fiber + ")", "True"),
            ("RecordConstrainsValueAt", "∀ configuration,", "∃ configuration,"),
            ("RecordConstrainsValueAt", "property (context.valueAt configuration)", "True"),
            ("RecordConstrainsValueAt", "∧", "∨"),
            ("RecordDeterminesValueAt", "candidate = value", "candidate ≠ value"),
            ("RecordDeterminesValueAt", "candidate = value", "True"),
            ("NonvacuousRecordAgreementAt", "first ≠ second", "True"),
            ("NonvacuousRecordAgreementAt", "(∃ configuration, context.admissible configuration)", "True"),
            ("NonvacuousRecordAgreementAt", "∀ configuration,", "∃ configuration,"),
            ("NonvacuousRecordAgreementAt", "context.recordAt second configuration", "context.recordAt first configuration"),
            ("RecordsRefineAt", "context.admissible first", "True"),
            ("RecordsRefineAt", "context.admissible second", "True"),
            ("RecordsRefineAt", "∀ first second,", "∃ first second,"),
            ("RecordsRefineAt", "context.recordAt fine first = context.recordAt fine second",
                "context.recordAt coarse first = context.recordAt coarse second"),
        ]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckRecordAccessDefinitions.lean",
            [(RECORD_ACCESS + "." + name, old, new) for name, old, new in mutations],
            "RecordAccessDefinitionMutant")

    def test_record_processing_shared_results_retain_realizability_and_injectivity(self) -> None:
        page = replace(REPRESENTATION_PAGE, module="PhysicsLogic.Philosophy.Measurement", directory=".",
            contract="tests/semantic_review/CheckRecordProcessingReadback.lean",
            build_modules=("PhysicsLogic.Philosophy.Measurement",))
        self.check_independent_contracts(page, include_primary=False,
            targets=[RECORD_ACCESS + ".record_processing_cannot_strengthen_realized_constraints",
                     RECORD_ACCESS + ".injective_record_processing_preserves_constraints",
                     RECORD_ACCESS + ".record_processing_preserves_all_value_constraints_iff"],
            module_alias="RecordProcessingReadbackMutant")

    def test_record_processing_clients_reject_weakened_physical_results(self) -> None:
        page = replace(REPRESENTATION_PAGE, contract="tests/semantic_review/CheckRecordProcessingResults.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[RECORD_PROCESSING + "." + name for name in (
                "the_reencoded_pointer_still_identifies_the_same_outcome",
                "squaring_a_positive_display_preserves_its_value_constraints",
                "processing_a_record_does_not_make_an_impossible_original_reading_real",
                "discarding_thermometry_destroys_gravity_identification",
                "retained_gravity_constraints_were_already_supported_by_the_full_record",
                "merging_pointer_outcomes_preserves_the_selected_yes_no_question",
                "the_same_merged_pointer_record_does_not_identify_the_full_outcome",
                "reversal_differences_preserve_every_gravity_value_constraint",
                "reversal_differences_merge_distinct_physical_records_with_the_same_gravity")],
            module_alias="RecordProcessingResultMutant")

    def test_processed_thermometry_definitions_retain_the_physical_description(self) -> None:
        index = LeanSourceIndex((ROOT / "tests/consumer/PhysicsLogicConsumer/MeasurementRecords.lean").read_text())
        names = ("MeanResponseState", "Readout", "temperatureSlope", "calibrationShift", "records", "ValidAt",
                 "measurementContext", "warmerSource", "strongerGravity", "omitTemperature")
        projection = ("import PhysicsLogic.Philosophy.Measurement\nimport Mathlib.Tactic\n"
            "open PhysicsLogic.Philosophy.Measurement\nnoncomputable section\nnamespace "
            + REVERSAL_CALIBRATION + "\n" + "\n".join(index.resolve(
                REVERSAL_CALIBRATION + "." + name).visible for name in names)
            + "\nend " + REVERSAL_CALIBRATION + "\n")
        self.assertEqual([item.kind for item in LeanSourceIndex(projection).declarations],
                         ["structure", "structure", *(["def"] * 8)])
        mutations = [
            ("temperatureSlope", "-2", "-1"),
            ("ValidAt", "0 < state.gain", "0 ≤ state.gain"),
            ("ValidAt", "0 < 300 + state.upwardTemperature", "True"),
            ("records", "state.intrinsicOffset + state.gravity", "state.intrinsicOffset - state.gravity"),
            ("records", "temperatureSlope * state.upwardTemperature", "temperatureSlope * state.downwardTemperature"),
            ("records", "state.calibrationCenter + calibrationShift", "state.calibrationCenter - calibrationShift"),
            ("records", "if thermometerAvailable then state.upwardTemperature else 0", "state.upwardTemperature"),
            ("measurementContext", "valueAt := MeanResponseState.gravity", "valueAt := MeanResponseState.gain"),
            ("omitTemperature", "upwardTemperature := 0", "upwardTemperature := readout.upwardTemperature"),
            ("omitTemperature", "downwardTemperature := 0", "downwardTemperature := readout.downwardTemperature"),
            ("warmerSource", "1 / 2, -1 / 2", "0, 0"),
            ("strongerGravity", "-2", "-1"),
        ]
        self.check_literal_definition_projection(projection, "PhysicsLogic.Philosophy.Measurement",
            "tests/semantic_review/CheckRecordProcessingDefinitions.lean",
            [(REVERSAL_CALIBRATION + "." + name, old, new) for name, old, new in mutations],
            "ProcessedThermometryDefinitionMutant", contract_module=REFERENCE_MODULE)

    def test_operational_value_readbacks_reject_weakened_results(self) -> None:
        page = replace(REPRESENTATION_PAGE, module=OPERATIONAL_VALUE, directory=".",
            contract="tests/semantic_review/CheckOperationalValueReadback.lean",
            build_modules=(OPERATIONAL_VALUE,))
        self.check_independent_contracts(page, include_primary=False,
            targets=[OPERATIONAL_VALUE + ".operational_value_iff_recorded_and_established_representation",
                     OPERATIONAL_VALUE + ".operational_value_iff_explicit_record_assignment_and_physical_value"],
            module_alias="OperationalValueReadbackMutant")

    def test_operational_value_definitions_reject_compiled_semantic_changes(self) -> None:
        source = (ROOT / "PhysicsLogic/Philosophy/OperationalValue.lean").read_text()
        index = LeanSourceIndex(source)
        projection = source[:index.resolve(
            OPERATIONAL_VALUE + ".recorded_measurement_contains_assigned_representation").start]
        projection += "\nend " + OPERATIONAL_VALUE + "\n"
        self.assertEqual([item.kind for item in LeanSourceIndex(projection).declarations],
                         ["structure", "def", "def"])
        recorded = OPERATIONAL_CONTEXT + ".RecordedMeasurementAssignmentAt"
        established = OPERATIONAL_CONTEXT + ".OperationallyEstablishedValueAt"
        clauses = (
            "context.measurementAccess.procedureMeasures\n        procedure physicalQuantity system regime",
            "context.measurementAccess.apparatusImplements\n          apparatus procedure regime",
            "context.measurementAccess.accessibleTo agent apparatus regime",
            "context.measurementPerformance.procedureMeasures\n              procedure physicalQuantity system regime",
            "context.measurementPerformance.procedurePerformedBy\n                agent procedure system regime",
            "context.procedureRecordsMathematicalStateAt\n                  procedure mathematicalState system regime",
            "context.quantityRepresentation.AssignedRepresentedValueAt\n                  mathematicalState physicalState mathematicalQuantity\n                    physicalQuantity mathematicalValue physicalValue system\n                      regime",
        )
        mutations = [(recorded, clause, "True") for clause in clauses]
        mutations += [
            (recorded, "exists procedure apparatus,", "forall procedure apparatus,"),
            (recorded, "context.measurementAccess.procedureMeasures", "context.measurementPerformance.procedureMeasures"),
            (recorded, clauses[5], "(exists otherProcedure, context.procedureRecordsMathematicalStateAt otherProcedure mathematicalState system regime)"),
            (established, "context.RecordedMeasurementAssignmentAt\n      agent mathematicalState physicalState mathematicalQuantity\n        physicalQuantity mathematicalValue physicalValue system regime", "True"),
            (established, "context.quantityRepresentation.physicallyHasValueAt\n      physicalQuantity physicalState system physicalValue regime", "True"),
            (established, "/\\", "\\/"),
        ]
        self.check_literal_definition_projection(projection, OPERATIONAL_VALUE,
            "tests/semantic_review/CheckOperationalValueDefinitions.lean", mutations,
            "OperationalValueDefinitionMutant")

    def test_representation_definitions_reject_compiled_semantic_changes(self) -> None:
        source = (ROOT / "PhysicsLogic/Philosophy/MathematicsAndNature.lean").read_text()
        index = LeanSourceIndex(source)
        prefix = source[:index.resolve(REPRESENTATION_PAGE.primary).start]
        # The trailing theorem docstring cannot attach to `end`. This prefix
        # contains no strings; demoting doc comments changes no Lean expression.
        self.assertNotIn('"', prefix)
        projection = prefix.replace("/--", "/-") + "\nend " + REPRESENTATION + "\n"
        projected = LeanSourceIndex(projection)
        self.assertEqual([item.kind for item in projected.declarations], ["structure", *(["def"] * 7)])
        mutations = (
            ("RepresentationalSetupAt", "context.mathematicalStateAdmissibleAt mathematicalState regime", "True"),
            ("RepresentationalSetupAt", "context.mathematicalQuantityAdmissibleAt mathematicalQuantity regime", "True"),
            ("RepresentationalSetupAt", "context.representsStateAt\n          mathematicalState physicalState system regime", "True"),
            ("RepresentationalSetupAt", "context.representsQuantityAt\n          mathematicalQuantity physicalQuantity system regime", "True"),
            ("AssignedRepresentedValueAt", "context.assignsValueAt\n        mathematicalQuantity mathematicalState mathematicalValue regime", "True"),
            ("AssignedRepresentedValueAt", "context.representsValueAt\n        mathematicalValue physicalValue mathematicalQuantity physicalQuantity\n          regime", "True"),
            ("ValueBearingRepresentationAt", "∃ mathematicalState physicalState mathematicalValue physicalValue,", "∀ mathematicalState physicalState mathematicalValue physicalValue,"),
            ("AssignmentSoundAt", "∀ mathematicalState physicalState mathematicalValue physicalValue,", "∃ mathematicalState physicalState mathematicalValue physicalValue,"),
            ("AssignmentSoundAt", "context.physicallyHasValueAt\n        physicalQuantity physicalState system physicalValue regime", "True"),
            # The deleted premise was the only source of the two mathematical
            # binder types. Keep those types so the incorrect law still compiles.
            ("AssignmentSoundAt", "context.AssignedRepresentedValueAt\n        mathematicalState physicalState mathematicalQuantity physicalQuantity\n          mathematicalValue physicalValue system regime",
             "((fun (_ : MathematicalState) (_ : MathematicalValue) => True) mathematicalState mathematicalValue)"),
            ("FaithfullyRepresentsAt", "∧", "∨"),
            ("FaithfullyRepresentsAt", "context.ValueBearingRepresentationAt\n      mathematicalQuantity physicalQuantity system regime", "True"),
            ("UnfaithfullyRepresentsAt", "¬context.physicallyHasValueAt", "context.physicallyHasValueAt"),
            ("EstablishedRepresentedValueAt", "context.physicallyHasValueAt\n      physicalQuantity physicalState system physicalValue regime", "True"),
            ("EstablishedRepresentedValueAt", "context.AssignedRepresentedValueAt\n      mathematicalState physicalState mathematicalQuantity physicalQuantity\n        mathematicalValue physicalValue system regime", "True"),
        )
        contract = (ROOT / "tests/semantic_review/CheckRepresentationDefinitions.lean").read_text().replace(
            "import " + REPRESENTATION + "\n", "import RepresentationProjection\n", 1)
        with tempfile.TemporaryDirectory(prefix="physicslogic-representation-definitions-") as temporary:
            path = Path(temporary) / "RepresentationProjection.lean"
            check = Path(temporary) / "CheckDefinitions.lean"
            check.write_text(contract)
            environment = {**os.environ, "LEAN_PATH": temporary}
            for mutation in [None, *mutations]:
                with self.subTest(mutation=mutation or "positive control"):
                    changed = projection
                    if mutation:
                        name, old, new = mutation
                        item = projected.resolve(REPRESENTATION_CONTEXT + "." + name)
                        self.assertEqual(item.raw.count(old), 1)
                        changed = projection[:item.start] + item.raw.replace(old, new) + projection[item.stop:]
                    path.write_text(changed)
                    compiled = subprocess.run([self.lean, "--root=" + temporary, "-o", str(path.with_suffix(".olean")), str(path)],
                        cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    self.assertEqual(compiled.returncode, 0, compiled.stdout)
                    checked = subprocess.run([self.lean, str(check)], cwd=ROOT, env=environment, text=True,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    if mutation is None:
                        self.assertEqual(checked.returncode, 0, checked.stdout)
                    else:
                        self.assertNotEqual(checked.returncode, 0, "Changed representation passed its literal definition contract")
                        self.assertIn("rfl", checked.stdout)

    def test_representation_graph_exposes_physical_relation_and_decoder_domain(self) -> None:
        report = extract_page(REPRESENTATION_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 40)
        self.assertEqual(len(REPRESENTATION_PAGE.exercises), 18)
        self.assertEqual(report["moduleSources"][REFERENCE_MODULE],
                         "tests/consumer/PhysicsLogicConsumer/MeasurementRecords.lean")
        nodes = {node["name"]: node for node in report["nodes"]}
        fields = [item["name"] for item in nodes[REPRESENTATION_CONTEXT]["fields"]]
        self.assertEqual(fields, [REPRESENTATION_CONTEXT + "." + name for name in (
            "physicallyHasValueAt", "mathematicalStateAdmissibleAt", "mathematicalQuantityAdmissibleAt",
            "representsStateAt", "representsQuantityAt", "assignsValueAt", "representsValueAt")])
        self.assertTrue(set(fields) <= set(report["roots"][0]["declarations"]))
        readback = nodes[REPRESENTATION_PAGE.primary]
        self.assertFalse(any(binder["hypothesis"] for binder in readback["statement"]["binders"]))
        self.assertIn("↔", readback["type"])
        self.assertIn("∃", readback["type"])
        self.assertIn("∀", readback["type"])
        for name in ("AssignmentSoundAt", "EstablishedRepresentedValueAt"):
            self.assertIn("AssignedRepresentedValueAt", nodes[REPRESENTATION_CONTEXT + "." + name]["body"])
            self.assertNotIn("representsStateAt", nodes[REPRESENTATION_CONTEXT + "." + name]["body"])
        for name in ("assignment_soundness_iff_explicit_assignments",
                     "established_value_iff_explicit_assignment_and_physical_value"):
            node = nodes[REPRESENTATION + "." + name]
            self.assertIn("↔", node["type"])
            self.assertFalse(any(b["hypothesis"] for b in node["statement"]["binders"]))
        for context, names in (
            (OPERATIONAL_CONTEXT, ("quantityRepresentation", "measurementAccess",
                "measurementPerformance", "procedureRecordsMathematicalStateAt")),
            ("PhysicsLogic.Philosophy.Observability.OperationalAccessContext",
                ("procedureMeasures", "apparatusImplements", "accessibleTo")),
            ("PhysicsLogic.Philosophy.Observability.MeasurementPerformanceContext",
                ("procedureMeasures", "procedurePerformedBy")),
        ):
            self.assertEqual([field["name"] for field in nodes[context]["fields"]],
                             [context + "." + name for name in names])
        body = nodes[OPERATIONAL_CONTEXT + ".OperationallyEstablishedValueAt"]["body"]
        self.assertIn("RecordedMeasurementAssignmentAt", body)
        self.assertIn("physicallyHasValueAt", body)
        self.assertNotIn("EstablishedRepresentedValueAt", body)
        for name in ("operational_value_iff_recorded_and_established_representation",
                     "operational_value_iff_explicit_record_assignment_and_physical_value"):
            node = nodes[OPERATIONAL_VALUE + "." + name]
            self.assertIn("↔", node["type"])
            self.assertFalse(any(b["hypothesis"] for b in node["statement"]["binders"]))
        helper = OPERATIONAL_VALUE + ".recorded_measurement_contains_assigned_representation"
        self.assertEqual([b["name"] for b in nodes[helper]["statement"]["binders"] if b["hypothesis"]],
                         ["recorded"])
        correct = nodes[REFERENCE_CORRECTION + ".one_correct_recorded_value_does_not_certify_global_soundness"]
        self.assertFalse(any(b["hypothesis"] for b in correct["statement"]["binders"]))
        self.assertIn("OperationallyEstablishedValueAt", correct["type"])
        self.assertIn("¬", correct["type"])
        self.assertIn("FaithfullyRepresentsAt", correct["type"])
        self.assertIn(helper, correct["proofReferences"])
        self.assertEqual([field["name"] for field in nodes[RECORD_ACCESS]["fields"]],
                         [RECORD_ACCESS + "." + name for name in ("admissible", "recordAt", "valueAt")])
        determined = nodes[RECORD_ACCESS + ".RecordDeterminesValueAt"]
        self.assertIn("RecordConstrainsValueAt", determined["body"])
        self.assertNotIn("RecordFiberAt", determined["body"])
        for name in ("records_refine_iff_fiber_inclusion", "records_refine_iff_coarse_record_decoder"):
            node = nodes[RECORD_ACCESS + "." + name]
            self.assertIn("↔", node["type"])
            self.assertFalse(any(b["hypothesis"] for b in node["statement"]["binders"]))
        decoderLaw = nodes[RECORD_ACCESS + ".records_refine_iff_coarse_record_decoder"]
        self.assertIn("∃ decode", decoderLaw["type"])
        self.assertIn("admissible", decoderLaw["type"])
        self.assertNotIn("valueAt", decoderLaw["type"])
        for name in ("reference_access_recovers_coarse_readout_but_not_conversely",
                     "pointer_access_is_strictly_finer_than_match_only_access"):
            node = nodes[RECORD_REFINEMENT + "." + name]
            self.assertIn(decoderLaw["name"], node["proofReferences"])
            self.assertIn("¬", node["type"])
        scoped = nodes[RECORD_REFINEMENT + ".identical_value_inferences_do_not_make_records_equivalent"]
        self.assertIn("∀ (property", scoped["type"])
        self.assertIn("↔", scoped["type"])
        self.assertIn("¬", scoped["type"])
        decoder = nodes[REFERENCE_CORRECTION + ".representation_faithful_iff_decoder_correct"]
        self.assertEqual([binder["name"] for binder in decoder["statement"]["binders"]], ["reference", "decode"])
        self.assertIn("|bias| ≤ 1", decoder["type"])
        self.assertIn("temperature + bias", decoder["type"])
        partial = next(item for item in report["roots"] if item["root"].endswith(
            "faithful_partial_representation_does_not_cover_other_admitted_states"))
        self.assertTrue({REFERENCE_CORRECTION + ".calibrationOnly",
                         REFERENCE_MODULE + ".EstimateAssignment.quantityRepresentation",
                         REFERENCE_MODULE + ".biasedThermometers"} <= set(partial["declarations"]))
        exact = REFERENCE_MODULE + ".ExactTemperatureInformation."
        interval = nodes[exact + "record_constraint_iff_exact_interval"]
        self.assertEqual([b["name"] for b in interval["statement"]["binders"]], ["reading", "property"])
        self.assertIn("max 0 (reading - 1)", interval["type"])
        self.assertIn("-1 ≤ reading", interval["type"])
        self.assertIn("∀ (temperature", interval["type"])
        self.assertIn(RECORD_ACCESS + ".record_constraint_holds_on_compatible_configuration",
            interval["proofReferences"])
        boundary = nodes[exact + "exact_temperature_iff_lowest_possible_reading"]
        self.assertIn("reading = -1 ∧ value = 0", boundary["type"])
        self.assertFalse(any(b["hypothesis"] for b in boundary["statement"]["binders"]))
        endpoints = nodes[exact + "uniform_error_iff_both_exact_endpoints"]
        self.assertFalse(any(b["hypothesis"] for b in endpoints["statement"]["binders"]))
        self.assertIn("|max 0 (reading - 1) - estimate| ≤ error", endpoints["type"])
        self.assertIn("|reading + 1 - estimate| ≤ error", endpoints["type"])
        error = nodes[exact + "uniform_absolute_error_iff_displacement_plus_bias"]
        self.assertEqual([b["name"] for b in error["statement"]["binders"] if b["hypothesis"]], ["awayFromBoundary"])
        self.assertIn("|estimate - reading| + 1 ≤ error", error["type"])
        impossible = nodes[exact + "no_estimate_has_a_uniform_error_below_the_bias_bound"]
        self.assertEqual([b["name"] for b in impossible["statement"]["binders"] if b["hypothesis"]],
            ["awayFromBoundary", "tooSmall"])
        self.assertIn("¬∃ estimate", impossible["type"])
        meaning = next(item["declarations"] for item in report["roots"] if item["root"] == interval["name"])
        self.assertIn(REFERENCE_MODULE + ".biasedThermometers", meaning)
        self.assertNotIn(REFERENCE_CORRECTION + ".representation", meaning)
        processed = nodes[RECORD_ACCESS + ".mapRecords"]
        for fragment in ("admissible := context.admissible", "valueAt := context.valueAt",
                         "encode (context.recordAt observer configuration)"):
            self.assertIn(fragment, processed["body"])
        monotone = nodes[RECORD_ACCESS + ".record_processing_cannot_strengthen_realized_constraints"]
        self.assertEqual([b["name"] for b in monotone["statement"]["binders"] if b["hypothesis"]],
                         ["admitted", "processed"])
        self.assertIn("encode (context.recordAt observer actual)", monotone["type"])
        reflection = nodes[RECORD_ACCESS + ".record_constraints_iff_of_record_fiber_reflection"]
        self.assertEqual([b["name"] for b in reflection["statement"]["binders"] if b["hypothesis"]], ["reflects"])
        self.assertIn("context.admissible configuration", reflection["type"])
        self.assertNotIn("Function.Injective", reflection["type"])
        injective = nodes[RECORD_ACCESS + ".injective_record_processing_preserves_constraints"]
        self.assertIn("Function.Injective encode", injective["type"])
        relabel = nodes[RECORD_PROCESSING + ".injective_pointer_relabeling_preserves_every_value_constraint"]
        self.assertIn("Sum.map id Fin.val", relabel["type"])
        self.assertIn(injective["name"], relabel["proofReferences"])
        square = nodes[RECORD_PROCESSING + ".squaring_a_positive_display_preserves_its_value_constraints"]
        self.assertEqual([b["name"] for b in square["statement"]["binders"] if b["hypothesis"]], ["aboveBoundary"])
        self.assertIn(reflection["name"], square["proofReferences"])
        loss = nodes[RECORD_PROCESSING + ".discarding_thermometry_destroys_gravity_identification"]
        self.assertFalse(any(b["hypothesis"] for b in loss["statement"]["binders"]))
        self.assertIn("¬∃ value", loss["type"])
        self.assertIn("mapRecords", loss["type"])
        loss_scope = next(item["declarations"] for item in report["roots"] if item["root"] == loss["name"])
        for name in ("measurementContext", "records", "omitTemperature", "warmerSource", "MeanResponseState", "Readout"):
            self.assertIn(REVERSAL_CALIBRATION + "." + name, loss_scope)
        self.assertIn(REVERSAL_CALIBRATION + ".strongerGravity", loss["proofReferences"])
        retained = nodes[RECORD_PROCESSING + ".retained_gravity_constraints_were_already_supported_by_the_full_record"]
        self.assertIn(monotone["name"], retained["proofReferences"])
        criterion = nodes[RECORD_ACCESS + ".record_processing_preserves_all_value_constraints_iff"]
        self.assertEqual([b["name"] for b in criterion["statement"]["binders"] if b["hypothesis"]], ["admitted"])
        for fragment in ("∀ (property", "∃ original", "RecordFiberAt",
                         "context.valueAt original = context.valueAt alternative"):
            self.assertIn(fragment, criterion["type"])
        self.assertNotIn("Function.Injective", criterion["type"])
        question = nodes[RECORD_PROCESSING + ".merging_pointer_outcomes_preserves_the_selected_yes_no_question"]
        entries = question["localStatementContext"]["entries"]
        self.assertEqual([e["name"] for e in entries if e["defined"]], ["context", "encode"])
        context = next(e for e in entries if e["name"] == "context")
        self.assertIn("decide (configuration.1 = 1)", context["value"])
        self.assertIn("valueAt", context["value"])
        for field in ("admissible", "recordAt"):
            self.assertIn("toCorrelationAccessContext." + field, context["value"])
        self.assertIn(criterion["name"], question["proofReferences"])
        merged = nodes[RECORD_PROCESSING + ".the_same_merged_pointer_record_does_not_identify_the_full_outcome"]
        for fragment in ("admissible (0, 0)", "admissible (2, 2)", "¬∃ value"):
            self.assertIn(fragment, merged["type"])
        differences = nodes[RECORD_PROCESSING + ".reversal_differences_preserve_every_gravity_value_constraint"]
        self.assertEqual([b["name"] for b in differences["statement"]["binders"] if b["hypothesis"]], ["valid"])
        self.assertIn(criterion["name"], differences["proofReferences"])
        common_shift = nodes[RECORD_PROCESSING + ".reversal_differences_merge_distinct_physical_records_with_the_same_gravity"]
        local = common_shift["localStatementContext"]["entries"]
        self.assertEqual([e["name"] for e in local], ["alternative", "encode"])
        for fragment in ("intrinsicOffset := -5", "calibrationCenter := -2"):
            self.assertIn(fragment, local[0]["value"])
        for node in (differences, common_shift):
            encode = next(e for e in node["localStatementContext"]["entries"] if e["name"] == "encode")
            for fragment in ("upwardContrast - readout.downwardContrast",
                             "calibrationPositive - readout.calibrationNegative",
                             "upwardTemperature - readout.downwardTemperature"):
                self.assertIn(fragment, encode["value"])
        self.assertIn("¬ReversalCalibration.measurementContext.RecordFiberAt", common_shift["type"])
        self.assertIn("warmerSource.gravity = alternative.gravity", common_shift["type"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("neither the model&#x27;s truth in nature", render(prepared, REPRESENTATION_PAGE))

    def test_independent_density_contracts_reject_weakened_results(self) -> None:
        page = replace(DENSITY_PAGE, exercises=[exercise for exercise in DENSITY_PAGE.exercises
            if exercise["id"] not in {"functional-coverage", "same-minimum-different-functional", "fixed-functional-route"}])
        self.check_independent_contracts(page, include_primary=True,
            source_stop_before=DENSITY_NAMESPACE + ".penalizedDensityModel")

    def test_chemical_force_definitions_reject_erased_conservation_and_changed_energy(self) -> None:
        index = LeanSourceIndex((ROOT / "PhysicsLogic/Papers/Onsager1931.lean").read_text())
        definitions = ("FormulaDomainAt", "idealFreeEnergyAt", "EquationThreeSevenAt", "EquationThreeEightAt",
                       "logarithmicForceAt", "linearizedForceAt", "EquationThreeNineAt", "forceLawRatesAt",
                       "massActionRatesAt", "EquationThreeTenAt", "SourceFormulaAt")
        projection = ("import Mathlib.Analysis.SpecialFunctions.Log.Deriv\nimport Mathlib.Data.Fin.VecNotation\nset_option autoImplicit false\n"
            "namespace " + ONSAGER + "\nuniverse u\n" + index.resolve(CHEMICAL_FORCE).visible +
            "\nnamespace ChemicalTriangleFormulaReadout\nvariable {Process : Type u}\n" +
            "\n".join(index.resolve(CHEMICAL_FORCE + "." + name).visible for name in definitions) +
            "\nend ChemicalTriangleFormulaReadout\nnamespace ReciprocalRelationsFramework.Countermodels\n" +
            "\n".join(index.resolve(CHEMICAL_CONTROLS + "." + name).visible for name in
                ("PositiveChemicalRateLaw", "wrongChemicalTriangleFormula", "equilibriumChemicalTriangleFormula",
                 "displacedChemicalTriangleFormula")) +
            "\nend ReciprocalRelationsFramework.Countermodels\nend " + ONSAGER + "\n")
        mutations = (
            (CHEMICAL_FORCE + ".FormulaDomainAt", "0 < readout.amountAValue", "0 ≤ readout.amountAValue"),
            (CHEMICAL_FORCE + ".idealFreeEnergyAt", "readout.gasConstantValue * readout.temperatureValue", "readout.gasConstantValue"),
            (CHEMICAL_FORCE + ".idealFreeEnergyAt", "amountA *", "amountB *"),
            (CHEMICAL_FORCE + ".idealFreeEnergyAt", "amountC / readout.equilibriumAmountCValue", "amountC / readout.equilibriumAmountAValue"),
            (CHEMICAL_FORCE + ".EquationThreeSevenAt", "readout.amountAValue readout.amountBValue readout.amountCValue",
                "readout.equilibriumAmountAValue readout.amountBValue readout.amountCValue"),
            (CHEMICAL_FORCE + ".EquationThreeEightAt", "deltaA + deltaB + deltaC = 0 ->", "True ->"),
            (CHEMICAL_FORCE + ".EquationThreeEightAt", "deltaA + deltaB + deltaC = 0", "deltaA + deltaB = 0"),
            (CHEMICAL_FORCE + ".EquationThreeEightAt", "readout.amountAValue + readout.amountBValue + readout.amountCValue =",
                "readout.amountAValue + readout.amountBValue + readout.amountCValue ≤"),
            (CHEMICAL_FORCE + ".EquationThreeEightAt", "-(readout.forceAValue * deltaA)", "readout.forceAValue * deltaA"),
            (CHEMICAL_FORCE + ".EquationThreeNineAt", "readout.forceAValue =", "readout.forceAValue ≤"),
            (CHEMICAL_FORCE + ".forceLawRatesAt", "readout.rateABValue * readout.equilibriumAmountBValue",
                "readout.rateBAValue * readout.equilibriumAmountBValue"),
            (CHEMICAL_FORCE + ".logarithmicForceAt", "amount / reference", "reference / amount"),
            (CHEMICAL_FORCE + ".linearizedForceAt", "-(readout.gasConstantValue", "(readout.gasConstantValue"),
            (CHEMICAL_FORCE + ".EquationThreeNineAt",
                "(readout.linearizedForceAt readout.displacementAValue readout.equilibriumAmountAValue) 0",
                "(readout.linearizedForceAt readout.displacementAValue readout.equilibriumAmountAValue) 1"),
            (CHEMICAL_FORCE + ".EquationThreeTenAt",
                "(readout.linearizedForceAt readout.displacementAValue readout.equilibriumAmountAValue)", "readout.forceAValue"),
            (CHEMICAL_FORCE + ".EquationThreeTenAt", "= (fun _ => 0)", "= (fun _ => 1)"),
            (CHEMICAL_FORCE + ".massActionRatesAt", "readout.rateBAValue * amountA", "-(readout.rateBAValue * amountA)"),
            (CHEMICAL_FORCE + ".SourceFormulaAt", "readout.EquationThreeEightAt", "readout.EquationThreeSevenAt"),
            (CHEMICAL_CONTROLS + ".equilibriumChemicalTriangleFormula", "freeEnergyValue := 0", "freeEnergyValue := 1"),
            (CHEMICAL_CONTROLS + ".displacedChemicalTriangleFormula", "rateBAValue := 2", "rateBAValue := 1"),
            (CHEMICAL_CONTROLS + ".displacedChemicalTriangleFormula", "displacementBValue := -displacement",
                "displacementBValue := displacement"),
            (CHEMICAL_CONTROLS + ".displacedChemicalTriangleFormula", "displacementRateAValue := -4 * displacement",
                "displacementRateAValue := -3 * displacement"),
        )
        self.check_literal_definition_projection(projection, ONSAGER, CHEMICAL_FORCE_PAGE.definition_contract,
            mutations, "ChemicalForceProjection")

    def test_chemical_force_results_reject_weakened_derivative_and_identifiability_claims(self) -> None:
        self.check_independent_contracts(CHEMICAL_FORCE_PAGE, include_primary=False, module_alias="ChemicalForceMutation",
            targets=[CHEMICAL_FORCE + "." + name for name in
                ("source_chemical_variation_is_the_actual_constrained_derivative",
                 "the_logarithmic_derivative_formula_is_exact_iff_total_variation_vanishes",
                 "equation_three_eight_retains_the_conserved_displacement",
                 "forces_agree_on_conserved_variations_iff_they_differ_by_a_common_shift")] +
                [CHEMICAL_CONTROLS + "." + name for name in
                ("changing_total_amount_is_not_the_fixed_number_variation",
                 "constrained_variations_do_not_select_the_absolute_logarithmic_forces")])

    def test_chemical_force_results_reject_weakened_first_order_and_finite_error_claims(self) -> None:
        self.check_independent_contracts(CHEMICAL_FORCE_PAGE, include_primary=False, module_alias="ChemicalLinearizationMutation",
            targets=[CHEMICAL_CONTROLS + "." + name for name in
                ("the_displaced_family_keeps_a_detailed_balanced_reference",
                 "the_exact_force_substitution_still_agrees_to_first_order",
                 "arbitrarily_small_displacements_do_not_make_the_linearized_substitution_exact")])

    def test_chemical_force_graph_exposes_the_conserved_direction_and_force_reference(self) -> None:
        report = extract_page(CHEMICAL_FORCE_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 28)
        self.assertEqual(len(CHEMICAL_FORCE_PAGE.exercises), 11)
        nodes = {node["name"]: node for node in report["nodes"]}
        primary = nodes[CHEMICAL_FORCE_PAGE.primary]
        self.assertEqual([binder["name"] for binder in primary["statement"]["binders"] if binder["hypothesis"]],
                         ["formulas", "conserving"])
        self.assertIn("deltaA + deltaB + deltaC = 0", primary["type"])
        self.assertIn("HasDerivAt", primary["type"])
        self.assertIn("freeEnergyVariationValueAt deltaA deltaB deltaC", primary["type"])
        meanings = set(report["roots"][0]["declarations"])
        self.assertTrue({CHEMICAL_FORCE, *(CHEMICAL_FORCE + "." + name for name in
            ("idealFreeEnergyAt", "EquationThreeEightAt", "SourceFormulaAt", "EquationThreeNineAt"))} <= meanings)
        variation = nodes[CHEMICAL_FORCE + ".EquationThreeEightAt"]
        self.assertIn("deltaA + deltaB + deltaC = 0", variation["body"])
        self.assertIn("equilibriumAmountCValue", variation["body"])
        shift = nodes[CHEMICAL_FORCE + ".forces_agree_on_conserved_variations_iff_they_differ_by_a_common_shift"]
        self.assertIn("∃", shift["type"])
        self.assertIn("forceC = readout.forceCValue + offset", shift["type"])
        counter = nodes[CHEMICAL_CONTROLS + ".changing_total_amount_is_not_the_fixed_number_variation"]
        self.assertFalse(counter["statement"]["binders"])
        self.assertIn("¬HasDerivAt", counter["type"])
        self.assertNotIn("approximatelyEqualAt", nodes[CHEMICAL_FORCE]["type"])
        first_order = nodes[CHEMICAL_FORCE + ".EquationThreeNineAt"]["body"]
        self.assertIn("HasDerivAt", first_order)
        self.assertIn("parameter * readout.displacementAValue", first_order)
        self.assertIn("linearizedForceAt", first_order)
        rates = nodes[CHEMICAL_FORCE + ".EquationThreeTenAt"]["body"]
        self.assertIn("massActionRatesAt", rates)
        self.assertIn("equilibriumAmountCValue", rates)
        self.assertIn("linearizedForceAt", rates)
        self.assertNotIn("readout.forceAValue", rates)
        tangent = nodes[CHEMICAL_CONTROLS + ".the_exact_force_substitution_still_agrees_to_first_order"]
        self.assertFalse(tangent["statement"]["binders"])
        self.assertRegex(tangent["type"], r"=\s*0\s*∧")
        self.assertIn("HasDerivAt", tangent["type"])
        arbitrarily_small = nodes[CHEMICAL_CONTROLS + ".arbitrarily_small_displacements_do_not_make_the_linearized_substitution_exact"]
        self.assertEqual([b["name"] for b in arbitrarily_small["statement"]["binders"] if b["hypothesis"]], ["positive"])
        self.assertIn("displacement < tolerance", arbitrarily_small["type"])
        self.assertIn("SourceFormulaAt", arbitrarily_small["type"])
        self.assertIn("massActionRatesAt", arbitrarily_small["type"])
        self.assertIn("forceLawRatesAt", arbitrarily_small["type"])
        self.assertIn(CHEMICAL_CONTROLS + ".displacedChemicalTriangleFormula",
            next(root["declarations"] for root in report["roots"] if root["root"] == arbitrarily_small["name"]))
        controlled = nodes[CHEMICAL_FORCE + ".a_relative_displacement_cutoff_gives_a_uniform_force_error_tolerance"]
        self.assertEqual([b["name"] for b in controlled["statement"]["binders"] if b["hypothesis"]],
                         ["positive", "gas", "temperature"])
        for fragment in ("0 < min", "∀ (reference displacement", "|displacement / reference|",
                         "0 < reference + displacement", "tolerance * |readout.linearizedForceAt"):
            self.assertIn(fragment, controlled["type"])
        absolute = nodes[CHEMICAL_CONTROLS + ".absolute_displacement_does_not_control_the_force_error_uniformly"]
        self.assertEqual([b["name"] for b in absolute["statement"]["binders"] if b["hypothesis"]], ["positive"])
        for fragment in ("displacement < cutoff", "displacement / reference = 1", "1 - Real.log 2"):
            self.assertIn(fragment, absolute["type"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("not an exact nonlinear kinetic claim", render(prepared, CHEMICAL_FORCE_PAGE))
        self.assertIn("microscopic reversibility remain separate", render(prepared, CHEMICAL_FORCE_PAGE))

    def test_chemical_force_relative_control_rejects_weakened_uniformity_and_smallness_claims(self) -> None:
        self.check_independent_contracts(CHEMICAL_FORCE_PAGE, include_primary=False, module_alias="ChemicalRelativeControlMutation",
            targets=[CHEMICAL_FORCE + ".a_relative_displacement_cutoff_gives_a_uniform_force_error_tolerance",
                     CHEMICAL_CONTROLS + ".absolute_displacement_does_not_control_the_force_error_uniformly"])

    def test_scf_energy_definitions_reject_changed_charge_and_double_counting(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/KohnSham1965.lean").read_text()
        index = LeanSourceIndex(source)
        names = ("Wave", "Operator", "density", "mass", "NormalizedAt", "energy", "EigenvectorAt", "MinimizesAt",
                 "realWave", "siteZero", "siteOne", "equalPhase", "exactHamiltonian", "waveVariation", "rayleighEnergy",
                 "RayleighStationaryAt", "interaction", "hartreePotential", "hartreeEnergy", "hartreeKinetic",
                 "hartreeHamiltonian", "totalEnergy", "leftHeavy", "rightHeavy", "SelfConsistentAt", "iteration")
        projection = ("import Mathlib.Analysis.Matrix.Hermitian\nimport Mathlib.Analysis.Calculus.Deriv.Basic\n"
            "import Mathlib.Tactic\nset_option autoImplicit false\nnamespace " + SCF_ENERGY + "\n"
            "noncomputable section\nopen Matrix\nopen scoped BigOperators\n" +
            "\n".join(index.resolve(SCF_ENERGY + "." + name).visible for name in names) +
            "\nend\nend " + SCF_ENERGY + "\n")
        mutations = (
            ("density", "Complex.normSq (wave site)", "(wave site).re ^ 2"),
            ("mass", "∑ site, density wave site", "density wave 0"),
            ("NormalizedAt", "mass wave = 1", "mass wave ≤ 1"),
            ("energy", "star (wave site)", "wave site"),
            ("EigenvectorAt", "(eigenvalue : Complex) * wave site", "(eigenvalue : Complex) * wave 0"),
            ("MinimizesAt", "NormalizedAt wave ∧", "True ∧"),
            ("MinimizesAt", "NormalizedAt candidate ->", "True ->"),
            ("waveVariation", "direction site", "direction 0"),
            ("rayleighEnergy", " / mass wave", ""),
            ("RayleighStationaryAt", " 0 0", " 1 0"),
            ("interaction", "!![6, 1; 1, 6]", "!![6, 0; 0, 6]"),
            ("hartreePotential", "interaction.mulVec charge", "charge"),
            ("hartreeEnergy", "(1 / 2)", "(1 : Real)"),
            ("hartreeHamiltonian", "hartreePotential charge site", "hartreePotential charge 0"),
            ("totalEnergy", "hartreeEnergy (density wave)", "2 * hartreeEnergy (density wave)"),
            ("leftHeavy", "3 / Real.sqrt 10", "2 / Real.sqrt 10"),
            ("rightHeavy", "3 / Real.sqrt 10", "2 / Real.sqrt 10"),
            ("SelfConsistentAt", "density wave", "density equalPhase"),
            ("iteration", "then leftHeavy else rightHeavy", "then leftHeavy else leftHeavy"),
        )
        self.check_literal_definition_projection(projection, SCF_MODULE, SCF_ENERGY_PAGE.definition_contract,
            tuple((SCF_ENERGY + "." + name, old, new) for name, old, new in mutations), "SCFEnergyProjection")

    def test_scf_energy_results_reject_weakened_residual_and_convergence_claims(self) -> None:
        self.check_independent_contracts(SCF_ENERGY_PAGE, include_primary=False, module_alias="SCFEnergyMutation",
            targets=[SCF_ENERGY + "." + name
            for name in ("the_hartree_energy_correction_is_exact_iff_the_input_density_is_reproduced",
                         "a_density_residual_bound_controls_the_total_energy_defect",
                         "zero_energy_changes_do_not_certify_self_consistency")])

    def test_scf_energy_graph_exposes_the_input_output_density_and_actual_cycle(self) -> None:
        report = extract_page(SCF_ENERGY_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 14)
        self.assertEqual(len(SCF_ENERGY_PAGE.exercises), 6)
        nodes = {node["name"]: node for node in report["nodes"]}
        main = nodes[SCF_ENERGY_PAGE.primary]
        self.assertFalse(main["statement"]["binders"])
        self.assertIn("4 / 5", main["type"])
        self.assertIn("7 / 5", main["type"])
        self.assertIn("∀ (limit :", main["type"])
        self.assertRegex(main["type"], r"¬(?:Filter\.)?Tendsto")
        meanings = set(report["roots"][0]["declarations"])
        self.assertTrue({SCF_ENERGY + "." + name for name in
            ("iteration", "leftHeavy", "rightHeavy", "density", "NormalizedAt", "MinimizesAt", "hartreeHamiltonian", "totalEnergy")} <= meanings)
        defect = nodes[SCF_ENERGY + ".a_frozen_density_eigenpair_has_an_exact_total_energy_defect"]
        self.assertEqual([binder["name"] for binder in defect["statement"]["binders"] if binder["hypothesis"]],
                         ["normalized", "eigen"])
        self.assertIn("density wave site - charge site", defect["type"])
        controlled = nodes[SCF_ENERGY + ".a_density_residual_bound_controls_the_total_energy_defect"]
        self.assertEqual([binder["name"] for binder in controlled["statement"]["binders"] if binder["hypothesis"]],
                         ["inputNumber", "normalized", "eigen", "residual"])
        self.assertIn("5 * tolerance ^ 2", controlled["type"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("not a continuum Coulomb solution", render(prepared, SCF_ENERGY_PAGE))
        self.assertIn("not distance from the ground state", render(prepared, SCF_ENERGY_PAGE))

    def test_density_completeness_definitions_retain_reference_candidate_and_energy_scope(self) -> None:
        module = "PhysicsLogic.Framework.DensityFunctional"
        model = "PhysicsLogic.Framework.GroundDensityModel"
        source = (ROOT / "PhysicsLogic/Framework/DensityFunctional.lean").read_text()
        index = LeanSourceIndex(source)
        projection = ("import PhysicsLogic.Philosophy.DescriptiveCompleteness\nimport Mathlib.Data.Real.Basic\n"
            "set_option autoImplicit false\nnamespace PhysicsLogic.Framework\n"
            "open PhysicsLogic.Philosophy.DescriptiveCompleteness\n"
            "universe uPotential uGroundState uDensity\n" + index.resolve(model).visible +
            "\nnamespace GroundDensityModel\nvariable {Potential : Type uPotential} "
            "{GroundState : Type uGroundState} {Density : Type uDensity}\n" +
            "\n".join(index.resolve(model + "." + name).visible for name in
                ("TotalEnergy", "toAdmissibleDensityCompletenessContext")) +
            "\nend GroundDensityModel\nend PhysicsLogic.Framework\n")
        adapter = model + ".toAdmissibleDensityCompletenessContext"
        mutations = [(model + ".TotalEnergy", " +", " -"), *[(adapter, old, new) for old, new in (
            ("physicallyAdmissible := model.admissibleDensityAt", "physicallyAdmissible := fun _ _ => True"),
            ("candidate.potential = model.potential", "True"),
            ("candidate.particleNumber = particleNumber", "True"),
            ("candidate.admissibleDensityAt density particleNumber", "model.admissibleDensityAt density particleNumber"),
            ("candidate.TotalEnergy candidate.potential density =", "candidate.TotalEnergy candidate.potential density ≤"),
            ("model.TotalEnergy model.potential density", "candidate.TotalEnergy candidate.potential density"),
            ("candidate.TotalEnergy candidate.potential density", "candidate.TotalEnergy model.potential density"),
        )]]
        self.check_literal_definition_projection(projection, module,
            "tests/semantic_review/CheckDensityCompletenessDefinitions.lean", mutations,
            "DensityCompletenessDefinitionMutant")

    def test_density_self_coverage_readback_rejects_a_weakened_result(self) -> None:
        module = "PhysicsLogic.Framework.DensityFunctional"
        page = replace(DENSITY_PAGE, module=module, directory=".", build_modules=(module,),
            contract="tests/semantic_review/CheckDensityCompletenessReadback.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=["PhysicsLogic.Framework.GroundDensityModel.self_density_completeness_iff_inhabited_selected_domain"],
            module_alias="DensityCompletenessReadbackMutant")

    def test_candidate_functional_results_retain_exactness_and_selected_route_boundaries(self) -> None:
        page = replace(DENSITY_PAGE, contract="tests/semantic_review/CheckCandidateDensityFunctional.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[DENSITY_NAMESPACE + "." + name for name in (
                "candidate_functional_completeness_iff_zero_penalty",
                "the_selected_route_rejects_a_nonzero_functional_penalty",
                "an_exact_ground_minimum_and_self_coverage_do_not_certify_the_functional")],
            module_alias="CandidateDensityFunctionalMutant")

    def test_independent_residual_diagnostic_contracts_reject_weakened_results(self) -> None:
        targets = [name for exercise in RESIDUAL_PAGE.exercises for name in exercise["roots"]
                   if name.startswith(RESIDUAL_MODULE + ".")]
        self.assertEqual(len(targets), 8)
        self.check_independent_contracts(RESIDUAL_PAGE, include_primary=False, targets=targets)

    def test_independent_quotient_diagnostic_contracts_reject_weakened_results(self) -> None:
        targets = [name for exercise in HK_QUOTIENT_PAGE.exercises for name in exercise["roots"]
                   if name.startswith(HK_QUOTIENT_MODULE + ".")]
        self.assertEqual(len(targets), 2)
        self.check_independent_contracts(HK_QUOTIENT_PAGE, include_primary=False, targets=targets)

    def test_independent_comparison_contract_rejects_a_weakened_determination(self) -> None:
        page = replace(HK_COMPARISON_PAGE, module=HK_COMPARISON, build_modules=(HK_COMPARISON,))
        self.check_independent_contracts(page, include_primary=True, targets=[page.primary])

    def test_bell_probability_contracts_reject_weakened_exclusion_and_controls(self) -> None:
        explicit = replace(BELL_PROBABILITY_PAGE, module=BELL_PROBABILITY, directory=".",
            contract="tests/semantic_review/CheckBellExplicitSpinIntegral.lean")
        self.check_independent_contracts(explicit, include_primary=True, targets=[explicit.primary],
            module_alias="BellExplicitIntegralMutant",
            source_stop_before=BELL_PROBABILITY + ".no_normalized_local_binary_spin_joint_model")
        representation = replace(explicit,
            contract="tests/semantic_review/CheckBellSpinReadoutRepresentation.lean",
            primary=BELL_PROBABILITY + ".common_law_exists_iff_explicit_local_spin_readouts")
        self.check_independent_contracts(representation, include_primary=True, targets=[representation.primary],
            module_alias="BellReadoutRepresentationMutant", source_stop_before=explicit.primary)
        page = replace(BELL_PROBABILITY_PAGE, module=BELL_PROBABILITY, directory=".",
            contract="tests/semantic_review/CheckBellProbabilityResults.lean",
            primary=BELL_PROBABILITY + ".no_common_probability_law_reproduces_actual_singlet_density_matrix")
        self.check_independent_contracts(page, include_primary=True, targets=[page.primary],
                                         module_alias="BellProbabilityResultMutant")
        self.check_independent_contracts(BELL_PROBABILITY_PAGE, include_primary=False, targets=[
            BELL_CHALLENGES + "." + name for name in (
                "no_single_null_set_works_for_all_settings", "null_set_order_preserves_the_bell_bound",
                "each_context_retains_normalization_locality_and_anticorrelation",
                "context_dependent_laws_violate_the_bell_bound",
                "continuous_readouts_match_all_five_correlations",
                "continuous_readouts_are_not_binary_spin_measurements",
                "biased_model_has_normalized_measurable_binary_readouts",
                "all_singlet_correlations_do_not_supply_the_singlet_joint_law",
                "biased_model_depends_on_the_distant_setting")])

    def test_bell_joint_statistics_reject_weakened_probability_and_moment_claims(self) -> None:
        probability = replace(BELL_PROBABILITY_PAGE, module=BELL_SCALAR, directory=".",
            contract="tests/semantic_review/CheckBellBinaryJointProbability.lean",
            primary=BELL_SCALAR + ".binary_joint_probability_eq_moments", build_modules=(BELL_SCALAR,))
        self.check_independent_contracts(probability, include_primary=True, targets=[probability.primary],
            module_alias="BellBinaryJointProbabilityMutant",
            source_stop_before=BELL_SCALAR + ".unbiased_binary_joint_law_iff_marginals_and_correlation")
        moments = replace(probability, contract="tests/semantic_review/CheckBellScalarCommonLaw.lean",
            primary=BELL_SCALAR + ".unbiased_binary_joint_law_iff_marginals_and_correlation")
        self.check_independent_contracts(moments, include_primary=True, targets=[moments.primary],
            module_alias="BellJointMomentsMutant")
        quantum = replace(BELL_PROBABILITY_PAGE, module=BELL_PROBABILITY, directory=".",
            contract="tests/semantic_review/CheckBellJointStatistics.lean")
        self.check_independent_contracts(quantum, include_primary=False, targets=[
            BELL_PROBABILITY + ".no_normalized_local_binary_spin_joint_model",
            "PhysicsLogic.Papers.Bell1964.FiniteSpinPair.actual_singlet_single_spin_means_are_zero",
            "PhysicsLogic.Papers.Bell1964.FiniteSpinPair.actual_singlet_binary_spin_probabilities"],
            module_alias="BellJointStatisticsMutant")

    def test_bell_five_correlations_have_an_independent_integral_contract(self) -> None:
        page = replace(BELL_PROBABILITY_PAGE, module=BELL_PROBABILITY, directory=".",
            contract="tests/semantic_review/CheckBellFiveCorrelations.lean",
            primary=BELL_PROBABILITY + ".no_common_probability_law_matches_five_singlet_correlations")
        self.check_independent_contracts(page, include_primary=True, targets=[page.primary],
            module_alias="BellFiveCorrelationMutant",
            source_stop_before=BELL_PROBABILITY + ".no_common_probability_law_reproduces_singlet")

    def test_bell_scalar_core_has_no_project_defined_physical_wrappers(self) -> None:
        page = replace(BELL_PROBABILITY_PAGE, module=BELL_SCALAR, directory=".",
            contract="tests/semantic_review/CheckBellScalarCommonLaw.lean",
            primary=BELL_SCALAR + ".no_common_dichotomic_law_matches_five_correlations",
            build_modules=(BELL_SCALAR,))
        self.check_independent_contracts(page, include_primary=True, targets=[page.primary],
            module_alias="BellScalarSpecificationMutant",
            source_stop_before=BELL_SCALAR + ".five_correlations_require_distant_setting_dependence")

    def test_bell_probability_definitions_reject_compiled_changes(self) -> None:
        source = (ROOT / (BELL_PROBABILITY.replace(".", "/") + ".lean")).read_text()
        index = LeanSourceIndex(source)
        average = index.resolve("PhysicsLogic.Papers.Bell1964.HiddenAverage.probabilityIntegral")
        record = index.resolve(BELL_PROBABILITY)
        first_proof = index.resolve(BELL_PROBABILITY + ".spin_outcome_is_dichotomic")
        projection = (source[:average.start] + source[record.start:first_proof.start]
                      + "\nend CommonProbabilityLaw\nend PhysicsLogic.Papers.Bell1964\n")
        projected = LeanSourceIndex(projection)
        self.assertEqual([item.kind for item in projected.declarations],
                         ["structure", *(["def"] * 5), "abbrev", "def"])
        mutations = (
            ("Normalized", "= 1", "= 0"),
            ("MeasurableResponses", "∀ setting,", "∃ setting,"),
            ("MeasurableResponses", "data.responses.right setting state", "data.responses.left setting state"),
            ("correlation", "data.responses.right b state", "data.responses.left b state"),
            ("correlation", "data.responses.right b state", "data.responses.right a state"),
            ("correlation", " *", " +"),
            ("OppositeAlmostEverywhereAt", "-singleSpinOutcomeValue", "singleSpinOutcomeValue"),
            ("OppositeAlmostEverywhereAt", "∀ᵐ state ∂data.distribution,", "∀ state,"),
            ("PerfectAnticorrelation", "= -1", "= 1"),
            ("UnitSetting", "direction.IsUnit", "direction.normSquared = 4"),
            ("ReproducesSinglet", "= singletCorrelation", "= -singletCorrelation"),
        )
        contract = (ROOT / "tests/semantic_review/CheckBellProbabilityDefinitions.lean").read_text()
        original_import = "import " + BELL_PROBABILITY + "\n"
        self.assertEqual(contract.count(original_import), 1)
        search_path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True, timeout=60).stdout.strip()
        with tempfile.TemporaryDirectory(prefix="physicslogic-bell-definitions-") as temporary:
            path = Path(temporary) / "BellProbabilityProjection.lean"
            check = Path(temporary) / "CheckProjection.lean"
            check.write_text(contract.replace(original_import, "import BellProbabilityProjection\n", 1))
            environment = {**os.environ, "LEAN_PATH": temporary + os.pathsep + search_path}
            for mutation in [None, *mutations]:
                with self.subTest(mutation=mutation or "positive control"):
                    changed = projection
                    if mutation is not None:
                        name, old, new = mutation
                        item = projected.resolve(BELL_PROBABILITY + "." + name)
                        self.assertEqual(item.raw.count(old), 1)
                        changed = projection[:item.start] + item.raw.replace(old, new) + projection[item.stop:]
                    path.write_text(changed)
                    compiled = subprocess.run([self.lean, "--root=" + temporary, "-o", str(path.with_suffix(".olean")), str(path)],
                        cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    self.assertEqual(compiled.returncode, 0, compiled.stdout)
                    checked = subprocess.run([self.lean, str(check)], cwd=ROOT, env=environment, text=True,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    if mutation is None:
                        self.assertEqual(checked.returncode, 0, checked.stdout)
                    else:
                        self.assertNotEqual(checked.returncode, 0, "Changed probability definition passed its independent contract")
                        self.assertIn("rfl", checked.stdout)

    def test_ordered_limit_definitions_reject_compiled_quantifier_changes(self) -> None:
        source = (ROOT / "PhysicsLogic/Paradigm/OrderedLimits.lean").read_text()
        index = LeanSourceIndex(source)
        family = ORDERED_LIMITS + ".ObservableLimitFamily"
        names = ("swap", "NontrivialApproaches", "RealizesFirstThenSecondAt",
                 "HasFirstThenSecondLimitAt", "CommutingLimitsAt", "NoncommutingLimitsAt")
        projection = ("import Mathlib.Topology.Instances.Real.Lemmas\n"
            "set_option autoImplicit false\nopen Filter Topology\n"
            "namespace PhysicsLogic.Paradigm.OrderedLimits\n"
            "universe uFirst uSecond uResult\n" + index.resolve(family).raw +
            "\nnamespace ObservableLimitFamily\n"
            "variable {First : Type uFirst} {Second : Type uSecond} {Result : Type uResult}\n" +
            "\n".join(index.resolve(family + "." + name).raw for name in names) +
            "\nend ObservableLimitFamily\nend PhysicsLogic.Paradigm.OrderedLimits\n")
        projected = LeanSourceIndex(projection)
        self.assertEqual([item.kind for item in projected.declarations], ["structure", *(["def"] * 6)])
        mutations = (
            ("NontrivialApproaches", "family.firstApproach.NeBot /\\ family.secondApproach.NeBot", "True"),
            ("NontrivialApproaches", " /\\ ", " \\/ "),
            ("RealizesFirstThenSecondAt", "(∀ᶠ second in family.secondApproach,", "(∀ second,"),
            ("RealizesFirstThenSecondAt", "fun first => family.valueAt first second", "fun _first => intermediate second"),
            ("RealizesFirstThenSecondAt", "family.firstApproach (nhds", "⊥ (nhds"),
            ("RealizesFirstThenSecondAt", "Tendsto intermediate family.secondApproach (nhds value)", "True"),
            ("HasFirstThenSecondLimitAt", "exists intermediate,", "forall intermediate,"),
            ("CommutingLimitsAt", "family.swap.HasFirstThenSecondLimitAt value", "family.HasFirstThenSecondLimitAt value"),
            ("NoncommutingLimitsAt", "firstValue ≠ secondValue", "firstValue = secondValue"),
        )
        contract = (ROOT / "tests/semantic_review/CheckOrderedLimitDefinitions.lean").read_text().replace(
            "import " + ORDERED_LIMITS + "\n", "import OrderedLimitProjection\n", 1)
        search_path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True, timeout=60).stdout.strip()
        with tempfile.TemporaryDirectory(prefix="physicslogic-ordered-definitions-") as temporary:
            path = Path(temporary) / "OrderedLimitProjection.lean"
            check = Path(temporary) / "CheckDefinitions.lean"
            check.write_text(contract)
            environment = {**os.environ, "LEAN_PATH": temporary + os.pathsep + search_path}
            for mutation in [None, *mutations]:
                with self.subTest(mutation=mutation or "positive control"):
                    changed = projection
                    if mutation:
                        name, old, new = mutation
                        item = projected.resolve(family + "." + name)
                        self.assertEqual(item.raw.count(old), 1)
                        changed = projection[:item.start] + item.raw.replace(old, new) + projection[item.stop:]
                    path.write_text(changed)
                    compiled = subprocess.run([self.lean, "--root=" + temporary, "-o", str(path.with_suffix(".olean")), str(path)],
                        cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    self.assertEqual(compiled.returncode, 0, compiled.stdout)
                    checked = subprocess.run([self.lean, str(check)], cwd=ROOT, env=environment, text=True,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    if mutation is None:
                        self.assertEqual(checked.returncode, 0, checked.stdout)
                    else:
                        self.assertNotEqual(checked.returncode, 0, "Changed limit definition passed the independent readback")
                        self.assertIn("rfl", checked.stdout)

    def test_ordered_limit_readbacks_reject_weakened_equivalences(self) -> None:
        page = replace(ORDERED_LIMIT_PAGE, module=ORDERED_LIMITS, directory=".",
            contract="tests/semantic_review/CheckOrderedLimitReadbacks.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[ORDERED_LIMITS + "." + name for name in (
                "volume_then_field_limit_iff_explicit_cutoffs", "field_then_volume_limit_iff_explicit_cutoffs")],
            module_alias="OrderedLimitReadbackMutant")

    def test_ordered_limit_diagnostics_reject_weakened_results(self) -> None:
        self.check_independent_contracts(ORDERED_LIMIT_PAGE, include_primary=False,
            targets=[ORDERED_CHALLENGES + "." + name for name in (
                "no_volume_cutoff_is_uniform_near_zero_field",
                "the_zero_field_value_is_not_the_positive_field_limit",
                "an_empty_approach_does_not_certify_a_magnetic_limit")])

    def test_mermin_spectral_definitions_reject_fixed_basis_substitutions(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/MerminWagner1966.lean").read_text()
        index = LeanSourceIndex(source)
        projection = source[:index.resolve(MERMIN + ".PositiveTemperature").start]
        projection += "\n" + "\n".join(index.resolve(MERMIN + "." + name).visible for name in
            ("SourceGibbsThermalStateAt", "SourceBogoliubovSpectralInnerProductAt")) + "\nend " + MERMIN + "\n"
        self.assertFalse(any(d.kind in {"theorem", "lemma"} for d in LeanSourceIndex(projection).declarations))
        mutations = [
            ("SourceOperatorReadout.inEnergyBasis", "Matrix.conjTranspose (operators.energyBasisAt channel field)",
                "operators.energyBasisAt channel field"),
            ("SourceOperatorReadout.inEnergyBasis", "Matrix.conjTranspose (operators.energyBasisAt channel field)",
                "Matrix.conjTranspose (operators.energyBasisAt channel 0)"),
            ("SourceGibbsThermalStateAt", "0 < beta", "0 ≤ beta"),
            ("SourceGibbsThermalStateAt", "operators.energyBasisAt channel field = 1 /\\",
                "operators.energyBasisAt channel field = 0 /\\"),
            ("SourceGibbsThermalStateAt", "Matrix.conjTranspose (operators.energyBasisAt channel field) = 1)",
                "Matrix.conjTranspose (operators.energyBasisAt channel field) = 0)"),
            ("SourceGibbsThermalStateAt", "operators.inEnergyBasis channel field\n                (operators.hamiltonianAt channel field) first second",
                "operators.hamiltonianAt channel field first second"),
            ("SourceGibbsThermalStateAt", "operators.inEnergyBasis channel field observable eigenstate eigenstate",
                "observable eigenstate eigenstate"),
            ("SourceBogoliubovSpectralInnerProductAt", "operators.energyAt channel field second then 0",
                "operators.energyAt channel field second then 1"),
            ("SourceBogoliubovSpectralInnerProductAt", "operators.inEnergyBasis channel field firstOperator first second",
                "firstOperator first second"),
            ("SourceBogoliubovSpectralInnerProductAt", "operators.inEnergyBasis channel field secondOperator first second",
                "secondOperator first second"),
            ("SourceBogoliubovSpectralInnerProductAt", "beta / 2 *", "beta *"),
        ]
        self.check_literal_definition_projection(projection, MERMIN,
            "tests/semantic_review/CheckMerminSpectralDefinitions.lean",
            [(MERMIN + "." + name, old, new) for name, old, new in mutations], "MerminSpectralDefinitionMutant")

    def test_mermin_spectral_readbacks_reject_weakened_reconstruction(self) -> None:
        page = replace(ORDERED_LIMIT_PAGE, module=MERMIN, directory=".",
            contract="tests/semantic_review/CheckMerminSpectralReadbacks.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[MERMIN + "." + name for name in (
                "source_gibbs_energy_coordinates_reconstruct_the_hamiltonian",
                "source_gibbs_thermal_average_is_the_fixed_coordinate_trace")],
            module_alias="MerminSpectralReadbackMutant")

    def test_mermin_spectral_controls_reject_weakened_physical_results(self) -> None:
        page = replace(ORDERED_LIMIT_PAGE,
            contract="tests/semantic_review/CheckMerminSpectralChallenges.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[MERMIN_SPECTRAL + "." + name for name in (
                "complete_gibbs_states_do_not_force_different_fields_to_commute",
                "energy_basis_coordinates_are_not_fixed_operator_entries",
                "ignoring_eigenvectors_changes_the_thermal_expectation",
                "the_hamiltonian_has_zero_source_spectral_seminorm")],
            module_alias="MerminSpectralResultMutant")

    def test_mermin_spectral_control_definitions_retain_matrices_and_weights(self) -> None:
        source = (ROOT / "tests/semantic_review/OrderedLimitChallenges.lean").read_text()
        index = LeanSourceIndex(source)
        projection = ("import " + MERMIN + "\nset_option autoImplicit false\n"
            "namespace " + MERMIN_SPECTRAL + "\nopen " + MERMIN + "\nnoncomputable section\n" +
            "\n".join(index.resolve(MERMIN_SPECTRAL + "." + name).visible for name in
                ("energy", "basis", "hamiltonian", "partition", "weight", "readout", "model")))
        projection += "\nend\nend " + MERMIN_SPECTRAL + "\n"
        self.assertEqual([d.kind for d in LeanSourceIndex(projection).declarations], ["def"] * 7)
        mutations = [
            ("energy", "![25, -25]", "![25, -24]"),
            ("basis", "field = 7", "field = -7"),
            ("basis", "4 / 5, -3 / 5", "4 / 5, 3 / 5"),
            ("hamiltonian", "field, 24; 24", "field, 0; 0"),
            ("partition", "Real.exp (-25)", "Real.exp (-24)"),
            ("weight", "Real.exp (-energy i)", "Real.exp (energy i)"),
            ("readout", "energyBasisAt := fun _ => basis", "energyBasisAt := fun _ _ => basis 7"),
            ("readout", "(Matrix.conjTranspose (basis field) * observable * basis field) i i", "observable i i"),
            ("readout", "(Matrix.conjTranspose (basis field) * firstOperator * basis field) i j", "firstOperator i j"),
            ("readout", "(Matrix.conjTranspose (basis field) * secondOperator * basis field) i j", "secondOperator i j"),
            ("model", "temperature := 1", "temperature := 2"),
        ]
        self.check_literal_definition_projection(projection, MERMIN,
            "tests/semantic_review/CheckMerminSpectralChallengeDefinitions.lean",
            [(MERMIN_SPECTRAL + "." + name, old, new) for name, old, new in mutations],
            "MerminSpectralControlDefinitionMutant", contract_module=ORDERED_CHALLENGES)

    def test_mermin_spin_definition_rejects_missing_observable_conditions(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/MerminWagner1966.lean").read_text()
        index = LeanSourceIndex(source)
        spin = index.resolve(MERMIN + ".SourceFiniteSpinAlgebraAt").visible
        projection = source[:index.resolve(MERMIN + ".PositiveTemperature").start]
        projection += "\n" + index.resolve(MERMIN + ".operatorCommutator").visible
        projection += "\n" + spin + "\nend " + MERMIN + "\n"
        self.assertFalse(any(d.kind in {"theorem", "lemma"} for d in LeanSourceIndex(projection).declarations))
        scoped_tail = spin[spin.index("(∀ otherSite ∈ operators.latticeSites,"):]
        conditional_tail = scoped_tail.replace("(∀ otherSite", "∀ otherSite").replace(
            "secondComponent) = 0)", "secondComponent) = 0")
        mutations = [
            ("(operators.spinAt site .x).IsHermitian /\\", ""),
            ("(operators.spinAt site .y).IsHermitian /\\", ""),
            ("(operators.spinAt site .z).IsHermitian", "(operators.spinAt site .x).IsHermitian"),
            (scoped_tail, conditional_tail),
            ("operators.spinAt site .x + Complex.I", "operators.spinAt site .x - Complex.I"),
            ("Complex.I • operators.spinAt site .z", "-Complex.I • operators.spinAt site .z"),
            ("model.spin + 1", "model.spin + 2"),
        ]
        self.check_literal_definition_projection(projection, MERMIN,
            "tests/semantic_review/CheckMerminSpinDefinitions.lean",
            [(MERMIN + ".SourceFiniteSpinAlgebraAt", old, new) for old, new in mutations],
            "MerminSpinDefinitionMutant")

    def test_mermin_spin_readbacks_reject_weakened_adjoint_and_reality_results(self) -> None:
        page = replace(ORDERED_LIMIT_PAGE, module=MERMIN, directory=".",
            contract="tests/semantic_review/CheckMerminSpinReadbacks.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[MERMIN + "." + name for name in (
                "source_spin_ladders_are_mutual_adjoints",
                "source_spin_components_have_real_thermal_averages")],
            module_alias="MerminSpinReadbackMutant")
        self.check_isolated_public_theorem_contracts(MERMIN, page.contract,
            [MERMIN + ".source_gibbs_average_of_hermitian_observable_is_real"], "MerminSpinRealityMutant")

    def test_mermin_spin_controls_reject_weakened_physical_boundaries(self) -> None:
        page = replace(ORDERED_LIMIT_PAGE, contract="tests/semantic_review/CheckMerminSpinChallenges.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[MERMIN_SPIN + "." + name for name in (
                "physical_spin_components_satisfy_the_source_contract",
                "skew_components_retain_commutators_ladders_and_casimir",
                "nonunitary_spin_algebra_is_rejected_despite_a_valid_gibbs_state",
                "the_skew_x_component_has_a_nonreal_normalized_state_expectation")],
            module_alias="MerminSpinResultMutant")

    def test_mermin_spin_control_definitions_retain_matrices_and_gibbs_data(self) -> None:
        source = (ROOT / "tests/semantic_review/OrderedLimitChallenges.lean").read_text()
        index = LeanSourceIndex(source)
        projection = ("import " + MERMIN + "\nset_option autoImplicit false\n"
            "namespace " + MERMIN_SPIN + "\nopen " + MERMIN + "\nnoncomputable section\n" +
            "\n".join(index.resolve(MERMIN_SPIN + "." + name).visible for name in
                ("physicalComponents", "skewComponents", "operators", "model")))
        projection += "\nend\nend " + MERMIN_SPIN + "\n"
        self.assertEqual([d.kind for d in LeanSourceIndex(projection).declarations], ["def"] * 4)
        mutations = [
            ("physicalComponents", "| .x => spinHalfX", "| .x => -spinHalfX"),
            ("physicalComponents", "| .y => spinHalfY", "| .y => spinHalfZ"),
            ("skewComponents", "!![0, 1; 1 / 4, 0]", "!![0, 1; 1 / 2, 0]"),
            ("skewComponents", "!![0, 2; 0, 0]", "!![0, 1; 0, 0]"),
            ("operators", "latticeSites := {[0, 0]}", "latticeSites := ∅"),
            ("operators", "spinAt := fun _ => components", "spinAt := fun _ _ => 0"),
            ("operators", "hamiltonianAt := fun _ _ => 0", "hamiltonianAt := fun _ _ => 1"),
            ("operators", "energyBasisAt := fun _ _ => 1", "energyBasisAt := fun _ _ => 0"),
            ("operators", "gibbsWeightAt := fun _ _ _ => 1 / 2", "gibbsWeightAt := fun _ _ _ => 1"),
            ("operators", "Matrix.trace observable / 2", "Matrix.trace observable"),
            ("model", "sourceOperatorsAt := fun _ => operators components",
                "sourceOperatorsAt := fun _ => operators physicalComponents"),
        ]
        self.check_literal_definition_projection(projection, MERMIN,
            "tests/semantic_review/CheckMerminSpinChallengeDefinitions.lean",
            [(MERMIN_SPIN + "." + name, old, new) for name, old, new in mutations],
            "MerminSpinControlDefinitionMutant", contract_module=ORDERED_CHALLENGES)

    def test_ordered_limit_graph_retains_actual_family_and_both_cutoff_orders(self) -> None:
        report = extract_page(ORDERED_LIMIT_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 21)
        self.assertEqual(len(ORDERED_LIMIT_PAGE.exercises), 12)
        nodes = {node["name"]: node for node in report["nodes"]}
        family = ORDERED_LIMITS + ".ObservableLimitFamily"
        self.assertEqual([field["name"] for field in nodes[family]["fields"]],
                         [family + "." + name for name in ("valueAt", "firstApproach", "secondApproach")])
        meanings = set(report["roots"][0]["declarations"])
        self.assertTrue({family + "." + name for name in (
            "NontrivialApproaches", "RealizesFirstThenSecondAt", "HasFirstThenSecondLimitAt", "swap")}
            <= meanings)
        self.assertTrue({MAGNETIC_LIMITS + "." + name for name in (
            "twoPhaseFamily", "polarization", "upWeight", "downWeight", "partition")} <= meanings)
        full = "PhysicsLogic.Papers.MerminWagner1966.Model"
        self.assertNotIn(full, meanings)
        certificate = next(item for item in report["roots"] if item["root"].endswith(
            "source_selected_magnetic_limit_does_not_certify_reversed_order"))
        self.assertIn(full, certificate["declarations"])
        for name in ("volume_then_field_limit_iff_explicit_cutoffs", "field_then_volume_limit_iff_explicit_cutoffs"):
            readback = nodes[ORDERED_LIMITS + "." + name]
            self.assertEqual([binder["name"] for binder in readback["statement"]["binders"]], ["response", "value"])
            self.assertFalse(any(binder["hypothesis"] for binder in readback["statement"]["binders"]))
            self.assertIn("↔", readback["type"])
            self.assertIn("epsilon", readback["type"])
            self.assertIn("delta", readback["type"])
        operators = nodes[MERMIN + ".SourceOperatorReadout"]
        self.assertIn(MERMIN + ".SourceOperatorReadout.energyBasisAt", [f["name"] for f in operators["fields"]])
        gibbs = nodes[MERMIN + ".SourceGibbsThermalStateAt"]["body"]
        for fragment in ("energyBasisAt channel field", "inEnergyBasis channel field",
                         "partitionFunctionAt", "thermalAverageAt", "conjTranspose"):
            self.assertIn(fragment, gibbs)
        spectral = nodes[MERMIN + ".SourceBogoliubovSpectralInnerProductAt"]["body"]
        for fragment in ("inEnergyBasis channel field firstOperator", "inEnergyBasis channel field secondOperator"):
            self.assertIn(fragment, spectral)
        for name in ("source_gibbs_energy_coordinates_reconstruct_the_hamiltonian",
                     "source_gibbs_thermal_average_is_the_fixed_coordinate_trace"):
            readback = nodes[MERMIN + "." + name]
            self.assertEqual([b["name"] for b in readback["statement"]["binders"] if b["hypothesis"]], ["gibbs"])
            self.assertIn("energyBasisAt channel field", readback["type"])
        commute = nodes[MERMIN_SPECTRAL + ".complete_gibbs_states_do_not_force_different_fields_to_commute"]
        self.assertFalse(commute["statement"]["binders"])
        self.assertIn("hamiltonian 7 * hamiltonian (-7) ≠", commute["type"])
        thermal = nodes[MERMIN_SPECTRAL + ".ignoring_eigenvectors_changes_the_thermal_expectation"]
        self.assertEqual([e["name"] for e in thermal["localStatementContext"]["entries"]], ["observable"])
        self.assertIn("!![1, 0; 0, -1]", thermal["localStatementContext"]["entries"][0]["value"])
        self.assertIn("7 / 25", thermal["type"])
        null = nodes[MERMIN_SPECTRAL + ".the_hamiltonian_has_zero_source_spectral_seminorm"]
        self.assertIn("SourceBogoliubovSpectralInnerProductAt", null["type"])
        self.assertIn("hamiltonian 7 0 1 ≠ 0", null["type"])
        spin = nodes[MERMIN + ".SourceFiniteSpinAlgebraAt"]["body"]
        for component in ("x", "y", "z"):
            self.assertIn("spinAt site SpinComponent." + component, spin)
        self.assertIn("IsHermitian", spin)
        adjoints = nodes[MERMIN + ".source_spin_ladders_are_mutual_adjoints"]
        self.assertEqual([b["name"] for b in adjoints["statement"]["binders"] if b["hypothesis"]],
                         ["algebra", "member"])
        self.assertIn("conjTranspose", adjoints["type"])
        real_average = nodes[MERMIN + ".source_gibbs_average_of_hermitian_observable_is_real"]
        self.assertEqual([b["name"] for b in real_average["statement"]["binders"] if b["hypothesis"]],
                         ["gibbs", "hermitian"])
        rejected = nodes[MERMIN_SPIN + ".nonunitary_spin_algebra_is_rejected_despite_a_valid_gibbs_state"]
        self.assertIn("SourceGibbsThermalStateAt", rejected["type"])
        self.assertIn("¬SourceFiniteSpinAlgebraAt", rejected["type"])
        self.assertFalse(rejected["statement"]["binders"])
        expectation = nodes[MERMIN_SPIN + ".the_skew_x_component_has_a_nonreal_normalized_state_expectation"]
        self.assertEqual([e["name"] for e in expectation["localStatementContext"]["entries"]], ["state"])
        self.assertIn("4 * Complex.I / 5", expectation["localStatementContext"]["entries"][0]["value"])
        self.assertIn("9 * Complex.I / 25", expectation["type"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("not a short-range Heisenberg model", render(prepared, ORDERED_LIMIT_PAGE))

    def test_measurement_definitions_reject_compiled_semantic_changes(self) -> None:
        module = "PhysicsLogic.Framework.LinearRelativeStateMeasurement"
        index = LeanSourceIndex((ROOT / (module.replace(".", "/") + ".lean")).read_text())
        outer = ("JointState", "ComparedState", "diagonalState", "communicatedState",
                 "correlationProjector", "outcomeComponent", "HasCertainCorrelation",
                 "HasCertainOutcome", "squaredNorm", "recordingMap", "communicationMap", "Process")
        inner = ("measuredState", "comparedState", "NormalizedInput", "MeasurementCalibration",
                 "CommunicationCalibration", "MeasurementInputs", "ComparisonInputs",
                 "toRecordAccessContext", "toCorrelationAccessContext", "HasCertainComparedOutcome",
                 "NonvacuousRecordComparisonAt")
        projection = ("import PhysicsLogic.Philosophy.Measurement\nimport Mathlib.Tactic\n"
            "import Mathlib.Algebra.BigOperators.Pi\nimport Mathlib.Data.Complex.Basic\n"
            "import Mathlib.LinearAlgebra.Pi\nset_option autoImplicit false\n"
            "namespace PhysicsLogic.Framework.CoherentRecordMeasurement\n"
            "open PhysicsLogic.Philosophy.Measurement\n"
            "variable {Outcome : Type*} [Fintype Outcome] [DecidableEq Outcome]\n" +
            "\n".join(index.resolve(COHERENT_MEASUREMENT + "." + name).raw for name in outer) +
            "\nnamespace Process\n" +
            "\n".join(index.resolve(MEASUREMENT_PROCESS + "." + name).raw for name in inner) +
            "\nend Process\nend PhysicsLogic.Framework.CoherentRecordMeasurement\n")
        projected = LeanSourceIndex(projection)
        self.assertEqual([item.kind for item in projected.declarations],
                         ["abbrev", "abbrev", *(["def"] * 9), "structure", *(["def"] * 11)])
        mutations = (
            ("diagonalState", "pair.1 = pair.2", "True"),
            ("communicatedState", "triple.2.1 = triple.2.2", "True"),
            ("outcomeComponent", "pair.1 = outcome", "pair.2 = outcome"),
            ("HasCertainCorrelation", "(∃ pair, state pair ≠ 0)", "True"),
            ("HasCertainOutcome", "∀ pair, state pair ≠ 0 -> pair.1 = outcome", "True"),
            ("squaredNorm", "Complex.normSq (state basis)", "(state basis).re"),
            ("Process.NormalizedInput", "= 1", "= 0"),
            ("Process.MeasurementCalibration", "(Pi.single outcome 1)", "(Pi.single outcome 0)"),
            ("Process.CommunicationCalibration", "(first, second, second)", "(first, first, second)"),
            ("Process.toCorrelationAccessContext", "if observer then", "if !observer then"),
            ("Process.toCorrelationAccessContext", "process.measuredState configuration ≠ 0", "True"),
            ("Process.toCorrelationAccessContext", "valueAt := Prod.fst", "valueAt := Prod.snd"),
            ("Process.HasCertainComparedOutcome", "(∃ configuration, process.comparedState configuration ≠ 0)", "True"),
            ("Process", "measurement : (Outcome -> Complex) →ₗ[Complex] JointState Outcome",
             "measurement : (Outcome -> Complex) -> JointState Outcome"),
            ("Process", "communication : JointState Outcome →ₗ[Complex] ComparedState Outcome",
             "communication : JointState Outcome -> ComparedState Outcome"),
        )
        contract = (ROOT / "tests/semantic_review/CheckMeasurementDefinitions.lean").read_text()
        original_import = "import " + module + "\n"
        self.assertEqual(contract.count(original_import), 1)
        search_path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True, timeout=60).stdout.strip()
        with tempfile.TemporaryDirectory(prefix="physicslogic-measurement-definitions-") as temporary:
            path = Path(temporary) / "MeasurementProjection.lean"
            check = Path(temporary) / "CheckDefinitions.lean"
            check.write_text(contract.replace(original_import, "import MeasurementProjection\n", 1))
            environment = {**os.environ, "LEAN_PATH": temporary + os.pathsep + search_path}
            for mutation in [None, *mutations]:
                with self.subTest(mutation=mutation or "positive control"):
                    changed = projection
                    if mutation:
                        name, old, new = mutation
                        item = projected.resolve(COHERENT_MEASUREMENT + "." + name)
                        self.assertEqual(item.raw.count(old), 1)
                        changed = projection[:item.start] + item.raw.replace(old, new) + projection[item.stop:]
                    path.write_text(changed)
                    compiled = subprocess.run([self.lean, "--root=" + temporary, "-o", str(path.with_suffix(".olean")), str(path)],
                        cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    self.assertEqual(compiled.returncode, 0, compiled.stdout)
                    checked = subprocess.run([self.lean, str(check)], cwd=ROOT, env=environment, text=True,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    if mutation is None:
                        self.assertEqual(checked.returncode, 0, checked.stdout)
                    else:
                        self.assertNotEqual(checked.returncode, 0, "Changed measurement definition passed its independent contract")
                        self.assertRegex(checked.stdout.lower(), r"rfl|type mismatch")

    def test_measurement_readbacks_reject_weakened_results(self) -> None:
        page = replace(MEASUREMENT_RECORD_PAGE, module="PhysicsLogic.Framework.LinearRelativeStateMeasurement",
            directory=".", contract="tests/semantic_review/CheckMeasurementReadbacks.lean")
        self.check_independent_contracts(page, include_primary=False,
            targets=[MEASUREMENT_PROCESS + "." + name for name in (
                "measurement_preserves_superpositions", "measurement_calibration_iff_amplitude_transport",
                "pointer_record_determination_iff_supported_value",
                "correlation_record_determination_iff_single_support")], module_alias="MeasurementReadbackMutant")

    def test_measurement_diagnostics_reject_weakened_results(self) -> None:
        self.check_independent_contracts(MEASUREMENT_RECORD_PAGE, include_primary=False,
            targets=[MEASUREMENT_CHALLENGES + "." + name for name in (
                "calibrated_communication_retains_agreement_without_a_single_outcome",
                "the_imaginary_amplitude_is_preserved_in_the_compared_state",
                "the_nonlinear_rule_calibrates_every_basis_input",
                "the_nonlinear_rule_preserves_normalization_and_selects_a_sector",
                "the_nonlinear_rule_does_not_preserve_superposition")])

    def test_measurement_graph_retains_linear_maps_and_record_fibers(self) -> None:
        report = extract_page(MEASUREMENT_RECORD_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 10)
        self.assertEqual(len(MEASUREMENT_RECORD_PAGE.exercises), 4)
        nodes = {node["name"]: node for node in report["nodes"]}
        self.assertEqual([field["name"] for field in nodes[MEASUREMENT_PROCESS]["fields"]],
                         [MEASUREMENT_PROCESS + "." + name for name in ("inputAmplitude", "measurement", "communication")])
        for name in ("measurement", "communication"):
            self.assertIn("LinearMap", nodes[MEASUREMENT_PROCESS + "." + name]["explicitType"])
        context = "PhysicsLogic.Philosophy.Measurement.RecordAccessContext"
        self.assertEqual([field["name"] for field in nodes[context]["fields"]],
                         [context + "." + name for name in ("admissible", "recordAt", "valueAt")])
        meanings = set(report["roots"][0]["declarations"])
        self.assertTrue({MEASUREMENT_CHALLENGES + "." + name for name in ("linearProcess", "coherentInput")} <= meanings)
        self.assertTrue({context + "." + name for name in ("RecordDeterminesValueAt", "RecordFiberAt")} <= meanings)
        for name in ("measurement_calibration_iff_amplitude_transport",
                     "pointer_record_determination_iff_supported_value", "correlation_record_determination_iff_single_support"):
            self.assertIn("↔", nodes[MEASUREMENT_PROCESS + "." + name]["type"])
        superposition = nodes[MEASUREMENT_PROCESS + ".measurement_preserves_superpositions"]
        self.assertNotIn("Fintype", superposition["explicitType"])
        self.assertNotIn("DecidableEq", superposition["explicitType"])
        calibration = nodes[MEASUREMENT_PROCESS + ".measurement_calibration_iff_amplitude_transport"]
        self.assertFalse(any(binder["hypothesis"] for binder in calibration["statement"]["binders"]))
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("outside linear quantum mechanics", render(prepared, MEASUREMENT_RECORD_PAGE))

    def test_bell_probability_graph_retains_law_locality_and_null_set_order(self) -> None:
        report = extract_page(BELL_PROBABILITY_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 42)
        nodes = {node["name"]: node for node in report["nodes"]}
        self.assertEqual(report["roots"][0]["declarations"], [BELL_PROBABILITY_PAGE.primary])
        self.assertEqual([binder["name"] for binder in nodes[BELL_PROBABILITY_PAGE.primary]["statement"]["binders"]
            if binder["hypothesis"]], ["normalized", "measurable", "binary"])
        representation = next(root for root in report["roots"] if root["root"] ==
            BELL_PROBABILITY + ".common_law_exists_iff_explicit_local_spin_readouts")
        self.assertFalse(any(".no_common_" in name or
            name == BELL_PROBABILITY_PAGE.primary for name in representation["proofDeclarations"]))
        self.assertEqual([field["name"] for field in nodes[BELL_PROBABILITY]["fields"]],
                         [BELL_PROBABILITY + ".distribution", BELL_PROBABILITY + ".responses"])
        finite_name = BELL_PROBABILITY + ".no_common_probability_law_matches_five_singlet_correlations"
        finite_root = next(root for root in report["roots"] if root["root"] == finite_name)
        meaning = set(finite_root["declarations"])
        self.assertTrue({BELL_PROBABILITY + "." + name for name in (
            "distribution", "responses", "Normalized", "correlation", "UnitSetting")} <= meaning)
        proof_scope = set(finite_root["proofDeclarations"])
        for unnecessary in ("MeasurableResponses", "PerfectAnticorrelation", "ReproducesSinglet",
                            "common_probability_law_satisfies_bell_inequality",
                            "equal_setting_correlation_iff_opposite_ae"):
            self.assertNotIn(BELL_PROBABILITY + "." + unnecessary, proof_scope)
        for unnecessary in ("CorrelationOrder", "orderedRingCorrelationOrder", "realCorrelationOrder",
                            "BellFramework.outcomeValue", "BellFramework.responseProduct"):
            self.assertNotIn("PhysicsLogic.Papers.Bell1964." + unnecessary, proof_scope)
        self.assertTrue({"PhysicsLogic.Papers.Bell1964." + name for name in
            ("bellDirectionA", "bellDirectionB", "bellDirectionC")} <= meaning)
        self.assertNotIn("PhysicsLogic.Papers.Bell1964.BellFramework", meaning)
        for unnecessary in ("CorrelationOrder", "orderedRingCorrelationOrder", "realCorrelationOrder",
                            "BellFramework.outcomeValue"):
            self.assertNotIn("PhysicsLogic.Papers.Bell1964." + unnecessary, meaning)
        bridge_name = "PhysicsLogic.Papers.Bell1964.BellFramework.singleSpinOutcomeValue_preserves_generic_encoding"
        bridge = next(item for item in report["roots"] if item["root"] == bridge_name)
        self.assertIn("PhysicsLogic.Papers.Bell1964.CorrelationOrder", bridge["declarations"])
        framework_roots = {selected["root"] for selected in report["roots"]
            if selected["root"].startswith("PhysicsLogic.Papers.Bell1964.BellFramework.")
            and selected["root"] != bridge_name}
        framework_roots.update(BELL_SOURCE + "." + name for name in (
            "common_probability_law_certifies_exact_source_route",
            "common_probability_law_certifies_physical_source_route"))
        order_roots = framework_roots | {bridge_name,
            BELL_PROBABILITY + ".integral_average_laws",
            BELL_CHALLENGES + ".interval_integral_realizes_the_original_average_argument"}
        for selected in report["roots"]:
            self.assertEqual("PhysicsLogic.Papers.Bell1964.BellFramework" in selected["declarations"],
                             selected["root"] in framework_roots)
            self.assertEqual("PhysicsLogic.Papers.Bell1964.CorrelationOrder" in selected["declarations"],
                             selected["root"] in order_roots)
        for name, hypotheses in (
            (BELL_PROBABILITY + ".integral_average_laws", ["normalized", "measurableLeft"]),
            ("PhysicsLogic.Papers.Bell1964.probability_integral_is_not_globally_subtractive",
                ["normalized", "nonintegrable"]),
            (BELL_SOURCE + ".common_probability_law_certifies_exact_source_route", ["normalized"]),
            (BELL_SOURCE + ".common_probability_law_certifies_physical_source_route",
                ["normalized", "measurable", "experiment", "separatedInfluenceIsInstantaneous",
                 "lorentzCausalDirection"]),
        ):
            self.assertEqual([binder["name"] for binder in nodes[name]["statement"]["binders"]
                if binder["hypothesis"]], hypotheses)
        bound = nodes[BELL_PROBABILITY + ".common_probability_law_satisfies_bell_inequality"]
        self.assertIn(BELL_PROBABILITY + ".equal_setting_correlation_iff_opposite_ae", bound["proofReferences"])
        self.assertIn(BELL_PROBABILITY + ".bell_inequality_at", bound["proofReferences"])
        selected = nodes[BELL_PROBABILITY + ".bell_inequality_at"]
        self.assertIn(BELL_SCALAR + ".three_setting_bound", selected["proofReferences"])
        self.assertEqual([binder["name"] for binder in selected["statement"]["binders"]
            if binder["hypothesis"]], ["normalized", "measurableA", "measurableB", "measurableC",
                                     "oppositeB", "oppositeC"])
        finite = nodes[finite_name]
        self.assertIn(BELL_SCALAR + ".no_common_dichotomic_law_matches_five_correlations", finite["proofReferences"])
        self.assertIn(BELL_PROBABILITY + ".five_source_correlations_iff_scalar_readouts", finite["proofReferences"])
        scalar = next(item for item in report["roots"] if item["root"] ==
            BELL_SCALAR + ".no_common_dichotomic_law_matches_five_correlations")
        self.assertEqual(scalar["declarations"], [scalar["root"]])
        self.assertEqual([binder["name"] for binder in nodes[scalar["root"]]["statement"]["binders"]
            if binder["hypothesis"]], ["normalized", "measurable", "dichotomic"])
        self.assertEqual({nodes[name]["module"] for name in scalar["proofDeclarations"]}, {BELL_SCALAR})
        self.assertTrue(any(name.endswith(".integrable_product") for name in scalar["proofDeclarations"]))
        self.assertIn("∃!", nodes[BELL_PROBABILITY +
            ".scalar_readout_is_uniquely_outcome_encoded_iff_dichotomic"]["type"])
        bridge = nodes[BELL_PROBABILITY + ".five_source_correlations_iff_scalar_readouts"]
        self.assertIn("↔", bridge["type"])
        self.assertIn("Real.sqrt", bridge["dependencies"])
        self.assertIn("Real.sqrt", bridge["explicitType"])
        physical = "PhysicsLogic.Papers.Bell1964.BellFramework."
        contextual = nodes[BELL_PROBABILITY + ".five_singlet_correlations_require_distant_setting_dependence"]
        self.assertIn(BELL_SCALAR + ".five_correlations_require_distant_setting_dependence",
                      contextual["proofReferences"])
        scalar_dependence = next(root for root in report["roots"] if root["root"] ==
            BELL_SCALAR + ".five_correlations_require_distant_setting_dependence")
        self.assertEqual(scalar_dependence["declarations"], [scalar_dependence["root"]])
        self.assertEqual({nodes[name]["module"] for name in scalar_dependence["proofDeclarations"]}, {BELL_SCALAR})
        self.assertEqual([binder["name"] for binder in nodes[scalar_dependence["root"]]["statement"]["binders"]
            if binder["hypothesis"]], ["normalized", "measurable", "dichotomic", "agreement"])
        self.assertIn(BELL_SCALAR + ".no_common_dichotomic_law_matches_five_correlations",
                      nodes[scalar_dependence["root"]]["proofReferences"])
        contextual_scope = next(root for root in report["roots"] if root["root"] == contextual["name"])
        self.assertNotIn("PhysicsLogic.Papers.Bell1964.BellFramework", contextual_scope["declarations"])
        conditions = [entry for entry in contextual["localStatementContext"]["entries"]
            if entry["propositionValued"] and not entry["defined"]]
        self.assertEqual(len(conditions), 7)
        self.assertIn("Set.univ", conditions[0]["explicitType"])
        self.assertTrue(all("AEStronglyMeasurable" in entry["explicitType"] for entry in conditions[1:6]))
        self.assertIn("MeasureTheory.integral", conditions[6]["explicitType"])
        distant = nodes[physical + "reproducing_completion_requires_distant_influence"]
        self.assertEqual([binder["name"] for binder in distant["statement"]["binders"]
            if binder["hypothesis"]], ["noLocalRepresentation", "averageConversion", "supplement"])
        lorentz = nodes[physical + "reproducing_completion_is_not_lorentz_invariant"]
        self.assertEqual([binder["name"] for binder in lorentz["statement"]["binders"]
            if binder["hypothesis"]], ["noLocalRepresentation", "averageConversion", "separation",
                                     "separatedInfluenceIsInstantaneous", "lorentzCausalDirection", "supplement"])
        self.assertNotIn(physical + "NoDistantInfluenceGivesLocalResponseDependence", nodes)
        supplement = nodes[physical + "DeterministicSupplementReproducesQuantumCorrelations"]
        self.assertNotIn("ResponsesAreDichotomic", supplement["body"])
        preservation = nodes[physical + "deterministic_correlation_supplement_iff_source_conditions"]
        self.assertIn(physical + "model_responses_are_dichotomic", preservation["proofReferences"])
        moments = nodes[BELL_SCALAR + ".unbiased_binary_joint_law_iff_marginals_and_correlation"]
        self.assertIn("↔", moments["type"])
        self.assertIn(BELL_SCALAR + ".binary_joint_probability_eq_moments", moments["proofReferences"])
        joint = nodes[BELL_PROBABILITY + ".no_normalized_local_binary_spin_joint_model"]
        self.assertEqual([binder["name"] for binder in joint["statement"]["binders"]
            if binder["hypothesis"]], ["normalized", "measurable", "binary"])
        self.assertIn(BELL_PROBABILITY_PAGE.primary, joint["proofReferences"])
        biased = nodes[BELL_CHALLENGES + ".all_singlet_correlations_do_not_supply_the_singlet_joint_law"]
        self.assertIn(BELL_CHALLENGES + ".biasedSingletResponses", biased["dependencies"])
        self.assertIn(BELL_CHALLENGES + ".intervalLaw", biased["dependencies"])
        for name in ("actual_singlet_single_spin_means_are_zero", "actual_singlet_binary_spin_probabilities"):
            self.assertIn("PhysicsLogic.Papers.Bell1964.FiniteSpinPair." + name, nodes)
        continuum = nodes[BELL_PROBABILITY + ".no_common_probability_law_reproduces_singlet"]
        self.assertIn(finite_name, continuum["proofReferences"])
        exclusion = nodes[BELL_PROBABILITY + ".no_common_probability_law_reproduces_actual_singlet_density_matrix"]
        self.assertIn("PhysicsLogic.Papers.Bell1964.FiniteSpinPair.actual_singlet_correlation_is_equation_three",
                      exclusion["proofReferences"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))

    def test_bell_scalar_dependence_rejects_a_weakened_physical_conclusion(self) -> None:
        page = replace(BELL_PROBABILITY_PAGE, module=BELL_SCALAR, directory=".",
            contract="tests/semantic_review/CheckBellScalarDependence.lean",
            primary=BELL_SCALAR + ".five_correlations_require_distant_setting_dependence",
            build_modules=(BELL_SCALAR,))
        self.check_independent_contracts(page, include_primary=True, targets=[page.primary],
            module_alias="BellScalarDependenceMutant")

    def test_bell_concrete_dependence_rejects_a_weakened_physical_conclusion(self) -> None:
        page = replace(BELL_PROBABILITY_PAGE, module=BELL_PROBABILITY, directory=".",
            contract="tests/semantic_review/CheckBellContextualProbability.lean",
            primary=BELL_PROBABILITY + ".five_singlet_correlations_require_distant_setting_dependence")
        self.check_independent_contracts(page, include_primary=True, targets=[page.primary],
            module_alias="BellContextualDependenceMutant")

    def test_bell_conditional_lorentz_result_retains_its_physical_bridges(self) -> None:
        page = replace(BELL_PROBABILITY_PAGE, module="PhysicsLogic.Papers.Bell1964", directory=".",
            contract="tests/semantic_review/CheckBellPhysicalLogic.lean",
            primary="PhysicsLogic.Papers.Bell1964.BellFramework.reproducing_completion_is_not_lorentz_invariant",
            build_modules=("PhysicsLogic.Papers.Bell1964",))
        self.check_independent_contracts(page, include_primary=True, targets=[page.primary,
            "PhysicsLogic.Papers.Bell1964.BellFramework.deterministic_correlation_supplement_iff_source_conditions"],
            module_alias="BellConditionalLorentzMutant")

    def test_bell_spin_values_compile_without_generic_operations_and_reject_changes(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/Bell1964.lean").read_text()
        index = LeanSourceIndex(source)
        prefix = "PhysicsLogic.Papers.Bell1964."
        outcome = index.resolve(prefix + "Outcome").raw
        encoding = index.resolve(prefix + "BellFramework.singleSpinOutcomeValue").raw
        contract = (ROOT / "tests/semantic_review/CheckBellSpinValues.lean").read_text().replace(
            "import PhysicsLogic.Papers.Bell1964\n", "import BellSpinProjection\n", 1)
        search_path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True, timeout=60).stdout.strip()
        mutations = (("| .plus => 1", "| .plus => 0"), ("| .minus => -1", "| .minus => 1"),
                     ("| .minus => -1", "| .minus => -2"))
        with tempfile.TemporaryDirectory(prefix="physicslogic-spin-values-") as temporary:
            path = Path(temporary) / "BellSpinProjection.lean"
            check = Path(temporary) / "CheckValues.lean"
            check.write_text(contract)
            environment = {**os.environ, "LEAN_PATH": temporary + os.pathsep + search_path}
            for mutation in [None, *mutations]:
                with self.subTest(mutation=mutation or "positive control"):
                    changed = encoding
                    if mutation:
                        old, new = mutation
                        self.assertEqual(changed.count(old), 1)
                        changed = changed.replace(old, new)
                    projection = ("import Mathlib.Data.Real.Basic\nset_option autoImplicit false\n"
                        "namespace PhysicsLogic.Papers.Bell1964\n" + outcome +
                        "\nnamespace BellFramework\n" + changed +
                        "\nend BellFramework\nend PhysicsLogic.Papers.Bell1964\n")
                    self.assertEqual([item.kind for item in LeanSourceIndex(projection).declarations], ["inductive", "def"])
                    path.write_text(projection)
                    compiled = subprocess.run([self.lean, "--root=" + temporary, "-o", str(path.with_suffix(".olean")), str(path)],
                        cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    self.assertEqual(compiled.returncode, 0, compiled.stdout)
                    checked = subprocess.run([self.lean, str(check)], cwd=ROOT, env=environment, text=True,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    if mutation is None:
                        self.assertEqual(checked.returncode, 0, checked.stdout)
                    else:
                        self.assertNotEqual(checked.returncode, 0, "Wrong spin value passed the independent readback")
                        self.assertIn("rfl", checked.stdout)

    def test_bell_encoding_preservation_rejects_a_weakened_bridge(self) -> None:
        page = replace(BELL_PROBABILITY_PAGE, module="PhysicsLogic.Papers.Bell1964", directory=".",
            contract="tests/semantic_review/CheckBellSpinBridge.lean",
            primary="PhysicsLogic.Papers.Bell1964.BellFramework.singleSpinOutcomeValue_preserves_generic_encoding")
        self.check_independent_contracts(page, include_primary=True, targets=[page.primary],
                                         module_alias="BellSpinBridgeMutant")

    def test_comparison_definitions_reject_compiled_changes_to_physical_inputs(self) -> None:
        source = (ROOT / (HK_COMPARISON.replace(".", "/") + ".lean")).read_text()
        index = LeanSourceIndex(source)
        first_proof = next(item for item in index.declarations if item.kind == "theorem")
        projection = source[:first_proof.start] + "\nend GroundStateComparison\nend PhysicsLogic.Papers.HohenbergKohn1964\n"
        projected = LeanSourceIndex(projection)
        self.assertEqual([item.kind for item in projected.declarations], ["structure", *(["def"] * 8)])
        mutations = (
            ("StateEnergyUnder", "data.kineticEnergy state +", "data.kineticEnergy state -"),
            ("GroundStateEnergyEquation", "data.groundStateFor state potential →", "(¬data.groundStateFor state potential) →"),
            ("PotentialEnergyDifferenceEquation", "data.potentialEnergy second density +", "data.potentialEnergy second density -"),
            ("StrictNondegenerateVariationalPrinciple", "data.groundEnergy potential <", "data.groundEnergy potential ≤"),
            ("StrictNondegenerateVariationalPrinciple", "data.particleNumber (data.densityOf correct) = data.particleNumber (data.densityOf candidate)", "True"),
            ("NonconstantPotentialsGiveDistinctGroundStates", "data.groundStateFor right rightPotential", "data.groundStateFor left rightPotential"),
            ("ConstantShiftPreservesGroundStates", "data.potentialsDifferOnlyByConstant first second", "data.potentialsDifferOnlyByConstant second first"),
            ("NondegenerateGroundStateUniqueness", "correct = candidate", "correct = correct"),
            ("NondegenerateGroundStateAtParticleNumber", "= number", "= number + 1"),
        )
        contract = (ROOT / "tests/semantic_review/CheckHKComparisonDefinitions.lean").read_text()
        original_import = "import " + HK_COMPARISON + "\n"
        self.assertEqual(contract.count(original_import), 1)
        search_path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True, timeout=60).stdout.strip()
        with tempfile.TemporaryDirectory(prefix="physicslogic-comparison-definitions-") as temporary:
            path = Path(temporary) / "HKComparisonProjection.lean"
            check = Path(temporary) / "CheckProjection.lean"
            check.write_text(contract.replace(original_import, "import HKComparisonProjection\n", 1))
            environment = {**os.environ, "LEAN_PATH": temporary + os.pathsep + search_path}
            for mutation in [None, *mutations]:
                with self.subTest(mutation=mutation or "positive control"):
                    changed = projection
                    if mutation is not None:
                        name, old, new = mutation
                        item = projected.resolve(HK_COMPARISON + "." + name)
                        self.assertEqual(item.raw.count(old), 1)
                        changed = projection[:item.start] + item.raw.replace(old, new) + projection[item.stop:]
                    path.write_text(changed)
                    compiled = subprocess.run([self.lean, "--root=" + temporary, "-o", str(path.with_suffix(".olean")), str(path)],
                        cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    self.assertEqual(compiled.returncode, 0, compiled.stdout)
                    checked = subprocess.run([self.lean, str(check)], cwd=ROOT, env=environment, text=True,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                    if mutation is None:
                        self.assertEqual(checked.returncode, 0, checked.stdout)
                    else:
                        self.assertNotEqual(checked.returncode, 0, "Changed physical input passed its independent definition contract")
                        self.assertIn("rfl", checked.stdout)

    def test_comparison_core_is_complete_and_used_by_the_existing_paper(self) -> None:
        report = extract_page(HK_COMPARISON_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 4)
        nodes = {node["name"]: node for node in report["nodes"]}
        main = nodes[HK_COMPARISON_PAGE.primary]
        self.assertEqual([b["name"] for b in main["statement"]["binders"] if b["hypothesis"]],
                         ["leftAdmissible", "rightAdmissible", "sameDensity", "separation", "energyEquation",
                          "differenceEquation", "variation", "shiftPreserves", "unique"])
        fields = {f["name"].removeprefix(HK_COMPARISON + ".") for f in nodes[HK_COMPARISON]["fields"]}
        self.assertEqual(fields, {"densityOf", "particleNumber", "groundEnergy", "kineticEnergy", "coulombRepulsionEnergy",
                                 "potentialEnergy", "potentialDifferenceIntegral", "groundStateFor",
                                 "nondegenerateGroundStateFor", "potentialsDifferOnlyByConstant"})
        paper = "PhysicsLogic.Papers.HohenbergKohn1964.DensityFunctionalFramework"
        meanings = set(report["roots"][0]["declarations"])
        self.assertTrue({HK_COMPARISON + "." + field for field in fields} <= meanings)
        self.assertNotIn(paper, meanings)
        self.assertTrue(all(name.startswith(HK_COMPARISON) for name in meanings))
        self.assertIn(paper, report["roots"][-1]["declarations"])
        self.assertEqual(report["moduleSources"][HK_COMPARISON_PAGE.module], "PhysicsLogic/Papers/HohenbergKohn1964.lean")
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        names = ["potential_difference_integral_is_antisymmetric", "strict_variational_inequalities_for_common_density",
                 "same_density_forces_potentials_to_differ_only_by_constant", "same_density_determines_nondegenerate_ground_state"]
        integrated = extract_page(replace(HK_COMPARISON_PAGE, primary=paper + "." + names[0], exercises=[{
            "id": "integration", "title": "Actual Paper Uses", "question": "Inspect actual proof dependencies.",
            "inspect": [paper + ".toGroundStateComparison"], "roots": [paper + "." + name for name in names[1:]],
        }]))
        for name in names:
            node = next(node for node in integrated["nodes"] if node["name"] == paper + "." + name)
            self.assertIn(HK_COMPARISON + "." + name, node["proofReferences"])
        self.assertEqual(len(integrated["roots"]), 4)

    def test_quotient_definition_contracts_reject_compiled_physical_changes(self) -> None:
        relative = Path(HK_QUOTIENT.replace(".", "/") + ".lean")
        source = (ROOT / relative).read_text()
        index = LeanSourceIndex(source)
        quotient_mutations = (
            ("StrictVariationUpTo", "¬relation.r correct candidate", "correct ≠ candidate"),
            ("StrictVariationUpTo", "framework.groundEnergy potential <", "framework.groundEnergy potential ≤"),
            ("NonconstantSeparationUpTo", "¬relation.r left right", "left ≠ right"),
            ("NondegenerateUniquenessUpTo", "relation.r correct candidate", "correct = candidate"),
            ("onClasses", "groundEnergy := framework.groundEnergy", "groundEnergy := fun potential => framework.groundEnergy potential + 1"),
            ("onClasses", "universalFunctional := framework.universalFunctional", "universalFunctional := framework.hartreeEnergy"),
            ("onClasses", "residualFunctional := framework.residualFunctional", "residualFunctional := framework.universalFunctional"),
            ("onClasses", "exactMomentumKernel := framework.exactMomentumKernel", "exactMomentumKernel := framework.exactPositionKernel"),
            ("onClasses", "externallyRealizableToFirstOrderAt := framework.externallyRealizableToFirstOrderAt", "externallyRealizableToFirstOrderAt := fun _ _ => False"),
            ("onClasses", "testedOnActualPhysicalSystems := framework.testedOnActualPhysicalSystems", "testedOnActualPhysicalSystems := fun _ => True"),
        )
        phase_mutations = (
            ("GlobalPhase", "Complex.normSq phase = 1", "0 < Complex.normSq phase"),
            ("GlobalPhase", "∃ phase : Complex, Complex.normSq phase = 1 ∧ ∀ configuration, right configuration = phase * left configuration",
             "∀ configuration, ∃ phase : Complex, Complex.normSq phase = 1 ∧ right configuration = phase * left configuration"),
        )
        groups = (
            (("Invariant", "onClasses", "StrictVariationUpTo", "NonconstantSeparationUpTo", "NondegenerateUniquenessUpTo"),
             HK_QUOTIENT_PAGE.definition_contract, quotient_mutations),
            (("GlobalPhase",), "tests/semantic_review/CheckHKPhaseDefinition.lean", phase_mutations),
        )
        search_path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True, timeout=60).stdout.strip()
        with tempfile.TemporaryDirectory(prefix="physicslogic-quotient-definitions-") as temporary:
            # A top-level fixture avoids shadowing the imported parent paper's
            # PhysicsLogic directory. All declaration namespaces stay unchanged.
            path = Path(temporary) / "HKQuotientProjection.lean"
            environment = {**os.environ, "LEAN_PATH": temporary + os.pathsep + search_path}
            for names, contract, mutations in groups:
                contract_source = (ROOT / contract).read_text()
                original_import = "import " + HK_QUOTIENT + "\n"
                self.assertEqual(contract_source.count(original_import), 1)
                projected_contract = Path(temporary) / "CheckProjection.lean"
                projected_contract.write_text(contract_source.replace(original_import, "import HKQuotientProjection\n", 1))
                declarations = [index.resolve(HK_QUOTIENT + "." + name) for name in names]
                self.assertTrue(all(item is not None and item.kind == "def" for item in declarations))
                self.assertTrue(all('"' not in item.raw for item in declarations))
                projection = (source[:index.declarations[0].start] + "\n".join(item.visible for item in declarations)
                              + "\nend " + HK_QUOTIENT + "\n")
                projected = LeanSourceIndex(projection)
                self.assertEqual([item.name for item in projected.declarations], [item.name for item in declarations])
                for mutation in [None, *mutations]:
                    with self.subTest(contract=contract, mutation=mutation or "positive control"):
                        changed = projection
                        if mutation is not None:
                            name, old, new = mutation
                            item = projected.resolve(HK_QUOTIENT + "." + name)
                            self.assertEqual(item.raw.count(old), 1)
                            changed = projection[:item.start] + item.raw.replace(old, new) + projection[item.stop:]
                        path.write_text(changed)
                        compiled = subprocess.run([self.lean, "--root=" + temporary, "-o", str(path.with_suffix(".olean")), str(path)],
                            cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                        self.assertEqual(compiled.returncode, 0, compiled.stdout)
                        checked = subprocess.run([self.lean, str(projected_contract)], cwd=ROOT, env=environment,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
                        if mutation is None:
                            self.assertEqual(checked.returncode, 0, checked.stdout)
                        else:
                            self.assertNotEqual(checked.returncode, 0, "Altered quotient definition passed its independent contract")
                            self.assertIn("rfl", checked.stdout)

    def test_quotient_graph_exposes_the_whole_adapter_and_joint_source_premises(self) -> None:
        report = extract_page(HK_QUOTIENT_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 8)
        nodes = {node["name"]: node for node in report["nodes"]}
        main = nodes[HK_QUOTIENT_PAGE.primary]
        self.assertEqual([binder["name"] for binder in main["statement"]["binders"] if binder["hypothesis"]],
                         ["invariant", "admissible", "separation", "energyEquation", "differenceEquation", "variation", "shiftPreserves", "unique"])
        paper = "PhysicsLogic.Papers.HohenbergKohn1964.DensityFunctionalFramework"
        self.assertIn(paper + ".nondegenerate_density_uniqueness_realizes_restricted_determination", main["proofReferences"])
        self.assertIn(paper + ".ground_density_realizes_variational_principle",
                      nodes[HK_QUOTIENT + ".class_ground_density_realizes_variational_principle"]["proofReferences"])
        fields = {field["name"].removeprefix(paper + ".") for field in nodes[paper]["fields"]}
        contract = LeanSourceIndex((ROOT / HK_QUOTIENT_PAGE.definition_contract).read_text()).visible
        pinned = {line.split("(onClasses f r h).", 1)[1].split()[0].split("(")[0]
                  for line in contract.splitlines() if "example : (onClasses f r h)." in line}
        self.assertEqual(pinned, fields)
        self.assertIn("phaseSetoid", nodes[HK_QUOTIENT + ".phase_class_equality_iff_global_phase"]["explicitType"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        html = render(prepared, HK_QUOTIENT_PAGE)
        self.assertIn("not a construction of continuum Coulomb wavefunctions", html)
        self.assertIn("Examples and distinctions", html)
        self.assertEqual(len(prepared["reviewExercises"]), 4)
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))

    def test_density_definition_contracts_reject_compiled_physical_changes(self) -> None:
        page = DENSITY_PAGE
        built = subprocess.run(["lake", "build", *page.build_modules], cwd=ROOT, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
        self.assertEqual(built.returncode, 0, built.stdout)
        relative = Path(page.module.replace(".", "/") + ".lean")
        source = (ROOT / page.directory / relative).read_text()
        index = LeanSourceIndex(source)
        first, last = index.declarations[0], index.declarations[-1]
        self.assertEqual({item.namespace for item in index.declarations}, {tuple(DENSITY_NAMESPACE.split("."))})
        self.assertTrue(all(item.kind in {"def", "abbrev", "structure", "theorem"} for item in index.declarations))
        # Keep the actual declaration bytes and shared context, excluding proofs.
        # Reject new interleaved commands rather than silently dropping their effects.
        for pattern in (OTHER_COMMAND, SCOPE_COMMAND):
            self.assertFalse(any(first.start <= match.start() < last.stop
                                 for match in pattern.finditer(index.visible)))
        definitions = [item for item in index.declarations if item.kind in {"def", "abbrev", "structure"}]
        self.assertEqual({item.short_name for item in definitions}, {
            "Wave", "Density", "kineticMatrix", "density", "mass", "NormalizedAt", "kineticEnergy",
            "AdmissibleAt", "positiveWave", "constrainedKinetic", "uniformDensity", "uniformWave",
            "phaseChangedWave", "context", "localizedDensity", "localizedWave", "LocalPotentialEigenstateAt",
            "GlobalPhaseEquivalent", "globallyNegatedWave",
            "totalEnergy", "ConstantShiftEquivalent", "NondegenerateGroundAt", "PotentialState",
            "potentialDetermination", "excitedPotential",
            "penalizedDensityModel",
        })
        projection = source[:first.start] + "".join(item.raw for item in definitions) + source[last.stop:]
        projected = LeanSourceIndex(projection)
        self.assertEqual([(item.name, item.raw) for item in projected.declarations],
                         [(item.name, item.raw) for item in definitions])
        mutations = (
            ("kineticMatrix", "then 2 else -1", "then 2 else 0"),
            ("density", "Complex.normSq (wave site)", "(wave site).re ^ 2"),
            ("NormalizedAt", "mass wave = 1", "mass wave ≤ 1"),
            ("kineticEnergy", "star (wave site)", "wave site"),
            ("AdmissibleAt", "(∀ site, 0 ≤ charge site) ∧", "True ∧"),
            ("constrainedKinetic", "(∑ site, Real.sqrt (charge site)) ^ 2", "(∑ site, charge site)"),
            ("context", "NormalizedAt wave ∧ kineticMatrix.mulVec wave = 0", "NormalizedAt wave ∧ True"),
            ("context", "number = 1 ∧ AdmissibleAt charge", "True ∧ AdmissibleAt charge"),
            ("LocalPotentialEigenstateAt", "(potential site : Complex) * wave site", "(potential site : Complex) * wave 0"),
            ("GlobalPhaseEquivalent", "Complex.normSq phase = 1", "0 < Complex.normSq phase"),
            ("GlobalPhaseEquivalent",
             "∃ phase : Complex, Complex.normSq phase = 1 ∧ ∀ site, right site = phase * left site",
             "∀ site, ∃ phase : Complex, Complex.normSq phase = 1 ∧ right site = phase * left site"),
            ("globallyNegatedWave", "-uniformWave site", "if site = 1 then -uniformWave site else uniformWave site"),
            ("totalEnergy", "kineticEnergy wave +", "kineticEnergy wave -"),
            ("ConstantShiftEquivalent", "∃ shift : Real, ∀ site,", "∀ site, ∃ shift : Real,"),
            ("NondegenerateGroundAt", "LocalPotentialEigenstateAt potential energy wave", "True"),
            ("NondegenerateGroundAt", "NormalizedAt candidate ->", "True ->"),
            ("NondegenerateGroundAt", "totalEnergy potential wave ≤", "totalEnergy potential wave ≥"),
            ("NondegenerateGroundAt", "GlobalPhaseEquivalent wave candidate", "density wave = density candidate"),
            ("potentialDetermination", "NondegenerateGroundAt state.potential state.energy state.wave",
                "NormalizedAt state.wave ∧ LocalPotentialEigenstateAt state.potential state.energy state.wave"),
            ("potentialDetermination", "density state.wave", "uniformDensity"),
            ("potentialDetermination", "ConstantShiftEquivalent left.potential right.potential", "left.potential = right.potential"),
            ("excitedPotential", "![-2, -4, -2]", "![-2, -2, -2]"),
            ("penalizedDensityModel", "constrainedKinetic charge + coupling", "constrainedKinetic charge - coupling"),
            ("penalizedDensityModel", "charge 0 - 1 / 3", "charge 0 - 1 / 2"),
            ("penalizedDensityModel", "^ 2", "^ 1"),
            ("penalizedDensityModel", "context.selectedModel with", "context.selectedModel with\n    particleNumber := 2"),
            ("penalizedDensityModel", "context.selectedModel with", "context.selectedModel with\n    physicalGroundEnergy := fun _ => 1"),
            ("penalizedDensityModel", "context.selectedModel with", "context.selectedModel with\n    admissibleDensityAt := fun _ _ => True"),
        )
        with tempfile.TemporaryDirectory(prefix="physicslogic-definition-mutations-") as temporary:
            path = Path(temporary) / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            environment = {**os.environ, "LEAN_PATH": temporary + os.pathsep + os.environ.get("LEAN_PATH", "")}
            for mutation in [None, *mutations]:
                with self.subTest(mutation=mutation or "positive control"):
                    changed = projection
                    if mutation is not None:
                        name, old, new = mutation
                        declaration = projected.resolve(DENSITY_NAMESPACE + "." + name)
                        self.assertIsNotNone(declaration)
                        self.assertEqual(declaration.raw.count(old), 1)
                        changed = (projection[:declaration.start] + declaration.raw.replace(old, new)
                                   + projection[declaration.stop:])
                    path.write_text(changed)
                    compiled = subprocess.run(
                        ["lake", "env", "lean", "--root=" + temporary, "-o", str(path.with_suffix(".olean")), str(path)],
                        cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT, timeout=180,
                    )
                    self.assertEqual(compiled.returncode, 0, compiled.stdout)
                    checked = subprocess.run(
                        ["lake", "env", "lean", str(ROOT / page.definition_contract)],
                        cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT, timeout=180,
                    )
                    if mutation is None:
                        self.assertEqual(checked.returncode, 0, checked.stdout)
                    else:
                        self.assertNotEqual(checked.returncode, 0, "Altered definition passed its independent contract")
                        self.assertIn("rfl", checked.stdout)

    def test_density_gauge_results_reject_lost_scope_and_physical_counterexamples(self) -> None:
        self.check_independent_contracts(DENSITY_GAUGE_PAGE, include_primary=False,
            targets=[DENSITY_NAMESPACE + "." + name for name in (
                "gauge_equivalence_laws_follow_from_the_actual_density_classification",
                "arbitrary_eigenstates_with_equal_density_need_not_have_gauge_equivalent_potentials",
                "nondegenerate_ground_state_iff_explicit_normalization_eigenstate_and_variation",
                "unequal_constant_potentials_share_the_actual_ground_density",
                "the_ground_domain_is_equivalent_to_the_explicitly_supported_domain",
                "a_nodal_eigenstate_ray_does_not_determine_unoccupied_site_potentials")],
            module_alias="DensityGaugeResultMutant")

    def test_density_gauge_graph_exposes_variation_support_and_actual_potentials(self) -> None:
        report = extract_page(DENSITY_GAUGE_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 15)
        self.assertEqual(len(DENSITY_GAUGE_PAGE.exercises), 5)
        nodes = {node["name"]: node for node in report["nodes"]}
        prefix = DENSITY_NAMESPACE + "."
        self.assertEqual([field["name"] for field in nodes[prefix + "PotentialState"]["fields"]],
            [prefix + "PotentialState." + name for name in ("potential", "energy", "wave")])
        closure = set(report["roots"][0]["declarations"])
        self.assertTrue({prefix + name for name in ("potentialDetermination", "NondegenerateGroundAt",
            "LocalPotentialEigenstateAt", "ConstantShiftEquivalent", "totalEnergy", "density", "kineticMatrix",
            "GlobalPhaseEquivalent")} <= closure)
        philosophy = "PhysicsLogic.Philosophy.Determination.EquivalenceQualifiedDeterminationContext."
        self.assertIn(philosophy + "ReducedClassifiesFullUpToAt", closure)
        self.assertIn("NondegenerateGroundAt", nodes[prefix + "potentialDetermination"]["body"])
        self.assertNotIn("≠ 0", nodes[prefix + "potentialDetermination"]["body"])
        pair = nodes[prefix + "ground_density_equality_iff_constant_potential_shift"]
        self.assertEqual([b["name"] for b in pair["statement"]["binders"] if b["hypothesis"]],
            ["leftGround", "rightGround"])
        self.assertIn("↔", pair["type"])
        support = nodes[prefix + "a_nondegenerate_ground_state_has_full_site_support"]
        self.assertEqual([b["name"] for b in support["statement"]["binders"] if b["hypothesis"]], ["ground"])
        self.assertIn(prefix + "a_nondegenerate_ground_state_has_full_site_support", pair["proofReferences"])
        domain = nodes[prefix + "the_ground_domain_is_equivalent_to_the_explicitly_supported_domain"]
        self.assertIn("↔", domain["type"])
        self.assertFalse(any(b["hypothesis"] for b in domain["statement"]["binders"]))
        recovery = nodes[prefix + "one_fully_supported_eigenstate_ray_fixes_the_potential_difference"]
        self.assertEqual([b["name"] for b in recovery["statement"]["binders"] if b["hypothesis"]],
            ["leftEquation", "rightEquation", "support", "sameRay"])
        self.assertIn("rightEnergy - leftEnergy", recovery["type"])
        derived = next(item for item in report["roots"] if item["root"] ==
            prefix + "gauge_equivalence_laws_follow_from_the_actual_density_classification")
        self.assertIn(philosophy + "classification_law_implies_equivalence_laws", derived["proofDeclarations"])
        diagnostic = nodes[prefix + "arbitrary_eigenstates_with_equal_density_need_not_have_gauge_equivalent_potentials"]
        self.assertFalse(any(b["hypothesis"] for b in diagnostic["statement"]["binders"]))
        self.assertIn("-8 / 3", diagnostic["type"])
        self.assertIn("¬NondegenerateGroundAt", diagnostic["type"])
        nodal = nodes[prefix + "a_nodal_eigenstate_ray_does_not_determine_unoccupied_site_potentials"]
        self.assertEqual([entry["name"] for entry in nodal["localStatementContext"]["entries"]], ["wave", "potential"])
        self.assertTrue(all(entry["defined"] for entry in nodal["localStatementContext"]["entries"]))
        self.assertIn("1 / 2", nodal["localStatementContext"]["entries"][0]["value"])
        self.assertIn("![0, 0, 1]", nodal["localStatementContext"]["entries"][1]["value"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("not a continuum Coulomb proof", render(prepared, DENSITY_GAUGE_PAGE))

    def test_bohm_observable_definitions_reject_changed_operators_measures_and_interpretations(self) -> None:
        source = (ROOT / "tests/semantic_review/BohmObservableChallenges.lean").read_text()
        index = LeanSourceIndex(source)
        projection = source[:index.resolve(BOHM_OBSERVABLE +
            ".the_momentum_operator_uses_the_actual_spatial_derivative").start] + "\nend\nend " + BOHM_OBSERVABLE + "\n"
        mutations = [(BOHM_OBSERVABLE + "." + name, old, new) for name, old, new in (
            ("momentumWave", "-Complex.I * deriv", "Complex.I * deriv"),
            ("momentumWave", "deriv (wave time) position", "wave time position"),
            ("operatorKineticExpectation", "(1 / 2) *", "(1 / 3) *"),
            ("guidingKineticExpectation", "guidanceVelocity time position ^ 2 / 2", "guidanceVelocity time position / 2"),
            ("guidingKineticExpectation", "GuidedDensityTransport.bornMeasure volume (wave time)", "volume"),
            ("kineticInterpretation", "value = guidingKineticExpectation time", "value = operatorKineticExpectation time"),
            ("kineticInterpretation", "mathematicalTime = physicalTime", "mathematicalTime = physicalTime + 1"),
            ("kineticInterpretation", "value = operatorKineticExpectation time", "value <= operatorKineticExpectation time"),
            ("kineticInterpretation", "mathematicalValue = physicalValue", "mathematicalValue = physicalValue + 1 / 4"),
        )]
        self.check_literal_definition_projection(projection, BOHM_PAPER,
            BOHM_OBSERVABLE_PAGE.definition_contract, mutations, "BohmObservableProjection",
            contract_module=BOHM_OBSERVABLE)

    def test_bohm_oscillator_definitions_reject_changed_wave_guidance_and_energy(self) -> None:
        source = (ROOT / "PhysicsLogic/Papers/Bohm1952.lean").read_text()
        index = LeanSourceIndex(source)
        names = ("amplitude", "phase", "phaseFactor", "wave", "energy", "guidanceVelocity", "quantumPotential")
        projection = source.split("namespace " + BOHM_PAPER + "\n", 1)[0] + (
            "namespace " + BOHM_OSCILLATOR + "\nnoncomputable section\n" +
            "\n".join(index.resolve(BOHM_OSCILLATOR + "." + name).visible for name in names) +
            "\nend\nend " + BOHM_OSCILLATOR + "\n")
        mutations = [(BOHM_OSCILLATOR + "." + name, old, new) for name, old, new in (
            ("amplitude", "Real.sqrt ((Real.sqrt Real.pi)⁻¹)", "((Real.sqrt Real.pi)⁻¹)"),
            ("amplitude", "-position ^ 2 / 2", "-position ^ 2"),
            ("phase", "-time / 2", "time / 2"),
            ("phaseFactor", "Complex.I * ", ""),
            ("wave", " * phaseFactor time", " + phaseFactor time"),
            ("energy", "-deriv phase time", "deriv phase time"),
            ("guidanceVelocity", ").im", ").re"),
            ("guidanceVelocity", " / wave time position", ""),
            ("quantumPotential", "-(1 / 2)", "(1 / 2)"),
            ("quantumPotential", "deriv (deriv amplitude)", "deriv amplitude"),
            ("quantumPotential", " / amplitude position", ""),
        )]
        self.check_literal_definition_projection(projection, BOHM_PAPER,
            "tests/semantic_review/CheckBohmOscillatorDefinitions.lean", mutations, "BohmOscillatorProjection")

    def test_bohm_observable_results_reject_lost_domain_energy_and_interpretation(self) -> None:
        self.check_independent_contracts(BOHM_OBSERVABLE_PAGE, include_primary=False,
            targets=[BOHM_OBSERVABLE + "." + name for name in (
                "the_momentum_wave_is_square_integrable",
                "kinetic_disagreement_is_compatible_with_equal_total_energy",
                "the_philosophy_library_rejects_direct_kinetic_identification")])

    def test_bohm_observable_graph_exposes_actual_wave_integrals_and_representation(self) -> None:
        report = extract_page(BOHM_OBSERVABLE_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 16)
        self.assertEqual(len(BOHM_OBSERVABLE_PAGE.exercises), 4)
        nodes = {node["name"]: node for node in report["nodes"]}
        closure = set(report["roots"][0]["declarations"])
        self.assertTrue({BOHM_OBSERVABLE + "." + name for name in (
            "momentumWave", "operatorKineticExpectation", "guidingKineticExpectation", "kineticInterpretation")} <= closure)
        self.assertTrue({BOHM_OSCILLATOR + "." + name for name in (
            "wave", "amplitude", "phase", "phaseFactor", "guidanceVelocity")} <= closure)
        self.assertIn(REPRESENTATION_CONTEXT + ".FaithfullyRepresentsAt", closure)
        self.assertIn(REPRESENTATION + ".unfaithful_representation_refutes_faithfulness",
            report["roots"][0]["proofDeclarations"])
        fields = nodes[REPRESENTATION_CONTEXT]["fields"]
        self.assertEqual(len(fields), 7)
        self.assertIn("mathematicalTime = physicalTime", nodes[BOHM_OBSERVABLE + ".kineticInterpretation"]["body"])
        self.assertIn("bornMeasure", nodes[BOHM_OBSERVABLE + ".guidingKineticExpectation"]["body"])
        self.assertIn("∫", nodes[BOHM_OBSERVABLE + ".operatorKineticExpectation"]["body"])
        self.assertIn("Complex.I", nodes[BOHM_OBSERVABLE + ".momentumWave"]["body"])
        for root in report["roots"]:
            self.assertFalse(any(b["hypothesis"] for b in nodes[root["root"]]["statement"]["binders"]))
        self.assertIn("MemLp", nodes[BOHM_OBSERVABLE + ".the_momentum_wave_is_square_integrable"]["type"])
        energy = nodes[BOHM_OBSERVABLE + ".kinetic_disagreement_is_compatible_with_equal_total_energy"]
        self.assertIn("≠", energy["type"])
        self.assertIn("quantumPotential", energy["type"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        self.assertIn("not a momentum-measurement model", render(prepared, BOHM_OBSERVABLE_PAGE))

    def test_spectral_definition_contracts_reject_well_typed_physical_changes(self) -> None:
        relative = Path("PhysicsLogic/Papers/PenziasWilson1965.lean")
        source = (ROOT / relative).read_text()
        index = LeanSourceIndex(source)
        prefix = "PhysicsLogic.Papers.PenziasWilson1965."
        names = ["ProofStageSpectrumFormulaReadout", *[
            "ProofStageSpectrumFormulaReadout." + name for name in (
                "FormulaDomainAt", "ReportedValuesAt", "NoSteeperThanWavelengthPowerAt", "SourceFormulaAt")],
            "RadioSourceSpectrum", "RadioSourceSpectrum.AccountsForWholeResidual",
            "RadioSourceSpectrum.SteeperThanReadoutBound"]
        declarations = [index.resolve(prefix + name) for name in names]
        self.assertTrue(all(declaration is not None for declaration in declarations))
        projection = "import Mathlib.Analysis.SpecialFunctions.Pow.Real\nset_option autoImplicit false\n"
        for declaration in declarations:
            self.assertIn(declaration.kind, {"structure", "def"})
            # These numeric definitions contain no strings. Mask comments so a
            # following theorem's doc comment is not attached to our namespace end.
            self.assertNotIn('"', declaration.raw)
            namespace = ".".join(declaration.namespace)
            projection += "namespace " + namespace + "\n" + declaration.visible + "\nend " + namespace + "\n"
        projected = LeanSourceIndex(projection)
        self.assertEqual([(declaration.name, declaration.kind) for declaration in projected.declarations],
                         [(declaration.name, declaration.kind) for declaration in declarations])
        mutations = (
            ("ProofStageSpectrumFormulaReadout.FormulaDomainAt",
             "readout.lowFrequencyMegacyclesPerSecondValue < readout.highFrequencyMegacyclesPerSecondValue",
             "0 < readout.highFrequencyMegacyclesPerSecondValue"),
            ("RadioSourceSpectrum.AccountsForWholeResidual", "spectrum.highFrequencyKelvin =", "spectrum.highFrequencyKelvin <="),
            ("RadioSourceSpectrum.AccountsForWholeResidual", "spectrum.lowFrequencyKelvin <=", "spectrum.lowFrequencyKelvin >="),
            ("RadioSourceSpectrum.AccountsForWholeResidual", "0 <= spectrum.lowFrequencyKelvin", "True"),
            ("RadioSourceSpectrum.SteeperThanReadoutBound", "readout.maximumWavelengthPowerValue <", "readout.maximumWavelengthPowerValue <="),
            ("ProofStageSpectrumFormulaReadout.NoSteeperThanWavelengthPowerAt",
             "readout.highFrequencyMegacyclesPerSecondValue /\n        readout.lowFrequencyMegacyclesPerSecondValue",
             "readout.lowFrequencyMegacyclesPerSecondValue /\n        readout.highFrequencyMegacyclesPerSecondValue"),
        )
        search_path = subprocess.run(
            ["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True, timeout=60).stdout.strip()
        with tempfile.TemporaryDirectory(prefix="physicslogic-spectral-definitions-") as temporary:
            path = Path(temporary) / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            # Lake prepends production paths; invoke the pinned Lean binary
            # directly so this replacement production module really wins.
            environment = {**os.environ, "LEAN_PATH": temporary + os.pathsep + search_path}
            for mutation in [None, *mutations]:
                with self.subTest(mutation=mutation or "positive control"):
                    changed = projection
                    if mutation is not None:
                        name, old, new = mutation
                        declaration = projected.resolve(prefix + name)
                        self.assertEqual(declaration.raw.count(old), 1)
                        changed = (projection[:declaration.start] + declaration.raw.replace(old, new)
                                   + projection[declaration.stop:])
                    path.write_text(changed)
                    compiled = subprocess.run(
                        [self.lean, "--root=" + temporary, "-o", str(path.with_suffix(".olean")), str(path)],
                        cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT, timeout=180)
                    self.assertEqual(compiled.returncode, 0, compiled.stdout)
                    checked = subprocess.run(
                        [self.lean, str(ROOT / RESIDUAL_PAGE.definition_contract)],
                        cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT, timeout=180)
                    if mutation is None:
                        self.assertEqual(checked.returncode, 0, checked.stdout)
                    else:
                        self.assertNotEqual(checked.returncode, 0, "Altered spectral definition passed its contract")
                        self.assertIn("rfl", checked.stdout)

    def check_isolated_public_theorem_contracts(self, module, contract, targets, alias,
            *, open_namespaces=(), elaboration_options=(), local_context="", declaration_modules=()) -> None:
        """Check exact public signatures without a weakened export breaking its clients first."""
        subprocess.run(["lake", "build", module], cwd=ROOT, check=True, stdout=sys.stderr)
        indexes = [LeanSourceIndex((ROOT / (owner.replace(".", "/") + ".lean")).read_text())
                   for owner in (module, *declaration_modules)]
        declarations = []
        for name in targets:
            matches = [declaration for index in indexes if (declaration := index.resolve(name)) is not None]
            self.assertEqual(len(matches), 1, name)
            declarations.append(matches[0])
        self.assertTrue(all(d is not None and d.kind in {"theorem", "lemma"} for d in declarations))
        namespaces = list(dict.fromkeys([*open_namespaces, *[".".join(d.namespace) for d in declarations]]))
        prefix = "import " + module + "\nset_option autoImplicit false\n"
        prefix += "".join("set_option " + option + "\n" for option in elaboration_options)
        prefix += "".join(
            "open " + namespace + "\n" for namespace in namespaces)
        prefix += local_context
        contract_source = (ROOT / contract).read_text()
        original_import = "import " + module + "\n"
        self.assertEqual(contract_source.count(original_import), 1)
        contract_source = contract_source.replace(original_import, "import " + alias + "\n", 1)
        pieces = []
        for number, declaration in enumerate(declarations):
            namespace = alias + "Exports.Case" + str(number)
            local_name = LeanSourceIndex(declaration.visible).declarations[0].name
            pieces.append(("namespace " + namespace + "\n", declaration,
                "\nend " + namespace + "\n", local_name))
            pattern = (r"(?<![\w.])(?:" + re.escape(targets[number]) + "|" +
                re.escape(declaration.short_name) + r")(?![\w'])")
            contract_source, count = re.subn(pattern, namespace + "." + local_name, contract_source)
            self.assertGreater(count, 0)
        cases = []
        for selected in [None, *range(len(declarations))]:
            source = prefix + "".join(start + (declaration.visible if number != selected else
                "theorem " + local_name + " : True := True.intro\n") + end
                for number, (start, declaration, end, local_name) in enumerate(pieces))
            cases.append((None if selected is None else targets[selected], source))
        search_path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT,
            text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True, timeout=60).stdout.strip()
        results = compile_mutation_cases(self.lean, cases, Path(alias + ".lean"), ROOT / contract,
            search_path, timeout=180, contract_source=contract_source)
        for target, compiled, checked in results:
            with self.subTest(target=target or "isolated positive control"):
                self.assertEqual(compiled.returncode, 0, compiled.stdout)
                self.assertEqual(checked.returncode, 0 if target is None else 1, checked.stdout)
                if target is not None:
                    # Replacing a theorem by True rejects both bare uses and
                    # applications; Lean reports the latter as non-functions.
                    self.assertRegex(checked.stdout.lower(), r"\btype mismatch\b|\bfunction expected at\b")

    def check_literal_definition_projection(self, projection, module, contract, mutations, alias,
            *, contract_module=None) -> None:
        subprocess.run(["lake", "build", module], cwd=ROOT, check=True, stdout=sys.stderr)
        index = LeanSourceIndex(projection)
        search_path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT,
            text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True, timeout=60).stdout.strip()
        source_contract = (ROOT / contract).read_text()
        original_import = "import " + (contract_module or module) + "\n"
        self.assertEqual(source_contract.count(original_import), 1)
        cases = [(None, projection)]
        for mutation in mutations:
            name, old, new = mutation
            item = index.resolve(name)
            self.assertEqual(item.raw.count(old), 1)
            cases.append((mutation, projection[:item.start] + item.raw.replace(old, new) + projection[item.stop:]))
        results = compile_mutation_cases(self.lean, cases, Path(alias + ".lean"), ROOT / contract,
            search_path, timeout=180,
            contract_source=source_contract.replace(original_import, "import " + alias + "\n", 1))
        for mutation, compiled, checked in results:
            with self.subTest(mutation=mutation or "positive control"):
                self.assertEqual(compiled.returncode, 0, compiled.stdout)
                if mutation is None:
                    self.assertEqual(checked.returncode, 0, checked.stdout)
                else:
                    self.assertEqual(checked.returncode, 1,
                        "Expected a normal literal-contract error, not success or an abnormal compiler exit:\n" + checked.stdout)
                    self.assertIn("rfl", checked.stdout)

    def test_mutation_workers_preserve_serial_verdicts_and_module_isolation(self) -> None:
        source = "namespace MutationCases\ndef value : Nat := 7\ntheorem claim : (7 : Nat) = 7 := rfl\nend MutationCases\n"
        contract = "import IsolatedMutationFixture\nexample : MutationCases.value = 7 := rfl\nexample : (7 : Nat) = 7 := MutationCases.claim\n"
        cases = [("positive", source),
            ("definition", source.replace("value : Nat := 7", "value : Nat := 6")),
            ("signature", source.replace("claim : (7 : Nat) = 7 := rfl", "claim : True := True.intro")),
            ("uncompilable", source.replace("claim : (7 : Nat) = 7", "claim : (7 : Nat) = 8"))]
        with tempfile.TemporaryDirectory(prefix="physicslogic-upstream-mutation-") as upstream:
            path = Path(upstream) / "IsolatedMutationFixture.lean"
            path.write_text(source)
            artifact = path.with_suffix(".olean")
            compiled = subprocess.run([self.lean, "--root=" + upstream, "-o", str(artifact), str(path)],
                cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
            self.assertEqual(compiled.returncode, 0, compiled.stdout)
            original = artifact.read_bytes()
            serial = compile_mutation_cases(self.lean, cases, path.name, None, upstream,
                timeout=60, contract_source=contract, jobs=1)
            lock = threading.Lock()
            gate = threading.Barrier(2)
            counts = {"active": 0, "peak": 0, "compiles": 0}
            real_run = subprocess.run

            def counted_run(command, **kwargs):
                with lock:
                    counts["active"] += 1
                    counts["peak"] = max(counts["peak"], counts["active"])
                    compiling = any(str(arg).startswith("--root=") for arg in command)
                    if compiling:
                        counts["compiles"] += 1
                    synchronize = compiling and counts["compiles"] <= 2
                try:
                    if synchronize:
                        gate.wait(timeout=10)
                    return real_run(command, **kwargs)
                finally:
                    with lock:
                        counts["active"] -= 1

            with patch.object(subprocess, "run", counted_run):
                concurrent = compile_mutation_cases(self.lean, cases, path.name, None, upstream,
                    timeout=60, contract_source=contract, jobs=2)
            self.assertEqual(counts, {"active": 0, "peak": 2, "compiles": 4})
            verdicts = lambda results: [(label, compiled.returncode,
                None if checked is None else checked.returncode) for label, compiled, checked in results]
            self.assertEqual(verdicts(serial), [("positive", 0, 0), ("definition", 0, 1),
                ("signature", 0, 1), ("uncompilable", 1, None)])
            self.assertEqual(verdicts(serial), verdicts(concurrent))
            self.assertIn("rfl", concurrent[1][2].stdout)
            self.assertIn("type mismatch", concurrent[2][2].stdout.lower())
            roots = [Path(compiled.args[-1]).parent for _, compiled, _ in serial + concurrent]
            self.assertEqual(len(set(roots)), 8)
            self.assertTrue(all(not root.exists() for root in roots))
            self.assertEqual(artifact.read_bytes(), original)

    def test_mutation_workers_clean_up_after_compiler_errors(self) -> None:
        roots = []
        lock = threading.Lock()

        def cannot_start(command, **_kwargs):
            root = Path(command[-1]).parent
            self.assertTrue(root.is_dir())
            with lock:
                roots.append(root)
            raise OSError("deliberate compiler startup failure")

        with patch.object(subprocess, "run", cannot_start), self.assertRaisesRegex(OSError, "deliberate"):
            compile_mutation_cases(self.lean, [(str(n), "def datum := 7") for n in range(4)],
                "FailedFixture.lean", None, "", timeout=60, contract_source="", jobs=2)
        self.assertTrue(roots)
        self.assertTrue(all(not root.exists() for root in roots))

    def test_mutation_worker_configuration_is_bounded_and_paths_stay_local(self) -> None:
        with patch.dict(os.environ):
            os.environ.pop("PHYSICSLOGIC_MUTATION_JOBS", None)
            self.assertEqual(mutation_jobs(), 2)
            for setting in ("1", "2"):
                os.environ["PHYSICSLOGIC_MUTATION_JOBS"] = setting
                self.assertEqual(mutation_jobs(), int(setting))
            for setting in ("", "0", "3", "-1", "many"):
                os.environ["PHYSICSLOGIC_MUTATION_JOBS"] = setting
                with self.assertRaisesRegex(ValueError, "must be 1 or 2"):
                    mutation_jobs()
        for jobs in (0, 3, True, "2"):
            with self.assertRaises(ValueError):
                compile_mutation_cases(self.lean, [], "Fixture.lean", None, "", timeout=60, jobs=jobs)
        for path in ("/tmp/escaped.lean", "../escaped.lean", "Fixture.txt"):
            with self.assertRaisesRegex(ValueError, "relative Lean source"):
                compile_mutation_cases(self.lean, [], path, None, "", timeout=60, jobs=1)

    def test_mutation_verdict_checks_reject_abnormal_process_exits(self) -> None:
        probe = MeaningInspectionTests()
        passed = subprocess.CompletedProcess(["lean"], 0, "")
        page = replace(THERMAL_PROBE_PAGE, module=DESCRIPTIVE_COMPLETENESS, directory=".",
            build_modules=(DESCRIPTIVE_COMPLETENESS,),
            contract="tests/semantic_review/CheckDescriptiveCompletenessResults.lean")
        target = DESCRIPTIVE_COMPLETENESS + ".not_complete_iff_empty_or_omitted"
        mutation = ("Fixture.value", "7", "6")
        for phase, code in (("compile", -9), ("compile", 2),
                            ("contract", -9), ("contract", 2), ("contract", 0)):
            failed = subprocess.CompletedProcess(["lean"], code, "rfl: type mismatch")
            result = (failed, None) if phase == "compile" else (passed, failed)
            with self.subTest(phase=phase, code=code), patch.object(subprocess, "run", return_value=passed):
                with patch(__name__ + ".compile_mutation_cases", return_value=[
                    (None, passed, passed), (mutation, *result)]):
                    with self.assertRaises(AssertionError):
                        probe.check_literal_definition_projection(
                            "namespace Fixture\ndef value : Nat := 7\nend Fixture\n",
                            DESCRIPTIVE_COMPLETENESS, "tests/semantic_review/CheckDescriptiveCompletenessDefinitions.lean",
                            [mutation], "Fixture")
                with patch(__name__ + ".compile_mutation_cases", return_value=[
                    (None, passed, passed), (target, *result)]):
                    with self.assertRaises(AssertionError):
                        probe.check_independent_contracts(page, include_primary=False,
                            targets=[target], module_alias="AbnormalContractFixture")

    def check_independent_contracts(self, page, *, include_primary, targets=None, module_alias=None,
            source_stop_before=None) -> None:
        def run(arguments, environment=None):
            return subprocess.run(["lake", *arguments], cwd=ROOT, env=environment, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)

        built = run(["build", *page.build_modules])
        self.assertEqual(built.returncode, 0, built.stdout)
        search_path = run(["env", "printenv", "LEAN_PATH"])
        self.assertEqual(search_path.returncode, 0, search_path.stdout)
        relative = Path(page.module.replace(".", "/") + ".lean")
        source = (ROOT / page.directory / relative).read_text()
        index = LeanSourceIndex(source)
        if source_stop_before is not None:
            # Later arguments can reuse formerly terminal results. Isolate the
            # indexed prefix and close its own scopes, independent of later namespaces.
            boundary = index.resolve(source_stop_before)
            self.assertIsNotNone(boundary)
            prefix = source[:boundary.start]
            prefix_index = LeanSourceIndex(prefix)
            # A dangling doc-comment must attach to a harmless data command, not `end`.
            source = prefix + "\nprivate def __independentContractPrefixBoundary : Unit := ()\n" + "".join(
                "end" + (" " + label if label else "") + "\n"
                for label, _ in reversed(prefix_index.open_scopes))
            index = LeanSourceIndex(source)
            self.assertFalse(index.open_scopes)
        if targets is None:
            targets = ([page.primary] if include_primary else []) + [
                name for exercise in page.exercises for name in exercise["roots"]]
        contract_path = ROOT / page.contract
        contract_source = None
        if module_alias:
            # A flat replacement alias keeps the real parent module import.
            contract = contract_path.read_text()
            original_import = "import " + page.module + "\n"
            self.assertEqual(contract.count(original_import), 1)
            contract_source = contract.replace(original_import, "import " + module_alias + "\n", 1)
            relative = Path(module_alias.replace(".", "/") + ".lean")
        cases = [(None, source)]
        for target in targets:
            declaration = index.resolve(target)
            self.assertIsNotNone(declaration)
            replacement = f"theorem {declaration.short_name} : True := True.intro\n\n"
            cases.append((target, source[:declaration.start] + replacement + source[declaration.stop:]))
        # Direct pinned Lean invocation preserves replacement-module precedence;
        # Lake builds stay serial, outside the isolated compiler workers.
        results = compile_mutation_cases(self.lean, cases, relative, contract_path,
            search_path.stdout.strip(), timeout=300, contract_source=contract_source)
        for target, compiled, checked in results:
            with self.subTest(target=target or "positive control"):
                self.assertEqual(compiled.returncode, 0, compiled.stdout)
                if target is None:
                    self.assertEqual(checked.returncode, 0, checked.stdout)
                else:
                    self.assertEqual(checked.returncode, 1,
                        "Expected a normal theorem-contract error, not success or an abnormal compiler exit:\n" + checked.stdout)
                    self.assertRegex(checked.stdout.lower(), r"type mismatch|invalid field notation|function expected at")

    def test_forecast_graph_retains_actual_information_and_evolution_semantics(self) -> None:
        report = extract_page(FORECAST_PAGE)
        validate_report(report)
        self.assertEqual(report["primaryRoot"], FORECAST_PAGE.primary)
        self.assertEqual(len(report["roots"]), 8)
        self.assertEqual(len(FORECAST_PAGE.exercises), 5)
        self.assertEqual(report["moduleSources"][FORECAST_MODULE],
                         "tests/consumer/PhysicsLogicConsumer/ClassicalDynamics.lean")
        meanings = set(report["roots"][0]["declarations"])
        self.assertTrue({FINITE_INFORMATION + ".PossibleOutcomeAt",
                         FINITE_INFORMATION + ".UniformForecastAt",
                         FINITE_INFORMATION + ".HasUniformForecastAt",
                         "PhysicsLogic.Paradigm.Dynamics.Dynamics.evolves",
                         FORECAST_MODULE + ".flow", FORECAST_MODULE + ".dynamics",
                         FORECAST_NAMESPACE + ".compatible"} <= meanings)
        nodes = {node["name"]: node for node in report["nodes"]}
        readback = nodes[DYNAMICS + ".total_deterministic_evolution_iff_unique_successors"]
        self.assertIn("↔", readback["type"])
        self.assertEqual([binder["name"] for binder in readback["statement"]["binders"]], ["State", "Time", "dynamics"])
        self.assertFalse(any(binder["hypothesis"] for binder in readback["statement"]["binders"]))
        self.assertIn("∀", nodes[DYNAMICS + ".Dynamics.ForwardTotal"]["body"])
        self.assertNotIn(DYNAMICS + ".Dynamics.WellPosedForwardEvolution", nodes)
        threshold = next(item for item in report["roots"] if item["root"].endswith(
            "unique_threshold_evolution_does_not_supply_continuous_dependence"))
        self.assertTrue({FORECAST_NAMESPACE + ".thresholdStep", FORECAST_NAMESPACE + ".thresholdDynamics",
                         DYNAMICS + ".Dynamics.TotalDeterministicEvolution"} <= set(threshold["declarations"]))
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))
        html = render(prepared, FORECAST_PAGE)
        self.assertIn('<a href="../papers/Lorenz1963.html">', html)
        self.assertIn("not numerical results attributed to those papers", html)
        self.assertNotIn("Original paper: Guth", html)

    def test_density_graph_retains_all_model_fields_and_the_parametric_readback(self) -> None:
        report = extract_page(DENSITY_PAGE)
        validate_report(report)
        self.assertEqual(report["primaryRoot"], DENSITY_PAGE.primary)
        self.assertEqual(len(report["roots"]), 16)
        nodes = {node["name"]: node for node in report["nodes"]}
        model = "PhysicsLogic.Framework.GroundDensityModel"
        fields = {item["name"] for item in nodes[model]["fields"]}
        self.assertEqual(fields, {model + "." + name for name in (
            "state", "potential", "density", "particleNumber", "densityOf", "particleNumberOf",
            "groundStateAt", "admissibleDensityAt", "externalPotentialEnergy",
            "universalInternalEnergy", "physicalGroundEnergy")})
        self.assertTrue(fields <= set(report["roots"][0]["declarations"]))
        readback = nodes[DENSITY_NAMESPACE + ".the_density_minimum_has_an_explicit_fixed_number_readback"]
        self.assertEqual([binder["name"] for binder in readback["statement"]["binders"]], ["wave", "number"])
        self.assertTrue(all(not binder["hypothesis"] for binder in readback["statement"]["binders"]))
        self.assertIn("↔", readback["type"])
        self.assertIn("kineticMatrix.mulVec", readback["type"])
        self.assertIn("∀ (candidate : Density)", readback["type"])
        phase = nodes[DENSITY_NAMESPACE + ".GlobalPhaseEquivalent"]
        self.assertIn("∃ phase", phase["body"])
        self.assertIn("Complex.normSq phase = 1", phase["body"])
        orbit = nodes[DENSITY_NAMESPACE + ".normalized_ground_vectors_are_exactly_one_global_phase_orbit"]
        self.assertEqual([binder["name"] for binder in orbit["statement"]["binders"] if binder["hypothesis"]], ["normalized"])
        self.assertIn("↔", orbit["type"])
        control = nodes[DENSITY_NAMESPACE + ".global_phase_freedom_refutes_literal_ground_wave_uniqueness"]
        self.assertEqual(control["statement"]["binders"], [])
        self.assertIn("uniformWave ≠ globallyNegatedWave", control["type"])
        self.assertIn(DENSITY_NAMESPACE + ".a_global_phase_preserves_density_and_energy", control["proofReferences"])
        obstruction = nodes[DENSITY_NAMESPACE + ".LocalPotentialEigenstateAt"]
        self.assertIn(DENSITY_NAMESPACE + ".kineticMatrix", obstruction["dependencies"])
        representability = next(exercise for exercise in DENSITY_PAGE.exercises if exercise["id"] == "potential-representability")
        self.assertIn(DENSITY_NAMESPACE + ".density", nodes[representability["roots"][-1]]["dependencies"])
        completeness = nodes[model + ".density_completeness_iff_domain_coverage_and_energy_agreement"]
        self.assertFalse(any(b["hypothesis"] for b in completeness["statement"]["binders"]))
        for fragment in ("candidate.potential = model.potential", "candidate.particleNumber = particleNumber",
                         "candidate.admissibleDensityAt", "candidate.universalInternalEnergy",
                         "model.universalInternalEnergy", "∃ density", "∀ (density"):
            self.assertIn(fragment, completeness["type"])
        self_coverage = nodes[model + ".self_density_completeness_iff_inhabited_selected_domain"]
        for absent in ("groundStateAt", "TotalEnergy", "VariationalCalculation"):
            self.assertNotIn(absent, self_coverage["type"])
        candidate = nodes[DENSITY_NAMESPACE + ".penalizedDensityModel"]
        self.assertIn("coupling * (charge 0 - 1 / 3) ^ 2", candidate["body"])
        characterization = nodes[DENSITY_NAMESPACE + ".candidate_functional_completeness_iff_zero_penalty"]
        self.assertIn("↔ coupling = 0", " ".join(characterization["type"].split()))
        self.assertIn(completeness["name"], characterization["proofReferences"])
        boundary = nodes[DENSITY_NAMESPACE + ".an_exact_ground_minimum_and_self_coverage_do_not_certify_the_functional"]
        self.assertEqual([b["name"] for b in boundary["statement"]["binders"] if b["hypothesis"]], ["positive"])
        self.assertIn("NonvacuousGroundDensityVariationalAt", boundary["type"])
        self.assertIn("CompleteAt", boundary["type"])
        self.assertIn("IncompleteAt", boundary["type"])
        fixed = nodes[DENSITY_NAMESPACE + ".the_selected_route_rejects_a_nonzero_functional_penalty"]
        self.assertIn("PhysicsLogic.Framework.DensityFunctionalContext.established_variational_principle_exposes_selected_semantics",
            fixed["proofReferences"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        html = render(prepared, DENSITY_PAGE)
        self.assertIn("Examples and distinctions", html)
        self.assertEqual(len(prepared["reviewExercises"]), 8)
        self.assertIn("not a continuum Coulomb system", html)
        self.assertIn('href="DensityVariational.html"', html)
        self.assertEqual(report["moduleSources"][DENSITY_MODULE],
                         "tests/consumer/PhysicsLogicConsumer/CondensedMatter/DensityVariational.lean")
        self.assertIn(DENSITY_PAGE.definition_contract, source_snapshot(ROOT))
        self.assertIn('href="../../tests/semantic_review/CheckDensityDefinitions.lean"', html)
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))

    def test_residual_graph_retains_record_admissibility_and_joint_origin_premises(self) -> None:
        report = extract_page(RESIDUAL_PAGE)
        validate_report(report)
        self.assertEqual(len(report["roots"]), 13)
        nodes = {node["name"]: node for node in report["nodes"]}
        context = "PhysicsLogic.Philosophy.Measurement.RecordAccessContext"
        fields = {field["name"] for field in nodes[context]["fields"]}
        self.assertEqual(fields, {context + "." + name for name in ("admissible", "recordAt", "valueAt")})
        self.assertTrue(fields <= set(report["roots"][0]["declarations"]))
        self.assertIn(RESIDUAL_RECORD + ".Estimate.errorKelvin", report["roots"][0]["declarations"])
        readback = nodes[RESIDUAL_RECORD + ".record_constraint_iff_interval"]
        self.assertEqual(len(readback["statement"]["binders"]), 3)
        self.assertTrue(all(not binder["hypothesis"] for binder in readback["statement"]["binders"]))
        self.assertIn("↔", readback["type"])
        origin = nodes[RESIDUAL_PAGE.exercises[-1]["roots"][0]]
        self.assertEqual([binder["name"] for binder in origin["statement"]["binders"] if binder["hypothesis"]],
                         ["nonnegativeError", "nonnegativeOther", "resolved"])
        self.assertIn("otherBound + uncertainty < center", origin["type"])
        bounded = nodes[RESIDUAL_MODULE + ".boundedOrigin"]
        self.assertIn(RESIDUAL_RECORD + ".recordAccess", bounded["dependencies"])
        self.assertIn(RESIDUAL_MODULE + ".UncertainComponents.toResidualEstimate", bounded["dependencies"])
        componentBox = nodes[FOREGROUND_ERRORS + ".component_box_fits_residual_record_iff"]
        self.assertEqual([binder["name"] for binder in componentBox["statement"]["binders"] if binder["hypothesis"]],
                         ["totalNonnegative", "atmosphereNonnegative", "ohmicNonnegative"])
        self.assertIn("|readout.centralSubtraction - center|", componentBox["type"])
        for index, bound in enumerate(("totalBound", "atmosphereBound", "ohmicBound"), start=3):
            refs = componentBox["statement"]["binders"][index]["references"]
            self.assertEqual(refs["binders"], [0])
            self.assertIn(FOREGROUND_ERRORS + ".Readout." + bound, refs["declarations"])
            self.assertNotIn(RESIDUAL_RECORD + ".recordAccess", refs["declarations"])
        conclusionRefs = componentBox["statement"]["conclusionReferences"]
        self.assertEqual(conclusionRefs["binders"], [0, 1, 2])
        self.assertIn(RESIDUAL_RECORD + ".recordAccess", conclusionRefs["declarations"])
        self.assertIn(FOREGROUND_ERRORS + ".Readout.ComponentErrorsBounded", conclusionRefs["declarations"])
        readout = nodes[FOREGROUND_ERRORS + ".Readout"]
        self.assertEqual({field["name"] for field in readout["fields"]},
                         {FOREGROUND_ERRORS + ".Readout." + name for name in
                          ("totalCenter", "atmosphereCenter", "ohmicCenter", "backlobe", "totalBound", "atmosphereBound", "ohmicBound")})
        bridge = nodes[FOREGROUND_ERRORS + ".Readout.toResidualEstimate"]
        self.assertIn(FOREGROUND_ERRORS + ".Readout.actualSubtraction", bridge["dependencies"])
        self.assertIn(RESIDUAL_RECORD + ".Estimate", bridge["dependencies"])
        self.assertIn("center - readout.actualSubtraction errors", bridge["body"])
        physical = nodes[RESIDUAL_MODULE + ".bounded_source_components_still_give_positive_actual_subtraction"]
        self.assertIn(FOREGROUND_ERRORS + ".bounded_components_give_a_recentered_residual_record", physical["proofReferences"])
        self.assertIn(context + ".record_constraint_holds_on_compatible_configuration", physical["proofReferences"])
        exclusion = nodes[RADIO_SPECTRUM + ".a_steeper_spectrum_cannot_account_for_the_whole_residual"]
        self.assertEqual([binder["name"] for binder in exclusion["statement"]["binders"] if binder["hypothesis"]],
                         ["domain", "bound", "steeper"])
        self.assertIn(RADIO_SPECTRUM + ".AccountsForWholeResidual", exclusion["dependencies"])
        self.assertEqual(len(nodes[RADIO_SPECTRUM]["fields"]), 2)
        partial = nodes[RESIDUAL_MODULE + ".a_steep_partial_contribution_survives_the_whole_explanation_test"]
        self.assertIn(exclusion["name"], partial["proofReferences"])
        prepared = prepare_report(report, source_snapshot(ROOT), {"schemaVersion": 1, "records": []})
        html = render(prepared, RESIDUAL_PAGE)
        self.assertIn("not a sampling distribution or a confidence level", html)
        self.assertIn("additional bound on other contributions is a diagnostic assumption", html)
        self.assertIn("not new observations or revised historical error bars", html)
        self.assertTrue(all(node["review"]["status"] == "pending" for node in prepared["nodes"]))

    def test_incomplete_graph_and_nonfoundational_axioms_fail_closed(self) -> None:
        for modification in ("closure", "axioms", "fields", "edge", "duplicate"):
            report = deepcopy(self.report)
            if modification == "closure": report["roots"][0]["declarations"].pop()
            if modification == "axioms": report["roots"][0]["axioms"].append("unsupported")
            if modification == "fields":
                node = next(item for item in report["nodes"] if item["name"] == "Stray.Child")
                node["dependencies"].remove("Stray.Child.unusedRestriction")
            if modification == "edge": report["nodes"][0]["dependencies"].append("missing")
            if modification == "duplicate": report["nodes"].append(report["nodes"][0])
            with self.subTest(modification=modification), self.assertRaises(ValueError):
                validate_report(report)

    def test_meaning_groups_match_independent_mutual_reachability(self) -> None:
        # Exhaust every directed graph on three nodes, including self-loops.
        names = ["a", "b", "c"]
        for mask in range(1 << 9):
            edges = {name: [other for j, other in enumerate(names) if mask & (1 << (3 * i + j))]
                     for i, name in enumerate(names)}
            reach = {name: {name, *edges[name]} for name in names}
            for middle in names:
                for name in names:
                    if middle in reach[name]:
                        reach[name].update(reach[middle])
            report = {"nodes": [{"name": name, "dependencies": edges[name]} for name in names],
                      "externalNodes": []}
            for start in names:
                groups = meaning_groups(report, start)
                actual = [name for group in groups for name in group["declarations"]]
                self.assertEqual(sorted(actual), sorted(reach[start]))
                positions = {name: i for i, group in enumerate(groups) for name in group["declarations"]}
                for group in groups:
                    members = group["declarations"]
                    expected = {name for name in reach[start]
                                if name in reach[members[0]] and members[0] in reach[name]}
                    self.assertEqual(set(members), expected)
                    self.assertEqual(group["recursive"], len(members) > 1 or members[0] in edges[members[0]])
                for name in actual:
                    for dependency in edges[name]:
                        self.assertLessEqual(positions[dependency], positions[name])
                reversed_report = {"nodes": list(reversed(report["nodes"])), "externalNodes": []}
                self.assertEqual(groups, meaning_groups(reversed_report, start))

    def test_complete_specification_groups_preserve_real_fields_and_deep_chains(self) -> None:
        report = prepare_report(deepcopy(self.report), self.review_sources(), {"schemaVersion": 1, "records": []})
        validate_report(report)
        for root in report["roots"]:
            names = [name for group in root["meaningGroups"] for name in group["declarations"]]
            self.assertEqual(sorted(names), root["declarations"])
        groups = meaning_groups(report, "localClaim")
        self.assertTrue(any("Stray.Child" in group["declarations"] and
                            "Stray.Child.unusedRestriction" in group["declarations"] and
                            group["recursive"] for group in groups))
        chain = {"nodes": [{"name": str(i), "dependencies": [str(i + 1)] if i < 1999 else []}
                            for i in range(2000)], "externalNodes": []}
        self.assertEqual([group["declarations"] for group in meaning_groups(chain, "0")],
                         [[str(i)] for i in reversed(range(2000))])

    def test_incomplete_misclassified_or_misordered_specification_groups_fail_closed(self) -> None:
        for mutation in ("missing", "omitted", "duplicate", "order", "recursive"):
            report = prepare_report(deepcopy(self.report), self.review_sources(), {"schemaVersion": 1, "records": []})
            groups = report["roots"][0]["meaningGroups"]
            if mutation == "missing": del report["roots"][0]["meaningGroups"]
            if mutation == "omitted": groups.pop()
            if mutation == "duplicate": groups.append(deepcopy(groups[0]))
            if mutation == "order": groups.reverse()
            if mutation == "recursive": groups[0]["recursive"] = not groups[0]["recursive"]
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                validate_report(report)

    def test_export_escapes_html_and_preserves_the_authoritative_data(self) -> None:
        report = prepare_report(deepcopy(self.report), self.review_sources(), {"schemaVersion": 1, "records": []})
        root = next(node for node in report["nodes"] if node["name"] == "localClaim")
        root["type"] = '</script><img src=x onerror="alert(1)">'
        html = render(report)
        self.assertNotIn('<img src=x', html)
        self.assertIn('&lt;/script&gt;', html)
        payload = html.split('<script type="application/json" id="graph-data">')[1].split('</script>')[0]
        self.assertEqual(json.loads(payload), report)


def regression_failures() -> list[str]:
    workers = mutation_jobs()
    started = time.monotonic()
    output = io.StringIO()
    result = unittest.TextTestRunner(stream=output).run(
        unittest.defaultTestLoader.loadTestsFromTestCase(MeaningInspectionTests))
    if not result.wasSuccessful():
        return [output.getvalue()]
    if result.testsRun == 0:
        return ["No meaning-inspection regression tests were discovered."]
    print(f"Meaning-inspection regressions passed: {result.testsRun} tests in "
          f"{time.monotonic() - started:.1f}s; configured physics mutation workers: {workers}, "
          "serial Lake builds, no reused test verdicts.", flush=True)
    return []


def browser_fixture(local_context: bool = False, applied_predicates: bool = False) -> str:
    """Compile the real layout fixtures without retaining their build artifacts."""
    try:
        MeaningInspectionTests.setUpClass()
        selected = ("Stray.localData", "Stray.unusedLocal", "Stray.shadowedLocal", "Stray.localProof", "Stray.nestedLocal") if local_context else (
            "diamondClaim", "hiddenClaim", "contextualClaim", "restrictedClaim")
        if applied_predicates:
            selected = ("Stray.scopedPredicateClaim", "Stray.localPredicate", "Stray.proofIndexedClaim", "externalPredicate")
        result = MeaningInspectionTests.invoke("--display-namespace", "Stray", "SelectedFixture", *selected)
        if result.returncode:
            raise RuntimeError(result.stdout)
        report = load_json(result.stdout)
        report["primaryRoot"] = selected[0]
        report["reviewExercises"] = [{
            "id": "hidden-fields", "title": "Implicit and instance fields",
            "question": "Does the compiled structure retain its implicit parameter, instance and restriction in declaration order? This is a tooling diagnostic, not physics.",
            "inspect": ["Stray.HiddenInputs"], "roots": ["hiddenClaim"],
        }, {
            "id": "dependent-fields", "title": "Dependent field types under shared parameters",
            "question": "Which parameters, earlier fields, and instance does each stored field actually use? The proposition-valued structure must keep its premise as well.",
            "inspect": ["Stray.DependentInputs", "Stray.RestrictedValue"], "roots": ["contextualClaim", "restrictedClaim"],
        }]
        if local_context:
            report["reviewExercises"] = [{
                "id": "local-scope", "title": "Local data and proof scope",
                "question": "Inspect assigned values, unused bindings, shadowing, and defined proofs without promoting them to free assumptions. Nested expressions keep their own scope. This is a compiled tooling diagnostic, not physics.",
                "inspect": ["Stray.calibrated"], "roots": list(selected[1:]),
            }]
        if applied_predicates:
            report["reviewExercises"] = [{
                "id": "applied-predicates", "title": "Actual arguments in one predicate expansion",
                "question": "Inspect implicit instances, proof arguments and assigned local values while keeping external predicates unexpanded. This is a compiled tooling diagnostic, not physics.",
                "inspect": ["Stray.Law"], "roots": list(selected[1:]),
            }]
        sources = {name: hashlib.sha256((MeaningInspectionTests.root / name).read_bytes()).hexdigest()
                   for name in ("PhysicsLogic/InspectionFixture.lean", "SelectedFixture.lean")}
        sources.update({name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                        for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")})
        report = prepare_report(report, sources, {"schemaVersion": 1, "records": []})
        page = replace(GUTH_PAGE, filename="StructureLayoutFixture.html", title="Structure Layout Diagnostic",
                       subtitle="Ordered fields, hidden bindings, and both diamond parents.",
                       scope="Synthetic Lean inspector fixture, not a physics argument or human semantic approval.",
                       source_label="Inspector regression fixture", source_link="", source_note="Compiled from the isolated Lean test fixture.",
                       primary=selected[0], exercises=report["reviewExercises"])
        if local_context:
            page = replace(page, filename="LocalStatementContextFixture.html", title="Local Statement Context Diagnostic",
                           subtitle="Assigned values, hypotheses, and their exact ordered scope.")
        if applied_predicates:
            page = replace(page, filename="AppliedPredicateFixture.html", title="Applied Predicate Diagnostic",
                           subtitle="One checked substitution in the original parameter scope.")
        return render(report, page, asset_prefix=(ROOT / "docs/review").as_uri() + "/")
    finally:
        MeaningInspectionTests.doClassCleanups()


def comparison_fixtures() -> dict:
    """Compiled semantic variants and a second printing of unchanged Lean."""
    try:
        MeaningInspectionTests.setUpClass()
        cls = MeaningInspectionTests

        def capture(*display_arguments: str) -> dict:
            result = cls.invoke(*display_arguments, "SelectedFixture", *ROOTS)
            if result.returncode:
                raise RuntimeError(result.stdout)
            sources = {name: hashlib.sha256((cls.root / name).read_bytes()).hexdigest()
                       for name in ("PhysicsLogic/InspectionFixture.lean", "SelectedFixture.lean")}
            sources.update({name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                            for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")})
            return prepare_report(load_json(result.stdout), sources, {"schemaVersion": 1, "records": []})

        before = capture()
        opened = capture("--open-namespace", "Stray")
        revised = PRODUCTION.replace("def Law (n : Nat) : Prop := n <= bound",
                                     "def replacementBound : Nat := 5\ndef Law (n : Nat) : Prop := n < replacementBound")
        revised = revised.replace("leftRestriction : Law datum", "leftRestriction : ExtraLaw datum")
        revised = revised.replace("remainingRestriction : Law datum", "remainingRestriction : Law datum\n  extraDatum : Nat")
        revised = revised.replace("let sample := n + bound", "let sample := n + (bound + 1)")
        (cls.root / "PhysicsLogic/InspectionFixture.lean").write_text(revised)
        for name in ("PhysicsLogic/InspectionFixture", "SelectedFixture"):
            path = cls.root / (name + ".lean")
            result = subprocess.run([cls.lean, "--root=" + str(cls.root), "-o", str(path.with_suffix(".olean")), str(path)],
                                    cwd=cls.root, env=cls.environment, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, check=False, timeout=60)
            if result.returncode:
                raise RuntimeError(result.stdout)
        return {"before": before, "after": capture(), "opened": opened}
    finally:
        MeaningInspectionTests.doClassCleanups()


if __name__ == "__main__":
    if sys.argv[1:] == ["--browser-fixture"]:
        print(browser_fixture())
    elif sys.argv[1:] == ["--local-context-browser-fixture"]:
        print(browser_fixture(local_context=True))
    elif sys.argv[1:] == ["--applied-predicate-browser-fixture"]:
        print(browser_fixture(applied_predicates=True))
    elif sys.argv[1:] == ["--comparison-fixtures"]:
        print(json.dumps(comparison_fixtures()))
    else:
        unittest.main()
