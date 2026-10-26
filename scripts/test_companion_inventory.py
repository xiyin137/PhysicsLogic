#!/usr/bin/env python3
"""Independent completeness, safe rendering, and synchronization regressions."""

from __future__ import annotations

from copy import deepcopy
import base64
import gzip
from hashlib import sha256
from html.parser import HTMLParser
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))

from companion_inventory_html import decode_payload, encode_payload, inventory_errors, synchronize_html
from companion_inventory import inventory_from_review, paper_semantic_modules, validate_inventory
from companion_source import enrich_source_snippets

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "PhysicsLogic.InventoryDiagnostic."
HOSTILE = '</script><img src=x onerror="globalThis.inventoryAttack=true">'


def diagnostic_report() -> dict:
    """Small explicit oracle, independent of the renderer's categorization."""
    def node(name, kind="definition", **extra):
        return {
            "name": PREFIX + name, "module": PREFIX.rstrip("."), "kind": kind,
            "type": "Nat", "explicitType": "Nat", "sourceLine": 1,
            "isStructure": False, "isClass": False, "isInstance": False,
            "proofValued": False, "dependencies": [], "proofReferences": [],
            "fields": [], "parents": [], "recursorRules": [], **extra,
        }

    predicate = node("Admissible", type="Nat → Prop", explicitType="Nat → Prop",
                     body="fun n => n ≤ 3", explicitBody="fun n => Nat.le n 3",
                     docString="A deliberately bounded admissibility choice.")
    field = {
        "name": PREFIX + "State.restriction", "type": "State → Prop",
        "explicitType": "State → Prop", "position": 0, "binding": "explicit",
        "subobject": None,
        "context": {"name": "restriction", "type": "Admissible datum",
                    "explicitType": PREFIX + "Admissible datum", "hypothesis": True,
                    "binding": "explicit", "references": {"binders": [], "declarations": [predicate["name"]]}},
    }
    structure = node("State", "inductive", type="Type", explicitType="Type",
                     isStructure=True, fields=[field], dependencies=[predicate["name"]])
    theorem = node("conditional_result", "theorem", proofValued=True,
                   type="∀ (n : Nat), Admissible n → Admissible n",
                   explicitType="∀ (n : Nat), " + PREFIX + "Admissible n → " + PREFIX + "Admissible n",
                   dependencies=[predicate["name"]],
                   statement={"binders": [
                       {"name": "n", "type": "Nat", "explicitType": "Nat", "binding": "explicit", "hypothesis": False},
                       {"name": "supplied", "type": "Admissible n", "explicitType": PREFIX + "Admissible n", "binding": "explicit", "hypothesis": True},
                   ], "conclusion": "Admissible n", "explicitConclusion": PREFIX + "Admissible n"})
    axiom = node("assumed_law", "axiom", proofValued=True,
                 type="Admissible 3", explicitType=PREFIX + "Admissible 3",
                 dependencies=[predicate["name"]])
    native_axiom = node("audit._native.native_decide.ax_1_1", "axiom", proofValued=True,
                        module="PhysicsLogic.Papers.Example.SourceMap", sourceRole="source-map",
                        type="True", explicitType="True")
    hostile = node("literal_text", type="String", explicitType="String", body=HOSTILE, explicitBody=HOSTILE)
    nodes = [predicate, structure, theorem, axiom, native_axiom, hostile]
    return {
        "schemaVersion": 1, "module": PREFIX.rstrip("."),
        "modules": [PREFIX.rstrip(".")],
        "scope": "Diagnostic complete project inventory; external bodies remain unexpanded.",
        "humanSemanticApproval": False, "externalDefinitionsExpanded": False,
        "definitionProofTermsElided": True,
        "roots": [item["name"] for item in nodes],
        "nodes": nodes,
        "externalNodes": [
            {"name": "Nat", "module": "Init.Prelude", "kind": "inductive", "type": "Type", "explicitType": "Type"},
            {"name": "ExternalInventoryDiagnostic.assumed_law", "module": "ExternalInventoryDiagnostic",
             "kind": "axiom", "proofValued": True, "type": "True", "explicitType": "True"},
        ],
    }


ORIGINAL = ('<!doctype html><html lang="en"><head><meta charset="utf-8">'
            '<meta name="viewport" content="width=device-width,initial-scale=1">'
            '<title>Inventory diagnostic</title></head><body><main>'
            '<p id="custom">Keep the scientific qualification &amp; its source anchor.</p>'
            '<svg aria-label="Preserved diagram"><path d="M 0 0 L 1 1"/></svg>'
            '</main><footer>Preserve the original footer.</footer></body></html>')

DIAGNOSTIC_SOURCE = '''namespace PhysicsLogic.InventoryDiagnostic
/-- A deliberately bounded admissibility choice. -/
def Admissible (n : Nat) : Prop :=
  n ≤ 3

/-- Keep every stored value and restriction visible together. -/
structure State where
  datum : Nat
  -- This restriction is part of the structure, not a separate theorem.
  restriction : Admissible datum

theorem conditional_result (n : Nat) (supplied : Admissible n) : Admissible n :=
  supplied

axiom assumed_law : Admissible 3

def literal_text : String := "inert diagnostic text"
end PhysicsLogic.InventoryDiagnostic
'''
DIAGNOSTIC_SOURCE = DIAGNOSTIC_SOURCE.replace('"inert diagnostic text"', json.dumps(HOSTILE))

SOURCE_STRUCTURE = '''/-- A complete authored structure, including its field documentation. -/
structure Sample (α : Type) where
  /-- The recorded value. -/
  value : α
  -- A proposition-valued restriction is preserved in the same excerpt.
  valid : True
  deriving Repr'''

SOURCE_FUNCTION = '''/-- A definition that uses the surrounding implicit typeclass context. -/
@[inline]
def choose
    (useDefault : Bool) (value : α) : α :=
  let candidate := if useDefault then default else value
  -- The body comment must survive extraction.
  candidate -- keep the Unicode compass 🧭'''

SOURCE_FIXTURE = ('''namespace PhysicsLogic.SnippetFixture
section Context
variable {α : Type} [Inhabited α]

''' + SOURCE_STRUCTURE + '''

namespace Nested
''' + SOURCE_FUNCTION + '''

/-- This neighboring documentation must not leak into choose. -/
@[inline,
  /- This next attribute's comment must not leak backward. -/
  reducible]
def nextChoice : Nat := 937
end Nested

private def secret : Nat := 611
end Context
end PhysicsLogic.SnippetFixture
''')


def browser_fixture(asset_prefix: str, *, compressed: bool = True) -> str:
    report = diagnostic_report()
    if compressed:
        # Exercise decompression even if the ordinary small diagnostic later shrinks.
        report["nodes"][-1]["body"] += "\n" + "λ inert diagnostic payload; no publication content.\n" * 160
        report["nodes"][-1]["explicitBody"] = report["nodes"][-1]["body"]
    else:
        report["nodes"] = [report["nodes"][-1]]
        report["externalNodes"] = []
        report["roots"] = [report["nodes"][0]["name"]]
    with tempfile.TemporaryDirectory(prefix="physicslogic-browser-source-") as directory:
        source_root = Path(directory)
        relative = "PhysicsLogic/InventoryDiagnostic.lean"
        path = source_root / relative
        path.parent.mkdir(parents=True)
        path.write_text(DIAGNOSTIC_SOURCE)
        for node in report["nodes"]:
            short = node["name"].removeprefix(PREFIX)
            match = re.search(r"(?m)^(?:def|structure|theorem|axiom) " + re.escape(short) + r"\b", DIAGNOSTIC_SOURCE)
            if match:
                node["sourceLine"] = DIAGNOSTIC_SOURCE.count("\n", 0, match.start()) + 1
        return synchronize_html(ORIGINAL, report, asset_prefix=asset_prefix,
                                source_root=source_root, source_files={relative: sha256(path.read_bytes()).hexdigest()})


class InventoryParser(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.stack = []
        self.buttons = []
        self.images = []
        self.payload = []
        self.main_text = []
        self.inventory_depth = None
        self.group_depth = None
        self.group_name = None
        self.groups = {}
        self.script_data = False
        self.encoding = "json"
        self.panel = None

    def handle_starttag(self, tag, attributes):
        attrs = dict(attributes)
        if tag not in {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source", "track", "wbr"}:
            self.stack.append(tag)
        if attrs.get("id") == "human-review-inventory":
            self.inventory_depth = len(self.stack)
            self.inventory_is_main_text = "main" in self.stack and "details" not in self.stack
        if tag == "button" and "data-companion-declaration" in attrs and self.inventory_depth:
            self.buttons.append(attrs["data-companion-declaration"])
            if self.group_name:
                self.groups[self.group_name].append(attrs["data-companion-declaration"])
        if "data-companion-group" in attrs:
            self.group_depth = len(self.stack)
            self.group_name = attrs["data-companion-group"]
            self.groups[self.group_name] = []
        if tag == "img":
            self.images.append(attrs)
        if attrs.get("id") == "companion-details-panel":
            self.panel = attrs
        if tag == "script" and attrs.get("id") == "companion-inventory-data":
            self.script_data = True
            self.encoding = attrs.get("data-encoding", "json")

    def handle_endtag(self, tag):
        if self.inventory_depth == len(self.stack):
            self.inventory_depth = None
        if self.group_depth == len(self.stack):
            self.group_depth = None
            self.group_name = None
        if tag == "script":
            self.script_data = False
        if self.stack and self.stack[-1] == tag:
            self.stack.pop()

    def handle_data(self, text):
        if self.script_data:
            self.payload.append(text)
        elif self.inventory_depth:
            self.main_text.append(text)


class CompanionInventoryTests(unittest.TestCase):
    def setUp(self):
        self.report = enrich_source_snippets(diagnostic_report(), source_root=ROOT)
        self.html = synchronize_html(ORIGINAL, self.report)

    def test_every_expected_declaration_is_in_static_main_text(self):
        parsed = InventoryParser()
        parsed.feed(self.html)
        expected = {PREFIX + item for item in ["Admissible", "State", "conditional_result",
                    "assumed_law", "audit._native.native_decide.ax_1_1", "literal_text"]} | {
                    "Nat", "ExternalInventoryDiagnostic.assumed_law"}
        self.assertEqual(set(parsed.buttons), expected)
        self.assertEqual(len(parsed.buttons), len(expected))
        self.assertTrue(parsed.inventory_is_main_text)
        self.assertIsNotNone(parsed.panel)
        self.assertIn("hidden", parsed.panel)
        self.assertFalse(inventory_errors(self.html, self.report))

    def test_axioms_remain_explicit_trust_boundaries_in_static_main_text(self):
        parsed = InventoryParser()
        parsed.feed(self.html)
        project_axioms = {node["name"] for node in self.report["nodes"] if node["kind"] == "axiom"}
        self.assertEqual(set(parsed.groups["axioms"]), project_axioms)
        for node in self.report["nodes"] + self.report["externalNodes"]:
            if node["kind"] != "axiom":
                continue
            entry = re.search(r'data-companion-declaration="' + re.escape(node["name"])
                              + r'".*?<span class="companion-inventory-kind">(.*?)</span>',
                              self.html, re.S)
            self.assertIsNotNone(entry)
            expected = "axiom / trust boundary" if node["name"] in project_axioms else "external axiom / trust boundary"
            self.assertEqual(entry.group(1), expected)
        self.assertIn(PREFIX + "conditional_result", parsed.groups["statements"])
        checked = re.search(r'data-companion-declaration="' + re.escape(PREFIX + "conditional_result")
                            + r'".*?<span class="companion-inventory-kind">(.*?)</span>', self.html, re.S)
        self.assertEqual(checked.group(1), "checked statement")

    def test_auxiliary_meanings_and_machine_metadata_remain_without_process_boilerplate(self):
        roles = ["source-map", "coverage-interpretation", "fidelity-ledger-and-boundaries"]
        for node, role in zip(self.report["nodes"], roles):
            node["sourceRole"] = role
        rendered = synchronize_html(ORIGINAL, self.report)
        parsed = InventoryParser()
        parsed.feed(rendered)
        self.assertEqual(set(parsed.groups["source-mappings"]),
                         {node["name"] for node in self.report["nodes"][:3]})
        visible = " ".join(parsed.main_text)
        for phrase in ["Human semantic review is pending", "Choose any entry", "complete inventory contains",
                       "do not grant approval", self.report["scope"]]:
            self.assertNotIn(phrase, visible)
        payload = decode_payload("".join(parsed.payload), parsed.encoding)
        self.assertTrue(payload["definitionProofTermsElided"])
        self.assertFalse(payload["humanSemanticApproval"])
        self.assertFalse(payload["externalDefinitionsExpanded"])
        self.assertNotIn("Definitions, structures, and assumptions to review", visible)
        self.assertIn("Definitions, structures, and assumptions", visible)
        self.assertIn("A deliberately bounded admissibility choice.", visible)

    def test_json_and_hostile_expression_roundtrip_without_markup_execution(self):
        parsed = InventoryParser()
        parsed.feed(self.html)
        self.assertEqual(parsed.images, [])
        raw = "".join(parsed.payload)
        payload = (json.loads(gzip.decompress(base64.b64decode(raw, validate=True)).decode("utf-8"))
                   if parsed.encoding == "gzip-base64" else json.loads(raw))
        self.assertEqual(payload, self.report)
        node = next(node for node in payload["nodes"] if node["name"] == PREFIX + "literal_text")
        self.assertEqual(node["body"], HOSTILE)
        self.assertNotIn('<img src=x', self.html)

    def test_plain_and_compressed_transport_are_exact_and_deterministic(self):
        for compressed in (False, True):
            report = deepcopy(self.report)
            if compressed:
                report["nodes"][0]["body"] = "λ n => n + 1\n" * 2000
            else:
                report["nodes"] = report["nodes"][-1:]
                report["externalNodes"] = []
            with self.subTest(compressed=compressed):
                encoding, payload = encode_payload(report)
                self.assertEqual(encoding, "gzip-base64" if compressed else "json")
                self.assertEqual(encode_payload(report), (encoding, payload))
                if compressed:
                    zipped = base64.b64decode(payload, validate=True)
                    self.assertEqual(zipped[:3], b"\x1f\x8b\x08")
                    self.assertEqual(zipped[4:8], b"\0\0\0\0", "gzip timestamp must not make output nondeterministic")
                    self.assertEqual(zipped[3] & 8, 0, "No machine-specific original filename")
                    canonical = json.dumps(report, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")
                    self.assertEqual(gzip.decompress(zipped), canonical)
                else:
                    self.assertNotIn("</script>", payload)
                    self.assertEqual(json.loads(payload), report)
                self.assertEqual(decode_payload(payload, encoding), report)

    def test_corrupt_or_malformed_compressed_payloads_are_rejected(self):
        encoding, payload = encode_payload({**self.report, "transportDiagnostic": "x" * 8192})
        self.assertEqual(encoding, "gzip-base64")
        valid = base64.b64decode(payload)
        corrupted = bytearray(valid)
        corrupted[-8] ^= 1  # CRC mismatch, rather than merely invalid JSON.
        invalid = ["!not base64!", base64.b64encode(b"not gzip").decode(),
                   base64.b64encode(valid[:-6]).decode(), base64.b64encode(corrupted).decode(),
                   base64.b64encode(gzip.compress(b"\xff", mtime=0)).decode(),
                   base64.b64encode(gzip.compress(b"{not JSON}", mtime=0)).decode()]
        for bad in invalid:
            with self.subTest(payload=bad[:30]), self.assertRaises(ValueError):
                decode_payload(bad, "gzip-base64")
        with self.assertRaises(ValueError):
            decode_payload(payload, "unknown-compression")
        parsed = InventoryParser()
        parsed.feed(self.html)
        original_payload = "".join(parsed.payload)
        for replacement in ["!!damaged!!", payload]:
            with self.subTest(replacement=replacement[:20]):
                changed = self.html.replace(original_payload, replacement, 1)
                self.assertTrue(inventory_errors(changed, self.report))

    def test_missing_duplicate_and_unknown_static_entry_are_rejected(self):
        name = re.escape(PREFIX + "State")
        button_pattern = rf'<button\b[^>]*data-companion-declaration="{name}"[^>]*>.*?</button>'
        match = re.search(button_pattern, self.html, re.S)
        self.assertIsNotNone(match)
        button = match.group()
        variants = {
            "missing": self.html.replace(button, "", 1),
            "duplicate": self.html.replace(button, button + button, 1),
            "unknown": self.html.replace(button, button.replace(PREFIX + "State", PREFIX + "Imagined"), 1),
            "wrong target": self.html.replace('aria-controls="companion-details-panel"', 'aria-controls="missing-panel"', 1),
        }
        for label, html in variants.items():
            with self.subTest(label=label):
                self.assertTrue(inventory_errors(html, self.report))

    def test_authoritative_body_fields_and_assumptions_cannot_be_tampered(self):
        for label in ["body", "field", "assumption"]:
            changed = deepcopy(self.report)
            if label == "body":
                changed["nodes"][0]["body"] = "fun n => n < 3"
            elif label == "field":
                changed["nodes"][1]["fields"][0]["context"]["type"] = "True"
            else:
                changed["nodes"][2]["statement"]["binders"][1]["type"] = "True"
            wrong = synchronize_html(ORIGINAL, changed)
            with self.subTest(label=label):
                self.assertTrue(inventory_errors(wrong, self.report))

    def test_managed_content_is_idempotent_and_preserves_scientific_prose(self):
        self.assertEqual(synchronize_html(self.html, self.report), self.html)
        for exact in [
            '<p id="custom">Keep the scientific qualification &amp; its source anchor.</p>',
            '<svg aria-label="Preserved diagram"><path d="M 0 0 L 1 1"/></svg>',
            '<footer>Preserve the original footer.</footer>',
        ]:
            self.assertIn(exact, self.html)
        # This authored sentence is inside a managed region, so silently replacing
        # that region would lose scientific content and must be refused.
        altered = self.html.replace('id="human-review-inventory"', 'id="human-review-inventory" data-author-note="retain this interpretation"', 1)
        with self.assertRaises(ValueError):
            synchronize_html(altered, self.report)

    def test_review_end_placement_preserves_existing_graph_controls_and_inspector(self):
        controls = '<section id="graph-controls"><button id="graph-filter">Filter graph</button></section>'
        inspector = '<aside id="graph-inspector"><p>Keep the selected argument and source notes.</p></aside>'
        authored = ORIGINAL.replace('<main>', '<main>' + controls + inspector, 1)
        rendered = synchronize_html(authored, self.report, inventory_position="end")
        self.assertFalse(inventory_errors(rendered, self.report, inventory_position="end"))
        self.assertTrue(inventory_errors(rendered, self.report, inventory_position="start"))
        self.assertLess(rendered.index(inspector), rendered.index('id="human-review-inventory"'))
        self.assertEqual(synchronize_html(rendered, self.report, inventory_position="end"), rendered)
        for exact in [controls, inspector, '<svg aria-label="Preserved diagram"><path d="M 0 0 L 1 1"/></svg>',
                      '<p id="custom">Keep the scientific qualification &amp; its source anchor.</p>']:
            self.assertIn(exact, rendered)
        at_start = synchronize_html(authored, self.report)
        self.assertTrue(inventory_errors(at_start, self.report, inventory_position="end"))
        relocated = synchronize_html(at_start, self.report, inventory_position="end")
        self.assertFalse(inventory_errors(relocated, self.report, inventory_position="end"))
        self.assertLess(relocated.index(inspector), relocated.index('id="human-review-inventory"'))
        self.assertIn(controls, relocated)
        self.assertIn(inspector, relocated)
        for position in ["middle", "", None]:
            with self.subTest(position=position), self.assertRaises(ValueError):
                synchronize_html(authored, self.report, inventory_position=position)

    def test_ambiguous_duplicate_managed_section_is_rejected(self):
        duplicate = self.html.replace('</main>', self.html.split('<main>', 1)[1].split('</main>', 1)[0] + '</main>', 1)
        self.assertTrue(inventory_errors(duplicate, self.report))
        with self.assertRaises(ValueError):
            synchronize_html(duplicate, self.report)

    def test_remote_or_active_asset_prefixes_are_rejected(self):
        for prefix in ["https://example.org/", "javascript:alert(1)", "file://remote-host/", "../\n"]:
            with self.subTest(prefix=prefix), self.assertRaises(ValueError):
                synchronize_html(ORIGINAL, self.report, asset_prefix=prefix)

    def test_intact_inventory_cannot_move_outside_main_or_hide_in_ancestors(self):
        match = re.search(r'<!-- BEGIN PHYSICSLOGIC COMPANION INVENTORY sha256=[0-9a-f]{64} -->.*?<!-- END PHYSICSLOGIC COMPANION INVENTORY -->', self.html, re.S)
        self.assertIsNotNone(match)
        block = match.group()
        moved = self.html.replace(block, "", 1).replace('</body>', block + '</body>', 1)
        variants = {"outside main": moved}
        for opening, closing in [("<details>", "</details>"), ("<div hidden>", "</div>"),
                                 ('<div style="display:none">', "</div>"),
                                 ('<div style="visibility: hidden">', "</div>")]:
            variants[opening] = self.html.replace(block, opening + block + closing, 1)
        for label, html in variants.items():
            with self.subTest(label=label):
                self.assertTrue(inventory_errors(html, self.report))

    def test_review_inventory_unions_all_arguments_and_excludes_proof_only_nodes(self):
        def declaration(name, dependencies):
            return {"name": name, "module": "PhysicsLogic.Fixture", "kind": "definition",
                    "type": "Nat", "dependencies": dependencies, "proofReferences": [],
                    "proofValued": False, "fields": [], "parents": []}
        report = {
            "module": "PhysicsLogic.Fixture",
            "moduleSources": {"PhysicsLogic.Fixture": "tests/consumer/PhysicsLogic/Fixture.lean"},
            "roots": [
                {"root": "first", "declarations": ["first", "shared"], "externalBoundaries": ["Nat"]},
                {"root": "second", "declarations": ["second", "shared"], "externalBoundaries": ["Nat"]},
            ],
            "nodes": [declaration("first", ["shared"]), declaration("second", ["shared"]),
                      declaration("shared", ["Nat"]), declaration("proofOnly", [])],
            "externalNodes": [{"name": "Nat", "kind": "inductive", "module": "Init.Prelude", "type": "Type"}],
        }
        inventory = inventory_from_review(report)
        self.assertEqual([node["name"] for node in inventory["nodes"]], ["first", "second", "shared"])
        self.assertEqual(inventory["roots"], ["first", "second"])
        self.assertEqual([node["name"] for node in inventory["externalNodes"]], ["Nat"])
        self.assertEqual(inventory["moduleSources"], report["moduleSources"])

    def test_module_discovery_includes_provenance_and_interpretation_modules(self):
        with tempfile.TemporaryDirectory(prefix="physicslogic-inventory-modules-") as directory:
            root = Path(directory)
            files = ["PhysicsLogic/Papers/Pilot.lean", "PhysicsLogic/Papers/Pilot/Definitions.lean",
                     "PhysicsLogic/Papers/Pilot/SourceMap.lean", "PhysicsLogic/Papers/Pilot/Coverage.lean",
                     "PhysicsLogic/Papers/Pilot/Fidelity.lean", "PhysicsLogic/Papers/Pilot/Nested/Coverage.lean"]
            for name in files:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("-- module-discovery diagnostic\n")
            self.assertEqual(paper_semantic_modules("Pilot", root=root), [
                "PhysicsLogic.Papers.Pilot", "PhysicsLogic.Papers.Pilot.Coverage",
                "PhysicsLogic.Papers.Pilot.Definitions", "PhysicsLogic.Papers.Pilot.Fidelity",
                "PhysicsLogic.Papers.Pilot.Nested.Coverage",
                "PhysicsLogic.Papers.Pilot.SourceMap",
            ])


EXTERNAL_SOURCE = """
namespace ExternalInventoryFixture
def accepted (n : Nat) : Prop := n < 19
end ExternalInventoryFixture
"""

SHARED_SOURCE = """
namespace PhysicsLogic.InventoryShared
def bound : Nat := 3
def Law (n : Nat) : Prop := n <= bound
structure Parent where
  datum : Nat
  restriction : Law datum
def proofOnlyPredicate : Prop := True
theorem proofOnlyWitness : proofOnlyPredicate := True.intro
end PhysicsLogic.InventoryShared
"""

PAPER_SOURCE = """
import PhysicsLogic.InventoryShared
import ExternalInventoryFixture
namespace PhysicsLogic.InventoryFixture
/-- An unused calibration choice still requires interpretation. -/
def unreferenced : Nat := 17
private def hiddenValue : Nat := 13
def visibleValue : Nat := hiddenValue
structure Child extends PhysicsLogic.InventoryShared.Parent where
  additionalRestriction : datum = 0
inductive Outcome where
  | measured (value : Nat)
  | unavailable
class Reading where
  offset : Nat
instance chosenReading : Reading := ⟨5⟩
def read [Reading] : Nat := Reading.offset
def calibrated : Nat := read
instance childCoercion : Coe Child Nat := ⟨fun state => state.datum⟩
def coerced (state : Child) : Nat := state
def boundaryClaim (n : Nat) : Prop := ExternalInventoryFixture.accepted n
axiom assumedLaw : PhysicsLogic.InventoryShared.Law 2
theorem conditional (n : Nat) (supplied : PhysicsLogic.InventoryShared.Law n) :
    PhysicsLogic.InventoryShared.Law n :=
  (And.intro supplied PhysicsLogic.InventoryShared.proofOnlyWitness).left
end PhysicsLogic.InventoryFixture
"""

HELPER_SOURCE = """
import PhysicsLogic.InventoryFixture
namespace PhysicsLogic.InventoryFixture.Helpers
def nestedUnreferenced : Nat := 23
end PhysicsLogic.InventoryFixture.Helpers
"""

SOURCE_MAP_SOURCE = """
import PhysicsLogic.InventoryFixture
namespace PhysicsLogic.InventoryFixture
inductive SourceAtom where
  | admissible
  | observed
def sourcePage : Nat := 7
end PhysicsLogic.InventoryFixture
"""

COVERAGE_SOURCE = """
import PhysicsLogic.InventoryFixture.SourceMap
namespace PhysicsLogic.InventoryFixture
structure SemanticContext where
  state : Child
  value : Nat
def SemanticContext.interpretAtom (context : SemanticContext) : SourceAtom → Prop
  | .admissible => PhysicsLogic.InventoryShared.Law context.value
  | .observed => context.state.datum = context.value
end PhysicsLogic.InventoryFixture
"""

FIDELITY_SOURCE = """
import PhysicsLogic.InventoryFixture.Coverage
namespace PhysicsLogic.InventoryFixture
inductive EpistemicKind where
  | supplied
  | interpreted
def epistemicLedger : SourceAtom → EpistemicKind
  | .admissible => .supplied
  | .observed => .interpreted
end PhysicsLogic.InventoryFixture
"""


class SourceSnippetTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="physicslogic-source-snippet-")
        self.addCleanup(temporary.cleanup)
        self.source_root = Path(temporary.name)
        self.relative = "PhysicsLogic/SnippetFixture.lean"
        path = self.source_root / self.relative
        path.parent.mkdir(parents=True)
        path.write_text(SOURCE_FIXTURE)
        self.source_files = {self.relative: sha256(path.read_bytes()).hexdigest()}
        prefix = "PhysicsLogic.SnippetFixture."

        def node(name, line_text, kind="definition", **extra):
            return {"name": prefix + name, "module": prefix.rstrip("."), "kind": kind,
                    "sourceLine": SOURCE_FIXTURE.count("\n", 0, SOURCE_FIXTURE.index(line_text)) + 1,
                    "type": "Nat", "explicitType": "Nat", "proofValued": False,
                    "fields": [], "parents": [], "dependencies": [], "proofReferences": [], **extra}

        structure = node("Sample", "structure Sample", "inductive", isStructure=True,
                         fields=[{"name": prefix + "Sample.value"}])
        function = node("Nested.choose", "def choose", type="∀ {α : Type}, [Inhabited α] → Bool → α → α",
                        explicitType="∀ {α : Type}, [inst : Inhabited α], Bool → α → α")
        private = node("secret", "private def secret")
        private["name"] = "_private.PhysicsLogic.SnippetFixture.0." + prefix + "secret"
        generated = node("Nested.choose._generated", "def choose")
        constructor = node("Sample.mk", "structure Sample", "constructor", constructorInductive=prefix + "Sample")
        projection = node("Sample.value", "  value : α")
        self.report = {**diagnostic_report(), "module": prefix.rstrip("."), "modules": [prefix.rstrip(".")],
                       "nodes": [structure, function, private, generated, constructor, projection], "externalNodes": []}
        self.report["roots"] = [node["name"] for node in self.report["nodes"]]

    def enrich(self, report=None, source_files=None):
        return enrich_source_snippets(self.report if report is None else report, source_root=self.source_root,
                                      source_files=self.source_files if source_files is None else source_files)

    def test_complete_authored_spans_keep_comments_attributes_and_nested_context(self):
        original = deepcopy(self.report)
        enriched = self.enrich()
        self.assertEqual(self.report, original, "Source enrichment must not mutate extracted meaning data")
        for node, expected in zip(enriched["nodes"][:2], [SOURCE_STRUCTURE, SOURCE_FUNCTION]):
            snippet = node["sourceSnippet"]
            self.assertEqual(snippet["code"].strip(), expected)
            self.assertEqual(snippet["declaration"], node["name"])
            self.assertEqual(snippet["match"], "declaration")
            self.assertEqual(snippet["path"], self.relative)
            self.assertEqual(snippet["sourceSha256"], self.source_files[self.relative])
            start = SOURCE_FIXTURE.index(expected)
            self.assertEqual(snippet["startLine"], SOURCE_FIXTURE.count("\n", 0, start) + 1)
            self.assertEqual(snippet["endLine"], snippet["startLine"] + expected.count("\n"))
            self.assertNotIn("nextChoice", snippet["code"])
            self.assertNotIn("neighboring documentation", snippet["code"])
            self.assertNotIn("end Context", snippet["code"])
            self.assertLess(len(snippet["code"]), len(SOURCE_FIXTURE) // 2)
            self.assertRegex(snippet["context"].lower(), r"(?:context|namespace|variables)")
            self.assertRegex(snippet["context"].lower(), r"(?:elaborated|signature)")
        self.assertEqual(enriched["nodes"][1]["explicitType"], original["nodes"][1]["explicitType"])
        next_report = deepcopy(self.report)
        next_report["nodes"][1].update(name="PhysicsLogic.SnippetFixture.Nested.nextChoice",
            sourceLine=SOURCE_FIXTURE.count("\n", 0, SOURCE_FIXTURE.index("def nextChoice")) + 1)
        adjacent = self.enrich(next_report)["nodes"][1]["sourceSnippet"]["code"]
        self.assertTrue(adjacent.startswith("/-- This neighboring documentation"))
        self.assertIn("This next attribute's comment must not leak backward.", adjacent)
        self.assertIn("reducible]", adjacent)
        self.assertTrue(adjacent.endswith("def nextChoice : Nat := 937"))

    def test_generated_owners_require_explicit_metadata_and_private_names_are_not_guessed(self):
        enriched = self.enrich()
        self.assertEqual(enriched["nodes"][2]["sourceSnippet"]["code"], "private def secret : Nat := 611")
        self.assertEqual(enriched["nodes"][2]["sourceSnippet"]["declaration"], "PhysicsLogic.SnippetFixture.secret")
        self.assertNotIn("sourceSnippet", enriched["nodes"][3])
        self.assertTrue(enriched["nodes"][3]["sourceSnippetUnavailable"])
        for name, line in [
            ("_private.Unrelated.0.PhysicsLogic.SnippetFixture.secret", self.report["nodes"][2]["sourceLine"]),
            ("_private.PhysicsLogic.SnippetFixture.0.PhysicsLogic.SnippetFixture.Nested.choose", self.report["nodes"][1]["sourceLine"]),
            (self.report["nodes"][2]["name"], 1),
        ]:
            forged = deepcopy(self.report)
            forged["nodes"][2].update(name=name, sourceLine=line)
            with self.subTest(name=name, line=line):
                self.assertNotIn("sourceSnippet", self.enrich(forged)["nodes"][2])
        for node in enriched["nodes"][4:]:
            snippet = node["sourceSnippet"]
            self.assertEqual(snippet["match"], "owning-declaration")
            self.assertEqual(snippet["declaration"], "PhysicsLogic.SnippetFixture.Sample")
            self.assertEqual(snippet["code"].strip(), SOURCE_STRUCTURE)
            self.assertRegex(snippet["label"].lower(), r"(?:own|generat|structure)")

    def test_compiler_ranges_preserve_utf16_text_and_reject_truncated_structure_spans(self):
        def position(offset):
            line = SOURCE_FIXTURE.count("\n", 0, offset)
            line_start = SOURCE_FIXTURE.rfind("\n", 0, offset) + 1
            column = len(SOURCE_FIXTURE[line_start:offset].encode("utf-16-le")) // 2
            return [line, column]

        def encoded(code, stop=None):
            start = SOURCE_FIXTURE.index(code)
            return position(start) + position(start + len(code) if stop is None else stop) + [0, 0, 0, 0]

        path = self.source_root / ".lake/build/lib/lean/PhysicsLogic/SnippetFixture.ilean"
        path.parent.mkdir(parents=True)
        compiler = {"version": 5, "module": "PhysicsLogic.SnippetFixture", "decls": {
            "PhysicsLogic.SnippetFixture.Nested.choose": encoded(SOURCE_FUNCTION),
            "PhysicsLogic.SnippetFixture.Sample": encoded(SOURCE_STRUCTURE,
                SOURCE_FIXTURE.index("  valid : True")),
        }}
        path.write_text(json.dumps(compiler))
        enriched = self.enrich()
        function = enriched["nodes"][1]["sourceSnippet"]
        self.assertEqual(function["rangeSource"], "compiler-declaration-range")
        self.assertEqual(function["code"], SOURCE_FUNCTION)
        structure = enriched["nodes"][0]["sourceSnippet"]
        self.assertEqual(structure["rangeSource"], "indexed-declaration-range")
        self.assertEqual(structure["code"], SOURCE_STRUCTURE, "A short compiler range must not drop later fields")
        compiler["decls"]["PhysicsLogic.SnippetFixture.Nested.choose"] = encoded(
            SOURCE_FUNCTION, SOURCE_FIXTURE.index("end Nested"))
        path.write_text(json.dumps(compiler))
        recovered = self.enrich()["nodes"][1]["sourceSnippet"]
        self.assertEqual(recovered["rangeSource"], "indexed-declaration-range")
        self.assertEqual(recovered["code"], SOURCE_FUNCTION, "A broad compiler range must not include the neighboring declaration")

    def test_missing_snapshot_stale_hash_or_wrong_location_never_reuses_a_guessed_snippet(self):
        stale = self.enrich()
        pinned_review = deepcopy(self.report)
        pinned_review["sourceSnapshot"] = sha256(json.dumps(
            self.source_files, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        self.assertIn("sourceSnippet", self.enrich(pinned_review)["nodes"][1])
        pinned_review["sourceSnapshot"] = "f" * 64
        with self.assertRaises(ValueError):
            self.enrich(pinned_review)
        variants = [({}, stale)]
        with self.assertRaisesRegex(ValueError, "source changed after extraction"):
            self.enrich(stale, {self.relative: "0" * 64})
        wrong_location = deepcopy(self.report)
        wrong_location["nodes"][1]["sourceLine"] = 1
        variants.append((self.source_files, wrong_location))
        for pinned, report in variants:
            with self.subTest(pinned=pinned, wrong_line=report["nodes"][1]["sourceLine"]):
                enriched = self.enrich(report, pinned)
                self.assertNotIn("sourceSnippet", enriched["nodes"][1])
                self.assertTrue(enriched["nodes"][1]["sourceSnippetUnavailable"])

    def test_html_payload_contains_only_fresh_declaration_excerpt_and_audits_tampering(self):
        expected = self.enrich()
        options = {"source_root": self.source_root, "source_files": self.source_files}
        rendered = synchronize_html(ORIGINAL, self.report, **options)
        parsed = InventoryParser()
        parsed.feed(rendered)
        self.assertEqual(decode_payload("".join(parsed.payload), parsed.encoding), expected)
        self.assertFalse(inventory_errors(rendered, self.report, **options))
        poisoned = deepcopy(expected)
        poisoned["nodes"][1]["sourceSnippet"]["code"] = SOURCE_FIXTURE
        self.assertEqual(synchronize_html(ORIGINAL, poisoned, **options), rendered,
                         "Public synchronization must refresh untrusted embedded snippets")
        source_path = self.source_root / self.relative
        source_path.write_text(SOURCE_FIXTURE.replace("candidate", "changedCandidate"))
        self.assertTrue(inventory_errors(rendered, self.report, **options))


class CompiledInventoryTests(unittest.TestCase):
    def test_elaborated_census_includes_unused_helpers_and_all_meaning_dependencies(self):
        with tempfile.TemporaryDirectory(prefix="physicslogic-inventory-test-") as directory:
            temporary = Path(directory)
            prefix = subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=ROOT,
                                    check=True, capture_output=True, text=True, timeout=60).stdout.strip()
            lean = str(Path(prefix) / "bin" / "lean")
            environment = {**os.environ, "LEAN_PATH": directory}
            sources = [
                ("ExternalInventoryFixture", EXTERNAL_SOURCE),
                ("PhysicsLogic.InventoryShared", SHARED_SOURCE),
                ("PhysicsLogic.InventoryFixture", PAPER_SOURCE),
                ("PhysicsLogic.InventoryFixture.Helpers", HELPER_SOURCE),
                ("PhysicsLogic.InventoryFixture.SourceMap", SOURCE_MAP_SOURCE),
                ("PhysicsLogic.InventoryFixture.Coverage", COVERAGE_SOURCE),
                ("PhysicsLogic.InventoryFixture.Fidelity", FIDELITY_SOURCE),
            ]
            for module, source in sources:
                path = temporary / (module.replace(".", "/") + ".lean")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(source)
                command = [lean, "--root=" + directory, "-o", str(path.with_suffix(".olean")), str(path)]
                result = subprocess.run(command, cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
                self.assertEqual(result.returncode, 0, result.stdout)
            result = subprocess.run([
                lean, "--run", "scripts/InspectMeaning.lean", "--inventory",
                "PhysicsLogic.InventoryFixture", "PhysicsLogic.InventoryFixture.Helpers",
                "PhysicsLogic.InventoryFixture.SourceMap", "PhysicsLogic.InventoryFixture.Coverage",
                "PhysicsLogic.InventoryFixture.Fidelity",
            ], cwd=ROOT, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
            self.assertEqual(result.returncode, 0, result.stdout[-8000:])
            report = json.loads(result.stdout)
            source_options = {"source_root": temporary, "source_files": {
                module.replace(".", "/") + ".lean": sha256(source.encode()).hexdigest()
                for module, source in sources}}
            report = enrich_source_snippets(report, **source_options)
            validate_inventory(report)
            nodes = {node["name"]: node for node in report["nodes"]}
            local = "PhysicsLogic.InventoryFixture."
            shared = "PhysicsLogic.InventoryShared."
            expected = {
                local + name for name in ["unreferenced", "visibleValue", "Child", "Outcome",
                    "Outcome.measured", "Outcome.unavailable", "Reading", "chosenReading", "read",
                    "calibrated", "childCoercion", "coerced", "boundaryClaim", "assumedLaw", "conditional", "Helpers.nestedUnreferenced",
                    "SourceAtom", "SourceAtom.admissible", "SourceAtom.observed", "sourcePage",
                    "SemanticContext", "SemanticContext.interpretAtom", "EpistemicKind", "epistemicLedger"]
            } | {shared + name for name in ["bound", "Law", "Parent"]}
            self.assertFalse(expected - nodes.keys(), sorted(expected - nodes.keys()))
            self.assertIn("unused calibration choice", nodes[local + "unreferenced"].get("docString", ""))
            self.assertTrue(any("hiddenValue" in name for name in nodes))
            self.assertNotIn(shared + "proofOnlyPredicate", nodes)
            self.assertNotIn(shared + "proofOnlyWitness", nodes)
            self.assertIn("ExternalInventoryFixture.accepted", {node["name"] for node in report["externalNodes"]})
            self.assertTrue(nodes[local + "chosenReading"]["isInstance"])
            self.assertTrue(nodes[local + "Child"]["isStructure"])
            self.assertTrue(nodes[shared + "Parent"]["fields"])
            self.assertTrue(nodes[local + "Child"]["parents"])
            self.assertEqual(nodes[local + "SemanticContext"]["module"], "PhysicsLogic.InventoryFixture.Coverage")
            self.assertIn("body", nodes[local + "SemanticContext.interpretAtom"])
            self.assertIn("body", nodes[local + "epistemicLedger"])
            assumptions = nodes[local + "conditional"]["statement"]["binders"]
            self.assertTrue(any(binder["name"] == "supplied" and binder["hypothesis"] for binder in assumptions))
            self.assertNotIn("body", nodes[local + "conditional"])
            self.assertEqual(nodes[local + "assumedLaw"]["kind"], "axiom")
            self.assertTrue(nodes[local + "assumedLaw"]["proofValued"])
            self.assertNotIn("body", nodes[local + "assumedLaw"])
            self.assertIn("additionalRestriction : datum = 0", nodes[local + "Child"]["sourceSnippet"]["code"])
            self.assertIn(".observed =>", nodes[local + "SemanticContext.interpretAtom"]["sourceSnippet"]["code"])
            self.assertNotIn("sourceSnippet", nodes[local + "conditional"])
            self.assertIn("Proof implementations", nodes[local + "conditional"]["sourceSnippetUnavailable"])
            hidden = next(node for node in nodes.values() if "hiddenValue" in node["name"])
            self.assertEqual(hidden["sourceSnippet"]["code"], "private def hiddenValue : Nat := 13")
            self.assertFalse(report["humanSemanticApproval"])
            self.assertFalse(report["externalDefinitionsExpanded"])
            # Derive the HTML oracle from a fresh elaborated environment, never from
            # the embedded payload that the generated page claims is complete.
            rendered = synchronize_html(ORIGINAL, report, **source_options)
            parsed = InventoryParser()
            parsed.feed(rendered)
            all_names = list(nodes) + [node["name"] for node in report["externalNodes"]]
            self.assertCountEqual(parsed.buttons, all_names)
            self.assertEqual(decode_payload("".join(parsed.payload), parsed.encoding), report)
            self.assertFalse(inventory_errors(rendered, report, **source_options))
            omitted = deepcopy(report)
            omitted["nodes"] = [node for node in omitted["nodes"]
                                if node["name"] != local + "SemanticContext.interpretAtom"]
            coherently_incomplete = synchronize_html(ORIGINAL, omitted, **source_options)
            self.assertTrue(inventory_errors(coherently_incomplete, report, **source_options))

def regression_failures(*, compiled: bool = True) -> list[str]:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(CompanionInventoryTests)
    suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(SourceSnippetTests))
    if compiled:
        suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(CompiledInventoryTests))
    output = io.StringIO()
    result = unittest.TextTestRunner(stream=output, verbosity=2).run(suite)
    if not result.wasSuccessful():
        return [output.getvalue()]
    print(f"Companion inventory regressions passed: {result.testsRun} tests (compiled census: {compiled}).", flush=True)
    return []


if __name__ == "__main__":
    if sys.argv[1:2] in (["--browser-fixture"], ["--browser-fixture-json"]):
        prefix = sys.argv[2] if len(sys.argv) > 2 else "./"
        print(browser_fixture(prefix, compressed=sys.argv[1] == "--browser-fixture"))
    else:
        failures = regression_failures(compiled="--no-compiled" not in sys.argv[1:])
        for failure in failures:
            print(failure, file=sys.stderr)
        raise SystemExit(bool(failures))
