#!/usr/bin/env python3
"""Audit human-readable HTML editions against the active Lean paper census."""

from __future__ import annotations

import argparse
from collections import Counter
from functools import cache
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_proof_trust import lean_declaration_matches, strip_lean_comments_and_strings
from lean_source_contracts import LeanSourceIndex
from paper_route_details import route_detail_errors
from paper_semantic_ledger import semantic_list_errors
from companion_inventory import load_paper_inventories
from companion_inventory_html import inventory_errors


PROJECT_ROOT = Path(__file__).resolve().parents[1]
PAPERS_ROOT = PROJECT_ROOT / "PhysicsLogic" / "Papers"
EDITIONS_ROOT = PROJECT_ROOT / "docs" / "papers"
CATALOG_PATH = EDITIONS_ROOT / "catalog.json"
SEMANTIC_ENUMS = ("Atom", "ClaimId", "StepId", "RouteId", "RouteKind")
SEMANTIC_INVENTORY_FIELDS = {
    "primaryTheoremCount": "primary theorems",
    "coverageTheoremCount": "coverage theorems",
    "sourceMapTheoremCount": "source-map theorems",
    "semanticAtomCount": "Atom",
    "sourceClaimCount": "ClaimId",
    "sourceStepCount": "StepId",
    "sourceRouteCount": "RouteId",
    "sourceRouteKindCount": "RouteKind",
}
SEMANTIC_HEADING_FIELDS = {
    "Primary semantic theorems": "primaryTheoremCount",
    "Coverage theorems": "coverageTheoremCount",
    "Source-map audit theorems": "sourceMapTheoremCount",
    "Semantic atoms": "semanticAtomCount",
    "Claim identifiers": "sourceClaimCount",
    "Step identifiers": "sourceStepCount",
    "Route identifiers": "sourceRouteCount",
    "Route kinds": "sourceRouteKindCount",
    "Fidelity countermodel boundaries": "fidelityBoundaryCount",
}
SEMANTIC_HEADING_PATTERN = re.compile(
    r"(?P<prefix><h(?P<level>[1-6])(?:\s[^>]*)?>\s*)"
    r"(?P<label>"
    + "|".join(re.escape(label) for label in SEMANTIC_HEADING_FIELDS)
    + r")\s*\((?P<count>[0-9]+)\)(?P<suffix>\s*</h(?P=level)>)"
)
ARCHITECTURE_VALUE_PATTERN = re.compile(
    r"(?P<prefix><span\b[^>]*\bclass=\"meta-value\"[^>]*>)"
    r"(?P<value>.*?)"
    r"(?P<suffix></span>)",
    re.DOTALL,
)
ARCHITECTURE_ROUTE_PATTERN = re.compile(
    r"(?P<prefix>^\s*)(?P<count>[0-9]+)"
    r"(?P<suffix>\s+(?:independent\s+)?routes\b)"
)
ARCHITECTURE_CLAIM_PATTERN = re.compile(
    r"(?P<prefix>(?:^|[·;])\s*)(?P<count>[0-9]+)"
    r"(?P<suffix>\s+(?:semantic|source)\s+claims\b)"
)
ARCHITECTURE_STEP_PATTERN = re.compile(
    r"(?P<prefix>(?:^|[·;])\s*)(?P<count>[0-9]+)"
    r"(?P<suffix>\s+sourced\s+steps\b)"
)
ARCHITECTURE_PRIMARY_THEOREM_PATTERN = re.compile(
    r"(?P<prefix>(?:^|[·;])\s*)(?P<count>[0-9]+)"
    r"(?P<suffix>\s+primary(?:\s+semantic)?\s+theorems\b)"
)
ARCHITECTURE_COVERAGE_THEOREM_PATTERN = re.compile(
    r"(?P<prefix>(?:^|[·;])\s*)(?P<count>[0-9]+)"
    r"(?P<suffix>\s+coverage\s+theorems\b)"
)
ARCHITECTURE_SOURCE_MAP_THEOREM_PATTERN = re.compile(
    r"(?P<prefix>(?:^|[·;])\s*)(?P<count>[0-9]+)"
    r"(?P<suffix>\s+source-map(?:\s+audit)?\s+theorems\b)"
)
ARCHITECTURE_BOUNDARY_PATTERN = re.compile(
    r"(?P<prefix>\b)(?P<count>[0-9]+)"
    r"(?P<suffix>\s+(?:(?:formal(?:\s+physical)?|physical|inhabited(?:\s+fidelity)?)"
    r"\s+countermodels|(?:(?:independently\s+audited|independent|audited|inhabited)\s+)?"
    r"fidelity\s+boundaries)\b)"
)
AMBIGUOUS_NONIMPLICATION_TOTAL_PATTERN = re.compile(
    r"(?:^|[·;])\s*(?P<count>[0-9]+)\s+"
    r"(?:(?:formal|physical|inhabited)\s+)?"
    r"non[-\u2010-\u2015 ]?implications?(?:\s+countermodels)?\b",
    re.IGNORECASE,
)
VOID_ELEMENTS = {
    "area", "base", "br", "col", "embed", "hr", "img", "input",
    "link", "meta", "param", "source", "track", "wbr",
}


SELECTED_STATE_SCOPE_CONTRACTS = {
    "WittenIndex1982": (
        "Admissibility retains the infinite-volume regime and the bounded phase label. Selection additionally matches the color number to the law and retains the condensate hypothesis.",
        "The actual modular generator is proved functional and preserves every selected vacuum in that family. Selection does not prove the condensate or identify finite-volume zero modes with infinite-volume vacua.",
        "the_chiral_generator_is_a_selected_vacuum_action",
    ),
    "SeibergWitten1994": (
        "Admissibility retains the mass-deformation regime and the bounded phase label. Selection additionally matches the parent group order to the law and retains the breaking premise.",
        "The actual modular generator is proved functional and preserves every selected vacuum in that family. Selection does not prove the Z4-to-Z2 expectation or the independent effective-theory vacuum calculation.",
        "the_chiral_generator_is_a_selected_vacuum_action",
    ),
    "GoldstoneSalamWeinberg1962": (
        "The selected states are the stipulated vacua, not arbitrary admissible excitations. Their law-specific selected orbit is now explicit in the shared semantics.",
        "This orbit alone supplies neither physical classification nor the complete action on the selected family. Perturbative self-consistency is not promoted to a proved global energy minimum.",
        "the_selected_vacuum_realizes_law_specific_state_selection",
    ),
    "Nambu1960": (
        "Both gauge-related representatives remain in the selected self-consistent family. Their law-specific selected orbit is explicit.",
        "Selected representatives are not automatically physically distinct states. The neutral adapter has no physical-classification field: it neither affirms nor denies that interpretation, and supplies no Ward or collective-mode calculation.",
        "the_selected_pairing_vacua_retain_selection_without_physical_classification",
    ),
    "Anderson1963": (
        "Selection refers to the uncoupled superconducting vacuum family. The selected source and transformed vacuum both retain that scope.",
        "Vacuum selection does not classify gauge-representative changes as physical transformations and does not determine the coupled spectrum. Those claims require their separate physical inputs.",
        "the_uncoupled_vacua_retain_law_specific_selected_states",
    ),
    "Kibble1976": (
        "Selected states belong to the low-temperature vacuum family. Free-energy selection of equilibrium values and the later formation of local domains remain distinct.",
        "The neutral adapter has no physical-classification field and makes no unconditional claim of nonphysical transformation. A full selected-family action, the vacuum-orbit bridge, and the thermal approximation remain separate source inputs.",
        "the_cosmological_vacuum_orbit_retains_law_specific_state_selection",
    ),
}


SYMMETRY_ROLE_SCOPE_CONTRACTS = {
    "Noether1918": (
        "The adapter records variational invariance and on-shell conservation only.",
        "It does not supply a physical transformation, a state action, an observable, or a selected vacuum family.",
        "selected_finite_noether_route_realizes_philosophy_bridge",
    ),
    "Onsager1931": (
        "The microscopic-reversal adapter retains physical field reversal, admissibility, and the selected coefficient readout.",
        "No selected vacuum family, descriptive classification, variational symmetry, or conservation predicate is filled in; regression and reciprocity retain their separate inputs.",
        "onsager_heat_setup_realizes_microscopic_field_reversal_physical_symmetry",
    ),
    "Casimir1945": (
        "The field-paired reversal adapter retains the physical transformation, both admissible field endpoints, and the coefficient readout.",
        "The regression hypothesis and coefficient calculation remain separate, and no vacuum selection or variational conservation predicate is supplied.",
        "casimir_field_setup_realizes_microscopic_field_reversal_physical_symmetry",
    ),
    "WittenIndex1982": (
        "The chiral adapter retains a physical transformation, the actual phase action, and a law-specific selected vacuum family.",
        "Condensate existence and the infinite-volume interpretation remain inputs; no descriptive, variational, or conservation classification is filled in.",
        "chiral_vacuum_breaking_realizes_foundation_symmetry",
    ),
    "SeibergWitten1994": (
        "The chiral adapter retains the physical discrete transformation, modular phase action, and selected vacua of the N=1 mass deformation.",
        "The discrete-breaking premise and deformation regime remain explicit; no descriptive, variational, or conservation classification is filled in.",
        "chiral_vacuum_breaking_realizes_foundation_symmetry",
    ),
    "WuEtAl1957": (
        "The reflection adapter retains the physical map, admissible configurations, and measured directional values.",
        "Parity falsification requires its controlled prediction and interpretation inputs, not vacuum selection or a variational conservation claim.",
        "wu_source_inputs_make_shared_controlled_symmetry_route_applicable",
    ),
    "GarwinLedermanWeinrich1957": (
        "The stopped-muon reflection adapter retains the physical map, admissible configurations, and angular readouts.",
        "Calibration, precession, controls, and parity interpretation remain separate inputs; no vacuum selection or variational conservation claim is supplied.",
        "glw_source_inputs_make_shared_controlled_symmetry_route_applicable",
    ),
}



class EditionParser(HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.stack: list[str] = []
        self.element_ids: list[str | None] = []
        self.element_parts: dict[str, list[str]] = {}
        self.errors: list[str] = []
        self.ids: list[str] = []
        self.hrefs: list[str] = []
        self.code_fragments: list[str] = []
        self.headings: list[str] = []
        self.abstract_containers = 0
        self.source_discipline_containers = 0
        self.metadata_values: list[str] = []
        self.in_code = False
        self.code_parts: list[str] = []
        self.code_has_markup = False
        self.heading_tag: str | None = None
        self.heading_parts: list[str] = []
        self.metadata_depth: int | None = None
        self.metadata_parts: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        attributes = dict(attrs)
        if ("abstract" in (attributes.get("class") or "").split()
                or attributes.get("id") in {"abstract", "paper-abstract"}):
            self.abstract_containers += 1
        if "source-discipline" in (attributes.get("class") or "").split():
            self.source_discipline_containers += 1
        element_id = attributes.get("id")
        if element_id:
            self.ids.append(element_id)
            self.element_parts.setdefault(element_id, [])
        href = attributes.get("href")
        if tag == "a" and href:
            self.hrefs.append(href)
        if self.in_code:
            self.code_has_markup = True
        if tag == "code":
            self.in_code = True
            self.code_parts = []
            self.code_has_markup = False
        if tag in {"h1", "h2", "h3", "h4", "h5", "h6"}:
            self.heading_tag = tag
            self.heading_parts = []
        if tag == "span" and "meta-value" in attributes.get("class", "").split():
            self.metadata_depth = len(self.stack)
            self.metadata_parts = []
        if tag not in VOID_ELEMENTS:
            self.stack.append(tag)
            self.element_ids.append(element_id)

    def handle_endtag(self, tag: str) -> None:
        if tag == "code":
            if not self.code_has_markup:
                self.code_fragments.append("".join(self.code_parts).strip())
            self.in_code = False
            self.code_parts = []
        if tag == self.heading_tag:
            self.headings.append("".join(self.heading_parts).strip())
            self.heading_tag = None
            self.heading_parts = []
        if (
            tag == "span"
            and self.metadata_depth is not None
            and len(self.stack) == self.metadata_depth + 1
        ):
            self.metadata_values.append("".join(self.metadata_parts).strip())
            self.metadata_depth = None
            self.metadata_parts = []
        if not self.stack or self.stack[-1] != tag:
            previous = self.stack[-1] if self.stack else "nothing"
            self.errors.append(f"unexpected </{tag}> after {previous}")
            return
        self.stack.pop()
        self.element_ids.pop()

    def handle_data(self, data: str) -> None:
        for element_id in self.element_ids:
            if element_id:
                self.element_parts[element_id].append(data)
        if self.in_code:
            self.code_parts.append(data)
        if self.heading_tag is not None:
            self.heading_parts.append(data)
        if self.metadata_depth is not None:
            self.metadata_parts.append(data)


CONDITIONED_TYPICALITY_SCOPE_FRAGMENTS = (
    "sum of the individual failure budgets",
    "unconditionalFailure = integral conditionalFailure",
    "A small average does not certify every admissible environment.",
    "membership in the agreement set",
    "not complete Bohmian",
    "not infer full joint independence from an empirical histogram",
)


NEBULAR_RADIAL_SHARED_SCOPE_FRAGMENTS = (
    "The shared coefficient is prescribed, not a recomputed estimator.",
    "The loss identity uses the same fixed weights on both sides.",
    "Nonvacuity means a nonempty finite sample with positive old and new distances.",
    "The shared comparison does not establish a fit, a new uncertainty bound, or a cosmological interpretation.",
    "Paired numerical offsets alone do not establish a physical observer transformation.",
)

NEBULAR_RADIAL_PAPER_SCOPE_FRAGMENTS = {
    "Hubble1929": "The adapter retains the selected angular solar-reflex projection; grouping and stellar distance calibration remain paper-local.",
    "Lemaitre1927": "The adapter retains the selected first-order correction; magnitude assignment, source weights, and mean inference remain paper-local.",
}


def nebular_radial_shared_scope_errors(stem: str, parser: EditionParser) -> list[str]:
    if stem not in NEBULAR_RADIAL_PAPER_SCOPE_FRAGMENTS:
        return []
    element_id = "shared-radial-data"
    errors = []
    if parser.ids.count(element_id) != 1:
        errors.append(f"#{element_id}: expected one shared radial-data scope section")
    displayed = " ".join("".join(parser.element_parts.get(element_id, [])).split())
    for fragment in (*NEBULAR_RADIAL_SHARED_SCOPE_FRAGMENTS, NEBULAR_RADIAL_PAPER_SCOPE_FRAGMENTS[stem]):
        if fragment not in displayed:
            errors.append(f"#{element_id}: missing shared radial-data qualification {fragment}")
    return errors


LEMAITRE_CALIBRATION_SCALE_SCOPE_FRAGMENTS = (
    "The actual selected identifiers, apparent magnitudes, velocities, and observer correction are unchanged.",
    "This is a common calibration sensitivity, not a change of distance units or the source's separate individual-luminosity scatter.",
    "Recomputing the source weights from the changed distances can change the mean estimator.",
    "A common positive transport factor for all selected weights is sufficient, not necessary, for weighted inverse scaling.",
    "The loss identity retains the old weights; the weighted-mean conclusion uses recomputed source weights and the stated common-factor hypothesis.",
    "A second, exactly proportional control with the same distances preserves inverse scaling despite the same nonuniform weight change.",
    "These are logical controls, not the historical catalog.",
    "The historical M=-15.2, coefficient reports 625 and 575, and report-error inputs are not changed.",
    "These identities do not certify new mean-to-report bounds, continued validity of the full astronomical regime, or a new physical expansion-rate measurement.",
)


def lemaitre_calibration_scale_scope_errors(stem: str, parser: EditionParser) -> list[str]:
    if stem != "Lemaitre1927":
        return []
    element_id = "calibration-scale-sensitivity"
    errors = []
    if parser.ids.count(element_id) != 1:
        errors.append(f"#{element_id}: expected one calibration-scale scope section")
    displayed = " ".join("".join(parser.element_parts.get(element_id, [])).split())
    for fragment in LEMAITRE_CALIBRATION_SCALE_SCOPE_FRAGMENTS:
        if fragment not in displayed:
            errors.append(f"#{element_id}: missing calibration-scale qualification {fragment}")
    return errors


LEMAITRE_ACTUAL_MEAN_SCOPE_FRAGMENTS = (
    "The common absolute magnitude is a distance-model assumption, not an independent luminosity measurement for every nebula.",
    "The solar correction is the selected first-order radial observer model.",
    "The weighted and unweighted means use the same selected objects and corrected velocity data.",
    "A positive common normalization of the source weights cancels from the means.",
    "These controls do not certify that the proposed weighting removes systematic error.",
    "Data-to-report bounds are explicit inputs, not newly certified statistical errors.",
    "The separately rounded coefficient is not replaced by the exact ratio of the printed means.",
    "The coefficient bounds concern the computed model-data estimators, not an independently proved true cosmic expansion rate.",
    "Lemaitre's weighted-mean inference is not silently replaced by a least-squares fit.",
    "The two-object example is a diagnostic, not a reconstruction of the forty-two historical observations.",
)


def lemaitre_actual_mean_scope_errors(stem: str, parser: EditionParser) -> list[str]:
    if stem != "Lemaitre1927":
        return []
    element_id = "actual-mean-calibration"
    errors = []
    if parser.ids.count(element_id) != 1:
        errors.append(f"#{element_id}: expected one actual-mean calibration scope section")
    displayed = " ".join("".join(parser.element_parts.get(element_id, [])).split())
    for fragment in LEMAITRE_ACTUAL_MEAN_SCOPE_FRAGMENTS:
        if fragment not in displayed:
            errors.append(f"#{element_id}: missing actual-mean calibration qualification {fragment}")
    return errors


HUBBLE_DISTANCE_CALIBRATION_SCOPE_FRAGMENTS = (
    "The distance scale is set by external calibration, not by agreement of the radial fits alone.",
    "The individual and grouped fits reuse observations; their agreement is not independent validation.",
    "The transformation keeps each selected solar solution and velocity data fixed.",
    "Fit-only rescaling freedom does not mean every rescaling is admissible after the Cepheid calibration is supplied.",
    "A nonzero exact distance anchor removes this rescaling freedom, not every other source of fit uncertainty.",
    "The quantitative anchor bound is a sufficient conditional reconstruction, not Hubble's reported probable error.",
    "These two-object data are diagnostics, not historical measurements or a revised Hubble constant.",
)


def hubble_distance_calibration_scope_errors(stem: str, parser: EditionParser) -> list[str]:
    if stem != "Hubble1929":
        return []
    element_id = "distance-calibration"
    errors = []
    if parser.ids.count(element_id) != 1:
        errors.append(f"#{element_id}: expected one distance-calibration scope section")
    displayed = " ".join("".join(parser.element_parts.get(element_id, [])).split())
    for fragment in HUBBLE_DISTANCE_CALIBRATION_SCOPE_FRAGMENTS:
        if fragment not in displayed:
            errors.append(f"#{element_id}: missing distance-calibration qualification {fragment}")
    return errors


BETHE_EMPIRICAL_FIT_SCOPE_FRAGMENTS = (
    "The fit uses laboratory energy, not relative kinetic energy.",
    "The finite selected data do not establish a continuum error bound or an exact potential range.",
    "The fit errors, slope accuracy, and rounding allowance are explicit inputs, not newly certified experimental uncertainties.",
    "Calibration and validation are distinct data selections, not a claim of statistical independence.",
    "Wilson's comparison is within its reported error; Dearnley's selected point lies above the line beyond its error.",
    "The constructed phase families are on-shell diagnostics, not fixed-potential realizations or historical measurements.",
    "The continuous control window is 0<E<=1; no zero-energy threshold value is substituted into the singular source formula.",
    "The charge readout uses this fitted intercept but requires a separate bound on its difference from the true zero-energy intercept.",
)


def bethe_empirical_fit_scope_errors(stem: str, parser: EditionParser) -> list[str]:
    if stem != "Bethe1949":
        return []
    element_id = "proton-data"
    errors = []
    if parser.ids.count(element_id) != 1:
        errors.append(f"#{element_id}: expected one finite empirical-fit scope section")
    displayed = " ".join("".join(parser.element_parts.get(element_id, [])).split())
    for fragment in BETHE_EMPIRICAL_FIT_SCOPE_FRAGMENTS:
        if fragment not in displayed:
            errors.append(f"#{element_id}: missing finite empirical-fit qualification {fragment}")
    return errors


LONGITUDINAL_LIMIT_SCOPE_FRAGMENTS = (
    "Fixed transverse width and fixed aspect ratio are different limiting prescriptions.",
    "Widths and lengths in these diagnostics are lattice counts.",
    "The actual aspect ratio is N/M, with the displayed control evaluated at N/M = 100.",
    "Uniform attenuation requires one longitudinal cutoff that works at every transverse width.",
    "This uniformity condition is sufficient, not asserted necessary for every fixed-aspect limit.",
    "Equal asymptotic rates at each fixed width do not control how their onset varies with width.",
    "These diagnostics do not construct Anderson Hamiltonians or refute the paper's separately qualified conclusions.",
)


def longitudinal_limit_scope_errors(stem: str, parser: EditionParser) -> list[str]:
    if stem != "MacKinnonKramer1981":
        return []
    element_id = "longitudinal-limits"
    errors = []
    if parser.ids.count(element_id) != 1:
        errors.append(f"#{element_id}: expected one longitudinal-limit scope section")
    displayed = " ".join("".join(parser.element_parts.get(element_id, [])).split())
    for fragment in LONGITUDINAL_LIMIT_SCOPE_FRAGMENTS:
        if fragment not in displayed:
            errors.append(f"#{element_id}: missing longitudinal-limit qualification {fragment}")
    return errors


RESOLVENT_NORMALIZATION_SCOPE_FRAGMENTS = (
    "The literal positive rate is retained for comparison, not assumed by the physical finite-bar route.",
    "The negative decay normalization is a separate reconstructed premise, not an author-approved erratum.",
    "The selected length is a defining rate parameter, not an exact finite noisy estimate.",
    "The full resolvent norm sequence is calibrated to the selected kernel, not just one finite value.",
    "Attenuation here holds at fixed disorder and transverse width, not in an unspecified infinite-volume limit.",
    "The complex-amplitude controls do not construct a microscopic Anderson Hamiltonian.",
)


def resolvent_normalization_scope_errors(stem: str, parser: EditionParser) -> list[str]:
    if stem != "MacKinnonKramer1981":
        return []
    element_id = "resolvent-normalization"
    errors = []
    if parser.ids.count(element_id) != 1:
        errors.append(f"#{element_id}: expected one resolvent-normalization scope section")
    displayed = " ".join("".join(parser.element_parts.get(element_id, [])).split())
    for fragment in RESOLVENT_NORMALIZATION_SCOPE_FRAGMENTS:
        if fragment not in displayed:
            errors.append(f"#{element_id}: missing resolvent-normalization qualification {fragment}")
    return errors


ACTUAL_LOCALIZATION_FLOW_SCOPE_FRAGMENTS = {
    "AbrahamsAndersonLicciardelloRamakrishnan1979": (
        "The beta relation is an actual derivative of the calibrated positive Thouless number.",
        "Continuation to every future logarithmic scale is a separate physical premise.",
        "A negative monotone beta function and that continuation imply a zero large-scale conductance.",
        "This two-dimensional premise is not added to the independent three-dimensional route.",
        "The constructed controls are not microscopic Anderson models.",
        "A finite positive branch need not continue to all scales.",
    ),
    "MacKinnonKramer1981": (
        "The reconstructed derivative belongs to the selected fitted scaling function, not directly to the raw samples.",
        "Both length and width vary when the aspect ratio is held fixed.",
        "The whole fitted scaling function and transport function are calibrated, not just one selected value.",
        "Two positive scaling functions can agree at two sampled points and have opposite actual beta signs.",
        "Holding length fixed gives a different derivative from fixed-aspect scaling.",
        "These controls do not establish an Anderson spectrum or exact infinite-volume localization.",
    ),
}


def actual_localization_flow_scope_errors(stem: str, parser: EditionParser) -> list[str]:
    if stem not in ACTUAL_LOCALIZATION_FLOW_SCOPE_FRAGMENTS:
        return []
    element_id = "actual-scale-flow"
    errors = []
    if parser.ids.count(element_id) != 1:
        errors.append(f"#{element_id}: expected one actual scale-flow scope section")
    displayed = " ".join("".join(parser.element_parts.get(element_id, [])).split())
    for fragment in ACTUAL_LOCALIZATION_FLOW_SCOPE_FRAGMENTS[stem]:
        if fragment not in displayed:
            errors.append(f"#{element_id}: missing actual scale-flow qualification {fragment}")
    return errors


FINITE_WORK_SAMPLING_SCOPE_FRAGMENTS = (
    "Finite work variance is not finite exponential second moment.",
    "Canonical single-trial marginals do not establish independence of repetitions.",
    "Budget-limited failure can coexist with eventual convergence.",
    "Statistical confidence does not make every positive-probability dataset accurate.",
    "membership of the selected sample in the accuracy event",
    "a sufficient verified realization, not a necessary condition stated by the author",
)


def finite_work_sampling_scope_errors(stem: str, parser: EditionParser) -> list[str]:
    if stem != "Jarzynski1997":
        return []
    element_id = "finite-sampling-scope"
    errors = []
    if parser.ids.count(element_id) != 1:
        errors.append(f"#{element_id}: expected one finite-sampling scope section")
    displayed = " ".join("".join(parser.element_parts.get(element_id, [])).split())
    for fragment in FINITE_WORK_SAMPLING_SCOPE_FRAGMENTS:
        if fragment not in displayed:
            errors.append(f"#{element_id}: missing finite-sampling qualification {fragment}")
    return errors


def conditioned_typicality_scope_errors(stem: str, parser: EditionParser) -> list[str]:
    if stem != "DurrGoldsteinZanghi1992":
        return []
    element_id = "conditioned-typicality-scope"
    errors = []
    if parser.ids.count(element_id) != 1:
        errors.append(f"#{element_id}: expected one conditioned-typicality scope section")
    displayed = " ".join("".join(parser.element_parts.get(element_id, [])).split())
    for fragment in CONDITIONED_TYPICALITY_SCOPE_FRAGMENTS:
        if fragment not in displayed:
            errors.append(f"#{element_id}: missing conditioned-typicality qualification {fragment}")
    return errors


def symmetry_role_scope_errors(stem: str, parser: EditionParser) -> list[str]:
    required = SYMMETRY_ROLE_SCOPE_CONTRACTS.get(stem)
    if required is None:
        return []
    element_id = "symmetry-role-scope"
    errors = []
    if parser.ids.count(element_id) != 1:
        errors.append(f"#{element_id}: expected one symmetry-role scope section")
    displayed = " ".join("".join(parser.element_parts.get(element_id, [])).split())
    for fragment in required:
        if fragment not in displayed:
            errors.append(f"#{element_id}: missing symmetry-role qualification {fragment}")
    return errors


def selected_state_scope_errors(stem: str, parser: EditionParser) -> list[str]:
    required = SELECTED_STATE_SCOPE_CONTRACTS.get(stem)
    if required is None:
        return []
    element_id = "selected-state-scope"
    errors = []
    if parser.ids.count(element_id) != 1:
        errors.append(f"#{element_id}: expected one selected-state scope section")
    displayed = " ".join("".join(parser.element_parts.get(element_id, [])).split())
    for fragment in required:
        if fragment not in displayed:
            errors.append(f"#{element_id}: missing selected-state qualification {fragment}")
    return errors


def displayed_equation_errors(stem: str, parser: EditionParser) -> list[str]:
    # Targeted guards for reviewed high-risk equations, not a semantic-equivalence prover.
    contracts = {
        "CHSH1969": {
            "eq-rate-identity": ("2R(x,∞)/R0", "2R(∞,y)/R0"),
            "separate-marginal-calibration": (
                "The supplied bookkeeping yields only the actual marginal identity, without Bell's bound or constancy of single-polarizer rates.",
                "The four selected single-rate equalities are a separate conditional empirical input.",
            ),
            "eq-varying-marginal-bound": (
                "[SR(b)−SR(c)]/2", "− SL(b′)", "− [SR(b)+SR(c)]/2",
                "Derived substitution form, not a separately printed CHSH equation.",
                "No constant-marginal assumption is used.",
            ),
            "varying-marginal-control": (
                "1/2 in the binary control and 3 in the independent three-state client.",
                "This diagnoses missing marginal calibration, not failure of locality or of detector bookkeeping.",
                "No optical detector model or quantum counting-rate formula is inferred.",
            ),
            "removed-polarizer-calibration": (
                "Substituting those constants at both removed settings would incorrectly give correlation 3 instead of 1.",
                "reference rate 9, left rate 6, right rate 3 and coincidence rate 3",
                "These are finite logical controls, not optical quantum-rate or detector-efficiency calculations.",
            ),
        },
        "LeeYang1952": {
            "eq-square-lattice-domain": (
                "Coordinates biject the sites with {0,...,R_N-1} x {0,...,C_N-1}.",
                "Actual bonds are exactly horizontal or vertical nearest-neighbor pairs, with the selected boundary identifications.",
                "R_N tends to infinity AND C_N tends to infinity; siteCount_N=R_N*C_N.",
            ),
            "eq-square-lattice-input": (
                "Imported conditional input: square-lattice domain + matched nonzero-field magnetization convergence + subcritical regime",
                "imply equation (47) and the positive-field spontaneous limit.",
            ),
            "square-lattice-scope": (
                "Coordinates and bond incidence, not a lattice label or coordination number, select the model.",
                "Either axis may have free or periodic boundaries; periodic axes have at least three sites.",
                "These finite representatives encode the domain of the imported calculation, not an assertion that the authors selected a particular finite boundary convention.",
                "Both side lengths must diverge; unbounded area alone is insufficient.",
                "Geometry alone proves neither thermodynamic convergence nor the exact solution or boundary independence.",
            ),
            "eq-finite-spin-reversal": (
                "Z_N(-H)=Z_N(H), F_N(-H)=F_N(H), I_N(-H)=-I_N(H), I_N(0)=0.",
                "rho_N(-H)+rho_N(H)=1, p_N(-H)=p_N(H)+2H, y(H)y(-H)=sigma^2.",
            ),
            "eq-spin-reversal-limits": (
                "Taking the volume limit at each nonzero field gives I_infinity(-H)=-I_infinity(H).",
                "The positive-field limit m therefore determines the negative-field limit -m.",
                "lim_N I_N(0)=0; a positive spontaneous amplitude cannot be this zero-field-first limit.",
            ),
            "spin-reversal-scope": (
                "The exact square-lattice input now supplies only the positive-field limit.",
                "The finite proof sums the full configuration ensemble; it does not say that every individual spin configuration is invariant.",
                "Symmetry alone does not establish a positive spontaneous amplitude.",
            ),
        },
        "Berry1984": {
            "eq-berry-spectral-projectors": (
                "R=sqrt(X2+Y2+Z2) > 0, P+=I/2+H/R, P-=I-P+, P\u00b12=P\u00b1, tr(P\u00b1)=1, HP\u00b1=(\u00b1R/2)P\u00b1. nonzero complementary Hermitian projectors of the actual canonical matrix",
            ),
            "eq-berry-actual-spectral-curvature": (
                "diH=\u03c3i/2, V+,k=Im tr(P+diH P-djH-P+djH P-diH)/R2=Rk/(2R3). cyclic (i,j,k); derivatives are computed from the same Hamiltonian entries",
            ),
            "eq-berry-real-circuit-eigenframes": (
                "R(a)=(sin(2a),0,cos(2a)), 0\u2264a\u2264\u03c0, v(a)=(cos(a),sin(a)), v(\u03c0)=-v(0), i\u27e8v,v'\u27e9=0, u(a)=(cos(a)+i sin(a))v(a), u(\u03c0)=u(0), i\u27e8u,u'\u27e9=-1, exp(i\u222b0\u03c0(-1) da)=-1. both frames are normalized eigenstates of the same Hamiltonian and represent the same ray",
            ),
            "eq-berry-independent-off-axis-client": (
                "(X,Y,Z)=(3,4,12), R=13, v=(25,3+4i), \u27e8v,v\u27e9=650, Hv=(13/2)v, V+=(3,4,12)/4394. independently constructed off-axis client; no production countermodel witnesses",
            ),
            "berry-canonical-operator-scope": (
                "The canonical reduced Hamiltonian now has checked Hermitian spectral projectors and actual parameter derivatives. The selected paper result binds them to its coordinates, matrix entries, energies, and curvature readout. The general-system two-level approximation, physical adiabatic evolution, and arbitrary-surface integration remain separate inputs.",
            ),
            "berry-eigenframe-scope": (
                "A returned eigenray need not be a returned eigenvector. Zero connection in the nonperiodic real frame does not imply a trivial phase in a periodic frame. This canonical circuit does not construct a globally single-valued eigenvector on all punctured parameter space.",
            ),
            "berry-geometry-boundaries": (
                "Twelve fidelity boundaries include the eigenvector/ray distinction, the periodic-frame condition, failure of an idempotent projector at degeneracy despite trace one, swapped eigenvalue assignments, and an unmatched curvature readout despite the correct spectrum.",
            ),
            "eq-berry-operator-readout-deduction": (
                "HP±=E±P±, c±Rk=Im tr(P±diH P∓djH-P±djH P∓diH)/(E+-E-)2 ⇒ E±=±R/2, E+-E-=R, c±=±1/(2R3). canonical matrix, computed R>0, trace-one projectors, and matched actual spectral readouts; cyclic (i,j,k)",
            ),
            "berry-operator-readout-scope": (
                "The raw source route supplies eigenvalue equations and spectral trace readouts, not the finished energy or curvature formulas. Positive computed radius supplies a nonzero coordinate needed to identify the radial coefficient. Physical two-level reduction and the phase-integration/sign inputs in equations (18)-(19) remain separate.",
            ),
            "berry-independent-readout-scope": (
                "The independent readout computes both curvature coefficients from spectral traces divided by its nonzero X coordinate. The public operator-input deduction recovers +1/4394 and -1/4394. Its supplied phase values do not prove surface integration or physical adiabatic evolution.",
            ),
        },
        "RiessEtAl1998": {
            "eq-selected-geometric-likelihood": (
                "theta in allowed posterior domain, i in fit sample:",
                "unit(theta,i)=Mpc and D_L(theta,i)>0;",
                "mu_p(theta,i)=5 log10 D_L(theta,i)+25.",
                "chi_m^2(theta)=sum_i [5 log10 D_L(theta,i)+25-mu_0,m,i]^2 / v_m,i >=0.",
                "v_m,i>0; m selects the actual method data and fit",
            ),
            "selected-distance-scope": (
                "Excluded numerical continuations are not certified physical predictions.",
                "Positivity along the observed redshift interval does not itself prove a complete nonbouncing cosmological history.",
                "not a reconstruction of the historical fit or a new acceleration probability",
            ),
            "eq-posterior-normalization": (
                "L_m(theta)=exp(-chi_m^2(theta)/2); Z_m=integral L_m d pi_m.",
                "0<Z_m<infinity; mu_m(A)=integral_A L_m d pi_m / Z_m.",
                "pi_m is the restricted uniform prior; m selects MLCS or template data.",
                "proper normalization is an explicit calculation input",
            ),
            "eq-actual-acceleration-probability": (
                "A={Lambda>M/2}; nu_m(A)=mu_m(A x R_H0).",
                "P_MLCS(q0<0)>=0.995; P_template(q0<0)>0.999.",
                "Positive-Lambda probability is a different event.",
                "quoted probabilities are imported numerical calculations, not inferred from sigmas",
            ),
            "eq-posterior-boundaries": (
                "nu_m(q0<=0)=nu_m(q0<0)+nu_m(q0=0).",
                "A density gives the coasting line zero mass; a coasting atom need not.",
                "A separate flat prior uses Lambda>1/3, not Lambda>0.",
                "the flat branch is not the primary two-dimensional posterior",
            ),
            "eq-acceleration": ("normalized method-specific acceleration probabilities",),
        },
        "PerlmutterEtAl1999": {
            "eq-normalized-joint-marginal": (
                "mu_C(all parameters)=1; nu_C(A)=mu_C(A x R_alpha x R_calM).",
                "nu_C(A)=integral_A [integral d alpha integral d calM_B P_C] dM dLambda.",
                "The inner integral is over calM_B; the outer nuisance integral is over alpha.",
                "nonnegative density, both integrability inputs, and normalization remain explicit",
            ),
            "eq-distinct-posterior-regions": (
                "nu_C({Lambda>0})>=0.998.",
                "Separately: 1/2<c_C<=nu_C({Lambda>M/2}).",
                "c_C is a declared acceleration bound, not the reported positive-Lambda percentage.",
                "no numerical acceleration probability is invented",
            ),
            "eq-acceleration": ("primary Fit C likelihood + normalized posterior + separate region calculations",),
        },
        "AbrahamsAndersonLicciardelloRamakrishnan1979": {
            "eq-actual-log-trajectory": (
                "t = ln L, g(t) = exp u(t) > 0, du/dt = beta(g(t)).",
                "EquationFiveBetaDefinitionAt identifies the selected Thouless readout with this same curve.",
            ),
            "eq-continued-negative-bound": (
                "beta(g) < 0 for every g > 0, beta monotone on g > 0,",
                "and the actual flow equation for every t \u2265 t0",
                "\u21d2 u(t) \u2264 u(t0) + beta(g(t0))(t - t0).",
                "A negative monotone beta function and that continuation imply a zero large-scale conductance.",
            ),
        },
        "MacKinnonKramer1981": {
            "eq-resolvent-rate-signs": (
                "rhoN = Tr |G1N|2 > 0 for N \u2265 2, qN = ln(rhoN)/[2(N-1)].",
                "Literal equation (1): qN \u2192 +1/lambda.",
                "Physical decay interpretation: qN \u2192 -1/lambda, lambda > 0.",
            ),
            "eq-resolvent-attenuation": (
                "Positive lambda and positive rhoN:",
                "qN \u2192 -1/lambda \u21d2 rhoN \u2192 0;",
                "qN \u2192 +1/lambda \u21d2 rhoN \u2192 infinity.",
                "The two rates cannot describe the same positive-length kernel.",
            ),
            "eq-resolvent-sign-controls": (
                "aN = exp[-(N-1)], bN = exp[N-1], bNaN = 1.",
                "|aN|2 = exp[-2(N-1)], qa,N = -1;",
                "|bN|2 = exp[2(N-1)], qb,N = +1 for N \u2265 2.",
                "The decaying control has defining length 1; independently assigning length 2 fails its rate condition.",
            ),
            "eq-longitudinal-orders": (
                "M = m + 1, N = rM, r = 100 in the control.",
                "\u03c1(M,N) = exp[-2(N-1)/M2].",
                "For each fixed M: \u03c1(M,N) \u2192 0 as N \u2192 infinity;",
                "along N = 100M: \u03c1(M,100M) \u2192 1 as M \u2192 infinity.",
            ),
            "eq-uniform-longitudinal-tail": (
                "For every epsilon > 0, there exists N0 such that",
                "for every M \u2265 1 and every N \u2265 N0: |\u03c1(M,N)| < epsilon.",
                "This implies \u03c1(M,rM) \u2192 0 for every fixed positive integer r.",
            ),
            "eq-common-rate-delayed-onset": (
                "\u03b7(M,N) = exp[-2 max(0,N-1-M2)], 0 < \u03b7(M,N) \u2264 1.",
                "For every fixed M: ln(\u03b7(M,N))/[2(N-1)] \u2192 -1 and \u03b7(M,N) \u2192 0.",
                "Nevertheless, \u03b7(M,100M) \u2192 1 as M \u2192 infinity.",
            ),
            "eq-calibrated-transport-curve": (
                "x = xi/M, kappa = d ln fd(x)/d ln x,",
                "T = exp[-2(N/M)/fd(x)], g = G(T).",
                "Positive geometry, the selected scaling equality, transmission, and actual derivatives calibrate the curve.",
            ),
            "eq-actual-two-length-chain": (
                "d ln g = beta1 d ln N + beta1(kappa - 1) d ln M,",
                "fixed N/M: d ln N = d ln M \u21d2 betad = beta1 kappa.",
                "Both length and width vary when the aspect ratio is held fixed.",
            ),
        },
        "HawkingOpenUniverses1965": {
            "eq-metric-normals": (
                "F=1-Kr^2>0; R>0; r>0.",
                "ds^2=dt^2-R^2[dr^2/F+r^2(dtheta^2+sin(theta)^2 dphi^2)].",
                "V=(1,0); q=(0,sqrt(F)/R); l_out=-V+q; l_in=-V-q.",
                "g(l_b,l_b)=0; g(V,l_b)=-1; both normals are orthogonal to the sphere.",
                "The past outward branch has positive radial velocity and the minus convergence term.",
                "(2a)",
            ),
            "eq-normal-area": (
                "A(R,r)=integral_0^pi integral_0^(2pi) R^2 r^2 sin(theta) dphi dtheta=4pi(Rr)^2.",
                "A_b(s)=4pi[R(t+s*l_b^t)*(r+s*l_b^r)]^2.",
                "theta_b=A'_b(0)/A_b(0); rho_b=-theta_b/2.",
                "The compact S2 readout uses these actual normal curves and area derivatives.",
                "Its local frames and area data still require an explicit ambient-geometric interpretation.",
                "(2b)",
            ),
            "eq-screen-normalization": (
                "m=(s+i*t)/sqrt(2); the real screen vectors s,t are orthonormal and spacelike.",
                "On a regular polar chart, l_(a;b) m^a conjugate(m)^b=rho_b.",
                "The local metric connection-component reconstruction gives P_b=2*rho_b.",
                "P_b is the literal printed scalar; rho_b is the normalized screen and half-area convergence.",
                "This comparison is not an author-approved erratum or a global connection theorem.",
                "(2c)",
            ),
            "eq-trapping": (
                "P_in=2*Rdot/R+2*sqrt(F)/(r*R); P_out=2*Rdot/R-2*sqrt(F)/(r*R).",
                "rho_in=P_in/2; rho_out=P_out/2; delta=P_out/2.",
                "Both past families contract if and only if Rdot*r>sqrt(F).",
                "When this holds, every point and both families satisfy rho_b>=delta>0.",
                "The formula and the positive uniform margin are derived, not supplied as finished conclusions.",
                "(2d)",
            ),
            "eq-density-threshold": (
                "3*(K+Rdot^2)/R^2=mu; Rdot>0.",
                "P_in/out=(2/R)[sqrt(mu*R^2/3-K) +/- sqrt(F)/r], with plus for inward.",
                "Both past families contract if and only if mu*(R*r)^2>3.",
                "For mu>0 and K=0 or -1, every r>sqrt(3/mu)/R gives a past-trapped round readout.",
                "The expanding branch is an independent input; the squared Friedmann equation does not select it.",
                "(2e)",
            ),
            "eq-stability": (
                "For every target point p and both normal families b:",
                "rho_ref(f(p),b)>=delta>0; |rho_target(p,b)-rho_ref(f(p),b)|<=epsilon.",
                "0<=epsilon<delta implies rho_target(p,b)>=delta-epsilon>0.",
                "Actual regular past-normal geometry plus these estimates gives target trapping.",
                "The comparison f and the error bound cover the whole surface, not one sampled point.",
                "Margin and error must use the same convergence normalization.",
                "(4a)",
            ),
            "eq-point-dependent-perturbation": (
                "Reference R(t)=1+t, t=0, r=2, K=0: (rho_in,rho_out)=(3/2,1/2).",
                "At p in S2, choose offset(p,b)=p_0/4 for both families.",
                "A_target(p,b,s)=A_ref(b,s)*exp[-2*offset(p,b)*s].",
                "Therefore rho_target(p,b)=rho_ref(b)+offset(p,b), with error at most 1/4.",
                "Every target convergence is at least 1/4; outward north=3/4, south=1/4.",
                "This is an actual nonuniform local area model, not a constructed global perturbed Einstein solution.",
                "(4b)",
            ),
            "eq-geometric-controls": (
                "At the flat reference, epsilon=delta=1/2 permits rho_target(out)=0.",
                "Offset(in)=0, offset(out)=-1 controls inward convergence but loses outward trapping.",
                "Offset(p,b)=p_0-1 preserves both families at the north pole but not over the whole sphere.",
                "Offset=-3/4 has normalized error 3/4<P_out=1, yet rho_target(out)=-1/4.",
                "Positive density alone, one-family control, point sampling, and mixed normalizations do not suffice.",
                "These are local geometric countermodels, not claimed global cosmological solutions.",
                "(7a)",
            ),
            "eq-independent-normal-reuse": (
                "A separate flat-spacetime consumer builds its own compact S2 and future null normals.",
                "Its actual Jacobi area density is (1+sign*s)^2, with sign=+1 outward and -1 inward.",
                "The shared derivative gives rho_in=1 and rho_out=-1.",
                "Closed spacelike geometry and actual ingoing focusing coexist without future trapping.",
                "The client imports frameworks only, not paper modules or their countermodel witnesses.",
                "(8a)",
            ),
        },
        "Penrose1965": {
            "eq-reference-metric": (
                "F=1-2m/r; ds^2=F dv^2-2 dr dv-r^2(dtheta^2+sin(theta)^2 dphi^2).",
                "Radial coordinates are (v,r): l=(1,F/2), n=(0,-1).",
                "g(l,l)=g(n,n)=0; g(l,n)=1.",
                "T=l+n; g(T,T)=2; g(T,l)=g(T,n)=1.",
                "The same printed metric fixes nullness, orthogonality, and the future orientation.",
            ),
            "eq-reference-area": (
                "A(r)=integral_0^pi integral_0^(2pi) r^2 sin(theta) dphi dtheta=4pi r^2.",
                "theta_l=(1-2m/r)/r; theta_n=-2/r; rho=-theta/2.",
                "For r>0: both future expansions are negative if and only if r<2m.",
                "At m=2,r=3: A=36pi, rho_l=1/18, rho_n=1/3.",
                "These values are computed from the metric and area variation, not independently assigned.",
            ),
            "eq-general-null-surface": (
                "S is a nonempty compact Hausdorff C1 two-manifold.",
                "At every p: the tangent plane is spacelike; both normals are null, future, and orthogonal.",
                "g(n_0,n_1)>0; gamma_(p,b)(s0)=0; gamma'_(p,b)(s0)=n_b(p).",
                "A_(p,b)(s)=a_p(gamma_(p,b)(s)); a_p is differentiable at 0; a_p(0)>0.",
                "theta_(p,b)=A'_(p,b)(s0)/a_p(0); rho_(p,b)=-theta_(p,b)/2.",
                "Future trapping requires theta_(p,b)<0 for every p and both b.",
                "No Schwarzschild-radius condition is imposed on the general surface.",
                "The local area density, tangent frame, and normal curves require an explicit ambient-geometric interpretation.",
            ),
            "eq-controlled-area-departure": (
                "Positive reference mass and radius, with r<2m, give theta_ref(b)<0.",
                "0<=delta<1; |theta_target(p,b)-theta_ref(b)|<=delta*(-theta_ref(b)) for every p and b.",
                "Therefore theta_target(p,b)<0 for every p and b.",
                "The collapse input supplies regular represented geometry and the relative bound; target trapping is derived.",
                "This is a sufficient reconstruction of small departure, not a metric-norm estimate proved in the original paper.",
            ),
            "eq-point-dependent-control": (
                "For the m=2,r=3 reference: q(p)=p_0^2/[4(1+p_0^2)], with 0<=q(p)<=1/4.",
                "The actual area curves give theta_target(p,b)=theta_ref(b)*(1+q(p)).",
                "At the north pole theta_target(out)=-1/8; at the equator it is -1/9.",
                "The point-dependent readout satisfies the strict relative bound and is future trapped.",
                "This local geometric control is not a constructed global nonspherical collapse spacetime.",
            ),
            "eq-actual-geometry-controls": (
                "Exterior reference m=1,r=3: one future family contracts, but the surface is not future trapped.",
                "Reference horizon m=2,r=4: theta_out=0, theta_in=-1/2; strict trapping fails.",
                "Both families contracting at one point does not establish contraction everywhere.",
                "At a relative budget delta=1, the m=3/2,r=3 target can be marginal.",
                "Reversing the outgoing area-curve parameter changes its tangent to -n_out; future normal labels do not repair that mismatch.",
            ),
            "eq-initial-convergence-identification": (
                "The surface curve and optical profile have the same affine origin and agree in a neighborhood of it.",
                "(sqrt A)'_geometry=-sqrt(A0)*rho_geometry.",
                "(sqrt A)'_optical=-sqrt(A0)*rho_optical.",
                "A0>0 and derivative uniqueness imply rho_optical=rho_geometry>0.",
                "The raw optical input contains neither positive initial rho nor the derived concavity inequality.",
                "Two trapped references with r=3 and masses 2 and 3 have the same initial area but different outgoing area derivatives.",
            ),
            "eq-uniform-normal-margin": (
                "S is compact; rho_(p,b)>0 for every p and b in {0,1}.",
                "For each b, p -> rho_(p,b) is continuous on S.",
                "Therefore there exists delta>0 such that delta<=rho_(p,b) for every p and both b.",
                "The common affine bound is s0+1/delta, using 1/rho_(p,b)<=1/delta.",
                "Pointwise differentiability along normal curves does not supply transverse continuity.",
            ),
            "eq-all-normal-focusing": (
                "Each (p,b) has its own represented normal congruence and actual area profile A_(p,b).",
                "Matched affine origins and local area curves identify optical rho_(p,b) with the geometric value.",
                "Every-normal optical evolution and continuation give s0<s_(p,b)<=s0+1/rho_(p,b), with A_(p,b)(s_(p,b))=0.",
                "Typed affine representation and the explicit area-zero-to-caustic bridge interpret each such zero.",
                "Thus every normal has a represented caustic within the same bound s0+1/delta.",
                "A selected profile's focusing result is not the premise of this all-normal derivation.",
            ),
            "eq-uniformity-controls": (
                "On the actual unit sphere, h(p)=1 at p_0=1 and h(p)=(1-p_0)^2 elsewhere.",
                "The represented area rates give rho_(p,b)=h(p)>0 in both families.",
                "There is no delta>0 bounding all h(p) below, and the values 1/h(p) are unbounded.",
                "This readout is discontinuous across the surface; it is not a smooth-spacetime counterexample.",
                "Unbounded inverse-convergence bounds do not assert unbounded actual caustic times.",
            ),
            "eq-family-profile-control": (
                "The reference has radius 1 and rho_(p,b)=1 for both normal families.",
                "A_0(s)=4pi(1-s)^2; A_1(s)=4pi f(s)^2.",
                "f(s)=1-s for s<=1/2; f(s)=(1/2)exp[-2(s-1/2)] for s>1/2.",
                "Both area profiles are continuous and agree locally with their actual normal-area curves at s=0.",
                "A_0(1)=0, but A_1(s)>0 for every s; one focusing profile does not focus the other family.",
                "The other family's full optical evolution is not supplied; this is a local profile diagnostic.",
            ),
            "eq-independent-normal-bound": (
                "Independent reference m=5,r=7 and target m=19/4,r=7 satisfy the strict relative area budget 1/4.",
                "The target's computed convergences are rho_out=5/196 and rho_in=1/7 at every point.",
                "Continuity and compactness supply a positive common margin; delta=5/196 is an explicit bound.",
                "Every target normal-area curve has a zero in (0,196/5]: outgoing at 196/5, ingoing at 7.",
                "These are local represented area zeros, not a constructed complete spacetime or a proved ambient caustic.",
            ),
        },
        "Nyquist1928": {
            "eq-frequency-balance": (
                "R>0; S_1,S_2>=0; both spectra are integrable on (0,infinity).",
                "p(nu)=[S_1(nu)-S_2(nu)]/(4*R); P=integral p dnu.",
                "For a measurable band B and 0<a<=1: t=1-a*1_B; r=a*1_B; t+r=1.",
                "P_transmitted+P_reflected=P; P_reflected=a*integral_B p dnu.",
                "P=0 and P_transmitted=0 imply integral_B p dnu=0.",
            ),
            "eq-frequency-boundary": (
                "Constructed spectra: R=1; S_1=4*1_(0,1]; S_2=4*1_(1,2].",
                "Both total transferred powers equal 1, but net power in (0,1] equals 1.",
                "If every measurable notch preserves balance, S_1=S_2 almost everywhere.",
                "A change at a single frequency can leave every band integral unchanged.",
            ),
            "eq-modes": (
                "ell,L,C>0; v=1/sqrt(L*C); Z_0=sqrt(L/C); tau=ell/v.",
                "Gamma(R)=(R-Z_0)/(R+Z_0); Gamma(Z_0)=0; Gamma(0)=-1.",
                "nu_n=n*v/(2*ell), n>0; sin(n*pi*x/ell) vanishes at x=0 and x=ell.",
                "B=(nu_0,nu_0+dnu]; nu_0>=0; dnu>0.",
                "N=floor[2*ell*(nu_0+dnu)/v]-floor[2*ell*nu_0/v].",
                "|N-2*ell*dnu/v|<1; the finite count need not equal the continuum count.",
            ),
            "eq-mode-energy": (
                "Magnetic energy=p^2/(2*m); electric energy=m*(2*pi*nu)^2*q^2/2.",
                "One probability law, positive m,nu,k,T, and both energy moments are required.",
                "Mean magnetic energy=k*T/2; mean electric energy=k*T/2; mean total energy=k*T.",
                "U_ell=sum_(n in B) mean energy_n=N*k*T; P_ell=U_ell/(2*tau).",
                "|P_ell-k*T*dnu|<=k*T/(2*tau); ell_s=(s+1)*ell.",
                "At fixed positive bandwidth, P_ell_s tends to k*T*dnu.",
            ),
            "eq-classical-law": (
                "R>0; V has a probability law, mean zero, and finite first and second moments.",
                "I=V/(2*R); P_load=mean(R*I^2)=mean(V^2)/(4*R).",
                "Source correspondence: P_load-P_ell_s tends to zero.",
                "Therefore mean(V^2)=4*R*k*T*dnu and S_band=mean(V^2)/dnu=4*R*k*T.",
            ),
            "eq-local-spectrum": (
                "Refined bands have the same lower frequency, positive widths dnu_m, and dnu_m tending to zero.",
                "Each refined band stays in the selected sector with the same matched resistance.",
                "An explicit local representation identifies lim_m S_band_m with S_V(nu).",
                "The derived band law then gives S_V(nu)=4*R*k*T.",
            ),
            "eq-ordered-limits": (
                "Constructed unit line: ell_s=s+1; v=1; mean mode energy=1; dnu_m=1/[2*(m+1)].",
                "D(s,m)=N(s,m)/[2*ell_s*dnu_m].",
                "lim_m lim_s D(s,m)=1; lim_s lim_m D(s,m)=0.",
                "Both approaches are genuine natural-number limits; the two orders do not commute.",
            ),
            "eq-network": (
                "R_ref>0; Re Z>=0; both voltage densities are nonnegative.",
                "D=(R_ref+Re Z)^2+(Im Z)^2>0.",
                "P_forward=S_ref*Re Z/D; P_backward=S_network*R_ref/D.",
                "P_forward=P_backward and S_ref=4*R_ref*k*T imply S_network=4*Re Z*k*T.",
            ),
            "eq-current-transfer": (
                "S_I_nu(nu)=S_V(nu)*|Y(2*pi*nu)|^2; |Y|^2=(Re Y)^2+(Im Y)^2.",
                "omega=2*pi*nu; S_I_omega(omega)=S_I_nu(omega/(2*pi))/(2*pi).",
                "S_I_omega(omega)=(2/pi)*k*T*R(omega)*|Y(omega)|^2 for omega>0.",
                "The classical voltage law is required only where the transfer modulus is nonzero.",
            ),
            "eq-finite-current": (
                "Integral_(0,infinity) S_I_omega domega = integral_(0,infinity) S_I_nu dnu.",
                "Finite response requires integrable ordinary current density and integrable R*|Y|^2.",
                "Then mean(I^2)=(2/pi)*k*T*integral_(0,infinity) R(omega)*|Y(omega)|^2 domega.",
                "An unfiltered nonzero white spectrum does not satisfy this finite-response domain.",
            ),
            "eq-planck-print": (
                "Positive h,nu,k,T,dnu; nonnegative R_nu; x=h*nu/(k*T).",
                "Equation (7): mean thermal energy=h*nu/(exp(x)-1).",
                "Literal equation (8): S_print*dnu=4*R_nu*h*dnu/(exp(x)-1).",
                "Substitution-consistent expression: S_sub*dnu=4*R_nu*h*nu*dnu/(exp(x)-1).",
                "These are separately stored spectra; no author-approved correction is asserted.",
            ),
            "eq-planck": (
                "Imported equation-(7) energy evaluation + R_nu>0 + S_sub/(4*R_nu)=mean thermal energy",
                "imply S_sub=4*R_nu*h*nu/(exp(x)-1).",
                "Zero-point contribution=0; a positive h*nu/2 term is excluded.",
                "Experimental indistinguishability is a separate source-scoped assessment, not S_sub=S_classical.",
            ),
            "eq-planck-boundary": (
                "Constructed h=k=T=R=dnu=1 and nu=2:",
                "S_print=4/(exp(2)-1); S_sub=8/(exp(2)-1); S_print!=S_sub.",
                "At numerical nu=1 these expressions coincide, which does not establish a universal identity.",
            ),
        },
        "PoundRebka1960": {
            "eq-gated-counts": (
                "N_+, N_- are natural-number counts; t_+>0; t_->0.",
                "C = N_+/t_+ - N_-/t_-.",
                "Only equal exposures t_+=t_-=t give C=(N_+-N_-)/t.",
            ),
            "eq-resonant-response": (
                "R(delta) = b + I * integral rho(nu)*A(nu+delta) dnu.",
                "I>0; b>=0; rho>=0; integral rho dnu=1; 0<=A<=1.",
                "Source and response integrability are explicit physical-domain inputs.",
            ),
            "eq-quarter-cycle-gates": (
                "G_+(delta) = (2/pi) * integral_[-pi/4,pi/4] R(delta+a*cos(phi)) dphi.",
                "G_-(delta) = (2/pi) * integral_[-pi/4,pi/4] R(delta-a*cos(phi)) dphi.",
                "F(delta)=G_+(delta)-G_-(delta); s=F'(0); L(delta)=F(delta)-F(0)-s*delta.",
                "a>0, positive line width, gate integrability, and actual differentiability are required.",
            ),
            "eq-calibration": (
                "q=v/c; 0<v<c; k_hat=(C_cal_plus-C_cal_minus)/(2*q); k_hat!=0.",
                "C_cal_plus=s*(d_0+q)+b_0+r_plus; C_cal_minus=s*(d_0-q)+b_0+r_minus.",
                "k_hat=s+(r_plus-r_minus)/(2*q).",
                "With both residuals zero, the center estimate is d_0+b_0/s, not necessarily d_0.",
                "Opposite q are a first-order Doppler convention, not an exact finite-velocity relativistic identity.",
            ),
            "eq-calibration-residual": (
                "k_hat = s + [L(d_0+q)+eta_plus-L(d_0-q)-eta_minus]/(2*q).",
                "eta_plus and eta_minus are actual measured-minus-response calibration residuals.",
                "Local gain transfer and nonlinearity remain separate from the calibration arithmetic.",
            ),
            "eq-recoil-free-energy": (
                "Delta m=-E_0/c^2; Delta E_lattice=-(Delta m/m)*K.",
                "E_emitted=E_0-Delta E_lattice; (E_emitted-E_0)/E_0=-K/(m*c^2).",
                "Phonon occupations can remain unchanged while K>0 makes this shift nonzero.",
                "This is a first-order mass-change model, not an exact finite-mass identity.",
            ),
            "eq-temperature-coefficient": (
                "f(T)=-K(T)/(m*c^2); harmonic sharing: K(T)=U(T)/2.",
                "U'(T)=C_L(T) implies f'(T)=-C_L(T)/(2*m*c^2).",
                "Positive mass, light speed, and lattice heat capacity make the coefficient negative.",
                "The sharing and derivative inputs are separate from recoil-free occupation conservation.",
            ),
            "eq-thermal-correction": (
                "w_j>=0; sum_j w_j=1; T_sj,T_aj,T_ref>0.",
                "theta_j=[f_s(T_sj)-f_s(T_ref)]-[f_a(T_aj)-f_a(T_ref)].",
                "theta=sum_j w_j*theta_j; theta_hat=alpha*measured_mean(T_s-T_a).",
                "|theta-theta_hat| <= epsilon_linear + |alpha|*epsilon_thermometer.",
                "The bound requires pointwise linearization control and measured mean-temperature accuracy.",
                "The selected thermometer accuracy is at most 0.03 C; it is not a sampling RMS.",
            ),
            "eq-count-estimator": (
                "y=C/k_hat-theta_hat; delta=b_intrinsic+direction*g+theta.",
                "eta=C-F(delta); Delta k=s-k_hat.",
                "e=[F(0)+Delta k*delta+L(delta)+eta]/k_hat+(theta-theta_hat).",
                "Therefore y=direction*g+b_intrinsic+e.",
                "Zero contrast, gain transfer, line nonlinearity, count residual, and thermal residual are all retained.",
            ),
            "eq-weighted-reversal": (
                "Each orientation has nonnegative period weights summing to one.",
                "Y_up=g+B_up+E_up; Y_down=-g+B_down+E_down.",
                "D=Y_up-Y_down=2*g+(B_up-B_down)+(E_up-E_down).",
                "A=(Y_up+Y_down)/2=(B_up+B_down)/2+(E_up+E_down)/2.",
                "Inversion stability B_up=B_down removes only the intrinsic-offset drift.",
            ),
            "eq-gravity-error": (
                "Under physical reversal and inversion stability, D=2*g+E_up-E_down.",
                "An independent bound |E_up-E_down|<=epsilon gives |D/2-g|<=epsilon/2.",
                "A reported sampling RMS does not supply that deterministic residual bound.",
            ),
            "eq-partial-area": (
                "Patch areas=(2,1,1); offsets=(0,-4,4); sampled area=2 of total 4.",
                "Close weights=(1,0,0); up weights=(1/2,3/8,1/8); down weights=(1/2,1/8,3/8).",
                "Close offset=0=(B_up+B_down)/2, but B_up=-1 and B_down=1.",
                "Exact half-area diagnostic agreement need not imply unchanged full weighted offset.",
            ),
            "eq-prediction": (
                "h_two=2*h_one; h_one=74 feet; h_two=148 feet.",
                "DeltaPhi=g_local*h; predicted fractional shift=-DeltaPhi/c^2.",
                "Positive g_local, h, and c imply a negative sign; the reported two-way prediction is -4.92*10^-15.",
                "The geometry does not by itself supply the potential or frequency law.",
            ),
            "eq-sampling-rms": (
                "D(omega)=Y_up(omega)-Y_down(omega); mu=integral D dP.",
                "sigma^2=integral (D-mu)^2 dP; sigma=sqrt(sigma^2).",
                "Var(D)=Var(Y_up)+Var(Y_down)-2*Cov(Y_up,Y_down).",
                "Only zero covariance permits addition of the two orientation variances.",
                "P is a probability measure; the actual count estimators have the required finite moments.",
            ),
            "eq-statistical-controls": (
                "Constructed count outcomes D=(0,2,-2) have probabilities (3/4,1/8,1/8).",
                "Mean=0; variance=1; RMS=1; an observed D=2 has probability 1/8 and lies outside one RMS.",
                "Shared orientation noise can have both variances 1 and covariance 1, but reversal variance 0.",
                "Gains 3 and 5 with equal probability have mean 4, but mean(4/gain)=16/15, not 1.",
            ),
            "eq-four-day-table": (
                "First-four-day means, in 10^-15 units: up=-19.7 +/- 0.8; down=-15.5 +/- 0.8.",
                "Reported average=-17.6 +/- 0.6; reported difference=-4.2 +/- 1.1.",
                "These are not the final ten-day observations and uncertainties.",
            ),
            "eq-final-report": (
                "Final two-way shift=-(5.13 +/- 0.51)*10^-15; prediction=-4.92*10^-15.",
                "|-5.13-(-4.92)|=0.21<=0.51; measured and predicted values are not equal.",
                "Separately printed ratio=1.05 +/- 0.10; exact printed-shift quotient=513/492!=1.05.",
                "|1.05-513/492|<=0.10 and |1.05-1|<=0.10.",
                "Compatibility at the reported scale is not an exact quotient or a recovered rounding certificate.",
            ),
            "eq-printed-row-rounding": (
                "Last upward row prints observed=-10.5, correction=-10.6, corrected=-21.0.",
                "The displayed addends sum to -21.1, not -21.0.",
                "Constructed unrounded values -10.46-10.56=-21.02 are each within 0.05 of the displayed entries.",
                "This proves possible rounding compatibility, not recovered raw data or an author-approved correction.",
            ),
            "eq-independent-gravity-decoder": (
                "Detuning and gravity numbers use constructed 10^-15 units; T denotes an offset in kelvin.",
                "C_up=k*(b+g+alpha*T_up); C_down=k*(b-g+alpha*T_down).",
                "C_cal_plus=k*(d_0+q); C_cal_minus=k*(d_0-q); q=4; alpha=-2.",
                "k_hat=(C_cal_plus-C_cal_minus)/(2*q)=k.",
                "g_hat=[C_up/k_hat-alpha*T_up-(C_down/k_hat-alpha*T_down)]/2=g.",
                "The affine mean-response law, common gain, and stable intrinsic offset are explicit model restrictions.",
            ),
            "eq-independent-ambiguous-records": (
                "Model A: g=-1, T_up=1/2, T_down=-1/2; model B: g=-2, T_up=T_down=0.",
                "Both have b=-6, k=5, d_0=-4 and identical count-contrast and calibration records.",
                "Absolute temperatures are 300+T and positive in both models.",
                "Thermometry distinguishes them; counts and calibration alone do not determine g.",
                "These are constructed mean-response models, not a noise-free reconstruction of the historical experiment.",
            ),
        },
        "KohnSham1965": {
            "eq-ground-orbital-domain": (
                "r in R^3; sigma in {0,1}; psi_i(sigma,r) in C; i in {1,...,N}; N>0.",
                "n(r)=sum_(i,sigma) |psi_i(sigma,r)|^2.",
                "integral sum_sigma conjugate(psi_i)*psi_j dr=delta_ij; integral n dr=N.",
                "K psi=-(1/2) Delta psi; each spin component and its kinetic action are square-integrable.",
                "The weak kinetic identity against every smooth compactly supported test function is required.",
            ),
            "eq-local-functional": (
                "V_v[n]=integral v(r)*n(r) dr; V_H[n](r)=integral n(r')/|r-r'| dr'.",
                "E_H[n]=(1/2)*integral n(r)*V_H[n](r) dr.",
                "E_xc_local[n]=integral n(r)*epsilon_xc(n(r)) dr.",
                "mu_xc(n)=d[n*epsilon_xc(n)]/dn.",
                "E_local[v,n]=V_v[n]+E_H[n]+T_s[n]+E_xc_local[n].",
            ),
            "eq-fixed-number-variation": (
                "n_t=n+t*delta_n; integral delta_n dr=0.",
                "For |t|<eta with eta>0, n_t is nonnegative almost everywhere, integrable, normalized to N, and representable.",
                "dE_local[n_t]/dt at t=0=integral delta_n*(v+V_H+q_s+mu_xc) dr.",
                "dT_s[n_t]/dt at t=0=integral delta_n*q_s dr.",
                "Reference Euler input: integral delta_n*(q_s+u_ref) dr=0.",
                "Local stationarity therefore gives integral delta_n*(v+V_H+mu_xc-u_ref) dr=0.",
            ),
            "eq-local-functional-domain": (
                "At selected n, v*n, n*V_H[n], and n*epsilon_xc(n) are integrable.",
                "The Coulomb integrand defining V_H[n](r) is integrable for almost every r.",
                "d[z*epsilon_xc(z)]/dz at z=n(r) exists and equals mu_xc(n(r)), almost everywhere.",
                "For every admitted delta_n, some eta>0 makes these energy integrals finite at n+t*delta_n for every |t|<eta.",
                "These are explicit domain inputs; a totalized integral or derivative alone is not enough.",
            ),
            "eq-local-system": (
                "v_eff=v+V_H+mu_xc=u_ref+c almost everywhere.",
                "c=(1/N)*integral (v_eff-u_ref)*n dr; epsilon_i=epsilon_i_ref+c.",
                "[-(1/2) Delta+v_eff] psi_i=epsilon_i*psi_i almost everywhere.",
                "n=sum_(i,sigma) |psi_i|^2; integral n dr=N>0.",
                "The selected orthonormal lowest-occupied reference and its kinetic-energy identification are retained.",
            ),
            "eq-local-energy": (
                "sum_i epsilon_i=T_s+V_v+2*E_H+integral n*mu_xc dr.",
                "E_local=sum_i epsilon_i-E_H+E_xc_local-integral n*mu_xc dr.",
                "The same normalized self-consistent orbitals and explicit energy integrability are required.",
            ),
            "eq-slater-comparison": (
                "k_F(n)=(3*pi^2*n)^(1/3); v_x_Slater=-3*k_F/(2*pi).",
                "mu_x_KS=-k_F/pi=(2/3)*v_x_Slater.",
                "The uniform-gas exchange derivative is an explicit calculation input.",
            ),
            "eq-nonlocal-fock": (
                "gamma(sigma,r;tau,r')=sum_i psi_i(sigma,r)*conjugate(psi_i(tau,r')).",
                "conjugate(gamma(sigma,r;tau,r'))=gamma(tau,r';sigma,r).",
                "(X psi)(sigma,r)=-integral sum_tau gamma(sigma,r;tau,r')*psi(tau,r')/|r-r'| dr'.",
                "E_x=-(1/2)*integral integral sum_(sigma,tau) |gamma(sigma,r;tau,r')|^2/|r-r'| dr' dr.",
                "For every occupied orbital and spin, the action integrand is integrable in r' for almost every r.",
                "The inner and outer exchange-energy integrals are integrable.",
            ),
            "eq-nonlocal": (
                "E_nonlocal=V_v+E_H+T_s+E_x+E_c_local; E_c_local=integral n*epsilon_c(n) dr.",
                "mu_c(n)=d[n*epsilon_c(n)]/dn.",
                "[-(1/2) Delta+X+v+V_H+mu_c] psi_i=epsilon_i*psi_i.",
                "n=sum_(i,sigma) |psi_i|^2; the occupied family is orthonormal and in the weak kinetic domain.",
                "This is an alternative approximate functional, not an identity for exact G.",
            ),
            "eq-nonlocal-energy": (
                "sum_i <psi_i,(K+X)psi_i>=T_s+2*E_x.",
                "sum_i epsilon_i=T_s+2*E_x+V_v+2*E_H+integral n*mu_c dr.",
                "E_nonlocal=sum_i epsilon_i-E_H-E_x+E_c_local-integral n*mu_c dr.",
                "The contraction, selected-orbital identifications, and integrability are explicit inputs.",
            ),
            "eq-exact-derivative": (
                "E_xc_exact[n]=G[n]-T_s[n].",
                "dE_xc_exact[n+t*delta_n]/dt at t=0=integral delta_n*v_xc_exact dr.",
                "The derivative concerns this same exact functional on admitted fixed-N variations.",
                "A known explicit formula is not a premise of the exact orbital theorem.",
            ),
            "eq-formal-exact": (
                "v_eff_exact=v+V_H+v_xc_exact=u_ref+c_exact almost everywhere.",
                "epsilon_i_exact=epsilon_i_ref+c_exact.",
                "[-(1/2) Delta+v_eff_exact] psi_i=epsilon_i_exact*psi_i almost everywhere.",
                "n_0=sum_(i,sigma) |psi_i|^2; integral n_0 dr=N>0.",
                "E_exact[v,n_0]=E_ground[v].",
            ),
            "eq-exact-orbital-energy": (
                "E_exact[v,n_0]=sum_i epsilon_i_exact-E_H[n_0]+E_xc_exact[n_0]-integral n_0*v_xc_exact dr.",
                "This identity uses the same exact functional and normalized selected orbitals, without the local approximation.",
            ),
            "eq-explicit-obligation": (
                "Exact one-particle formulation established under its analytic and representation premises.",
                "Separately supplied author-status premise: no explicit exact potential formula is known.",
                "The paired result retains both; it does not prove nonavailability from the functional's existence.",
            ),
            "eq-orbital-logic-controls": (
                "psi=(1,0) and i*psi have the same normalized density, but different literal complex squares.",
                "Two occupied copies of psi each have norm 1 and total density mass 2, but their overlap is 1, not 0.",
                "K=[[1,-1],[-1,1]]; psi_plus=(1,1)/sqrt(2); psi_minus=(1,-1)/sqrt(2).",
                "Both densities are (1/2,1/2), but their kinetic energies are 0 and 2.",
                "H=diag(0,1): (0,1) is stationary for the Rayleigh quotient in every complex direction, but is not a minimum.",
                "H_approx=diag(1,0) has a ground state that is not a ground state of H.",
            ),
            "eq-hartree-cycle-model": (
                "K=(3/2)*[[1,-1],[-1,1]]; C=[[6,1],[1,6]].",
                "rho_j=|psi_j|^2; V_H=C*rho; E_H=(1/2)*rho dot C*rho.",
                "H[rho]=K+diag(V_H); E[psi]=psi_dagger*K*psi+E_H[rho].",
                "dE_H[rho+t*delta_rho]/dt at t=0=delta_rho dot V_H.",
                "psi_A=(3,1)/sqrt(10); psi_B=(1,3)/sqrt(10); psi_star=(1,1)/sqrt(2).",
                "rho_A=(9/10,1/10); rho_B=(1/10,9/10); rho_star=(1/2,1/2).",
            ),
            "eq-hartree-cycle": (
                "H[rho_A]=[[7,-3/2],[-3/2,3]] has ground state psi_B with eigenvalue 5/2.",
                "H[rho_B]=[[3,-3/2],[-3/2,7]] has ground state psi_A with eigenvalue 5/2.",
                "H[rho_star]=[[5,-3/2],[-3/2,5]] has ground state psi_star with eigenvalue 7/2.",
                "For every normalized complex psi: E[psi]-7/4=(3/2)*|psi_0-psi_1|^2+(5/4)*(rho_0-rho_1)^2.",
                "Thus psi_star is a self-consistent global minimum, while exact ground updates alternate A,B,A,B,...",
                "Every update solves its actual ground eigenproblem; the density has no limit.",
            ),
            "eq-hartree-energy-control": (
                "E[psi_A]=E[psi_B]=63/20; E_H[rho_A]=51/20.",
                "The nonselfconsistent substitution 5/2-E_H[rho_A]=-1/20 is not E[psi_B]=63/20.",
                "At the fixed point, E[psi_star]=7/4=7/2-E_H[rho_star], with E_H[rho_star]=7/4.",
                "Even the self-consistent eigenvalue 7/2 is not the total energy 7/4.",
            ),
            "eq-functional-and-gauge-controls": (
                "epsilon(n)=n^2: epsilon(2)=4, but d[n*epsilon(n)]/dn at n=2 is 12.",
                "F(rho)=rho_1 and G(rho)=rho_0 agree at rho=(1/2,1/2).",
                "Along rho(t)=(1/2+t,1/2-t), their actual derivatives are -1 and 1.",
                "A constant potential shift 2 pairs to zero with every fixed-number variation.",
                "The same normalized state has energy 0 under diag(0,1) and energy 2 under diag(2,3).",
            ),
            "eq-independent-density-consumer": (
                "K=3*I-J on three sites, where every entry of J is 1.",
                "E[psi]=3*sum_j |psi_j|^2-|sum_j psi_j|^2=sum_(j<k) |psi_j-psi_k|^2.",
                "Admissible rho: rho_j>=0 and sum_j rho_j=1.",
                "T_s[rho]=3-(sum_j sqrt(rho_j))^2; psi_j=sqrt(rho_j) realizes its minimum.",
                "Every normalized complex wave with density rho has energy at least T_s[rho].",
                "rho_star=(1/3,1/3,1/3) attains T_s=0.",
                "Changing the middle sign preserves rho_star but gives energy 8/3.",
                "rho_bad=(4,0,0) has totalized T_s=-1 but lies outside the fixed-number domain.",
            ),
            "eq-thermal": (
                "Omega_exact(T,n)=V_v[n]+E_H[n]+G(T,n)-mu*integral n dr.",
                "G_s(T,n)=T_s(T,n)-T*S_s(T,n); F_xc_exact(T,n)=G(T,n)-G_s(T,n).",
                "f_xc(T,n)=f_uniform(T,n)-f_uniform_0(T,n).",
                "F_xc_local(T,n)=integral n(r)*f_xc(T,n(r)) dr.",
                "Omega_local(T,n)=V_v[n]+E_H[n]+G_s(T,n)+F_xc_local(T,n)-mu*integral n dr.",
                "The exact Mermin minimum and the approximate stationary density are separate.",
            ),
            "eq-thermal-gibbs": (
                "k_B>0; T>0; beta=1/(k_B*T); n_i in {0,1}.",
                "Z_i=1+exp(-beta*(epsilon_i-mu)); p_i(n_i)=exp(-beta*(epsilon_i-mu)*n_i)/Z_i.",
                "f_i=p_i(1)=1/(exp(beta*(epsilon_i-mu))+1); 0<f_i<1.",
                "mean(n_i)=f_i; Var(n_i)=f_i*(1-f_i)>0.",
                "S_i=-k_B*(f_i*log(f_i)+(1-f_i)*log(1-f_i)).",
                "Omega_i=-k_B*T*log(Z_i)=mean(E_i)-T*S_i-mu*mean(n_i).",
            ),
            "eq-thermal-spectrum": (
                "psi_i(sigma,r) in C; the available spectral index i is countable, not the mean particle number.",
                "n(r)=sum_i f_i*sum_sigma |psi_i(sigma,r)|^2; integral n dr=sum_i f_i=N_mean.",
                "T_s=sum_i f_i*kineticEnergy(psi_i); S_s=sum_i S_i.",
                "Normalization, orthogonality, completeness, weak kinetic domains, and actual summability are required.",
                "The chemical potential calibrates N_mean=N>0.",
                "For a finite nonempty set of M available modes at positive temperature, sum_i f_i<M.",
            ),
            "eq-thermal-variation": (
                "mu_xc(T,n)=d[n*f_xc(T,n)]/dn; v_eff=v+V_H+mu_xc.",
                "delta Omega_local=integral delta_n*(q_s+v_eff-mu) dr; q_s=delta G_s/delta n.",
                "Grand-canonical density variations may change integral n dr.",
                "Admitted density paths remain nonnegative, integrable, representable, and in the actual local functional domain.",
                "Reference Euler input: integral delta_n*(q_s+u_ref-mu_ref) dr=0.",
                "Stationarity and unrestricted variation separation give v_eff-u_ref=mu-mu_ref almost everywhere.",
                "epsilon_i=epsilon_i_ref+(mu-mu_ref); shifting energy and chemical potential together preserves every f_i and n.",
                "[-(1/2) Delta+v_eff] psi_i=epsilon_i*psi_i almost everywhere.",
            ),
            "eq-thermal-entropy": (
                "F(T)=V_v[n(T)]+E_H[n(T)]+G_s(T,n(T))+F_xc_local(T,n(T)).",
                "N(T)=integral n(T,r) dr; Omega(T)=F(T)-mu(T)*N(T).",
                "S(T)=-partial_T[G_s(T,n)+F_xc_local(T,n)] at fixed n=n(T).",
                "Along a stationary density path, -F'(T)=S(T)-mu(T)*N'(T).",
                "Fixed mean particle number near T gives N'(T)=0 and -F'(T)=S(T).",
                "D_xc(T)=integral n(T,r)*partial_T f_xc(T,n(T,r)) dr; S(T)=S_s(T)-D_xc(T).",
            ),
            "eq-thermal-printed-signs": (
                "Printed (3.13): S=S_s+D_xc. Thermodynamic reconstruction: S=S_s-D_xc.",
                "These two entropy equations agree only when D_xc=0.",
                "Printed (3.15): partial_T f_xc=+A*T*(g_h-g_0).",
                "From f_xc=f-f_0 and s=-partial_T f: partial_T f_xc=-(s_h-s_0).",
                "With s_h-s_0=A*T*(g_h-g_0), the thermodynamic sign is negative.",
                "The two printed sign changes cancel in the displayed leading coefficient; no author-approved correction is asserted.",
            ),
            "eq-thermal-dos": (
                "A=pi^2*k_B^2/3.",
                "A supplied energy-counting measure defines C(E)=measure((E_floor,E])/normalization; g=C'(mu_0).",
                "Finite band masses, positive normalization, and the actual nonnegative count derivative are required.",
                "The effective-state count is normalized by N; its g_s is distinct from the homogeneous interacting g_h and noninteracting g_0.",
                "D=integral n_0(r)*(g_h(n_0(r))-g_0(n_0(r))) dr.",
                "gamma=A*(N*g_s+D).",
            ),
            "eq-thermal-caloric-remainders": (
                "S_s(T)=A*N*g_s*T+r_s(T); D_xc(T)=-A*D*T+r_xc(T).",
                "S(T)=gamma*T+r_s(T)-r_xc(T).",
                "C_V(T)=T*S'(T); C_V(T)/T=gamma+r_s'(T)-r_xc'(T).",
                "The remainders are defined from the actual component functions, not supplied heat-capacity values.",
            ),
            "eq-thermal-caloric-domain": (
                "T>0; k_B>0; N>0; d_s(T)>=0; d_xc(T)>=0.",
                "|r_s(T)|<=d_s(T)*T; |r_xc(T)|<=d_xc(T)*T.",
                "|r_s'(T)|<=d_s(T); |r_xc'(T)|<=d_xc(T), with actual differentiability.",
                "|S(T)/T-gamma|<=d_s(T)+d_xc(T); |C_V(T)/T-gamma|<=d_s(T)+d_xc(T).",
                "If the valid regime persists as T tends to 0 from above and both error budgets vanish, C_V(T)/T tends to gamma.",
                "An entropy asymptotic alone does not supply the required derivative limit.",
            ),
            "eq-thermal-ensemble-controls": (
                "Two zero-grand-energy fermionic modes have four configurations, each with probability 1/4.",
                "Their mean particle number is 1, their number variance is 1/2, and each mode has occupation 1/2.",
                "The fixed-one-particle sector has two configurations of probability 1/2 and number variance 0.",
                "Both site occupation densities are (1/2,1/2), but the entropies at k_B=1 are 2*log(2) and log(2).",
                "Two available modes are not two mean particles; mean-number calibration is not a sharp-number constraint.",
            ),
            "eq-thermal-fixed-mu-control": (
                "k_B=1; epsilon=2; mu=1; f(T)=exp(-1/T)/(1+exp(-1/T)).",
                "At T=1, the actual grand free energy is stationary with respect to occupation.",
                "N'(1)=exp(-1)/(1+exp(-1))^2>0.",
                "The actual Gibbs means give F'(1)=-S(1)+mu*N'(1), so -F'(1) is not S(1).",
            ),
            "eq-thermal-zero-limit-control": (
                "k_B=1; epsilon=1; mu=0; positive-temperature occupations are actual Gibbs probabilities.",
                "As T tends to 0 from above, f(T) tends to 0.",
                "Direct substitution T=0 in the totalized reciprocal formula gives 1/2.",
                "The formula is not continuous at that substituted endpoint; substitution is not a physical zero-temperature limit.",
            ),
            "eq-thermal-sign-control": (
                "n(r)=exp(-pi*|r|^2) in R^3 is positive and has integral 1.",
                "f_uniform(T)=-2*T^2; f_uniform_0(T)=-T^2; f_xc(T)=-T^2.",
                "The actual entropy and heat capacity are S(T)=4*T and C_V(T)=4*T; S_s(T)=2*T.",
                "D_xc(T)=-2*T; the printed entropy sum S_s+D_xc is 0, not 4*T.",
                "The uniform entropy difference is 2*T, while partial_T f_xc=-2*T.",
                "Both entropy and heat are positive for T>0; this is a thermodynamic sign diagnostic, not a microscopic material model.",
            ),
            "eq-thermal-slope-control": (
                "S(T)=3*T+T^2*sin(1/T); F(T)=-integral_(0..T) S(t) dt; F'(T)=-S(T).",
                "S(T)/T tends to 3 as T tends to 0 from above.",
                "C(T)=T*S'(T); S'(T)=3+2*T*sin(1/T)-cos(1/T) for T!=0.",
                "Both S(T) and C(T) are positive for 0<T<1/4.",
                "Along T_j=1/(2*pi*(j+1)), C(T_j)/T_j=2, so C(T)/T does not tend to 3.",
                "Small entropy remainders do not ensure small derivative remainders.",
            ),
            "eq-independent-thermal-consumer": (
                "beta=1; E(configuration)=log(2)*N(configuration); mu=0; Z_grand=27/8.",
                "Each mode has occupation 1/3; the grand mean number is 1 and its variance is 2/3.",
                "The three fixed-one-particle configurations each have probability 1/3 and number variance 0.",
                "Both site occupation densities are (1/3,1/3,1/3).",
                "S_grand=3*log(3)-2*log(2); S_fixed=log(3); these entropies differ.",
                "P_grand(N=1)=4/9; conditioning on that sector gives probability 1/3 for each one-particle configuration.",
                "The probabilities, densities, fluctuations, and entropies are computed from the actual energy functions.",
            ),
        },
        "Rabi1939": {
            "eq-rabi-magnetic-sublevels": (
                "N=2J; i,j in {0,...,N}; m_i=J-i; mu_i=(mu/J)m_i.",
                "J_aux=1/2; mu_aux=mu/(2J); mu_aux/J_aux=mu/J.",
                "A nonzero moment distinguishes every magnetic sublevel.",
                "The selected Li-7 matrix has N=3, not two target states.",
            ),
            "eq-rabi-majorana-kernel": (
                "F_ij=(N-i)! i! (N-j)! j!; e_nu=2nu+i-j.",
                "D_nu=nu! (nu+i-j)! (N-i-nu)! (j-nu)!.",
                "Admissible terms satisfy j<=nu+i<=N and nu<=j.",
                "P_ij=F_ij [sum_nu (-1)^nu c^(N-e_nu) s^e_nu / D_nu]^2.",
                "c=sqrt(1-p_aux); s=sqrt(p_aux); 0<=p_aux<=1.",
                "Every probability is nonnegative; rows sum to one for N=1,2,3.",
                "The polynomial is continuous, including c=0; its tangent form requires c!=0.",
            ),
            "eq-rabi-ray-transport": (
                "Drift_L(z,theta)=(z+L theta,theta).",
                "Magnet_(L,k)(z,theta)=(z+L theta+k L^2/2,theta+k L).",
                "k_A=mu_before g_A/(m v^2); k_B=-mu_after g_B/(m v^2).",
                "The selected initial slope passes through the collimating slit.",
            ),
            "eq-rabi-deflection": (
                "S=l_0+l_A+l_1; T=l_2+l_B+l_3.",
                "G_A=l_A(2l_0+l_A)T/S; G_B=l_B(l_B+2l_3).",
                "z_D=mu_before g_A G_A/(2m v^2)-mu_after g_B G_B/(2m v^2).",
                "If g_A G_A=g_B G_B, z_D=(mu_before-mu_after)g_A G_A/(2m v^2).",
                "These G factors are a constant-gradient, point-source/slit reconstruction of the printed deflections.",
            ),
            "eq-rabi-aperture-and-counts": (
                "rho_i(v)>=0; sum_i rho_i(v)=1; 0<=eta_i(v)<=1.",
                "A_ij(v)=1_{|z_D(v,i,j)|<=w}; P_ij(v)=Majorana_N(p_aux(L/v);i,j).",
                "I_0=integral sum_i rho_i eta_i A_ii dnu(v).",
                "I_R=integral sum_i rho_i eta_i sum_j P_ij A_ij dnu(v).",
                "Matched fields give A_ii=1; normalized rows give sum_j P_ij=1.",
                "I_0-I_R=integral sum_i rho_i eta_i sum_j P_ij(1-A_ij) dnu(v).",
            ),
            "eq-readout": (
                "nu{v: exists i,j with rho_i>0, eta_i>0, P_ij>0, |z_D(v,i,j)|>w}>0 implies I_R<I_0.",
                "S_0=g I_0+b_0; S_R=g I_R+b_R.",
                "With g>0 and b_R=b_0, the same beam loss gives S_R<S_0.",
                "A controlled drop excludes: for almost every v, rho_i P_ij=0 for every i!=j.",
                "This indicates some populated reorientation, not one identified pair.",
                "Locating a minimum in the field scan remains a separate observational step.",
            ),
            "eq-rabi-mean-and-observed": (
                "I_0 and I_R are mean fluxes; S_0 and S_R are mean signals, not individual readings.",
                "eps_0>=0; eps_R>=0; |Y_0-S_0|<=eps_0; |Y_R-S_R|<=eps_R.",
                "eps_0+eps_R<S_0-S_R implies Y_R<Y_0.",
                "eps_0+eps_R<Y_0-Y_R implies S_R<S_0.",
                "Under the multiplet and detector controls, resolved observed loss requires some populated reorientation.",
                "These are conditional deterministic bounds, not asserted statistical coverage.",
            ),
            "eq-rabi-baseline-law": (
                "Normalized rho and eta_i(v)=eta_0>0 almost everywhere give I_0=eta_0 I_ref.",
                "Normalized baseline speed averages equal the reference averages.",
                "Equality of normalized velocity laws does not imply I_0=I_ref.",
                "The 19/20 control is illustrative; the source reports about 95 percent, not an exact fraction.",
            ),
            "eq-rabi-readout-controls": (
                "Equal gradient magnitudes do not compensate unequal geometric factors.",
                "With m=1, v=3, mu_before=1, mu_after=-1, g_A G_A=2, w=1/4: z_D=2/9, so the changed ray is accepted.",
                "At populated v=3 with P=1/2, I_0=I_R=1: positive transition probability alone gives no loss.",
                "A resolvable v=1 transition has no source weight in a beam supported only at v=3.",
                "For speeds 1 and 3 with P=1/2, I_0=2 and I_R=3/2; mean detected speeds are 2 and 7/3.",
                "Uniform eta=19/20 preserves the baseline velocity law while I_0=19/10 and I_ref=2.",
                "With P=0, unchanged beam mean intensities, and drifting background, S_0=3 and S_R=2.",
                "Equal zero transmission through the separate magnets need not imply g_A G_A=g_B G_B.",
                "S_0=2, S_R=3/2; Y_0=Y_R=7/4 with errors 1/4: mean loss need not order readings.",
                "With P=0 and controlled background, S_0=S_R=2; Y_0=21/10, Y_R=19/10 with errors 1/10: the observed drop is unresolved.",
            ),
            "eq-rabi-multiplet-controls": (
                "For J=3/2 and p_aux=1/2, the extremal row is (1/8,3/8,3/8,1/8).",
                "The slow beam has unit baseline and loss 7/8, not p_aux=1/2 or full reversal 1/8.",
                "The same field history gives p_aux=1/2 at speeds 1 and 5; the fast aperture accepts every final sublevel.",
                "Different initial sublevels give the same detector loss but different selected-pair intensities.",
                "Mean signals 1 and 1/8 admit equal readings 9/16 with errors 7/16.",
                "A zero-pulse beam has both means 1 and no reorientation; readings 11/10 and 9/10 with errors 1/10 have an unresolved drop.",
            ),
            "eq-rabi-independent-multiplet": (
                "Independent client: J=3/2, mu=3/2, mass=2; G_A=4, G_B=3; g_A=3, g_B=4; w=1/5.",
                "Speed weights are 1 at v=1 and 2 at v=5; rho=(2/3,1/3,0,0); eta=3/4.",
                "One length L=5/6 computes p_aux(v)=sin(5pi/(6v))^2, equal to 1/4 at both speeds.",
                "The slow aperture accepts only i=j; the fast aperture accepts |j-i|<=1.",
                "Driven densities are 57/256 and 163/256; I_ref=3, I_0=9/4, I_R=383/256; loss=193/256.",
                "Gain 2 and background 5 give S_0=19/2 and S_R=1023/128.",
                "Readings 47/5 and 81/10 with errors 1/8 resolve some populated reorientation.",
                "This constructed client imports no production countermodel and is not historical data.",
            ),
            "eq-rabi-electronic-sector": (
                "P^dagger=P; P^2=P; P!=0; mu_e^dagger=mu_e; P mu_e P=0.",
                "First-order neutrality is a restriction to a nonempty electronic sector.",
                "It does not imply mu_e P=0: coupling to other sectors may remain.",
                "ElectronicSector.FirstOrderNeutralAt \u00b7 a_nonempty_first_order_neutral_sector_retains_couplings_to_other_states",
            ),
            "eq-rabi-molecular-spectrum": (
                "N=2J; m_i=N/2-i; E_i,s(B)=-h gamma B m_i+E_s(B)+V_i,s(B).",
                "nu_i,s=gamma B+(V_(i+1),s-V_i,s)/h; positive frequency=|nu_i,s|.",
                "Adjacent sublevels have unit spacing; the same spectator energy cancels.",
                "h>0, B>0, N>0, gamma!=0; |V_(i+1),s-V_i,s|<=h D for every branch and spectator.",
                "mu=(N/2)h|gamma|; mu_hat=(N/2)h|nu_i,s|/B.",
                "|mu_hat-mu|/mu<=D/(|gamma|B)<epsilon when B>D/(|gamma|epsilon), epsilon>0.",
                "This controls individual spectral moment estimates, not a measured line minimum or a pulse probability.",
                "MolecularHighFieldSetup \u00b7 MolecularInteractionCalculation \u00b7 molecular_regime_and_interaction_control_establish_relative_moment_precision",
            ),
            "eq-rabi-valid-field-family": (
                "Uniform gap control for every valid B, plus: for every threshold R there is a valid B>R.",
                "Together these imply: for every epsilon>0 there is a valid field with relative moment error<epsilon.",
                "A result at one high field does not supply unbounded valid-field access.",
                "Constructed bounded regime: 0<B<=1000; relative error=4/B.",
                "At B=1000 it meets tolerance 1/200, but no valid field meets tolerance 1/251.",
                "a_uniform_interaction_bound_and_unbounded_valid_fields_allow_any_relative_precision \u00b7 selected_high_field_precision_does_not_supply_arbitrary_precision_in_the_valid_regime",
            ),
            "eq-rabi-molecular-pulse-boundary": (
                "Constructed effective model: h=2pi, J=1/2, gamma=1/(2pi), V=-4m; angular resonance=B+4.",
                "The inferred relative moment error is 4/B, arbitrarily small at sufficiently large B.",
                "Driving at angular frequency B with Rabi rate 3 for time pi gives P_shifted=9/25.",
                "Deleting the interaction gives P_ideal=1; their difference remains 16/25.",
                "Both selected rotating-frame generators have checked Schrodinger solutions.",
                "Small relative moment error does not imply accurate unshifted-pulse prediction.",
                "arbitrarily_small_relative_carrier_shift_does_not_control_transition_probability \u00b7 constructed model, not historical data or exact laboratory evolution",
            ),
            "eq-rabi-independent-molecular-regime": (
                "Independent client: J=3/2, h=3, gamma=2; a spin-1 spectator; V=-6 m_n m_s+m_n^2.",
                "The nine adjacent interaction gaps have magnitude at most 8; frequency budget D=8/3.",
                "A rank-two electronic projector has P mu_e P=0 but mu_e P!=0.",
                "At B=1000 within 0<B<2000, every relative moment error is below 1/700.",
                "A selected inferred moment is 2253/250 instead of 9, with relative error 1/750.",
                "These are computed from fresh data through the public molecular API, not imported countermodel witnesses.",
            ),
            "eq-rabi-molecular-force": (
                "E_i,s(B)=-h gamma B m_i+E_s(B)+V_i,s(B).",
                "mu_A(i,s)=h gamma m_i-E'_s(B_A)-V'_i,s(B_A).",
                "mu_B(j,t)=h gamma m_j-E'_t(B_B)-V'_j,t(B_B).",
                "Adiabatic force law: F_A=mu_A g_A; F_B=-mu_B g_B.",
                "The force-derived ray uses mu_before=F_A/g_A and mu_after=-F_B/g_B.",
                "Accurate nuclear energy gaps alone do not identify these total forces.",
                "AdiabaticForceAt \u00b7 the_spectral_calculations_determine_both_actual_forces",
            ),
            "eq-rabi-joint-population-readout": (
                "At each v,i: w_s is a spectator PMF and K_(j,t|i,s) is a joint outgoing PMF.",
                "The discrete spectator support need not be finite; 0<=eta_i,s<=1.",
                "I_0^mol=integral sum_i rho_i sum_s w_s eta_i,s A_(i,s;i,s) dnu(v).",
                "I_R^mol=integral sum_i rho_i sum_s w_s eta_i,s sum_(j,t) K_(j,t|i,s) A_(i,s;j,t) dnu(v).",
                "Spectator-dependent preparation, joint transitions, and aperture acceptance are averaged separately.",
                "Conditional expectations and the outer speed integrals have explicit integrability results.",
                "incoherent joint preparation \u00b7 ConditionalExpectationsDefinedAt",
            ),
            "eq-rabi-molecular-reduction": (
                "Match g_A G_A=g_B G_B and the nuclear scale mu=J h gamma.",
                "In the selected secular model V'_A=V'_B=0; baseline spectator slopes agree.",
                "On populated outgoing support, E'_s(B_A)=E'_t(B_B).",
                "For every populated spectator branch, sum_t K_(j,t|i,s)=P_ij.",
                "Calculate eta_i=sum_s w_s eta_i,s from the actual prepared beam.",
                "Then z_D^mol=z_D^nuc on controlled channels and I_0^mol=I_0, I_R^mol=I_R.",
                "These are required readout inputs, not consequences of a high-field moment-error bound.",
                "EstablishedMolecularBeamReduction \u00b7 JointReadoutCalculationAt",
            ),
            "eq-rabi-force-error-margin": (
                "C(v)=g_A G_A/(2m v^2)>0.",
                "Delta=E'_s(B_A)+V'_i,s(B_A)-E'_t(B_B)-V'_j,t(B_B).",
                "z_D^mol-z_D^nuc=-C(v) Delta; |Delta|<=d implies |z_D^mol-z_D^nuc|<=C(v)d.",
                "If |z_D^nuc|+C(v)d<=w, the molecular ray is accepted.",
                "If w+C(v)d<|z_D^nuc|, the molecular ray is rejected.",
                "No unchanged-aperture conclusion follows inside the unresolved boundary band.",
                "This is a force-slope budget, not a frequency-gap budget or a bound on fringe-field errors.",
                "a_force_error_budget_preserves_aperture_decisions_only_with_a_margin",
            ),
            "eq-rabi-force-controls": (
                "Constructed J=1 target and spin-half spectator: nu_n=B, nu_s=2B.",
                "Deleting spectator energy preserves the nuclear gaps but changes total force.",
                "The separate spectator-resonant pulse U=I_3 tensor (-i sigma_x) is unitary and supplies the actual joint Born kernel.",
                "It leaves the nucleus unchanged while S_0=1 and S_R=0; the bare nuclear model gives both means 1.",
                "A conserved spectator has the same matched endpoint but initial slopes -1/2 and 0 for molecular and bare rays.",
                "A source-direction window [-3/4,1/4] transmits one of two equally populated spectator branches: mean eta=1/2, not 1.",
                "In a mismatched apparatus, zero mean spectator projection coexists with mean acceptance 0 and bare-ray acceptance 1.",
                "The spectator-resonant drive is not the source's selected nuclear-resonant drive; these are constructed diagnostics.",
            ),
            "eq-rabi-independent-force-readout": (
                "Independent joint client: J=3/2, h=2, gamma=1/2, mu=3/2; mass=2 and v=2.",
                "G_A=G_B=5; g_A=g_B=2; w=1/2; B_A=5000 and B_B=7000.",
                "Three spectator weights are (1/2,1/3,1/6), with transmissions (1,1/2,0); mean eta=2/3.",
                "An actual auxiliary pulse has p_aux=1/4; the populated extremal nuclear row is (27/64,27/64,9/64,1/64).",
                "The aperture accepts only unchanged nuclear sublevels; I_0=2/3 and I_R=9/32.",
                "Gain 6 and background 2 give S_0=6 and S_R=59/16 for the full joint molecular model.",
                "Readings 6 and 59/16 with separate errors 1/10 resolve some populated nuclear reorientation.",
                "Fresh data exercise the force and joint-state APIs without importing production countermodels.",
            ),
        },
        "EvansCohenMorriss1993": {
            "eq-computed-contraction-spread": (
                "E_bar=sum_F E_i / card(F); S=max_{i in F}|E_i-E_bar|.",
                "|log(R_F)-E_bar|<=S; target=log(R_F), approximation=E_bar.",
                "Diagnostic: E_bar=log(4), S=log(2), R_F=5, not 4.",
                "S=0 gives R_F=exp(E_bar); the constant-contraction control has R_F=2.",
                "The maximum spread is computed from the actual contractions. No extra printed aggregation claim is used for this error bound.",
            ),
            "eq-spread-family-rate": (
                "For every n>0: physical weights, nonempty selected class, and duration tau_n>0.",
                "tau_n -> infinity; S_n/tau_n -> 0; E_bar_n/tau_n -> r.",
                "Then log(R_n)/tau_n -> r.",
                "Both growing actual durations and the sublinear spread are explicit family hypotheses. A single window does not supply them.",
            ),
            "eq-actual-weight-aggregation": (
                "w_i=1/Lambda_i=exp(-u_i*tau); E_i=(u_rev(i)-u_i)*tau.",
                "For starred segments, E_i=N*d*alpha_i*tau.",
                "P(F)=sum_F w_i / sum_all w_i; R_F=P(F)/P(rev(F)).",
                "R_F=sum_F(w_rev(i)*exp(E_i)) / sum_F w_rev(i).",
                "Positive weights, a nonempty exact stress class, and involutive fixed-shear combined reversal.",
            ),
            "eq-printed-aggregation-diagnostic": (
                "w=(1/4,1,1/8,1/8); F={0,1}; rev(0)=2; rev(1)=3.",
                "Pair ratios: 2 and 8. Actual event ratio: (1/4+1)/(1/8+1/8)=5.",
                "exp((log(2)+log(8))/2)=4 != 5.",
                "Constant-contraction control: both pair ratios and the aggregate are 2.",
                "Both selected contractions are positive.",
                "These finite-weight diagnostics are not SLLOD solutions or complete Lyapunov-spectrum realizations.",
            ),
            "eq-exact-family-time-scope": (
                "At every positive duration tau_n=n, retain the physical inputs and the extra printed claim.",
                "R_n=exp(E_n); C_n=R_n/exp(E_n)=1; (log(R_n)-E_n)/n=0.",
                "Positive E_n gives P(F_n)>P(rev(F_n))>0.",
                "A selected window does not supply this whole-family hypothesis.",
                "No microscopic irreversibility or pathwise second law follows.",
            ),
        },
        "GallavottiCohen1995": {
            "eq-reflected-bin-endpoints": (
                "F={i: lower<=a_i<=upper}; rev(F)={i: -upper<=a_i<=-lower}.",
                "The reflection of [p,p+dp] is [-p-dp,-p].",
                "The printed negative interval [-p,-p+dp] is not generally that finite event.",
                "The source interval notation is preserved. A density or boundary comparison needs an additional argument; the exact-value sums remain distinct.",
            ),
            "eq-finite-resolution-error": (
                "r=max(|lower-p|,|upper-p|); L=(a/b)*l; U=(b/a)*u.",
                "K=max(|log(L)|,|log(U)|); S=(2*N-2)*<sigma>*tau*t0.",
                "R=P_q(F)/P_q(rev(F)); |log(R)-p*S|<=K+|S|*r.",
                "A conditional finite-resolution corollary from the source weight and geometry inputs, not an error estimate stated in the Letter. Both event probabilities are positive.",
            ),
            "eq-finite-bin-probabilities": (
                "q=(3/10,1/10,2/5,1/5); a=(3,-3,2,-2); sum_i q_i*a_i=1.",
                "F=[2,3]: P_q(F)=7/10; P_q(rev(F))=3/10; R=7/3.",
                "Using the printed interval [-2,-1] gives probability 1/5 and ratio 7/2.",
                "The inhabited bin [2,3] has zero probability at its exact center 5/2.",
                "Actual positive normalized weights with the checked Jacobian and angle bounds; not a realization of an Anosov fluid.",
            ),
            "eq-sublinear-resolution-limit": (
                "tau_n=2*n; S_n=tau_n*c with fixed c>0 and fixed comparison bounds.",
                "For every n>0 the selected bin is nonempty; r_n -> 0.",
                "(K+S_n*r_n)/tau_n -> 0; log(R_n)/tau_n -> p*c.",
                "Fixed-resolution control (duration n): R_n=exp(2*n), reference exponent n, error n, rate 2 not 1.",
                "Sublinear control (duration n+1): R_n=(n+1)*exp(n+1), error log(n+1), rate 1.",
                "Uniform multiplicative bounds are sufficient, not necessary: the last correction n+1 is unbounded. Fixed nonzero resolution does not automatically disappear.",
            ),
            "eq-transverse-jacobian": (
                "A_i=v_final(i)/v_initial(i); w_rev(i)=s_i.",
                "w_i^(-1)*s_i*A_i=exp(-E_i).",
                "w_i/w_rev(i)=A_i*exp(E_i); l<=A_i<=u.",
                "Initial and final transverse volumes are positive; the determinant identity remains a calculation input.",
            ),
            "eq-srb-comparison": (
                "sum_i q_i=1; Z=sum_i w_i; a*w_i/Z<=q_i<=b*w_i/Z.",
                "E=p*(2*N-2)*<sigma>*tau*t0.",
                "R=P_q(F)/P_q(rev(F)); C=R/exp(E).",
                "(a/b)*l<=C<=(b/a)*u.",
                "Positive a,b,l,u and a nonempty exact-value event.",
                "true SRB probabilities are not identified with the finite weights.",
            ),
            "eq-finite-weight-controls": (
                "Both controls: sum_i q_i*a_i=1, the actual normalized production mean.",
                "Measure control: E=log(2)>0; R=1/3<1; C=1/6.",
                "Angular control: A=1/2; E=log(4); R=2; C=1/2.",
                "Bin control: 1 lies in [2-1,2+1], but 1!=2.",
                "Finite positive-weight diagnostics, not Anosov-fluid realizations.",
                "Positive mean and leading exponent do not alone force finite-time preference.",
            ),
            "eq-uniform-correction": (
                "There exist fixed L>0,U>0 such that for every n>0, L<=R_n/exp(E_n)<=U.",
                "log(L)/n <= (log(R_n)-E_n)/n <= log(U)/n; remainder tends to 0.",
                "GC full interval count tau_n=2*n gives the same zero remainder limit.",
                "Pointwise control: R_n=exp(-n), E_n=n, C_n=exp(-2*n)>0, with no uniform positive lower bound.",
                "Common bounds are a whole-family hypothesis, not a consequence of separate selected-time estimates.",
                "Finite-bin errors need separate control.",
            ),
        },
        "Everett1957": {
            "eq-actual-record-dynamics": (
                "U e_i=e_(i,i); V e_(i,j)=e_(i,j,j), for every basis input.",
                "psi=U a; Psi=V psi; psi(i,i)=Psi(i,i,i)=a(i).",
                "sum |a(i)|^2=1 implies ||psi||^2=||Psi||^2=1.",
                "maps on ready-apparatus subspaces, not arbitrary-state cloning or a derived physical Hamiltonian.",
            ),
            "eq-physical-record-access": (
                "A={(i,j,k): Psi(i,j,k)!=0}; r_O(i,j,k)=j; r_P(i,j,k)=k.",
                "A is nonempty; every admitted configuration has i=j=k.",
                "A record determines v only if its compatible set is nonempty and every compatible configuration has value v.",
                "Agreement is derived from calibration and actual support, not supplied as an endpoint.",
                "Agreement alone does not establish true value determination or select a single-outcome quantum state.",
            ),
            "eq-coherent-record-control": (
                "Illustrative input: a(0)=3/5; a(1)=4i/5.",
                "Psi(0,0,0)*conj(Psi(1,1,1))=-12i/25 != 0.",
                "An unread receiving register instead has Psi_unread(1,1,0)=4i/5: norm one, but records do not agree.",
                "Finite physical controls, not numerical data reported by Everett.",
            ),
        },
        "Rovelli1996": {
            "eq-actual-correlation-projector": (
                "psi_P=a|00>+b|11>; |a|^2+|b|^2=1.",
                "M=diag(1,0,0,1) in the basis (00,01,10,11); M psi_P=psi_P.",
                "a!=0 and b!=0 imply neither individual outcome is certain.",
                "The eigenstate control has certain correlation and a certain individual outcome.",
            ),
            "eq-correlation-record-access": (
                "A_P={(i,j): psi_P(i,j)!=0}.",
                "r_pointer(i,j)=inr(j); r_match(i,j)=inl(i=j).",
                "A supported pointer record determines its correlated value.",
                "With both alternatives supported, the match-yes record does not.",
                "two record functions within one description, not a cross-reference state identity or a general information-acquisition law.",
            ),
            "eq-imperfect-correlation-control": (
                "Balanced control: a=(1+i)/2; b=(1-i)/2.",
                "Separate imperfect state: psi(i,j)=1/2 for all four pairs.",
                "||psi||^2=1; ||M psi||^2=1/2; 0<||M psi||^2<1.",
                "Imperfect correlation has nonzero, nonunit projector weight, not an impossible match.",
                "the probability interpretation uses the usual quantum rule.",
            ),
            "eq-comparison-reference": (
                "R!=S; R!=O; R!=P. The coherent comparison is described relative to R.",
                "U_R e_i=e_(i,i); V_R e_(i,j)=e_(i,j,j); sum |a_R(i)|^2=1.",
                "Psi_R=sum_i a_R(i)|i,i,i>: nonempty support and matching O-P records.",
                "Both physical state-coordinate attachments use R.",
                "Neither agreement nor an equality between distinct reference descriptions is an input.",
            ),
            "eq-conditioned-p-comparison": (
                "chi_q(i,j)=if i=q then psi_P(i,j) else 0.",
                "a_P(q)!=0 implies nonempty support only at (q,q).",
                "In the balanced two-term control, chi_0 is not the same nonzero ray as psi_P.",
                "This unnormalized component expresses P's selected-outcome account.",
                "It neither chooses an actual outcome nor identifies that account with the further observer's coherent description.",
            ),
        },
        "Chandrasekhar1931": {
            "eq-index-three-selection": (
                "gamma=4/3 and gamma=1+1/n imply n=3.",
                "The completed index selection is derived, not supplied by the mass-calculation input.",
            ),
            "eq-polytropic-profile": (
                "u(0)=1; u'(0)=0; u(R')=0; R'>0; u'(R')<0.",
                "For 0<z<R': u(z)>0 and u''(z)+2*u'(z)/z+u(z)^3=0.",
                "M'=-R'^2*u'(R'); d(-z^2*u'(z))/dz=z^2*u(z)^3.",
                "The mass coefficient and local balance use actual derivatives of one profile.",
            ),
            "eq-polytropic-scaling": (
                "alpha=sqrt(4*pi*G/(4*K)^3); a=1/(alpha*phi0); R=a*R'.",
                "phi(r)=phi0*u(r/a); M=-R^2*phi'(R)/G=M'/(G*alpha).",
                "G>0, K>0, phi0>0. Doubling phi0 halves R and leaves M unchanged.",
                "The same mass does not imply the same radius.",
            ),
            "eq-radial-density-pressure": (
                "rho(r)=(phi(r)/(4*K))^3; P(r)=rho(r)*phi(r)/4=K*rho(r)^(4/3).",
                "rho(r)>0 and P(r)>0 for 0<r<R; rho(R)=P(R)=0.",
                "actual fields from the same surface-zero potential",
            ),
            "eq-actual-newtonian-radial-balance": (
                "M(r)=-r^2*phi'(r)/G; M'(r)=4*pi*r^2*rho(r).",
                "P'(r)=rho(r)*phi'(r)=-G*M(r)*rho(r)/r^2, for 0<r<R.",
                "M'(R/2)>0, with actual positive source density at R/2.",
                "EOS and force balance alone do not supply it.",
            ),
            "eq-unique-mass": (
                "(G*M/M')^2=(4*K)^3/(4*pi*G), with M>0.",
                "Every positive solution equals M'/(G*alpha).",
                "Uniqueness is proved on the positive branch; the squared equation alone also admits a negative root.",
            ),
            "eq-polytropic-reports": (
                "Original table reports: R'=6.9011; -u'(R')=0.04231; M'=2.0150.",
                "Mass reports: 1.822e33 g and nearly 0.91 solar masses.",
                "Reported decimals are not exact profile constraints or an exact computed mass.",
                "No unstated numerical error certificate is asserted.",
            ),
            "eq-upper-limit": (
                "Selected computed mass M*=M'/(G*alpha) is supported.",
                "Every supported ideal equilibrium has 0<M<=M*.",
                "This is a separate model-scoped interpretation, not an exact bound at the printed decimal.",
            ),
            "eq-rounded-mass-boundary": (
                "A rounded maximum can differ from its printed report.",
                "Example: supported masses are 1.822e33+1 g and 1.822e33-1 g.",
                "The actual maximum rounds to 1.822e33 g at a 1e30 g step, but exceeds that decimal.",
                "This is a rounding diagnostic, not a claimed error bound for either original calculation.",
            ),
            "polytropic-controls": (
                "u(z)=1-z^2 has a normalized first surface but fails the Lane-Emden equation.",
                "Its mass-sign and homology controls are diagnostics, not white-dwarf solutions.",
            ),
        },
        "OppenheimerVolkoff1939": {
            "eq-dimensional-constant-map": (
                "m_g=G*m/c^2; h_g=G*h/c^3; p_g=G*p_max/c^3.",
                "K_phys=pi*m^4*c^5/(4*h^3); K_g=G*K_phys/c^4.",
                "p_g/m_g=p_max/(m*c); (8*pi/(3*h_g^3))*p_g^3=(8*pi/(3*h^3))*p_max^3.",
                "h is Planck's constant, not hbar.",
                "final dimensionless volume rescaling is separate.",
            ),
            "eq-physical-unit-calibration": (
                "a=1/sqrt(4*pi*K_g)>0; b=c^2*a/G; tau=a/c.",
                "a^2=h^3/(pi^2*m^4*c*G); a^2*K_g=1/(4*pi).",
                "c*tau/a=1; G*b*tau^2/a^3=1; K_phys/(b*c^2/a^3)=1/(4*pi).",
                "m,c,h,G>0.",
                "no exact identification with rounded numerical unit reports is asserted.",
            ),
            "eq-actual-unit-map": (
                "R=a*s; v(s)=u(a*s)/a; T(s)=t(a*s).",
                "dv/ds=du/dR at R=a*s; dT/ds=a*dt/dR at R=a*s.",
                "u(R)=a*v(s); M_grav=b*v(s).",
                "Dimensional gravitational mass is not proper rest mass or an independently assigned numerical table label.",
            ),
            "eq-derived-dimensionless-system": (
                "F(T)=(sinh(T)-2*sinh(T/2))/(cosh(T)-4*cosh(T/2)+3).",
                "v'=s^2*(sinh(T)-T).",
                "T'_derived=-4*F(T)/(s*(s-2*v))*[s^3*(sinh(T)-8*sinh(T/2)+3*T)/3+v].",
                "The raw calculation does not assume this output.",
            ),
            "eq-printed-rate-discrepancy": (
                "T'_printed=-4*F(T)/(s*(s-2*v))*[s^3*(sinh(T)+8*sinh(T/2)+3*T)/3+v].",
                "s>0, 2*v<s, T>0 imply T'_printed<T'_derived.",
                "Printed equation (19) is retained literally and rejected as the same actual derivative.",
            ),
            "eq-nonunit-radial-control": (
                "a=2; K_g=1/(16*pi); R=2; s=1; u=1/2; v=1/4; T=log(4).",
                "u(R)=1/2+(15/8-log(4))*(R-2); t(R)=log(4)+(27/2-12*log(4))*(R-2).",
                "u'=v'=15/8-log(4)>0; t'=27/2-12*log(4)<0.",
                "T'_derived=27-24*log(4); T'_printed=-69-24*log(4); T'_derived-T'_printed=96.",
                "Smooth local diagnostics with positive pressure and density, not whole neutron-star solutions.",
            ),
            "eq-particle-mass-scaling": (
                "m becomes q*m, q>0: a becomes a/q^2 and b becomes b/q^2.",
                "Doubling particle mass quarters both units; it does not halve them.",
                "Comparing whole physical stars additionally requires the same dimensionless profile; global solution uniqueness is not inferred from a change of units.",
            ),
            "eq-static-einstein-reduction": (
                "8*pi*p=exp(-lambda)*(nu'/r+1/r^2)-1/r^2.",
                "8*pi*rho=exp(-lambda)*(lambda'/r-1/r^2)+1/r^2.",
                "p'=-(p+rho)*nu'/2.",
                "Actual differentiable functions; G=c=1; rho is proper energy density evaluated through rho(p(r)).",
            ),
            "eq-actual-metric-mass": (
                "u(r)=r*(1-exp(-lambda(r)))/2; exp(-lambda(r))=1-2*u(r)/r.",
                "For r>0: r-2*u(r)=r*exp(-lambda(r))>0.",
                "not a continuation through a horizon or a proof of central regularity",
            ),
            "eq-actual-relativistic-first-order": (
                "u'(r)=4*pi*r^2*rho(r).",
                "p'(r)=-(p(r)+rho(r))*(4*pi*p(r)*r^3+u(r))/(r*(r-2*u(r))).",
                "Derived from equations (3)-(5) and the metric definition of u, not independently assigned derivative values.",
            ),
            "eq-neutron-radial-growth": (
                "At the selected matter interior: r>0, p(r)>0, rho(r)>0, 2*u(r)<r.",
                "u'(r)=4*pi*r^2*rho(r)>0.",
                "The completed neutron family derives and consumes NonvacuousMassGrowthAt; it does not assume the mass-growth conclusion.",
            ),
        },
        "Gamow1928": {
            "eq-decay-records": (
                "S_t={record | t<T(record)}; S(t)=mu(S_t).",
                "mu is a probability measure; T is measurable; S(0)=1.",
                "C(a,u)=mu(S_a intersect S_(a+u))/S(a).",
                "P_escape(a,u)=mu(S_a minus S_(a+u))/S(a).",
                "a>=0, u>=0, S(a)>0.",
                "mu=Exp(lambda), T=id; S(t)=N(t)/N0 for t>=0.",
                "lambda>0 implies C(a,u)=exp(-lambda*u) and P_escape(a,u)=1-exp(-lambda*u).",
                "A normalized lifetime law is not spatial normalization or a quantum first-exit rule.",
                "physical record identification remains separate",
            ),
            "eq-coherent-revival": (
                "a_in(t)=cos(t); a_out(t)=i*sin(t).",
                "a_in'=i*a_out; a_out'=i*a_in; |a_in|^2+|a_out|^2=1.",
                "Q(pi/2)=0; Q(pi)=1, where Q(t)=|a_in(t)|^2.",
                "Lifetime tails are antitone, so no normalized lifetime law represents this occupation.",
                "closed two-state diagnostic, not Gamow's nuclear resonance",
            ),
            "eq-travelling-current": (
                "A cos(kq+alpha) + i A cos(kq+alpha-pi/2) = A exp(i(kq+alpha)).",
                "j_left = -h*k*A^2/(2*pi*m) < 0; A!=0.",
                "Bulk derivatives exclude q=0 and q=l; interfaces use actual branch derivatives.",
            ),
            "eq-scattering-control": (
                "k=k'=1; h=2*pi, m=1; any l>0.",
                "Phi_left(q)=exp(i*q); Phi_barrier(q)=cosh(q)+i*sinh(q).",
                "Phi_right(q)=cosh(l)*exp(i*(q-l))+i*sinh(l)*exp(-i*(q-l)).",
                "All three wave equations and both value/derivative matches are checked.",
                "j_inc=-cosh(l)^2; j_ref=sinh(l)^2; j_trans=-1.",
                "T=1/cosh(l)^2; R=sinh(l)^2/cosh(l)^2; T+R=1; T!=exp(-2*l).",
            ),
            "eq-interior-conservation": (
                "psi(q,t)=Phi(q)*exp(+2*pi*i*E*t/h).",
                "j=-h/(2*pi*m)*Im(conj(psi)*deriv_q(psi)); R=l+q0.",
                "N(t)=integral[-R,R] |psi(q,t)|^2 dq; N'(t)+j(R,t)-j(-R,t)=0.",
                "N0=A^2/[4 sin(theta)^2]*(1+(k'/k)^2)*exp(2*k'*l)*2*R*chi.",
                "F0=h*k*A^2/(pi*m); lambda*N0=F0.",
                "Large opacity and small |lambda|*h/E0 remain explicit leading-regime inputs.",
                "selected cutoffs are not certified numerical error bounds",
            ),
            "eq-actual-survival": (
                "|time phase|=exp(-lambda*t/2); N(t)=exp(-lambda*t)*N0.",
                "S(t)=N(t)/N0=exp(-lambda*t), for t>=0; N0>0.",
                "The outgoing profile is distinct from the real-energy standing basis.",
                "Finite interior normalization is not global normalization of the outgoing state.",
            ),
            "eq-radial": (
                "U_eff(r)=U(r)+h^2*n*(n+1)/(8*pi^2*m*r^2), for r>0.",
                "chi''+(2/r)*chi'+(8*pi^2*m/h^2)*(E_complex-U_eff)*chi=0.",
                "lambda = D exp[-(2 pi sqrt(2m)/h) integral",
                "actual integrals, integrability, turning-point equations, and nonzero selected radial-wave binding",
            ),
            "eq-geiger": (
                "C=2*Z*e^2; I_C(E)=integral[0,C/E] sqrt(C/r-E) dr.",
                "|I_rad-I_C| <= K*sqrt(r_cut/r2)*|I_C|; DeltaE/E0 and sqrt(r_cut/r2) are small.",
                "lambda_C(E)=D0*exp[-(4*pi*sqrt(2m)/h)*I_C(E)].",
                "I_C'(E)=-pi*C/(4*E^(3/2)) is a calculation input.",
                "b_nat(E)=pi^2*sqrt(2m)*C/(h*E^(3/2)); b_base(E)=b_nat(E)/log(base).",
                "L(E)=log(lambda_C(E))/log(base); L'(E0)=b_base(E0).",
                "|log_base(lambda_high)-[L(E0)+L'(E0)*DeltaE]| <= delta_model+delta_Taylor.",
                "L'(E0+DeltaE)<L'(E0), with fixed positive mass, h, charge, and base>1.",
                "model transfer and Taylor remainder remain separate obligations",
            ),
            "eq-calibrated-rate-order": (
                "lambda_low>0; lambda_high>0; base>1; b>0; DeltaE>0; errors>=0.",
                "|log_base(lambda_low)-L(E0)| <= delta_reference.",
                "|log_base(lambda_high)-[L(E0)+b*DeltaE]| <= delta_model+delta_Taylor.",
                "|log_base(lambda_high/lambda_low)-b*DeltaE| <= delta_reference+(delta_model+delta_Taylor).",
                "delta_reference+(delta_model+delta_Taylor)<b*DeltaE implies lambda_low<lambda_high.",
                "rates expressed in a common unit",
            ),
            "calibrated-rate-order-scope": (
                "not certified numerical estimates in Gamow's paper",
                "not an already established faster-decay conclusion",
                "The existing empirical rate-order input remains available independently.",
                "bounded endpoint errors can permit reversed rates",
                "a non-strict margin can permit equal rates",
                "comparison-inference diagnostics, not solved nuclear resonances",
            ),
            "printed-reading-boundaries": (
                "Literal equation (6) has the 2*pi coefficient; the p. 211 comparison has 4*pi.",
                "At common positive action and prefactor, the two rates are unequal.",
                "The comparison deduction does not identify them as one exact law.",
                "These diagnose literal readings, not author-approved errata.",
                "The displayed slope has natural-log normalization; choosing another base changes the slope.",
            ),
        },
        "GurneyCondon1928": {
            "eq-decay-records": (
                "S_t={record | t<T(record)}; S(t)=mu(S_t).",
                "mu is a probability measure; T is measurable; S(0)=1.",
                "C(a,u)=mu(S_a intersect S_(a+u))/S(a).",
                "P_escape(a,u)=mu(S_a minus S_(a+u))/S(a).",
                "a>=0, u>=0, S(a)>0.",
                "Observed input: S(t)=exp(-lambda*t), t>=0, lambda>0.",
                "Derived: C(a,u)=exp(-lambda*u); P_escape(a,u)=1-exp(-lambda*u).",
                "Age independence is conditional on survival, not arbitrary histories or interventions.",
                "event formulas are the mathematical realization",
            ),
            "eq-record-boundaries": (
                "mu=Dirac(1), T=id: S(0)=1, S(1)=0.",
                "This normalized positive-lifetime law has no positive exponential tail.",
                "S(a)=0 makes the totalized ratios C(a,u)=P_escape(a,u)=0, not C+P_escape=1.",
                "statistical countermodels, not measured nuclei",
            ),
        },
        "Kennard1927": {
            "eq-amplitudes": (
                "M_p(p)=1/sqrt(h) integral M_q(q) exp(+2*pi*i*p*q/h) dq.",
                "rho_q=|M_q|^2, rho_p=|M_p|^2; integral rho_q=integral rho_p=1.",
                "The positive Fourier convention is retained. Integrability is explicit; the transform equality is a calculation input.",
            ),
            "eq-precision": (
                "q_m=integral q*rho_q dq; p_m=integral p*rho_p dp.",
                "q_i^2=2 integral (q-q_m)^2*rho_q dq.",
                "p_i^2=2 integral (p-p_m)^2*rho_p dp.",
                "B=h/(2*pi); h>0, q_i>0, p_i>=0.",
                "The square of precision, not precision itself, is twice the variance. The selected moments are finite.",
            ),
            "eq-gaussian": (
                "M_0(q)=C_0 exp[-(q-q_m)^2/(2*q_i^2)-i*k*q], k=2*pi*p_m/h.",
                "Zero quadratic phase; p_i^2=h^2/(4*pi^2*q_i^2) is the Gaussian width input.",
                "Thus q_i*p_i=h/(2*pi)=B.",
                "Gaussian density alone does not establish saturation. This branch does not prove the general inequality.",
            ),
            "eq-general": (
                "f=M_q/M_0; M_q=f*M_0; C_0!=0.",
                "R=integral |f'|^2*|M_0|^2 dq>=0.",
                "The factor and its derivative are computed from the selected amplitude. The remainder is not an assigned scalar.",
            ),
            "eq-factorization-inputs": (
                "J=integral Im(conj(M_q)*M_q') dq; D=integral |M_q'|^2 dq.",
                "C=integral Im(conj(f)*f')*|M_0|^2 dq.",
                "Fourier inputs: p_m=-h*J/(2*pi); p_i^2+2*p_m^2=h^2*D/(2*pi^2).",
                "Integrated factorization inputs: J=C-k*N; D=N/q_i^2-V/q_i^4+k^2*N-2*k*C+R.",
                "Differentiability, integrability, boundary decay, and the two integration identities remain explicit analytical obligations.",
            ),
            "eq-derived-bound": (
                "N=1, V=q_i^2/2, and the matched mean imply C=0.",
                "Therefore p_i^2=h^2/(2*pi^2) * [1/(2*q_i^2)+R].",
                "(q_i*p_i)^2-(h/(2*pi))^2=h^2/(2*pi^2)*q_i^2*R>=0.",
                "Hence q_i*p_i>=h/(2*pi); R>0 makes the inequality strict.",
                "The final bound and the simplified balance are derived, not supplied by GeneralPositivityCalculation.",
                "This is the selected finite-moment calculus domain, not every normalized L2 state.",
            ),
            "eq-continuum-controls": (
                "M(gamma,c;q)=sqrt(1/sqrt(pi)) exp(-q^2/2) exp[i*(gamma*q^2+c*q)].",
                "Every member is normalized; its coordinate mean is 0 and variance is 1/2.",
                "J=c; D=(1+4*gamma^2)/2+c^2.",
                "For c=0 and reference gamma=0: R=2*gamma^2.",
                "The unshifted reference with c=1 leaves factor current C=1, not 0.",
                "Actual continuum derivative and moment controls. Their general Fourier and integration-by-parts interpretation remains conditional on the source identities.",
            ),
            "eq-printed-phase-caution": (
                "Literal printed phase coefficient gamma=b^2, with b=2, gives gamma=4.",
                "For h=2*pi, q_i=1, c=0, the actual derivative moment gives 2*D=65.",
                "The printed width correction read literally gives 1+4*b^2=17.",
                "This tests the literal reading, not an author-approved erratum.",
                "The two conflicting formulas are not assumed together. Zero-phase saturation and the separate general proof do not use this ambiguity.",
            ),
        },
        "Robertson1929": {
            "eq-doubled-schwarz": (
                "u=(A-A0)psi, v=(B-B0)psi; F=(u,conj(u)), G=(v,-conj(v)).",
                "z=integral sum_i conj(F_i)*G_i=integral [conj(u)*v-u*conj(v)].",
                "N_F=2*(dA)^2, N_G=2*(dB)^2; |z|^2<=N_F*N_G=4*(dA*dB)^2.",
                "<[A,B]>=z; dA>=0, dB>=0 imply |z|/2<=dA*dB.",
                "The printed bilinear convention has f=(conj(u),u) and g=G.",
                "The final product bound is derived, not a calculation premise.",
                "Operator-domain, norm-calibration, Schwarz, and surface-term obligations remain explicit.",
                "(2a)",
            ),
            "eq-doubled-schwarz-controls": (
                "Pauli X,Y and spin-up: dA=dB=1, N_F=N_G=2, z=2i.",
                "Replacing -conj(v) by +conj(v) gives the wrong overlap 0.",
                "Equatorial state: single overlap=-12/25, doubled overlap=0;",
                "N_F=32/25, N_G=18/25. Single-vector Schwarz saturates, doubled Schwarz does not.",
                "Finite normalized operator-state controls, not realizations of the source's momentum-linear differential-operator domain.",
                "Zero commutator expectation does not erase centered covariance.",
                "(2b)",
            ),
        },
        "FermiPastaUlam1955": {
            "eq-force-derived-hamiltonian": (
                "r_b=x_(b+1)-x_b; U_quadratic(r)=r^2/2+alpha*r^3/3.",
                "U_cubic(r)=r^2/2+beta*r^4/4.",
                "U_broken(r)=r^2/2+kappa*(max(0,r-d)^2+max(0,-r-d)^2)/2, d>=0.",
                "H(z)=sum_(i=1..B-1) v_i^2/2+sum_(b=0..B-1) U(r_b).",
                "U'(r)=F(r); x_i''=F(r_i)-F(r_(i-1)) is the negative local potential gradient.",
                "the_energy_primitive_differentiates_to_the_selected_run_force",
                "equation_one_acceleration_is_the_negative_local_potential_gradient",
                "same force coefficients, unit masses, and once-counted bonds; the selected grid does not resolve the historical Fourier indexing",
                "(2h)",
            ),
            "eq-energy-component-evaluation": (
                "R_n=L_read(n)+U_read(n); H(z_n)=H_linear(z_n)+U_nonlinear(z_n).",
                "|L_read(n)-H_linear(z_n)|<=ell_n; |U_read(n)-U_nonlinear(z_n)|<=u_n.",
                "ell_n>=0, u_n>=0; delta_n=ell_n+u_n.",
                "|R_n-H(z_n)|<=delta_n for n in {0} union S.",
                "NumericalEnergyRepresentationAt",
                "controlling_both_computed_energy_components_controls_the_total_readout",
                "explicit component evaluation inputs; LA-1940 supplies no complete energy-evaluation algorithm or exact evaluation budget",
                "(2i)",
            ),
            "eq-physical-energy-drift": (
                "R_0>0; 0<=epsilon<1; |R_n-R_0|<=epsilon*R_0 for n in S.",
                "|H(z_n)-H(z_0)|<=epsilon*R_0+delta_n+delta_0 for n in S.",
                "delta_0<R_0 gives H(z_0)>=R_0-delta_0>0.",
                "If tau>=0 and epsilon*R_0+delta_n+delta_0<=tau*(R_0-delta_0),",
                "then |H(z_n)-H(z_0)|/H(z_0)<=tau on the checked samples.",
                "Diagnostic: R_0=1, delta_0=1, H(z_0)=0 gives a totalized zero fraction, not physical relative precision.",
                "the_validated_check_retains_both_endpoint_component_errors",
                "the_actual_fractional_drift_needs_the_reference_energy_and_both_evaluation_errors",
                "energy evaluation is not an exact-trajectory error estimate", "(2j)",
            ),
            "eq-energy-validation-controls": (
                "alpha=1/20; fixed-end q=(0,1,-1,0) and -q, with v=0.",
                "Every linear modal energy agrees, but H(q)=29/10 and H(-q)=31/10.",
                "Constant readout R=3 has evaluation error 1/10 at each endpoint and actual drift 1/5.",
                "A static q=(0,1,0), v=0 has constant H=1 but force -2 at its moving site.",
                "At q=(0,40,0), nonlinear bond potentials cancel although the bond forces are not weak.",
                "constant_approximate_energy_has_a_nonzero_actual_drift",
                "identical_linear_modal_energies_need_not_determine_the_nonlinear_hamiltonian",
                "a_static_fixed_end_curve_conserves_energy_but_fails_newtons_equation",
                "zero_net_nonlinear_energy_does_not_bound_the_actual_bond_forces",
                "constructed controls, not nonlinear FPU solutions", "(2k)",
            ),
            "eq-independent-cubic-energy-check": (
                "Independent cubic record: beta=1/8, B=4, q=(0,1,0,-1,0), v=(0,1,2,1,0).",
                "H_linear=5, U_nonlinear=1/8, H=41/8; reversing the phase preserves H.",
                "R_0=83/16, R_1=81/16; delta_0=delta_1=1/16; epsilon=1/40.",
                "The reported budget is 83/640; the physical drift budget is 163/640.",
                "The controlled relative bound is 1/20, while the actual Hamiltonian difference is zero.",
                "Independent internal FPUEnergyClient in CheckIndependentReuse.lean; no production countermodel, original run, or exact ODE trajectory is reused",
                "(2l)",
            ),
            "eq-validation": (
                "modal energy calculation + force-derived component evaluation",
                "HamiltonianEnergyValidationAt is required by the reliability bridge and shared adapter",
            ),
            "eq-linear-periods": (
                "T_obs=N_c*h; omega_k=2*sin(pi*k/(2*N)); T_lin=2*pi/omega_k.",
                "P=T_obs*omega_k/(2*pi) >= P_min > 1, with h>0 and omega_k>0.",
                "The reference mode k is active and satisfies 0<k<N.",
                "For s>0, a consistent change h to s*h and omega to omega/s preserves P.",
                "Diagnostic: 30,000 cycles at h=10^-6 last only 3/100 time units.",
                "linearPeriodObservation · observedForManyLinearPeriods · a characteristic modal period, not a common period of arbitrary multimode motion; the report's several-hundred-period scale does not specify an exact universal threshold",
                "(2g)",
            ),
            "eq-perron-direction": (
                "A_ij>0, x_i>0; d(v)=v/(sum_i v_i).",
                "d(A^n x) tends to v_*; A v_*=lambda v_*, lambda>0, sum_i v_*i=1.",
                "Nonnegative nonzero eigenvectors have the same d(v), not necessarily the same v.",
                "A=[[1,1],[1,1]]: A^(n+1)(1,2)=3*2^n*(1,1); d=(1/2,1/2).",
                "PositiveMatrixComparison.DirectionConclusionAt · normalized_direction_convergence_does_not_supply_a_finite_vector_limit · imported comparison, not a nonlinear conclusion",
                "(5c)",
            ),
            "eq-quadratic-occupation": (
                "Q_i(x)=sum_j L_ij x_j + sum_jk B_ijk x_j x_k.",
                "D_infinity={x : Q^n x!=0 for every n>=0}.",
                "a_N(C,x)=(1/N) sum_{j=1}^N 1_C(Q^j x).",
                "On the declared nearlinear regime: ||B(x,x)||_1 <= epsilon ||Lx||_1, 0<=epsilon<1.",
                "QuasiState.occupationAverage · nonvanishingOrbitDomain · cones exclude zero and are invariant under positive real scaling; the explicit norm bound is a modeling qualification, not a reported exact constant",
                "(5d)",
            ),
            "eq-conewise-uniform-quantifiers": (
                "Cone-wise: for every C, there is a finite V_C such that",
                "every x in D_infinity has a_N(C,x) tending to some value in V_C.",
                "Uniform: there is one finite class map c(x), unchanged by positive rescaling within D_infinity,",
                "such that for every x in D_infinity and every C, a_N(C,x) tends to v_{c(x)}(C).",
                "Uniform finite direction classes imply cone-wise finite limits; the converse fails.",
                "UniformFiniteDirectionClassesOn · FiniteValuesForEachConeOn · every class is inhabited; both source proposals remain conjectural",
                "(5e)",
            ),
            "eq-quadratic-quantifier-control": (
                "Q(x,y)=(17/16-x/16)(x,y).",
                "The regime 0<x<=1, 0<=y<=x is forward invariant; the relative remainder is bounded by 1/8.",
                "For every cone, every nonvanishing initial orbit has occupation limit 0 or 1.",
                "The unit segment (1,r), 0<=r<=1, gives infinitely many distinct cone-membership patterns.",
                "Thus no single finite direction partition works for every cone, despite unique deterministic evolution.",
                "the_all_initial_direction_quantifiers_are_not_equivalent_even_for_weak_quadratic_dynamics · a planar diagnostic, not an FPU return map; its linear part is not the strictly positive matrix of the separate analogy",
                "(5f)",
            ),
            "eq-literal-sine-domain": (
                "a_k=sum_(i=1..N) x_i*sin(i*k*pi/N): a_N=0.",
                "Changing the terminal x_N leaves every printed coefficient unchanged.",
                "The literal sum therefore does not invert all N listed free coordinates.",
                "For N>1, phi_i=sin(i*pi/N) has phi_N=0 but phi_(N+1)=-sin(pi/N)<0.",
                "The printed denominator does not silently fix the interior-count endpoint convention.",
                "diagnostic consequences of the literal formula, not a corrected historical indexing", "(2e)",
            ),
            "eq-fixed-end-energy-calibration": (
                "Endpoints 0,B; moving sites 1..B-1; unit masses and springs.",
                "H_linear=(1/2)*sum_i p_i^2+(1/2)*sum_(b=0..B-1) (x_(b+1)-x_b)^2.",
                "Kinetic and spring Parseval calculations give H_linear=(2/B)*sum_k E_raw,k.",
                "For B=4, a central velocity impulse has raw modal sum 1 but H_linear=1/2.",
                "A central displacement impulse has printed particle sum 2 but H_linear=1.",
                "Each physical spring bond is counted once; the printed displays are preserved unchanged.",
                "constructed phase states, not original run data", "(2f)",
            ),
            "eq-calibrated-relative-return": (
                "c>0; E_initial>0; the same c converts both energy samples.",
                "|c*E_final-c*E_initial|<=(1/100)*c*E_initial",
                "if and only if |E_final-E_initial|<=(1/100)*E_initial.",
                "An absolute bound E<=20 instead becomes c*E<=20*c, not c*E<=20.",
                "The calibrated source-graph result uses the formula and numeric return only.",
                "CalibratedFirstModeOnePercentReturnAt",
                "validated_quadratic_run_proves_calibrated_one_percent_energy_return",
                "no mixing or quasi-state input", "(3b)",
            ),
            "eq-active-modal-record": (
                "S is the nonempty active mode set; m=|S|.",
                "K_k(n)=p_k(n)^2/2; E_k(n)=K_k(n)+2*q_k(n)^2*sin(pi*k/(2*N))^2.",
                "E_S(n)=sum_(k in S) E_k(n); mean E(n)=E_S(n)/m.",
                "The tail H={k in S : k>k_low} uses its actual cardinality.",
                "sum_(k in H) E_k(n)+|H|*epsilon < |H|*mean E(n)",
                "excludes |E_k(n)-mean E(n)|<=epsilon for every active mode.",
                "ModalHistory", "LowModeConcentrationAt", "RecordedModalRepresentationAt",
                "finite numerical phase data, not an exact ODE trajectory", "(2c)",
            ),
            "eq-optional-linear-controls": (
                "q_ref(t)=A*cos(omega*t); q_ref''=-omega^2*q_ref.",
                "|q_num(n)-q_ref(n*h)|<=tau*|A| on the declared control samples.",
                "|tau-1/100|<=eta records the separate percentage-rounding budget.",
                "Some selected run has a control; only available controls must pass.",
                "Total-energy drift has a different declared tolerance.",
                "LinearModeControl.CheckedAt", "availableLinearControlsPass",
                "p. 986 reports controls only in some cases, not a complete validation log", "(2d)",
            ),
            "eq-figure-nine-kinetic-average": (
                "A_k(nu)=(1/nu)*sum_(j=1..nu) p_k(j)^2/2; k in {1,3,5,7}.",
                "0<nu<=last cycle; |A_k(nu)-A_l(nu)|>epsilon rejects agreement.",
                "Figure 6 reports effective N=16, not a derived active-mode cardinality; h>0; h^2=1/64;",
                "unit-amplitude threshold 5/128; outer slope increment 1/4.",
                "These are kinetic averages, not instantaneous or total modal energies.",
                "The numeric test does not depend on the mixing assessment or quasi-state proposal.",
                "FigureSixBrokenLinearRunParameters", "FigureNineKineticAverageEvidenceAt",
                "figure_nine_kinetic_average_test_is_independent_of_mixing_interpretation",
                "original Figures 6 and 9, pp. 984 and 986", "(4a)",
            ),
            "eq-finite-record-continuation": (
                "Four-mode phase records coincide at every cycle n<=L.",
                "Both have positive conserved modal energy 8.",
                "Initially K_1=8 and K_2=K_3=K_4=0; after L, one continuation has every K_k=2.",
                "For 0<L<=nu: A_1(nu)=2+6*L/nu; A_k(nu)=2-2*L/nu for k!=1.",
                "All continued kinetic averages tend to 2, despite the unequal finite record.",
                "Constructed modal-observation diagnostics, not solutions of the nonlinear FPU equations or a uniqueness counterexample for fixed dynamics.",
                "(5a)",
            ),
            "eq-active-sector-control": (
                "S={1,3}: E_1=E_3=2, while inactive E_2=0.",
                "Mean energy on S is 2 and the active-sector test passes.",
                "Adding mode 2 changes the mean to 4/3 and the test fails.",
                "The phase records have not changed; the tested sector has.",
                "including_an_inactive_mode_changes_the_actual_equipartition_test",
                "no mixing or nonlinear-chain solution is asserted", "(5b)",
            ),
            "eq-integration-clock": (
                "h>0; h^2=1/8; therefore h=sqrt(1/8) and h!=1/8.",
                "t_n=n*h; t_(n+1)-t_n=h. For n>0: t_n!=n/8.",
                "A negative square root satisfies h^2=1/8 but runs the clock backward.",
                "About 30,000 cycles is not an exact executed count or elapsed duration.",
                "The count 30,017 is a diagnostic witness, not recovered run data.",
                "IntegrationClock.FigureOneStepAt", "IntegrationClock.elapsedTime",
                "original Figure 1, p. 982, and the explicit caption explanation on p. 987",
                "(3a)",
            ),
        },
        "BardeenCooperSchrieffer1957": {
            "route-caption": (
                "argument is a qualified side route from the attractive-pairing result;",
                "it does not consume the lower-energy ground-state result.",
            ),
            "eq-thermal-source-functional": (
                "beta=1/(k_B*T), E=sqrt(epsilon^2+Delta^2), f=1/(exp(beta*E)+1).",
                "h=(1-epsilon/E)/2; n=h+(1-2*h)*f.",
                "I(T,Delta)=integral_0^Omega tanh(beta*E/2)/E d epsilon; P=N*Delta*I.",
                "F(T,Delta)=F_out(T)+4*N*integral_0^Omega epsilon*n d epsilon - V*P^2",
                "+4*N*k_B*T*integral_0^Omega [f*log(f)+(1-f)*log(1-f)] d epsilon.",
                "dF/dDelta=2*N*V*Delta*P'*(1/(N*V)-I), with P'=dP/dDelta>0.",
                "This is the source variational family, not an auxiliary off-shell gap potential.",
                "A lower-bound reduction to this family is required for every admitted competing state.",
                "(4a)",
            ),
            "eq-thermal-branch-selection": (
                "Delta*(1/(N*V)-I(T,Delta))=0 retains the normal stationary branch Delta=0.",
                "Delta>0 permits division; strict decrease of I with Delta selects the lower free-energy paired minimum.",
                "I(T,0)<=1/(N*V) excludes every positive root and selects the normal minimum.",
                "I(Tc,0)=1/(N*V) is a limit of positive-gap solutions, not division by the zero gap.",
                "At Delta=0 the actual electron occupation is the normal Fermi distribution.",
                "Scope: k_B,N,V,Omega,Tc>0; H=0; 0<T<Tmax; Tc<Tmax.",
                "(4b)",
            ),
            "eq-critical-thermal-limits": (
                "s(T)=k_B*Tc*sqrt(1-T/Tc); Delta(T)/s(T)->A>0 as T->Tc-.",
                "|A-3.2|<=eta; for every rho>0, eventually |Delta(T)-3.2*s(T)|<=(eta+rho)*s(T).",
                "S=-dF/dT and C=T*dS/dT use the same actual free-energy family.",
                "Gap closure plus envelope regularity gives F_s-F_n->0 and S_s-S_n->0.",
                "A positive finite heat jump requires the separate squared-gap derivative and heat calculation.",
                "Neither endpoint zero nor a leading profile asserts exact equality at a selected finite temperature.",
                "(4c)",
            ),
            "eq-thermal-cutoff-jump": (
                "beta_c=1/(k_B*Tc); D_beta=d[Delta(1/(k_B*beta))^2]/d beta at beta_c from above.",
                "J_infinity=k_B*N*beta_c^2*D_beta; J=J_infinity*tanh(beta_c*Omega/2).",
                "0<J<J_infinity and |J-J_infinity|<=2*J_infinity*exp(-beta_c*Omega).",
                "The finite phonon shell is retained; integration to infinity is an approximation.",
                "Printed references 3.2, 10.2, and 1.52 have separate error budgets, not jointly exact assignments.",
                "The reported 1.52 is compared with the actual one-sided relative heat jump.",
                "(4d)",
            ),
            "eq-actual-thermal-controls": (
                "Delta=3.2*sqrt(1-T)*(1+sqrt(1-T)) has the printed leading coefficient, but remainder 4/5 at T=3/4.",
                "F=-T^2+w*[Delta^4-2*(1-T)*Delta^2] selects Delta=sqrt(1-T) below Tc=1 and has heat jump 2*w.",
                "F=-T^2+Delta^4-2*(1-T)^3*Delta^2 selects Delta=sqrt((1-T)^3), with continuous F and S but zero heat jump.",
                "An exactly literal 3.2 square-root curve has squared-gap slope 10.24, not 10.2.",
                "These are actual near-critical diagnostic functions, not microscopic BCS solutions or an author-approved erratum.",
                "The independent client uses its own gap and free energy; it does not import production control witnesses.",
                "(4e)",
            ),
            "eq-spatial-london-limit": (
                "q=r*d, r>0, d!=0; A in C^3, A!=0, d.A=0.",
                "J(r)=[K_para(r)-d_D*I3] A, with d_D=n*e^2/(m*c).",
                "K_para(r) A -> d_D*(1-Lambda/Lambda_T)*A as r->0+.",
                "Thus J(r)->-kappa_T*A, kappa_T=d_D*Lambda/Lambda_T=1/(Lambda_T*c)>0.",
                "Equations (5.14), (5.22), and (5.26), pp. 1193-1194.",
                "The paramagnetic limit remains a calculation input; the total limit is derived.",
                "A finite-q opposing current alone is insufficient.",
                "(7a)",
            ),
            "eq-temperature-gap-derivative": (
                "beta=1/(k_B*T), T>0; g(beta)=epsilon_0(T)>0.",
                "g is differentiable at the selected beta; g'=deriv(g).",
                "Lambda_T=Lambda*[1+beta/g(beta)*g'(beta)], Lambda=m/(n*e^2).",
                "Equation (5.25), p. 1194.",
                "The same gap curve is calibrated at every represented positive temperature.",
                "epsilon_0(T) is not the zero-temperature gap.",
                "(7b)",
            ),
            "eq-actual-response-controls": (
                "g(beta)=1-1/beta: at beta=2, g=1/2 and g'=1/4; Lambda=1 gives Lambda_T=2.",
                "A constant g=1/2 matches the gap value but gives g'=0, contradicting Lambda_T=2.",
                "K_normal(r)=diag(-r^2,-r^2,0) is gauge invariant along q=(0,0,r): finite-r transverse opposition, but J(r)->0.",
                "K=-(1/2)*I3 has a nonzero transverse London limit but fails K*q=0 for nonzero q.",
                "Constructed response and gap controls, not a solution of the microscopic BCS gap equation.",
                "London response does not by itself establish longitudinal gauge restoration or bulk field expulsion.",
                "(7c)",
            ),
        },
        "Nambu1960": {
            "eq-gauge-repair": (
                "J(q)=K(q) A(q), q!=0; K=K_1a+K_2+K_1b+K_pol.",
                "(K_1a+K_2) q=0, K_1b q=0, K_pol=0 imply K q=0.",
                "K q=0 is equivalent to K(A+chi*q)=K A for every complex A and chi.",
                "Equation (5.9) controls contact plus vertex only; (5.10) and the static polarization argument supply the remaining terms.",
                "The Fourier factor i is absorbed in chi. pp. 657-658.",
                "(4)",
            ),
            "eq-qualified-transverse-response": (
                "q=r*d, r>0; d!=0, A!=0, d.A=0; kappa(eta)>0.",
                "K_eta(r) A -> -kappa(eta)*A as r->0+.",
                "For some C>=0 and delta>0, if 0<eta<delta:",
                "kappa_ref(eta)>0 and |kappa(eta)-kappa_ref(eta)|<=C*eta*|kappa_ref(eta)|.",
                "eta represents the weak-coupling order g^2 N; the reference retains renormalization.",
                "This is not exact equality or a numerical error bar at the selected finite coupling. p. 658.",
                "(4a)",
            ),
            "eq-actual-ward-controls": (
                "q=(0,0,1); K_1a=-I3, K_2=diag(-eta,-eta,1), K_1b=K_pol=0.",
                "K=diag(-(1+eta),-(1+eta),0): at eta=1/10, stiffness=11/10, not 1.",
                "Adding an unchecked I3 to K_1b or K_pol preserves (5.9) but breaks full gauge invariance.",
                "H=[[0,0,1],[0,0,0],[1,0,0]] is Hermitian: q.H.q=0 but H*q!=0.",
                "Finite tensor controls, not reconstructed microscopic loop integrals.",
                "Zero-wavevector cancellation is vacuous; gauge invariance alone does not establish a nonzero London limit.",
                "(4b)",
            ),
            "eq-uncertified-finite-coupling-error": (
                "kappa_ref(eta)=1, kappa(eta)=1+10000*eta has the same asymptotic order.",
                "At eta=1/1000, |kappa-kappa_ref|=10>1 while kappa=11>0.",
                "A constructed correction family, not Nambu's numerical coefficient.",
                "An unspecified asymptotic constant cannot certify a relative error below one at a chosen coupling.",
                "(4c)",
            ),
            "static-response-calculation-boundary": (
                "Nambu explicitly notes that the individual loop integrals are infinite",
                "the momentum translation used in (5.6) is ambiguous.",
                "it does not evaluate those divergent integrals or establish regulator independence.",
                "the source's warning about unassessed neglected terms",
            ),
        },
        "Friedmann1922": {
            "eq-actual-radius-history": (
                "R'=deriv(R); R''=deriv(deriv(R)); rho'=deriv(rho).",
                "On an open domain: R>0, c>0, kappa>0; R, R', rho differentiable.",
                "Nonstationary means some R'(t)!=0; isolated turning points are allowed.",
                "Selected growth: t_earlier<t_later and R_earlier<R_later.",
                "One history with calibrated radius and density readouts. Metric reduction and integration remain inputs.",
                "(5a)",
            ),
            "eq-cosmic-compatibility": (
                "C=3*R'^2+3*c^2-(Lambda+g*rho)*R^2.",
                "S=2*R*R''+R'^2+c^2-(Lambda-g*p)*R^2.",
                "E=R*rho'+3*R'*(rho+p).",
                "C=0 in a neighborhood implies 3*R'*S=g*R^2*E.",
                "S=0 gives E=0; E=0 and R'!=0 give S=0.",
                "Here g=kappa*c^2 and p=0; radius and density derivatives belong to the same history.",
                "(5b)",
            ),
            "eq-actual-dust-controls": (
                "Stalled candidate: R=1, rho=3, p=0, c=kappa=1, Lambda=0, A=1.",
                "Constraint, first integral, and conservation hold, but S=1.",
                "Separate Einstein dust: R=1, rho=2, Lambda=1 solves all equations but does not expand.",
                "The stalled candidate is a logical diagnostic, not a source solution.",
                "(5c)",
            ),
        },
        "Lemaitre1927": {
            "eq-calibration-magnitude-shift": (
                "M'=M+DeltaM; lambda=10^(-DeltaM/5)>0.",
                "S'=S; r'_i=lambda*r_i; u'_i=u_i.",
                "K'_u=K_u/lambda.",
                "For lambda>0, DeltaM=-5*log_10(lambda) realizes this scale.",
                "The actual finite selection remains 42 objects with positive assigned distances.",
            ),
            "eq-calibration-weight-transport": (
                "e_i(K)=u_i-K*r_i; e'_i(K/lambda)=e_i(K).",
                "sum_S w_i*e'_i(K/lambda)^2=sum_S w_i*e_i(K)^2.",
                "w_i=1/sqrt(1+r_i^2); w'_i=1/sqrt(1+(lambda*r_i)^2).",
                "If w'_i=g*w_i for all i in S and g>0, then K'_w=K_w/lambda.",
                "The loss identity retains the old weights; the weighted-mean conclusion uses recomputed source weights and the stated common-factor hypothesis.",
            ),
            "eq-calibration-scale-control": (
                "lambda=5/9; r=(3/4,12/5); r'=(5/12,4/3); u=(500,1000).",
                "w=(4/5,5/13); w'=(12/13,3/5); no common factor g exists.",
                "K_w=17000/33; K'_w=69000/77; K_w/lambda=10200/11.",
                "K'_w!=K_w/lambda.",
                "sum_S w'_i*e'_i(K_w/lambda)=-480/13; sum_S w'_i*e'_i(K'_w)=0.",
                "For the separate exact data u_i=500*r_i: K_w=500 and K'_w=900=K_w/lambda.",
                "Both controls retain positive distances and the same first-order solar reflex of 100 km/s.",
            ),
            "eq-mean-photometry": (
                r"#C=43; 5194 in C; S=C\{5194}; 5195 in S; hence #S=42.",
                "d_i(pc)=10^(1+(m_i-M)/5); r_i(Mpc)=d_i/10^6>0.",
                "M=-15.2 gives log_10 d_i=0.2*m_i+4.04.",
                "P_i=V*[cos(delta_s)*cos(delta_i)*cos(alpha_i-alpha_s)+sin(delta_s)*sin(delta_i)].",
                "u_i=v_obs,i+P_i; solar_reflex_i=-P_i.",
                "V=300 km/s; alpha_s=315 degrees; delta_s=62 degrees.",
                "Angles are converted from degrees to radians before the solar-apex projection.",
            ),
            "eq-mean-estimators": (
                "w_i=1/sqrt(1+r_i^2); W=sum_S w_i>0.",
                "r_w=sum_S w_i*r_i/W; u_w=sum_S w_i*u_i/W.",
                "K_w=u_w/r_w=sum_S w_i*u_i/sum_S w_i*r_i.",
                "sum_S w_i*(u_i-K_w*r_i)=0.",
                "r_u=sum_S r_i/#S; u_u=sum_S u_i/#S; K_u=u_u/r_u.",
                "Replacing w_i by c*w_i, c>0, leaves both weighted means unchanged.",
                "Positive selected distances make the weighted and unweighted mean distances positive.",
            ),
            "eq-mean-report-control": (
                "|r-r_report|<=e_r; |u-u_report|<=e_u; 0<ell<=r.",
                "|u/r-K_report|<=[e_u+|K_report|*e_r+|u_report-K_report*r_report|]/ell.",
                "Weighted reports: (r_report,u_report,K_report)=(0.95,600,625); rounding term=6.25.",
                "Unweighted reports: (r_report,u_report,K_report)=(1.16,670,575); rounding term=3.",
                "The source adapter uses each actual positive mean distance for ell, retaining separate weighted and unweighted controls.",
            ),
            "eq-mean-loss-diagnostic": (
                "r=(3/4,4/3), v_obs=(600,1100), solar_reflex=(100,100).",
                "u=(500,1000), w=(4/5,3/5).",
                "K_LS=sum_i w_i*r_i*u_i/sum_i w_i*r_i^2.",
                "K_w=5000/7; K_LS=66000/91.",
                "L(K)=sum_i w_i*(u_i-K*r_i)^2.",
                "L(K_w)=50000/21; L(K_LS)=200000/91<L(K_w).",
                "The same two positive-distance observations have zero weighted mean residual at K_w.",
            ),
            "eq-field-system": (
                "3*R'^2/R^2+3/R^2=Lambda+kappa*rho.",
                "2*R''/R+R'^2/R^2+1/R^2=Lambda-kappa*p.",
                "Equations (2)-(3), p. 52. Length-valued proper time has c=1 here; the velocity conversion retains c explicitly.",
                "(2)",
            ),
            "eq-lemaitre-conservation": (
                "rho'+3*R'/R*(rho+p)=0.",
                "R'=deriv(R), R''=deriv(deriv(R)); density and pressure belong to that history.",
                "Constraint, conservation, and R'!=0 imply the pressure equation.",
                "Equation (4) follows from the field equations on a regular open positive-radius domain. A pointwise constraint alone cannot be differentiated as an identity.",
                "(2a)",
            ),
            "eq-expansion": (
                "beta=0; alpha=2*R0; Lambda=1/R0^2; R0>0.",
                "R(t)>R0 and R'(t)>0 for every finite t.",
                "R(t)->R0 as t->-infinity; R(t)->infinity as t->infinity.",
                "R0<R_emission<R_observation at ordered finite times.",
                "Selected-branch integration remains an input; constant mass alone does not select this solution. Equations (14)-(16), pp. 53-54; integral and limits, pp. 57-58.",
                "(4)",
            ),
            "eq-matter-radiation-scaling": (
                "kappa*(rho-3*p)=alpha/R^3; kappa*p=beta/R^4.",
                "kappa*rho=alpha/R^3+3*beta/R^4.",
                "R'^2/R^2=Lambda/3-1/R^2+alpha/(3*R^3)+beta/R^4.",
                "M=pi^2*R^3*(rho-3*p)=pi^2*alpha/kappa.",
                "E_rad=3*pi^2*beta/(kappa*R).",
                "Equations (6), (8)-(10), p. 53. The simply elliptic volume is pi^2*R^3; for beta>0, radius growth decreases radiation energy while matter mass stays constant.",
                "(4a)",
            ),
            "eq-actual-cosmic-controls": (
                "Vacuum R=cosh(t), rho=p=0, Lambda=3: R'(0)=0 but R''(0)=1.",
                "R_plus=cosh(t+1), R_minus=cosh(t-1): same R(0), opposite R'(0), different R(1).",
                "Kinematic R_a=1+t and R_b=1+t+t^2 share R'(0)/R(0)=1 but differ later.",
                "The vacuum examples realize equation (12), not the selected positive-mass branch. The kinematic pair is not claimed to solve the field equations. Radius-only ambiguity is not failure of determinism with complete initial data.",
                "(4b)",
            ),
        },
        "Mayer1949": {
            "eq-source-spin-records": (
                "Na-23: I=3/2 disagrees with the expected 5/2 spin.",
                "Mn-55: I=5/2 permits l=2 or l=3; orbital parity differs.",
                "Co-59: I=7/2, moment l=4, not expected l=3.",
                "Eu-153: I=5/2, moment l=3, not expected l=2.",
                "Nb-93: I=9/2, moment l=4 selects the higher-j g partner.",
                "Mo-95: reported I=1/2 is doubtful, not a confirmed exception.",
                "The six selected records include Na-23. They do not replace the global compiled-data interpretation, which remains an explicit input.",
            ),
            "eq-effective-spin-orbit": (
                "E(j)=E0+c[j(j+1)-l(l+1)-3/4]/2; B(j)=-E(j).",
                "For l>0: E_high=E0+c*l/2; E_low=E0-c*(l+1)/2.",
                "E_low-E_high=-c*(2*l+1)/2; E_high<E_low iff c<0.",
                "Fixed-orbital effective reconstruction, not a microscopic force or radial calculation performed in the original letter.",
            ),
            "eq-actual-shell-controls": (
                "c=-1 for l=3,4,5,6 gives gaps 7/2,9/2,11/2,13/2 without growing |c|.",
                "Actual f/g doublets with c=-4,-1 favor higher j but have decreasing gaps 14,9/2.",
                "A constructed 20-state core plus f/p doublets fills 28 states at mu=1 for f-coupling -1, but 26 for +1.",
                "These are interaction-derived finite controls, not empirical nuclear energies or a full radial-force solution.",
            ),
            "eq-complete-result": (
                "higher-j evidence + calculated closures + qualified isotope agreement",
                "+ spin-orbit account and isomerism interpretation,",
                "with stated exceptions, limited data, qualified ordering, paired filling, and expected different parity.",
                "CompleteScopedResult; declared main conclusion",
                "(7)",
            ),
        },
        "HaxelJensenSuess1949": {
            "eq-hjs-effective-pair": (
                "For l>0: E_high=E0+c*l/2; E_low=E0-c*(l+1)/2.",
                "E_completed<E_high<E_residual<=E_low implies c<0.",
                "The completed edge bounds every physical branch in the completed prefix; the residual edge bounds every remaining parent-group branch, including other orbitals.",
                "Both partners use the same effective interaction. This is a fixed-orbital reconstruction, not a microscopic Yukawa-force calculation in the letter.",
            ),
            "eq-hjs-actual-isolation": (
                "Reversed d: E0=4,c=1 gives E_high=5,E_low=5/2; 0<5<6 does not make 6 a residual lower bound.",
                "An eight-state core with d(E0=2,c=-1) and s energy 4 fills 14 states at mu=2.",
                "With d(E0=2,c=-1/10) and s energy 3/2, the same high-j capacity six instead gives occupation 16.",
                "Negative coupling does not exclude a competing orbital. These finite spectra are logical controls, not empirical nuclear energies.",
            ),
            "eq-scope": (
                "preferred anharmonic schematic potential + empirical success + detailed account deferred",
                "→ qualified shell-model explanation.",
                "Deferred detail does not assert or promise an exact many-body derivation.",
                "(5)",
            ),
        },
        "Bohm1952": {
            "eq-bohm-actual-stationary-wave": (
                "hbar=m=1; V(x)=x^2/2.",
                "A(x)=sqrt(1/sqrt(pi))*exp(-x^2/2); psi_t(x)=A(x)*exp(-i*t/2).",
                "i*d_t psi=-(1/2)*d_xx psi+V*psi; nu_t=N(0,1/2).",
                "v=Im(d_x psi/psi)=0; E=-d_t phase=1/2.",
                "Q=-A''/(2*A)=(1-x^2)/2; -V'-Q'=0.",
                "The same actual wave supplies the Born law, derivatives, guidance, energy, and quantum potential.",
                "At x=0, Q=1/2 is nonzero.",
                "This is a constructed control, not an extra calculation attributed to Bohm.",
            ),
            "eq-bohm-energy-origin": (
                "V_C(x)=V(x)+C; psi_C(t,x)=exp(-i*C*t)*psi_t(x).",
                "nu_C(t)=nu_t; v_C(t,x)=0; E_C(t)=E(t)+C.",
                "C=-1 gives E_C=-1/2 with normalized stationary rest.",
                "The shifted wave solves the actual shifted Schrodinger equation.",
                "This is the constant-potential freedom of the nonrelativistic fixed-particle model, not a claim about gravitational vacuum energy.",
            ),
            "eq-bohm-born-transport": (
                "For measurable events A: nu_t(A)=integral_A |psi_t(q)|^2 d lambda(q).",
                "nu_t=(Phi_s,t)_*nu_s; mu_t=(Phi_s,t)_*mu_s.",
                "mu_s=nu_s implies mu_t=nu_t, with normalized laws at both times.",
                "The initial wave is square-integrable and its Born law normalized; the later wave is a.e. strongly measurable.",
                "The flow map is a.e. measurable under both initial laws.",
                "The nonvacuous result also requires s!=t and an initial event with probability strictly between zero and one.",
            ),
            "eq-bohm-exact-transport-scope": (
                "With common transport and a measurable embedding Phi_s,t:",
                "mu_t=nu_t if and only if mu_s=nu_s.",
                "In the stationary control, nu_t=N(0,1/2), mu_t=N(1,1/2), and Phi_s,t=id.",
                "This excludes finite-time exact fine-grained equilibration in the selected flow.",
                "It does not rule out weak, asymptotic, or coarse-grained relaxation, modified dynamics, or Bohm's proposed chaotic macroscopic mechanism.",
                "Forward equivariance does not assume a global inverse through nodes.",
            ),
        },
        "DurrGoldsteinZanghi1992": {
            "eq-dgz-born-transport": (
                "For measurable events A: nu_t(A)=integral_A |psi_t(q)|^2 d lambda(q).",
                "nu_t=(Phi_s,t)_*nu_s; mu_t=(Phi_s,t)_*mu_s.",
                "mu_s=nu_s implies mu_t=nu_t, with normalized laws at both times.",
                "The initial wave is square-integrable and its Born law normalized; the later wave is a.e. strongly measurable.",
                "The flow map is a.e. measurable under both initial laws.",
                "The nonvacuous result also requires s!=t and an initial event with probability strictly between zero and one.",
            ),
            "eq-dgz-actual-gaussian-wave": (
                "hbar=2, m=1; V(x)=x^2/2.",
                "A_t(x)=sqrt(1/sqrt(2*pi))*exp(-(x-sin(t))^2/4).",
                "theta_t(x)=cos(t)*x/2-sin(t)*cos(t)/4-t/2; psi_t=A_t*exp(i*theta_t).",
                "2*i*d_t psi=-2*d_xx psi+V*psi; v=2*Im(d_x psi/psi)=cos(t).",
                "Phi_s,t(x)=x+sin(t)-sin(s); nu_t=N(sin(t),1).",
                "J=|psi|^2*v; d_t |psi|^2+d_x J=0.",
                "The wave, current, derivatives, and trajectory law are computed from the same functions.",
                "This is a constructed control, not an additional calculation attributed to the original paper's universal system.",
            ),
            "eq-dgz-stationarity-and-phase": (
                "nu_0=N(0,1), but nu_(pi/2)=N(1,1): equivariance is not stationarity.",
                "At t=0, psi and conjugate(psi) have the same Born law,",
                "but their actual guidance velocities are +1 and -1.",
                "The phase comparison is instantaneous; timewise conjugation is not asserted to solve the same forward Schrodinger evolution.",
                "A frozen ensemble has initial Born agreement but fails common transport and later agreement.",
            ),
            "eq-dgz-modular-record": (
                "mu_t=N(sin(t)+1,1); nu_t=N(sin(t),1); R(x)=x-floor(x).",
                "R_*mu_t=R_*nu_t, while mu_t!=nu_t.",
                "0 < (R_*nu_t)([0,1/4]) < 1.",
                "The record is measurable and genuinely random, not a constant readout.",
                "The two full laws follow the same actual guided flow.",
                "Selected record statistics do not reconstruct the full configuration law.",
            ),
            "eq-dgz-exact-transport-scope": (
                "With common transport and a measurable embedding Phi_s,t:",
                "mu_t=nu_t if and only if mu_s=nu_s.",
                "Only finite-time exact fine-grained equilibration is excluded.",
                "Weak, asymptotic, and coarse-grained relaxation are different questions; a global inverse through nodes is not assumed by forward equivariance.",
            ),
        },
        "AndersonLocalization1958": {
            "eq-anderson-defined-evolution": (
                "h_j(t)=sum_(k!=j) V_jk*a_k(t), with a summable row.",
                "a_j'(t)=-i*(E_j*a_j(t)+h_j(t)), t>=0; E_j real; hbar=1.",
                "a_j(0)=delta_(j,j0).",
                "The derivative belongs to the actual amplitude, not an independent readout.",
                "At t=0 the derivative is taken within the future-time domain.",
            ),
            "eq-anderson-probability-flow": (
                "P_j(t)=|a_j(t)|^2; P_j'(t)=2*Im(conj(a_j(t))*h_j(t)).",
                "J_(j<-k)=2*Im(conj(a_j)*V_jk*a_k), for k!=j.",
                "V_jk=conj(V_kj) gives J_(j<-k)=-J_(k<-j).",
                "For finite site sets: sum_j P_j'(t)=0 and sum_j P_j(t)=1.",
                "Normalization is derived from actual evolution, Hermitian hopping, and the single-site initial datum.",
                "No infinite-sum derivative interchange or general infinite-site norm theorem is inferred.",
            ),
            "eq-anderson-evolution-controls": (
                "Frozen a=(1,0), H=[[0,1],[1,0]]: sum_j |a_j|^2=1.",
                "An assigned d=-i*H*a satisfies i*d=H*a, but d is not da/dt.",
                "One-way H=[[0,0],[1,0]], a=(1,-i*t): i*da/dt=H*a.",
                "Its total probability is 1+t^2, and H is not Hermitian.",
                "On one site with E=0 and V_jj=5+2*i, the off-diagonal action is zero.",
                "Including V_jj changes the source equation; its diagonal contribution is excluded.",
                "These are constructed dynamics controls, not realizations of Anderson's random-disorder localization.",
            ),
            "eq-anderson-spectral-pole": (
                "G(E,sigma)=1/(E+i*sigma-E_j-Sigma(sigma)); E-E_j-Re Sigma(0)=0.",
                "p=lim_(sigma->0+) i*sigma*G(E,sigma).",
                "Im Sigma(sigma)=-sigma*X(sigma); X(sigma)->X0, with 0<=X0<infinity.",
                "The imaginary-part limiting reduction gives p=1/(1+X0), hence 0<p<=1.",
                "The reduction is asymptotic, not an exact finite-broadening identity.",
                "The Green representation and pole extraction remain explicit calculation inputs.",
            ),
            "eq-anderson-transform-sign": (
                "Printed (86): s=sigma+i*E, so i*s=i*sigma-E.",
                "The right side of (88) instead uses i*sigma+E; these agree only at E=0.",
                "s=sigma-i*E gives the positive resolvent energy convention.",
                "The mismatch is recorded without silently repairing the original.",
                "The pole readout uses the right-hand resolvent convention of (88).",
            ),
            "eq-anderson-volume-control": (
                "p_N=1/(1+X_N); 0<=X_N; eventually X_N<=C, with 0<=C.",
                "If p_N->p_infinity, then 0<1/(1+C)<=p_infinity<=1.",
                "The uniform bound and tracked-weight limit are explicit inputs.",
                "Positive finite-volume weights alone do not establish positive infinite-volume persistence.",
            ),
            "eq-anderson-coherent-return": (
                "a_0(t)=(1+exp(-i*omega*t))/2; a_1(t)=(1-exp(-i*omega*t))/2.",
                "H=(omega/2)*[[1,-1],[-1,1]]; i*da/dt=H*a; sum_j |a_j(t)|^2=1.",
                "The two separated energies 0 and omega each have pole weight 1/2.",
                "|a_0(t)|^2=(1+cos(omega*t))/2.",
                "For omega>0, the actual time mean tends to 1/2; at omega=1, a_0((2n+1)*pi)=0.",
                "Adding decoupled sites gives an unbounded lattice with uniform two-site confinement.",
                "This is a constructed coherent control, not the full Anderson random lattice.",
            ),
            "eq-anderson-degenerate-energy": (
                "Pole weights group all modes with the same energy before squaring.",
                "At omega=0, two mode weights 1/2 combine into one pole weight 1.",
                "The mode-square sum is 1/2, but the actual return probability and its mean are 1.",
                "The finite spectral extraction is proved for grouped energies.",
                "A generic spectral-to-time-average theorem is not silently assumed.",
            ),
            "eq-anderson-vanishing-volume": (
                "N+1 normalized modes each have weight 1/(N+1); only one has energy zero.",
                "Its selected pole has p_N=1/(N+1)>0 at every finite N, but p_N->0.",
                "These weights are computed from actual overlaps and a finite spectral Green function.",
                "Finite positivity is not a uniform lower bound.",
            ),
        },
        "Hubble1929": {
            "eq-distance-scale-family": (
                "v_i=K*r_i+solar_i+epsilon_i, with epsilon_i the actual residual.",
                "r_i'=lambda*r_i; K'=K/lambda; lambda>0.",
                "K'*r_i'=K*r_i; v_i and solar_i are unchanged.",
                "(v_i-solar_i)-K'*r_i'=(v_i-solar_i)-K*r_i.",
                "sum_i w_i*epsilon_i'^2=sum_i w_i*epsilon_i^2 on any finite sample.",
                "K>0 and lambda!=1 imply K'!=K.",
                "No fitting algorithm or new group construction is inferred from this identity.",
            ),
            "eq-distance-calibration-anchor": (
                "r_ref!=0 and lambda*r_ref=r_ref imply lambda=1.",
                "r_ref>0 and |lambda*r_ref-r_ref|<=e_r imply |lambda-1|<=e_r/r_ref.",
                "With that same controlled anchor, 0<ell<=lambda and K>=0 imply",
                "|K/lambda-K|<=K*e_r/(ell*r_ref).",
                "The quantitative anchor bound is a sufficient conditional reconstruction, not Hubble's reported probable error.",
            ),
            "eq-distance-scale-control": (
                "r=(1,2), v=(700,1050), K=500.",
                "alpha_i=delta_i=0 and (X,Y,Z)=(100,0,0) give solar_i=100.",
                "epsilon=(100,-50); both residual magnitudes are at most 100.",
                "lambda=2 gives r'=(2,4), K'=250, with the same radial readouts and residuals.",
                "The counterexample changes the calibration assignment; it does not recompute the published observations.",
            ),
            "eq-hubble-observer-residual": (
                "v_s=X cos(alpha) cos(delta)+Y sin(alpha) cos(delta)+Z sin(delta).",
                "v=K*r+v_s+epsilon; u=v-v_s; D=K*r; w=u-D.",
                "The fitted equation gives epsilon=w and u=D+epsilon.",
                "the solar argument belongs to the selected fit.",
                "Zero residual recovers the printed equation, not a universal exact law.",
            ),
            "eq-hubble-solar-solutions": (
                "Individual: K=465 +/- 50; (X,Y,Z)=(-65,226,-195); (A,D_apex,V0)=(286,40,306).",
                "Grouped: K=513 +/- 60; (X,Y,Z)=(3,230,-133); (A,D_apex,V0)=(269,33,247).",
                "Adopted: K=500; (A,D_apex,V0)=(277,36,280).",
                "A and D_apex are in degrees; velocities are km/s; K is km/s/Mpc.",
                "These are separate reported solutions, not one common solar correction.",
            ),
            "eq-hubble-report-precision": (
                "Individual Cartesian squared norm: 93326; printed speed squared: 93636.",
                "Grouped Cartesian squared norm: 70598; printed speed squared: 61009.",
                "The printed central values are preserved without asserting joint exactness or silently repairing the discrepancy.",
                "No exact Cartesian-to-polar identification is assumed.",
            ),
            "eq-hubble-relative-motion": (
                "D>0; 0<=eta<1; |u|<=eta*D, with u=v-v_s.",
                "Then w=u-D<0 and (1-eta)*D<=|w|<=(1+eta)*D.",
                "NGC 404: v=-25, v_s=-65, hence u=40 km/s.",
                "Under these conditions its positive u gives 0<|w|<D, not D<|w|.",
                "The assigned distance and eta are explicit conditional inputs.",
                "Hubble gives no numerical eta and leaves the NGC 404 distance entry blank.",
            ),
            "eq-hubble-correction-controls": (
                "NGC 278 central readouts: (650-(-110))/500=1.52 Mpc; adding the reflex gives the wrong distance.",
                "Constructed NGC 404 distance effect D=40: u=40 and w=0, despite v=-25.",
                "Constructed D=400: eta=1/10, u=40, w=-360; the relative bound holds without |w|>D.",
                "These distance effects are diagnostic assignments, not determinations of NGC 404's physical distance.",
            ),
            "eq-hubble-observer-change": (
                "Consistent projected observer change: v'=v-b and v_s'=v_s-b, with D fixed.",
                "Therefore u'=u and w'=w; relative smallness is unchanged.",
                "Changing v alone is not a consistent observer change.",
                "The independent client uses a different sky direction, solar vector, distance scale, and observer shift.",
            ),
        },
        "Onsager1931": {
            "eq-onsager-actual-correlation": (
                "C_ij(0,t) = integral a_i(x) a_j(Phi_0(t,x)) dmu_0(x).",
                "mu_0 is normalized and stationary; the centered observables are square-integrable.",
                "R Phi_0(t,x) = Phi_0(-t,Rx); R_*mu_0 = mu_0; a_i(Rx) = a_i(x).",
                "With reversal-fixed zero field, C_ij(0,t) = C_ji(0,t).",
                "the two displayed cross-correlation functions are these actual integrals, not independent readouts.",
                "Microscopic realization is an explicit input; heat regression is not inferred from symmetry.",
            ),
            "eq-onsager-actual-lag-window": (
                "0<delta<1; 0<tau_micro; tau_micro<=delta*tau; tau<=delta*T.",
                "Hence 0<tau and tau_micro<tau<T.",
                "the formula lag equals the selected physical clock.",
                "A chosen relative tolerance does not by itself justify regression.",
            ),
            "eq-onsager-dissipation-functionals": (
                "T(x)>0; L(x)R(x)=R(x)L(x)=I; L(x)^T=L(x) implies R(x)^T=R(x).",
                "B(J,K)=integral_V J(x)^T R(x) K(x)/T(x) dV; Phi(J)=B(J,J)/2.",
                "s(J)=integral_V J dot grad(1/T) dV.",
                "Ssystem(J)=integral_V -div(J)/T dV; Sboundary(J)=integral_boundary J_n/T dA.",
                "Green input: Ssystem(J)+Sboundary(J)=s(J) for every admissible flow.",
                "differentiability, integrability, and the continuum integral representations remain explicit inputs.",
            ),
            "eq-onsager-variation-gap": (
                "T and R are fixed throughout variation; F(J)=s(J)-Phi(J).",
                "B(u,v)=B(v,u); constitutive flow J_* satisfies s(v)=B(v,J_*) for every v.",
                "F(J_*+v)=F(J_*)-Phi(v).",
                "Phi(v)>=0 for all v gives a maximum; Phi(v)>0 for every nonzero v gives uniqueness.",
                "the desired maximum is not a variational-calculation input.",
            ),
            "eq-onsager-physical-versus-trial": (
                "At the physical flow: s(J_*)=2*Phi(J_*); this is not an identity in arbitrary trial J.",
                "Constructed control: T=2, R=[[2,1],[1,2]], X=(4,5), J_*=(1,2).",
                "s(J_*)=7; Phi(J_*)=7/2; s(2J_*)=14; Phi(2J_*)=14.",
                "F(J_*)=7/2 > F(2J_*)=0, while Phi(2J_*)>Phi(J_*).",
                "substituting s=2*Phi before variation changes the extremum.",
                "Maximizing F does not maximize unconstrained entropy supply.",
            ),
            "eq-onsager-dissipation-boundaries": (
                "Nonsymmetric control: T=1, R=[[1,1],[-1,1]], X=(1,-1), J_*=(1,0).",
                "Phi(x,y)=(x^2+y^2)/2 is strictly positive away from zero; s(x,y)=x-y.",
                "Its constitutive flow is not a maximum: F(1,-1)=1 > F(1,0)=1/2.",
                "Semidefinite control: Phi(x,y)=x^2/2, s(x,y)=x; (1,0) and (1,1) are distinct maxima.",
                "A resistance tensor and its transpose have the same quadratic dissipation but can give different forces.",
                "The semidefinite case tests nonnegativity alone, not the full invertible-conductivity setup.",
                "These finite matrices are controls, not fitted crystals.",
            ),
            "eq-onsager-temperature-weight": (
                "Keeping R, X and J_*=(1,2) fixed while changing T from 2 to 4:",
                "Phi changes from 7/2 to 7/4; s changes from 7 to 7/2.",
                "the same constitutive flow does not fix temperature-independent numerical functionals.",
            ),
            "eq-onsager-stationary-constraints": (
                "div(J_*)=div(J)=0; F(J)=Sboundary(J)-Phi(J).",
                "Power constraints: Sboundary(J_*)=2*Phi(J_*) and Sboundary(J)=2*Phi(J).",
                "F(J)<=F(J_*) then gives Sboundary(J)<=Sboundary(J_*).",
                "The obstacle trial also satisfies J dot n_obstacle=0, using the same frozen T and R functional.",
                "Stationarity alone does not replace the trial power constraint.",
            ),
            "eq-onsager-prescribed-flux": (
                "Prescribe the full normal-flux profile: J_n=J_*n=g almost everywhere on the boundary.",
                "With both flows stationary, Sboundary(J)=Sboundary(J_*), so Phi(J_*)<=Phi(J).",
                "integral_boundary g dA=0 is only compatibility, not equality of boundary profiles.",
                "The p. 424 compatibility integral is unnumbered; equation (6.7) prescribes J_n.",
            ),
        },
        "Casimir1945": {
            "eq-casimir-actual-correlation": (
                "C_ij(H,t) = integral a_i(H,x) a_j(H,Phi_H(t,x)) dmu_H(x).",
                "mu_H is normalized and stationary; the centered observables are square-integrable.",
                "R Phi_H(t,x) = Phi_-H(-t,Rx); R_*mu_H = mu_-H.",
                "a_i(-H,Rx) = epsilon_i a_i(H,x), with epsilon_i in {+1,-1}.",
                "Change variables by x -> R Phi_H(t,x):",
                "C_ij(H,t) = epsilon_i epsilon_j C_ji(-H,t).",
                "evolution and state reversal are invertible, with both reversal maps involutive.",
                "The ensemble realization is supplied; the correlation identity is derived.",
            ),
            "eq-casimir-actual-lag-window": (
                "0<delta<1; 0<tau_micro; tau_micro<=delta*tau; tau<=delta*T.",
                "Hence 0<tau and tau_micro<tau<T.",
                "the same numeric clock is used by the moment equation.",
                "A chosen relative tolerance does not by itself justify regression.",
            ),
            "eq-casimir-gaussian-oscillator": (
                "mu = N(0,1) x N(0,1); E(q,p)=(q^2+p^2)/2.",
                "q(t)=q_0 cos(t)+p_0 sin(t); p(t)=-q_0 sin(t)+p_0 cos(t).",
                "q'=p; p'=-q; E is conserved; q is even and p is odd under reversal.",
                "C(t)=[[cos(t),-sin(t)],[sin(t),cos(t)]].",
                "C_qq'(0)=0, but C_qp'(0)=-1.",
                "[C_qq(pi)-C_qq(0)]/pi=-2/pi; [C_qq(2*pi)-C_qq(0)]/(2*pi)=0.",
                "This reversible equilibrium has no global exponential relaxation.",
                "That does not rule out a separately controlled intermediate-time approximation.",
                "These are constructed controls, not additional computations attributed to Casimir.",
            ),
            "eq-casimir-regression-residual": (
                "r_ij(H,tau)=C_ji(H,tau)-C_ji(H,0)-tau*k*L_ij(H).",
                "tau*k*[L_ij(H)-epsilon_i epsilon_j L_ji(-H)]",
                "= epsilon_i epsilon_j r_ji(-H,tau)-r_ij(H,tau).",
                "For tau!=0 and k!=0, zero residuals at both fields give exact reciprocity.",
                "If |r_ij(H,tau)|<=E_f and |r_ji(-H,tau)|<=E_b, then",
                "|L_ij(H)-epsilon_i epsilon_j L_ji(-H)|<=(E_f+E_b)/|tau*k|.",
                "finite-lag moment equations are explicit inputs, not an instantaneous derivative or a proof of conditional regression.",
            ),
            "eq-casimir-controlled-error": (
                "At lag 1, let L_ij=C_ji(1)-C_ji(0).",
                "Set Lhat_01=L_01+eta and leave every other coefficient unchanged.",
                "For every eta>0: r_01=-eta, r_10=0, and Lhat_01+Lhat_10=eta!=0.",
                "small residuals constrain coefficient estimates but do not establish exact equality.",
                "This is not a microscopic violation of exact reciprocity.",
            ),
            "eq-casimir-field-control": (
                "Phi_H(t)=Phi(H*t); R=id; epsilon_0=epsilon_1=+1; reverseField(H)=-H.",
                "C_01(H,t)=C_10(-H,t), but C_01(1,pi/2)=-1 and C_10(1,pi/2)=1.",
                "this is a reversal-odd rotation-parameter control, not a fitted Hall conductor.",
            ),
        },
        "Stanley1968": {
            "eq-stanley-functional-comparison": (
                "F_n(T) -> F_infinity(T) for admitted noncritical T.",
                "D_n(t)=g[F_n,Tc_n](Tc_n+t); D_infinity(t)=g[F_infinity,Tc_infinity](Tc_infinity+t).",
                "A3 compares lim_(n->infinity) lim_(t->0) D_n(t) with lim_(t->0) D_infinity(t).",
                "Tc_n need not equal Tc_infinity; the critical approach is chosen explicitly.",
                "The original argument establishes neither equality nor inequality.",
            ),
            "eq-stanley-functional-transport": (
                "Extra compatibility: D_n(t) -> D_infinity(t) as n->infinity, eventually along the selected critical approach.",
                "If the spherical critical index exists, this condition realizes it as the component-first, critical-second limit of the same diagnostic family.",
                "Without this condition, applying g after the free-energy limit is not identified with taking the limit of g[F_n].",
            ),
            "eq-stanley-critical-potential": (
                "Constructed control: a_n=1/(n+1); t=T-1>0.",
                "F_a(T)=-(4/3)a t^(3/2)-(16/21)t^(7/4).",
                "C_a(T)=-T F_a''(T)=T[a t^(-1/2)+t^(-1/4)]>0 for a>=0.",
                "A_a(t)=-t C_a'(1+t)/C_a(1+t).",
                "A_a(t)=(2a+t^(1/4))/(4(a+t^(1/4)))-t/(1+t).",
            ),
            "eq-stanley-actual-critical-limits": (
                "On 1<=T<=2: |F_(a_n)(T)-F_0(T)|<=4a_n/3 ->0.",
                "F_(a_n)(1)=F_0(1)=0.",
                "lim_(n->infinity) lim_(t->0+) A_(a_n)(t)=1/2.",
                "lim_(t->0+) lim_(n->infinity) A_(a_n)(t)=lim_(t->0+) A_0(t)=1/4.",
                "Along t=a_n^4, A_(a_n)(t)->3/8.",
            ),
            "eq-stanley-derivative-transport-control": (
                "r_n=n+1; H_n(T)=-T^2-cos(r_n(T-2))/r_n^2; H_infinity(T)=-T^2.",
                "C_n(T)=-T H_n''(T)=T[2-cos(r_n(T-2))]>0 for T>0.",
                "|H_n(T)-H_infinity(T)|<=1/r_n^2; |H_n'(T)-H_infinity'(T)|<=1/r_n.",
                "C_n(2)=2 for every n; C_infinity(2)=4.",
                "Uniform free-energy and entropy convergence therefore do not supply specific-heat transport.",
            ),
        },
        "EvansColeman1994": {
            "eq-similarity": (
                "n>0, C>0, c_s^2=1/3, xi=r/[C(-t)^n], rho=Omega(xi)/(4*pi*r^2), alpha=n*r*N(xi)/t.",
                "Phi_lambda(t,r)=(lambda^(1/n)*t,lambda*r): pullback g=lambda^2*g, pullback T=T.",
                "actual profile functions; local density uses Omega(xi), not its exterior limit; homothety is derived from the ansatz",
                "(3)",
            ),
            "eq-actual-reduced-system": (
                "x=xi, A=a, U=a*U^r, W=sqrt(1+U^2); primes denote d/dx.",
                "-x*(A*Omega*W)' + N*Omega*U + x*(N*Omega*U)'",
                "+ (Omega/3)*[-x*(A*W)' + 3*N*U + x*(N*U)'] = 0.",
                "-(4/3)*x*(A^2*Omega*W*U)' + (4/3)*[N*A*Omega*U^2 + x*(N*A*Omega*U^2)']",
                "+ (4/3)*[A*Omega*W^2*(N+x*N') - N*Omega*U^2*x*A']",
                "+ (N*A/3)*[x*Omega'-2*Omega] = 0.",
                "x*A'/A+(A^2-1)/2=A^2*Omega*(4*W^2/3-1/3).",
                "1+x*N'/N-(A^2-1)/2=A^2*Omega*(4*U^2/3+1/3).",
                "all four profiles are C1 for x>0; these equations are reconstructed from the printed PDEs, not printed ODEs in the Letter",
            ),
            "eq-calibrated-similarity-geometry": (
                "a(x)->a_inf, Omega(x)->Omega_inf as x->infinity; q_inf=(1-a_inf^(-2))/2.",
                "|n-1.1485|<=delta_n, |a_inf-1.07|<=delta_a,",
                "|q_inf-0.0596|<=delta_q, |Omega_inf-0.00956|<=delta_Omega.",
                "All budgets are nonnegative; delta_n<0.1485 and delta_a<0.07 imply n>1 and a_inf>1.",
                "nonflatness follows from the actual calibrated tail and the necessary flat radial-metric condition; the rounded labels are not simultaneous exact identities",
            ),
            "evans-construction-scope": (
                "Setup contains only the positive parameter domain, selected-index binding, radiation gamma, and a necessary radial-tail condition for asymptotic flatness.",
                "The supplied calculation contains the actual reduced equations, their analytic correspondence to the PDEs, three field-regularity conditions, exterior limits, and calibration budgets.",
                "The checked deduction gives the selected profile's radiation field equations and an admissible index.",
                "Admissibility is existence of a regular boundary-value solution, not uniqueness or equality to a printed decimal.",
                "The Letter does not supply certified calibration budgets or a proof of the reconstruction's analytic equivalence.",
            ),
            "evans-calibrated-geometry-countermodel": (
                "A kinematic profile with n=23/20, C=3, a=16/15, U^r=0, Omega=239/25000, N=-1 satisfies the geometry contract with budgets delta_n=1/500, delta_a=1/250, delta_q=1/1000, delta_Omega=1/100000.",
                "Its mass ratio is exactly 31/512, calculated from its metric, and its index differs from 1.1485.",
                "Yet it fails the radial Einstein constraint.",
                "Calibrated geometry therefore does not certify dynamics.",
                "This is a constructed field-consistency model, not the original numerical solution.",
            ),
            "eq-actual-center-regularity": (
                "r=sqrt(sum_i x_i^2), g_ij=delta_ij+(a^2-1)*x_i*x_j/r^2, U^i=U^r*x_i/r.",
                "For every t0<0: C2 lapse and Cartesian metric, C1 density and spatial velocity near (t0,0), matched to the actual profile for t<0 and r>0.",
                "At the center: alpha>0, rho>=0, g_ij=delta_ij, U^i=0.",
                "actual neighborhood extensions, not a scalar regularity residual; no uniform bound as t0 approaches zero",
                "(3a)",
            ),
            "eq-actual-boundary-regularity": (
                "For every r0>0: C2 radial metric and lapse, C1 density and coordinate U^r through (t,r)=(0,r0).",
                "The extension matches the selected profile on the t<0, r>0 side; a>0, alpha>0, rho>=0 at the boundary.",
                "the singular point (0,0) is excluded; no field-equation solution beyond the boundary is asserted",
                "(3b)",
            ),
            "eq-actual-sonic-regularity": (
                "n>0, C>0, a(1)>0, Omega(1)>0, N(1)<0; all four profiles are C1 at xi=1.",
                "V=a*U^r/sqrt(1+(a*U^r)^2), c_s=sqrt(1/3).",
                "N(1)*(V(1)-c_s)=a(1)*(1-V(1)*c_s).",
                "smoothness and acoustic alignment are separate; fluid principal-symbol identification is now derived, while smooth crossing and the nonlinear eigenvalue calculation remain unproved",
                "(3c)",
            ),
            "eq-fluid-principal-jacobians": (
                "U=a*U^r, W=sqrt(1+U^2), p=rho/3, h=rho+p.",
                "A=[[a*W,a*h*U/W],[4*a^2*W*U/3,a^2*h*(W+U^2/W)]].",
                "B=[[alpha*U,alpha*h],[alpha*a*(4*U^2/3+1/3),2*alpha*a*h*U]].",
                "P(s)=B-s*A; columns are density and orthonormal-velocity perturbations.",
                "Both matrices are computed from derivatives of the same printed fluid fluxes used by the PDE definitions.",
            ),
            "eq-acoustic-characteristics": (
                "detP(s)=a*h*((a*s*W-alpha*U)^2-(alpha*W-a*s*U)^2/3).",
                "s_minus=alpha*(U-c_s*W)/(a*(W-c_s*U)), s_plus=alpha*(U+c_s*W)/(a*(W+c_s*U)).",
                "For alpha>0, a>0, rho>0: detP(s)=0 iff s=s_minus or s=s_plus.",
                "detP(s)=0 iff there is deltaq!=0 with P(s)*deltaq=0.",
                "-alpha/a<s_minus<s_plus<alpha/a.",
                "Nonzero principal amplitudes and causal local characteristics do not establish global wave solutions.",
            ),
            "eq-selected-sonic-characteristic": (
                "There is a physical point on xi=1.",
                "At every t<0, r>0 with xi=1: s_star=n*r/t=s_minus, detP(s_star)=0, and a nonzero principal amplitude exists.",
                "The state is evaluated from the same selected profile used in construction.",
            ),
            "evans-acoustic-scope": (
                "This is a kernel-checked reconstruction of the frozen-metric fluid principal block, not a printed Jacobian calculation or the full gauge-coupled Einstein principal symbol.",
                "The pressure times volume-derivative term and separate pressure gradient are retained.",
                "The sonic-characteristic claim uses construction setup and calculation, not the local-attractor expectation or curvature/redshift premises.",
                "It does not prove smooth sonic crossing or select the nonlinear similarity eigenvalue.",
            ),
            "evans-acoustic-countermodels": (
                "At the physical rest state (alpha,a,rho,U)=(3,2,5,0), the outgoing characteristic is distinct from the incoming branch, and detP(c_s)=-200/9.",
                "Proper sound speed is not coordinate characteristic speed.",
                "At (1,1,0,0), every speed has zero determinant, but zero is neither acoustic root.",
                "Vacuum degeneracy is not interpreted as sound propagation.",
                "These are local fluid-state diagnostics, not critical Einstein-fluid solutions.",
            ),
            "eq-independent-acoustic-client": (
                "Independent moving state: (alpha,a,rho,U)=(4,3,6,3/4), W=5/4.",
                "A=[[15/4,72/5],[45/4,612/5]], B=[[3,32],[13,144]].",
                "detP(s)=297*s^2-360*s+16.",
                "0<s_minus<s_plus<alpha/a; both branches have nonzero principal amplitudes.",
                "Incoming/outgoing labels refer to the fluid frame; both modes here move outward in coordinates.",
            ),
            "evans-regularity-scope": (
                "C2 metric and C1 fluid regularity are explicit reconstruction conventions, not smoothness theorems proved in the Letter.",
                "The local construction result and complete conclusion retain all three conditions for the same selected profile.",
                "The former regularity residual fields and freely assignable regularity relations are removed.",
                "The main route also replaces dynamical labels and homothety residuals with actual equations and derived scaling; construction existence remains an explicit input.",
            ),
            "evans-local-expectation-scope": (
                "The source anticipates local asymptotic representation; the scope bridge has author-expectation status, not physical-principle status.",
                "The local result inherits that expectation.",
                "Finite comparison of selected fields does not require the scope bridge or a solved-profile certificate.",
                "The complete result retains the local interpretation separately from the numerical witnesses.",
            ),
            "eq-selected-local-field-limit": (
                "X_c=(a_c,U_c^r,4*pi*r^2*rho_c,t*alpha_c/(n*r)), X*=(a(xi),U^r(xi),Omega(xi),N(xi)).",
                "For every fixed xi>0: X_c(-tau,C*tau^n*xi) -> X*(xi) as tau->0+.",
                "The evolution is the selected family's actual critical-strength member; the profile, n, and C are those used in construction.",
                "all four fields in common polar coordinates and time normalization; tau=-t is coordinate time, not central proper time",
            ),
            "evans-local-field-scope": (
                "The former freely assignable local-representation predicate is removed.",
                "The checked consequence gives each rescaled field's profile limit and proves that the comparison paths approach (t,r)=(0,0) from t<0, r>0.",
                "Fixed-coordinate pointwise convergence is a disclosed reconstruction; the Letter supplies no uniform topology.",
                "No convergence of derivatives or convergence along every path is inferred.",
                "The separate only-critical continuation expectation uses this same field limit and additionally restricts the nearby parameter values that can possess it.",
            ),
            "evans-local-field-countermodel": (
                "The evolution a_c(t,r)=16/15+t^2, with the calibrated kinematic profile's other three fields, converges to that profile along every fixed positive similarity coordinate.",
                "At t=-1 its radial metric tends to 31/15, not one, as r tends to infinity; it also differs from the profile at (t,r)=(-1,1).",
                "Local convergence therefore supplies neither the necessary flat radial tail nor exact equality of the evolving fields with the profile.",
                "This is a field-consistency countermodel, not an Einstein-fluid solution.",
            ),
            "evans-comparison-not-dynamics": (
                "A kinematic profile with n=C=1, a=1, U^r=0, Omega=1, N=-1 has exact sampled metric agreement with the polynomially perturbed evolution.",
                "Yet its radial Einstein constraint at (t,r)=(-1,1) would require 0=1.",
                "The formal countermodel therefore rejects a dynamical-solution inference from the finite comparison.",
                "It is not an Einstein-fluid solution or original numerical data.",
            ),
            "evans-regularity-countermodels": (
                "The kinematic profile n=C=1, a=1, U^r=0, Omega=xi^2, N=-1/xi has lapse one and density 1/(4*pi*t^2).",
                "It is regular at every negative-time center, but its boundary density diverges and its radial Einstein constraint fails.",
                "A separate Omega=1 profile supplies a regular positive-radius boundary.",
                "A smooth acoustic-sonic profile with index two falls outside a 1/1000 budget about the reported index.",
                "These are field-consistency models, not original numerical data or claimed Einstein-fluid solutions.",
            ),
            "eq-intermediate": (
                "X=(a,U^r,4*pi*r^2*rho,t*alpha/(n*r)), X*=(a(xi),U^r(xi),Omega(xi),N(xi)).",
                "gap=|eta-eta_c|>0, K>0, beta>0, r1>0, |r1-K*gap^beta|<=delta1, delta1>=0.",
                "0<epsilon<1, r1/epsilon<epsilon*r0; samples S and observed set O are nonempty; Figure 4 selects O={radialMetric}.",
                "At every sample: t_i<0, r1/epsilon<r_i<epsilon*r0, |X_j-X*_j|<=delta_j for every measured j in O.",
                "A later point has t_later<0, r_later=r1>0, t_later>t_i for every sample, and |X_j-X*_j|>delta_j for some measured j in O.",
                "nonnegative comparison budgets; actual parameters rather than exact printed labels; finite evidence does not establish permanent nonconvergence",
                "(4)",
            ),
            "eq-critical-continuation": (
                "P(eta): for every xi>0, X_j(-tau,C*tau^n*xi)-X*_j(xi) -> 0 as tau->0+ for all four observables.",
                "Separate expectation: 0<Delta<eta_c, P(eta_c), and |eta-eta_c|<Delta implies [P(eta) implies eta=eta_c].",
                "Nonzero gap inside this neighborhood plus that expectation implies not P(eta).",
                "fixed-coordinate pointwise convergence; no uniform estimate or critical-limit proof follows from finite samples",
                "(4a)",
            ),
            "evans-intermediate-scope": (
                "The finite comparison and its actual early/late witnesses are independent of the only-critical continuation expectation.",
                "The latter is an author expectation on a nonempty positive-parameter neighborhood, not a controlled numerical result.",
                "Eventual nonpersistence consumes that expectation separately.",
                "Full regularity and the Einstein-fluid evolution remain separate obligations.",
            ),
            "evans-metric-only-scope": (
                "Figure 4 plots the radial metric, not all four fields.",
                "The formal numerical contract therefore selects only that observable and does not infer the unplotted fluid values.",
                "The original paper does not certify the finite error budgets.",
                "Full four-field persistence is a separate claim about the similarity-ansatz variables, not a consequence of the metric plot.",
            ),
            "evans-unobserved-fluid": (
                "A further countermodel preserves every sampled metric value but doubles the density.",
                "Its scaled-density discrepancy is one at (t,r)=(-1,1), despite exact metric agreement.",
                "A metric plot alone does not determine the fluid comparison.",
            ),
            "evans-departure-location": (
                "The selected later mismatch occurs at the actual departure radius r1 used by the approximate fit, below every compared sample radius.",
                "This does not locate the first breakdown time or an exact horizon.",
                "A countermodel agrees at all samples and differs only beyond r0=100; its mismatch at r=101 cannot establish departure at r1=1/100.",
            ),
            "evans-intermediate-countermodels": (
                "The metric perturbations f(t)=(t+1)^2*(t+2)^2 and t^2*f(t) both vanish at t=-2 and t=-1 and are nonzero at t=-1/8.",
                "As t approaches zero, the first tends to four while the second tends to zero.",
                "Thus finite later departure can coexist with eventual return to the profile.",
                "A separate parameterized field family realizes only-critical persistence.",
                "These are field-consistency models, not Einstein-fluid solutions or original simulation data.",
            ),
            "eq-bound-central-clock": (
                "s=-t>0; rho_c(s)=lim_(r->0+) rho(-s,r), alpha_c(s)=lim_(r->0+) alpha(-s,r).",
                "tau=tau(s), d tau/ds=alpha_c(s)>0; s=s(tau) is a local inverse, and both clocks approach zero from above.",
                "tau(s)/s^n -> A_T>0, s^(2*n)*rho_c(s) -> A_rho>0.",
                "rho_readout(tau)=rho_c(s(tau)) implies tau^2*rho_readout(tau) -> A_T^2*A_rho.",
                "same selected profile and index; actual traces and inverse-clock substitution, not identification of coordinate time with proper time",
            ),
            "eq-bound-boundary-lapse": (
                "For every r>0: alpha_b(r)=lim_(s->0+) alpha(-s,r), using the selected profile's lapse.",
                "alpha_b(r)/r^(1-1/n) -> A_alpha>0 as r->0+; the readout index equals that profile's index.",
                "negative-time limit at fixed positive radius; no direct substitution t=0 into the singular polar formula",
            ),
            "evans-clock-field-scope": (
                "The main calculation now supplies actual central traces, a lapse-defined proper clock, its local inverse and power scaling, and coordinate-time density scaling.",
                "Lean derives the proper-time density limit by reparameterization.",
                "The singularity result retains all central-density, clock, boundary-lapse, and profile-index bindings.",
                "The radiation Ricci-square identity remains a separate supplied geometric calculation; its tensor is computed from actual metric derivatives and its central readout is explicitly bound. Photon propagation is now encoded through actual trajectories; critical continuation and photon-family existence remain open.",
            ),
            "evans-clock-field-countermodels": (
                "A kinematic profile with n=2, C=1, a=1, U^r=0, Omega=xi^2, N=-1/xi has alpha_c(s)=2s and rho_c(s)=1/(4*pi*s^4).",
                "Its proper clock is tau=s^2, giving rho_readout=1/(4*pi*tau^2); the identity clock fails the lapse derivative condition.",
                "A doubled density readout has its own inverse-square scaling but fails the same-field binding.",
                "A separate profile has boundary lapse one, while the scaling readout 2*r^(3/23) equals two at r=1 and cannot represent that boundary.",
                "These are clock and field consistency tests, not Einstein-fluid solutions or certificates of the radiation curvature identity.",
            ),
            "eq-bound-metric-curvature": (
                "g_00=-alpha^2, g_ij=delta_ij+((a^2-1)/r^2)*x_i*x_j; g_0i=0.",
                "g^00=-1/alpha^2, g^ij=delta_ij+(1/a^2-1)*x_i*x_j/r^2.",
                "The real metric two-jet uses first and second derivatives of these metric functions.",
                "K(t,r)=g^(mu rho)*g^(nu sigma)*R_(mu nu)*R_(rho sigma), evaluated at (t,r,0,0).",
                "K_readout(tau)=lim_(r->0+) K(-s(tau),r), with s(tau) the inverse proper clock.",
                "t<0, r>0; C2 metric, positive lapse and radial metric, and coherent inverse and mixed derivatives; the pointwise identity K=(256/3)*pi^2*rho^2 remains a supplied calculation",
            ),
            "evans-metric-curvature-countermodels": (
                "A regular flat metric has K=0 even with separately assigned density rho=1/(4*pi*t^2) and radiation pressure p=rho/3.",
                "Its proper clock is tau=-t.",
                "A fictitious scalar readout 16/(3*tau^4) has the same density, satisfies the abstract radiation formula, and diverges, but fails the actual geometric-curvature binding.",
                "Radiation matter alone does not establish the metric identity.",
                "These are kinematic countermodels, not solutions of the Einstein-fluid equations.",
            ),
            "eq-singularity": (
                "tau^2 rho(tau) -> A_T^2*A_rho>0,",
                "R_munu R^munu=(256/3)*pi^2*rho^2",
                "imply R_munu R^munu -> +infinity as tau->0+.",
                "alpha(r)/r^(1-1/n) -> A_alpha>0,",
                "n>1 from a separate calibration margin",
                "imply alpha(r) -> 0 as r->0+.",
                "calculation inputs and an open calibration obligation; no nakedness or measure-zero premise",
                "(5)",
            ),
            "evans-singularity-calibration": (
                "The actual index is compared with the reported 1.1485 using an explicit error budget.",
                "The original paper does not certify this calibration bound.",
                "The lapse amplitude is not fixed to one, and its exponent is not forced to be exactly 297/2297.",
                "The limit deduction consumes the density and lapse calculations and the calibration margin separately.",
            ),
            "evans-measure-scope": (
                "The nakedness suggestion remains an independent interpretation.",
                "The likely measure-zero critical set is represented by a chosen measurable space, an actual set of critical initial data, and a reference measure; nullity is assumed only as an author expectation.",
                "The paper does not specify that measure.",
                "A singleton parameter has zero Lebesgue measure but unit Dirac measure, so fine tuning does not establish measure-independent nullity.",
            ),
            "eq-observed-redshift": (
                "g=-alpha^2 dt^2+a^2 dr^2, u=(1/alpha,0), k=(E/alpha^2,E/(alpha*a)).",
                "g(u,u)=-1, g(k,k)=0, E=-k_t, nu=-g(u,k)=E/alpha.",
                "nu_rec/nu_emit = alpha_emit * F, F=(E_rec/E_emit)/alpha_rec.",
                "alpha_emit -> 0 and F -> B>0 imply nu_rec/nu_emit -> 0 and z=nu_emit/nu_rec-1 -> +infinity.",
                "positive endpoints; emitting lapse matched to the selected solution; transport and receiving-clock control are separate open obligations",
                "(5a)",
            ),
            "eq-actual-photon-transport": (
                "q(lambda)=(t(lambda),r(lambda)), 0<=lambda<=1; t'=E/alpha^2, r'=E/(alpha*a).",
                "p_t=-E, p_r=a^2*r'; p'_mu=(1/2)[partial_mu(-alpha^2)*(t')^2 + partial_mu(a^2)*(r')^2], mu=t,r.",
                "Both covector equations use derivatives of the actual continued metric along the trajectory.",
                "positive lapse, radial metric, radius and energy; C2 metric; affine parameter, not merely a null tangent",
            ),
            "eq-photon-continuation": (
                "The continued alpha and a match the selected profile for t<0,r>0.",
                "q(0)=(0,r_emit), r(1)=R>r_emit>0, with one fixed receiver radius R.",
                "Positive t' implies t(1)>0. C2 continuity and the actual boundary limit imply alpha(q(0))=alpha_b(r_emit).",
                "Endpoint lapse, radial metric and energy are evaluated from this same trajectory and metric.",
                "critical continuation and photon-family existence remain open; the precritical profile alone does not provide the future geometry",
            ),
            "evans-photon-controls": (
                "In the unit flat metric, q(lambda)=(lambda+lambda^2,1+lambda+lambda^2) with E=1+2*lambda has the correct outgoing null position derivatives, but p'_t=-2 contradicts zero covector force.",
                "It is a non-affine parameterization, not parallel-transported photon momentum.",
                "A different flat family q(lambda)=((1-r)*lambda,r+(1-r)*lambda), E=1-r reaches the fixed observer at R=1 and satisfies both transport equations.",
                "It receives at t=1-r>0 and cannot remain in the precritical patch.",
                "Correct propagation still does not imply matching a different selected lapse profile.",
                "These are geometric diagnostics, not critical Einstein-fluid solutions.",
            ),
            "evans-photon-scope": (
                "The redshift result now retains the selected metric continuation, actual affine photon propagation, and future reception.",
                "The original paper does not construct this continuation or photon family.",
                "The transfer-factor limit remains a separate explicit calculation input.",
                "Vanishing time derivatives of the metric along a propagated ray imply conserved coordinate energy; no stationarity is assumed in the general route.",
            ),
            "evans-photon-independent": (
                "Independent consumer: alpha=3, a=2, R=2, q(lambda)=((2/3)*(2-r_emit)*lambda,r_emit+(2-r_emit)*lambda), E=6*(2-r_emit).",
                "Actual propagation, boundary matching and future reception hold; the transfer amplitude is 1/3.",
                "Changing-clock consumer: alpha=t+1, a=1, q(lambda)=(sqrt(1+2*lambda)-1,1+lambda), E=sqrt(1+2*lambda).",
                "Both covector equations hold on 0<=lambda<=1. E(0)=1<sqrt(3)=E(1), while nu(0)=nu(1)=1.",
                "These are independent regular-domain transport models, not a construction of the critical radiation-fluid continuation.",
            ),
            "evans-observer-scope": (
                "The original paper does not calculate this sufficient transport condition.",
                "Coordinate photon energy is not assumed conserved, and the receiving lapse is not fixed to one.",
                "Endpoint nullness does not establish null-geodesic propagation between endpoints.",
                "The observed-redshift deduction uses lapse asymptotics, calibration, and transport, not curvature divergence, nakedness, or a measure-zero expectation.",
            ),
            "evans-observer-countermodels": (
                "With receiving lapse 3 and energy transfer 4/2, the transport amplitude is 2/3 and the measured redshift diverges.",
                "Unbounded energy gain can instead keep the frequency ratio equal to one despite a vanishing emitting lapse.",
                "Even conserved coordinate energy can leave that ratio equal to one when the receiving lapse vanishes too.",
                "These are endpoint consistency models, not claimed Einstein-fluid solutions or integrated photon trajectories.",
            ),
            "eq-mass-scaling": (
                "Reported fit labels: eta_c=1.018828234, K=3.27, beta=0.36.",
                "Reported minimum mass fraction approximately 0.001; observed mass range=100.",
                "Two discretization scales: 0.0033 and 0.001.",
                "No exact zero grid residual or measured out-of-range failure is imposed.",
                "Reported numerals are retained without making the physical parameters exact.",
                "(2)",
            ),
            "eq-evans-calibration": (
                "|eta*-eta_hat| <= delta_eta; |C-K_hat| <= delta_C; |beta-beta_hat| <= delta_beta.",
                "All calibration budgets are nonnegative and supplied explicitly.",
                "The mass curve is m(g)=M(eta*+g), centered at the actual physical threshold.",
                "The original paper does not certify these error budgets; a positive budget does not imply exact parameter equality.",
            ),
            "eq-evans-mass-limit": (
                "beta>0; choose one r>0 and B>=0 before varying 0<g<r.",
                "|m(g)-C |g|^beta| <= B |C |g|^beta| implies m(g)->0 as g->0+.",
                "Separately, every sufficiently small positive gap has an evolution with M=m(g)>0 and r_H=2M.",
                "Together these give arbitrarily small positive black-hole masses and no positive mass floor.",
                "This is conditional shared mass logic, not a consequence of finite fits or of the independent self-similar ODE construction.",
            ),
            "eq-evans-finite-fit": (
                "Synthetic diagnostic: m(g)=3.27 |g|^(9/25)+((g-1)(g-2))^2.",
                "Both grid readouts fit the power law exactly at g=1 and g=2.",
                "The curve is continuous but m(g)->4 as g->0+; the fit fails at g=3.",
                "Finite two-grid agreement therefore does not determine the threshold limit.",
                "These are constructed mass readouts, not the original measurements or Einstein-fluid solutions.",
            ),
            "eq-evans-polar-estimator": (
                "Enclosed mass on a finite polar slice: m(r)=r(1-a^(-2))/2.",
                "For r>0 and finite a>1, 2m(r)<r; the slice is outside the horizon.",
                "|m(r)-M_final| <= delta_M is a separate nonnegative estimator budget.",
                "Constructed example: r=1, a=2, m=3/8, M_final=1/2, delta_M=1/8.",
                "Finite horizon-avoiding evidence is not an exact apparent-horizon equation.",
            ),
            "eq-collapse-framework-client": (
                "Framework-only consumer: m(g)=2 |g|^(1/2) (1+g/(1+|g|)), C=2, beta=1/2, threshold=5.",
                "Its relative factor B=1 and radius r=2 suffice without exact power-law equality.",
                "Independent exterior readouts satisfy r_H=2M and 1-2M/r_H=0.",
                "Five audited public API uses test actual limits, positive masses, and a fixed-tolerance counterexample.",
                "No paper modules or production diagnostics are imported; these are algebraic exterior data, not Einstein-matter Cauchy evolutions or held-out-paper validation.",
            ),
        },
        "Choptuik1993": {
            "eq-vanishing-mass": (
                "For g=p-p*>0, m(g) is the mass readout of the selected family.",
                "gamma>0; choose r>0 and K>=0 before varying 0<g<r.",
                "|m(g)-C |g|^gamma| <= K |C |g|^gamma|.",
                "Then m(g)->0 as g->0+ and no positive eventual mass floor exists.",
                "This sufficient continuum-control premise is not certified by the finite numerical fit.",
            ),
            "eq-choptuik-physical-family": (
                "For every sufficiently small g>0, there are p,e,M with p=p*+g.",
                "evolution(f,p)=e; e forms a black hole; M=m(g)>0; r_H(e)=2M.",
                "With the derived limit, every epsilon>0 admits such an evolution with 0<M<epsilon.",
                "Curve calibration and physical-family continuation are explicit hypotheses, not consequences of an interpolation.",
            ),
            "eq-choptuik-finite-fit": (
                "For a finite set S of positive gaps, m_S(g)=|g|^(37/100)+product_{s in S}((g-s)/s)^2.",
                "At every sampled s, m_S(s)=s^(37/100), with zero residual.",
                "The curve is continuous and positive for g>0, but m_S(g)->1 as g->0+.",
                "S={1/100,1/50} supplies an inhabited two-point witness.",
                "This is a mass-readout diagnostic, not an Einstein-scalar solution.",
            ),
            "eq-choptuik-boundary-controls": (
                "m(g)=|g|^(37/100)+epsilon fits every positive gap with fixed absolute error epsilon>0, yet has a positive mass floor.",
                "A gap-dependent C(g)=1/|g|^(37/100) fits m=1 without a common relative bound.",
                "At gamma=0, an exact m=1 fit does not vanish; a zero curve vanishes without positive-mass objects.",
                "For the same curve M(p)=|p|^(37/100), shifting the threshold by any fixed d>0 gives limit d^(37/100), even when d is arbitrarily small.",
            ),
            "eq-choptuik-independent-client": (
                "Own-data client: m(g)=3 |g|^(2/5) (1+g/(2+|g|)), C=3, gamma=2/5.",
                "One common relative factor K=1 and radius r=2 suffice; m(g)>0 for g>0.",
                "Four public-API calls derive the zero limit, exclude a positive mass floor, produce small positive masses, and normalize the horizon.",
                "At p*=7 and p=8, M=4, r_H=8, fitted mass=3 and residual=1.",
                "This is independent paper-local API reuse, not a new collapse simulation or a validation of Choptuik's fitted exponent.",
            ),
            "eq-collapse-framework-client": (
                "Framework-only consumer: m(g)=2 |g|^(1/2) (1+g/(1+|g|)), C=2, beta=1/2, threshold=5.",
                "Its relative factor B=1 and radius r=2 suffice without exact power-law equality.",
                "Independent exterior readouts satisfy r_H=2M and 1-2M/r_H=0.",
                "Five audited public API uses test actual limits, positive masses, and a fixed-tolerance counterexample.",
                "No paper modules or production diagnostics are imported; these are algebraic exterior data, not Einstein-matter Cauchy evolutions or held-out-paper validation.",
            ),
            "eq-onset": (
                "Derived conditional mass limit + separately supported echoing + interpretation bridge",
                "=> the author's qualified infinitesimal-onset interpretation.",
                "Both equation (12) and equation (11) are predecessors.",
                "The selected-family deduction is not a proof of genericity or naked-singularity visibility.",
            ),
        },
        "MerminWagner1966": {
            "eq-mw-corrected-small-field": (
                "At fixed T>0, choose one radius r>0 and coefficient C>0 before varying h with 0<|h|<r.",
                "d=1: |m(h)|^3 T^2 < C^3 |h|; d=2: |m(h)| sqrt(T) sqrt(|log |h||) < C.",
                "Each bound implies m(h)->0 as h->0+; this limit is derived, not part of the infrared-calculation input.",
                "Equation (2) uses the author's erratum, PRL 17, 1307; uniformity across different temperatures is not asserted.",
            ),
            "eq-mw-actual-susceptibility": (
                "m_c(h)=sgn(h) sqrt(|h|)/(4(1+sqrt(|h|))); m_c(0)=0; |m_c(h)|<1/4.",
                "For h>0, chi_c(h)=m_c'(h)=1/(8 sqrt(h)(1+sqrt(h))^2).",
                "Both corrected bounds hold at T=1, with r=C=1; m_c(h)->0 while chi_c(h)->infinity.",
                "Susceptibility requires an actual derivative eventually near zero; this response is not a microscopic Heisenberg construction.",
            ),
            "eq-mw-response-boundaries": (
                "The ordered response is -1/4 for h<0, zero at h=0, and 1/4 for h>0.",
                "At T=0 both estimate forms hold but the positive-field limit is 1/4.",
                "The uncorrected extra-field form |h m(h)|^3 T^2 < C^3 |h| permits this nonzero limit at T=1.",
                "Allowing a different coefficient for every field does not supply one common two-dimensional bound.",
            ),
            "eq-mw-source-domain": (
                "In both exchange branches, the reported moment is HasSum_R |R|^2 |J(R)|; finite support alone cannot identify its value.",
                "The denominator estimate uses <=, retaining zero-mode equality. Ratio formulas (13)-(14) require omega>0, h!=0, and m(h)!=0.",
                "The corrected arctangent argument is sqrt(omega/|h m(h)|), not its reciprocal.",
                "Zero-exchange normalized spin-half readouts have m(h)>0 at positive h and m(h)->0; the positive-omega ratio formulas do not apply there.",
            ),
            "eq-mw-finite-mode-normalization": (
                "m_N=Re< S_z(K) >/N; doubleCommutatorMean=4D; commutatorMeanSquared=4N^2 m_N^2.",
                "With transverseSpinWeight=anticommutatorMean and D>0, the Bogoliubov inequality gives (1/2) transverseSpinWeight D >= N^2 k_B T m_N^2.",
                "These are readouts of the selected thermal operators; the complete finite spin-sum and integral calculations remain explicit inputs.",
            ),
            "eq-mw-independent-response": (
                "Fresh client: m(h)=h/(3(1+|h|)); |m(h)|<1/3; m(h)>0 for h>0.",
                "At T=3 both corrected estimates hold with r=C=1, and each library theorem independently derives m(h)->0.",
                "For h>0 the actual derivative is 1/(3(1+h)^2), tending to 1/3; divergent susceptibility is excluded.",
                "The client uses paper-local public lemmas without production diagnostic witnesses; no new framework or microscopic realization is claimed.",
            ),
            "eq-common-magnetic-limits": (
                "m_N(h) -> m_infinity(h) as N->infinity, eventually as h->0+.",
                "m_infinity(h) -> m_sp as h->0+.",
                "Both approach filters are nontrivial; the inner limit uses the same finite-volume magnetization.",
            ),
            "eq-two-phase-magnetic-control": (
                "Z(b)=exp(b)+exp(-b); p_+(b)=exp(b)/Z(b); p_-(b)=exp(-b)/Z(b).",
                "p_+(b)>0; p_-(b)>0; p_+(b)+p_-(b)=1; s(b)=p_+(b)-p_-(b).",
                "m_N(h)=s((N+1)h); m_N(0)=0.",
                "lim_(h->0+) lim_(N->infinity) m_N(h)=1; lim_(N->infinity) lim_(h->0+) m_N(h)=0.",
                "This two-phase control is not a short-range Heisenberg realization of the theorem's full hypotheses.",
            ),
            "eq-magnetic-order-certification": (
                "Noninteracting spin-half control: m_N(h)=m_infinity(h)=s(h/2)/2; m_sp=0.",
                "Both actual iterated limits equal 0.",
                "The source certifies volume before field, not the reverse; lack of certification does not imply noncommutation.",
            ),
            "eq-assigned-magnetic-limit-failure": (
                "Assigned readouts: m_N(h)=0 for all N,h, while m_infinity(h)=1 for all h.",
                "The finite-volume limit is 0, so this assignment does not realize the claimed thermodynamic limit.",
            ),
        },
        "LandauSuperfluidity1941": {
            "eq-landau-microscopic-operators": (
                "One whole-liquid wavefunction; p_ai=(hbar/i) partial_ai.",
                "rho(f)=sum_a m_a localization_a(f).",
                "j_i(f)=(1/2)sum_a[p_ai localization_a(f)+localization_a(f) p_ai].",
                "v_reg(R)=(1/2)[rho_reg(R)^(-1) j_reg(R)+j_reg(R) rho_reg(R)^(-1)].",
                "Both inverse identities and the delta, density, current, velocity, and inverse-curl limits are explicit inputs.",
                "The same wavefunction has the stated L2 inner product; no joint microscopic realization is constructed.",
            ),
            "eq-landau-equal-time-algebra": (
                "[rho(f),rho(g)]=0.",
                "[v_i(f),rho(g)]=(hbar/i)(integral f partial_i g) I.",
                "Omega_ik(f)=v_i(partial_k f)-v_k(partial_i f).",
                "[v_i(f),v_k(g)]=(hbar/i)(rho^(-1) curl v)_ik(f g).",
                "Inverse density is on the left of curl in this distributional input.",
                "The explicit mixed-derivative pairing identity gives [Omega_ik(f),rho(g)]=0.",
            ),
            "eq-landau-potential-sector": (
                "K=intersection_q ker Omega(q); normalized potential states satisfy norm(psi)=1 and psi in K.",
                "[Omega(q),F] is a weak limit of sums A_r Omega(q_r), with curl on the right.",
                "H is the actual strong limit of polynomials in the same density and velocity fields.",
                "U(t)psi=lim_N sum_(n=0)^N [(-i t/hbar)^n/n!] H^n psi is an explicit implementation input.",
                "Closed K and these limits give H K subset K; norm preservation gives normalized potential-motion conservation.",
                "Sector invariance alone does not supply a normalized potential state or an energy gap.",
            ),
            "eq-landau-spectral-state-domain": (
                "E_p and E_v belong to actual normalized stationary states of the whole liquid.",
                "Pure vortex states lie in K_perp; normalized pure-sector energy expectations are bounded below by E_p or E_v.",
                "The selected state domain is all normalized states, stationary eigenstates, or the union of the two pure sectors.",
                "For probe size integral |f|<=1, separation excludes uniformly small nonzero curl within that selected domain.",
                "The extra source inference from ground states and vorticity separation to E_p!=E_v remains an open input.",
                "Stationary and pure-sector readings are not silently strengthened to all quantum superpositions.",
            ),
            "eq-ordering": (
                "E_p<E_v is the separate physical supposition for helium.",
                "Delta=E_v-E_p>0 uses the actual sector-energy reference.",
                "No assigned Boolean or residual records whether the ordering was derived.",
            ),
            "eq-landau-operator-controls": (
                "With rho=diag(1,2), p exchanging the basis states, and j=(p rho+rho p)/2, the symmetrized v is not rho^(-1)j.",
                "With rho=diag(1,4), p=diag(2,1), and psi=(3/5,4/5), the same construction gives:",
                "<rho>=73/25, <j>=82/25, <v>=34/25, while <j>/<rho>=82/73.",
                "With H=diag(0,1,1), Omega=diag(0,16,-9), and psi=(0,3/5,4/5): norm(psi)=1 and H psi=psi.",
                "Here <Omega>=0 but Omega psi!=0.",
                "These normalized finite controls are not a representation of the source liquid's local commutator algebra.",
            ),
            "eq-landau-spectral-controls": (
                "H=diag(2,0), Omega=diag(0,1): both actual sector minima exist and are unequal, but E_p>E_v.",
                "H=0, Omega=diag(0,1): normalized pure sectors are conserved and vorticity-separated, but their energies coincide.",
                "H=0, Omega=I: commutation and conservation hold, with a normalized stationary state, but no normalized potential state.",
                "H=diag(0,1), Omega=diag(0,1): stationary vortex states have curl norm 1.",
                "Normalized psi_a=((1-a^2)/(1+a^2),2a/(1+a^2)) nevertheless has arbitrarily small nonzero curl as a->0+.",
                "For 0<a<1 this superposition is not stationary; the separate three-state client has energies 5,5,11 and gap 6.",
            ),
            "eq-landau-free-energy-entropy": (
                "F_ex(T)=-E_ph(T)/3-k T N_rot(T); E_ex(T)=E_ph(T)+E_rot(T).",
                "s=-d_T F_ex; C_v=d_T E_ex; E_ex=F_ex+T s.",
                "As T->0+: s/T^3->4alpha/3; C_v/T^3->4alpha; f_n/T^4->4alpha/(3c^2).",
                "For every nonnegative integer m, N_rot(T)/T^m->0 as T->0+.",
                "B_v(T)=T s(T)^2[1-f_n(T)]/[C_v(T)f_n(T)]->c^2/3.",
                "These fixed-parameter excitation functions are not a complete density-dependent liquid free energy.",
            ),
            "eq-landau-thermodynamic-conventions": (
                "F(rho,T): specific Helmholtz free energy; s=-d_T F; E=F+T s; p=rho^2 d_rho F.",
                "C_v=(d_T E)_rho; A_T=(d_rho p)_T; p_T=(d_T p)_rho; s_rho=(d_rho s)_T.",
                "Take rho_n,rho_s,T,s,C_v,A_T>0; rho=rho_n+rho_s.",
                "A_s=A_T-p_T s_rho T/C_v; C_p=C_v-T s_rho p_T/A_T; A_s C_v=A_T C_p.",
                "B_v=T s^2 rho_s/(C_v rho_n); B_p=T s^2 rho_s/(C_p rho_n).",
                "When C_p>0, A_s B_p=A_T B_v.",
                "The printed equation (9) does not specify these held-variable conventions.",
            ),
            "eq-hydrodynamics": (
                "Let r=delta rho and theta=delta T; rho=rho_n+rho_s.",
                "J=rho_n V_n+rho_s V_s; delta p=A_T r+p_T theta; delta s=s_rho r+(C_v/T)theta.",
                "u r=J; u J=delta p; u V_s=delta p/rho-s theta.",
                "u(rho delta s+s r)=rho s V_n.",
                "k>0, u>0, (r,theta)!=(0,0); each perturbation has profile cos[k(x-u t)].",
                "For nonzero k, these balances are equivalent to four actual linearized differential equations.",
                "Positive common amplitude rescaling preserves the speed and balances, with arbitrarily small density, temperature, and velocity fields.",
            ),
            "eq-landau-coupled-sound": (
                "z=u^2; (z-A_T)(z-B_v)+z p_T s_rho T/C_v=0.",
                "Equivalently, z^2-(A_s+B_v)z+A_T B_v=0.",
                "For r_1!=0: u_1^2-A_T=e_1=p_T theta_1/r_1.",
                "For theta_2!=0: u_2^2-B_v=-e_2=-u_2^2 s_rho r_2 T/(C_v theta_2).",
                "The computed errors satisfy |e_i|<=epsilon_i, with epsilon_i>=0.",
                "If epsilon_1+epsilon_2<A_T-B_v, the positive modes obey u_2<u_1.",
                "The decoupled coefficients are controlled estimates, not exact speeds when mixing is nonzero.",
                "The computed coupling corrections are unchanged by nonzero amplitude rescaling; small waves do not imply weak thermal mixing.",
            ),
            "eq-landau-actual-sound-limits": (
                "As T->0+, matching the same excitation entropy, heat, and normal response gives B_v->c^2/3.",
                "With actual modes, A_T->c^2 and |e_1|,|e_2|->0 imply u_1->c and u_2->c/sqrt(3).",
                "As T->T_lambda-: rho_s->0 and K(T)=T s^2/(C_v rho_n)->finite K_0 imply B_v->0.",
                "With actual modes and |e_2|->0, second sound tends to zero.",
                "A finite K_0 is a sufficient condition, not a necessary one.",
                "The lambda assumptions do not certify dilute-gas validity at the transition.",
            ),
            "eq-landau-sound-family-controls": (
                "F=4 log(rho)-T^4/64; rho=4; s=T^3/16; C_v=3T^3/16; A_T=4; p_T=s_rho=0.",
                "With rho_n=T^4/16 and 0<T<sqrt(8): u_1=2 and u_2^2=(4/3)(1-T^4/64).",
                "At T=2: rho_n=1, rho_s=3, u_1=2, u_2=1.",
                "Second sound tends to 2/sqrt(3) at T->0+ and to zero below the diagnostic endpoint sqrt(8).",
                "Replacing rho_n by T^2/4 keeps the same state and both speeds at T=2, but gives u_2->0 at T->0+.",
                "The totalized formula value at T=0 is not its right limit or a physical propagating state.",
                "These are diagnostic reference-unit models, not fitted helium data or a measured lambda temperature.",
            ),
            "eq-landau-coupling-and-lambda-controls": (
                "For F=(1+T)log(rho)-T^2/2 at rho=T=1: rho_n=1/3, rho_s=2/3, s=C_v=1.",
                "A_T=2, A_s=3, C_p=3/2, B_v=2; the actual coupled modes have u_1=2 and u_2=1.",
                "Thus one potential does not identify held-variable conventions or make the decoupled estimates exact.",
                "For F=4log(rho)-Tlog(T)-T+T^2/2, take rho=1 and rho_n=T near T=1 from below.",
                "Then s=log(T)-T+2, C_v=1-T, rho_s=1-T, and K=s^2/(1-T).",
                "Actual modes exist in that neighborhood; rho_s->0 while u_2->1.",
                "Vanishing superfluid density alone therefore does not prove a zero second-sound limit.",
            ),
            "eq-landau-viscous-wave-controls": (
                "R_eta=partial_t J+partial_x(delta p)-eta_L partial_x^2(v_n).",
                "For V_n the normal-velocity amplitude: R_eta=R_0+eta_L k^2 V_n cos[k(x-u t)].",
                "The leading-family density mode at T=2, eta_L=k=1 has R_eta(0,0)=1/2.",
                "At k=0 the profile is constant and does not enforce the propagation balances.",
                "An independent client uses F=9log(rho)-T^4/32, rho=28, and rho_n=T^4/4.",
                "Its speeds at T=2 are 3 and 2; eta_L=3 and k=2 give R_eta(0,0)=9/7.",
                "Neither ideal wave solves its positive-viscosity momentum equation at all spacetime points.",
            ),
            "eq-landau-excitation-response": (
                "sigma=1 (Bose), 0 (Boltzmann), or -1 (Fermi); beta=1/(kT)>0; D>0.",
                "n_sigma(E)=[exp(beta E)-sigma]^(-1); w_sigma(p)=n_sigma(E(p))(1+sigma n_sigma(E(p))).",
                "j_i(v)=integral p_i n_sigma(E(p)-p_j v) dmu/D.",
                "M=integral p^2 w_sigma dmu>0; K_ij=integral p_i p_j w_sigma dmu=delta_ij M/3.",
                "Actual integral differentiation and isotropy give d_v j_i(0)=delta_ij beta M/(3D).",
                "Positive mode energies and integrability are explicit inputs; this is a zero-chemical-potential excitation component.",
            ),
            "eq-landau-thermal-families": (
                "Fix positive k,c,Delta,m_r,hbar,rho and integer g>0; take T>0.",
                "C=(2 pi hbar)^3; theta=Delta/k; alpha=pi^2 k^4/(30 hbar^3 c^3 rho).",
                "A=g(2 pi m_r k)^(3/2)/(C rho).",
                "E_ph(T)=alpha T^4; N_rot(T)=A T^(3/2) exp(-theta/T).",
                "E_rot(T)=N_rot(T)[Delta+(3/2)kT].",
                "E_ph and E_rot are energies per unit mass; N_rot is number per unit mass.",
                "The original roton minimum is p=0; the three-dimensional integral evaluation is an explicit input.",
            ),
            "eq-landau-derived-heat": (
                "C_ph=d_T E_ph=4alpha T^3.",
                "C_rot=d_T E_rot=N_rot k[(theta/T)^2+3theta/T+15/4].",
                "d_T(E_ph+E_rot)=C_ph+C_rot.",
                "The printed p. 357 heat statement is proportional to T^4; the p. 358 phonon energy is proportional to T^4.",
                "For every U>0, no constant b>0 gives C_ph(T)=b T^4 for all 0<T<U.",
                "The two readings remain separate; this is not an author-approved erratum.",
            ),
            "eq-landau-normal-mass-fraction": (
                "M_ph=integral p^2 w_Bose d^3p; M_rot=g integral p^2 n_Boltzmann d^3p.",
                "Imported radial moment identities: beta M_ph=(4/c^2) integral epsilon_ph(p)n_Bose(p) d^3p.",
                "beta M_rot=3m_r g integral n_Boltzmann(p) d^3p.",
                "rho_n=d_v j_x(0); rho_n/rho=(4/3) E_ph/c^2+m_r N_rot.",
                "Both branches use D=C, with roton multiplicity g in its measure; division by rho occurs only in per-mass quantities.",
                "The selected liquid, temperature, spectrum, density, and actual current are the same on both sides.",
            ),
            "eq-landau-statistics-error": (
                "q=exp(-Delta/(kT)); 0<q<1; delta(q)=q(2+q)/(1-q)^2.",
                "For sigma in {1,0,-1}: b(p)=exp(-epsilon_rot(p)/(kT))<=q; w_sigma=b/(1-sigma b)^2.",
                "|w_sigma-b|<=delta(q)b.",
                "Given quantum response integrability, differentiation, and isotropy: |f_sigma-f_classical|<=delta(q)m_r N_rot.",
                "If delta(q)<=epsilon and 0<epsilon<1, the same bound holds with epsilon.",
                "This controls the statistics correction only, not interactions or lambda-point extrapolation.",
            ),
            "eq-landau-thermal-boundary-controls": (
                "k=1, c=3, Delta=8, m_r=4, hbar=rho=g=1, T=1/4: delta(q)<=1/100.",
                "A cubic phonon energy has a quadratic heat derivative, even when kT<Delta.",
                "A single-level Boltzmann population exp(-Delta/(kT)) lacks the three-dimensional T^(3/2) prefactor.",
                "For the same gap at T=4 and p=(4,0,0), epsilon_rot=10: kT<Delta, but the Bose response error exceeds 1%.",
                "This last ideal-model control does not represent physical helium II at 4 K.",
                "The full thermal family with vessel Omega=1 and gas Omega=0 does not establish rotating-wall equilibrium.",
            ),
            "eq-landau-current-laws": (
                "rho=rho_n+rho_s; sigma=rho s; rho_n>0; rho_s>0; T>0; s>0.",
                "j(v_n,v_s)=rho_n v_n+rho_s v_s; j_S(v_n,v_s)=sigma v_n.",
                "J_thermal=T j_S; J_energy_linear=mu j+J_thermal.",
                "These are first-order velocity families at the selected thermodynamic state, not full nonlinear energy currents.",
            ),
            "eq-landau-current-frames": (
                "v_bar=j/rho; q_relative=T(j_S-sigma v_bar).",
                "For a frame boost b: j'=j-rho b; j_S'=j_S-sigma b.",
                "q_relative is unchanged by the boost, while J_thermal generally changes.",
                "When j=0: q_relative=J_thermal=T j_S.",
            ),
            "eq-landau-small-counterflow": (
                "For every B>0 choose v_n=B rho_s/(2rho), v_s=-B rho_n/(2rho).",
                "Then j=0; 0<v_n<B; |v_s|<B; j_S>0; J_thermal>0.",
                "This is a constitutive comparison within any small speed window, not a solved hydrodynamic boundary-value problem.",
            ),
            "eq-landau-rotating-response": (
                "G>0; L=G(rho_n Omega_n+rho_s Omega_s); I_full=G rho.",
                "If Omega_n=Omega_wall>0 and Omega_s=0, then I_carried=L/Omega_wall=G rho_n.",
                "Thus I_carried/I_full=rho_n/rho<1; d_Omega[G rho_n Omega]=G rho_n.",
                "The zero-temperature and lambda-point fractions use their own positive total densities.",
                "Rotating-vessel statistics do not imply a nonzero axial heat flux.",
            ),
            "eq-landau-thermal-controls": (
                "rho_n=1; rho_s=3; s=1/2; T=2; v_n=3; v_s=-1.",
                "These data give j=0, j_S=6, and J_thermal=q_relative=12.",
                "With v_n=0 and v_s=1 instead: j=3; j_S=0; J_thermal=0; q_relative=-3.",
                "Heatless transport in the aperture frame is not heatless transport in every frame.",
            ),
            "eq-landau-phonon-partition": (
                "Six phonon modes: p=+/-e_i; E(p)=(log 3)|p|; beta=1; V=1.",
                "The Bose occupation is 1/2, and d_(v_j) j_i(0)=(3/2) delta_ij.",
                "For N=100 unit-mass atoms: rho=100; rho_n=3/2; rho_s=197/2.",
                "No subset A of these atoms has |A|=rho_n V/m=3/2.",
                "In contrast, rho_n=1 and rho_s=3 admit an arithmetic partition of four atoms.",
                "These tests neither construct microscopic helium nor prove the author's full nonliteral interpretation from density arithmetic.",
            ),
        },
        "FeynmanTwoFluid1954": {
            "eq-shared-excitation-reuse": (
                "Feynman: sigma=1; D=m_He(2 pi)^3; the original number-current normalization is unchanged.",
                "Landau: D=(2 pi hbar)^3; mass response is divided by rho only for the normal mass fraction.",
                "Independent six-mode client: p=+/-2e_i, E=log 3, beta=1, D=3.",
                "n=1/2; n(1+n)=3/4; M=18; d_v j_i(0)=2 delta_ij.",
                "An occupation-only weight gives 4/3, not the actual diagonal derivative 2.",
                "These are component reuse tests, not a microscopic realization of either liquid.",
            ),
            "eq-bose-printed-and-response": (
                "n(p)=[exp(beta E(p))-1]^(-1); C=(2 pi)^3.",
                "rho_printed=beta/(3m C) integral p^2 n(p)^2 dmu.",
                "rho_response=beta/(3m C) integral p^2 n(p)(1+n(p)) dmu.",
            ),
            "eq-bose-current-tensor": (
                "j_i(v)=integral p_i [exp(beta(E(p)-p_j v))-1]^(-1) dmu/(m C).",
                "K_ij=integral p_i p_j n(p)(1+n(p)) dmu.",
                "Isotropy: K_ij=delta_ij integral p^2 n(p)(1+n(p)) dmu/3.",
                "Then d_v j_i(0)=beta K_ij/(m C)=delta_ij rho_response.",
            ),
            "eq-bose-density-difference": (
                "rho_response-rho_printed=beta integral p^2 n(p) dmu/(3m C).",
                "If integral p^2 n(p) dmu>0, then rho_response>rho_printed.",
                "The literal printed coefficient cannot be the same diagonal current derivative.",
            ),
            "eq-bose-six-mode-controls": (
                "Six modes: p=+/-e_1,+/-e_2,+/-e_3; beta=m=1; E=log 2; n=1.",
                "Counting measure gives rho_printed=2/C and rho_response=4/C.",
                "Independent client: p=+/-2e_i; beta=1; m=2; rho_printed=4/C; rho_response=8/C.",
                "These finite excitation gases are not microscopic continuum helium models.",
            ),
        },
        "Wetterich1993": {
            "eq-inverse": (
                "A = Gamma^(2) + R; G A = I; A G = I.",
                "A is invertible; Ring.inverse A = G.",
            ),
            "eq-connected-flow": (
                "Supplied fixed-field calculation: partial_t Gamma = (1/2) Tr[G partial_t R].",
                "Inverse identities then give partial_t Gamma = (1/2) Tr[(Ring.inverse A) partial_t R].",
            ),
            "eq-quadratic-flow-control": (
                "m>=0; R(t)=exp(t); A(t)=m+exp(t).",
                "W_t(J)=J^2/[2 A(t)]-log(A(t))/2; J=A(t) phi.",
                "Gamma_t(phi)=m phi^2/2+log(A(t))/2.",
                "d_J W=J/A; d_J^2 W=1/A; d_phi^2 Gamma=m.",
                "J phi-W_t(J)-R(t) phi^2/2=Gamma_t(phi).",
                "partial_t Gamma=(1/2) exp(t)/A(t).",
                "These controls do not construct the continuum functional integral or establish the endpoint route.",
            ),
            "eq-flow-domain-controls": (
                "Invertible-domain control: Gamma=phi^2/2; R=exp(t); G=1/(1+exp(t)).",
                "At t=0, partial_t Gamma=0 but the inverse-trace contribution is 1/4.",
                "False-propagator control: Gamma=0; R=exp(t); G=0.",
                "The connected trace equality holds, but G A is not I.",
                "Singular control: Gamma=0; R=0; G=0.",
                "The totalized inverse trace equality holds, but A=0 is not invertible.",
            ),
            "eq-endpoints": (
                "k->0: R_k->0 and Gamma_k->Gamma.",
                "k->infinity at fixed momentum: R_k->infinity and Gamma_k->S.",
                "At a sufficiently large finite cutoff Lambda, Gamma_Lambda is approximately S.",
                "Adequate finite-cutoff initial data and infrared convergence are separate inputs.",
                "The infinite-scale ultraviolet limit is not an exact equality at a finite cutoff.",
            ),
            "eq-regulator": (
                "x=q^2>0; k>0; a>0; beta>0.",
                "f_k(x)=exp[-a(x/k^2)^beta].",
                "P_(beta,a)(k,x)=x/[1-exp(-2a(x/k^2)^beta)].",
                "R_(beta,a,Z)(k,x)=Z(x)[P_(beta,a)(k,x)-x].",
            ),
            "eq-actual-preferred-regulator": (
                "beta=1; a=1/2; fixed k>0.",
                "lim_(x->0+) P_(1,1/2)(k,x)=k^2.",
                "lim_(x->0+) [P_(1,1/2)(k,x)-(k^2+x/2)]/x=0.",
                "lim_(k->0+) lim_(x->0+) P=0; lim_(x->0+) lim_(k->0+) P=0.",
                "The leading expression k^2+x/2 is not the exact finite-momentum inverse propagator.",
            ),
            "eq-actual-sharper-regulator": (
                "For every a>0 and beta>1:",
                "lim_(k->0+) lim_(x->0+) P_(beta,a)(k,x)=+infinity.",
                "lim_(x->0+) lim_(k->0+) P_(beta,a)(k,x)=0.",
                "If Z(x)->z0 with 0<z0<infinity, the two orders of R also give +infinity and 0.",
            ),
            "eq-actual-softer-regulator": (
                "For every a>0 and 0<beta<1, if Z(x)->z0 is finite:",
                "lim_(x->0+) R_(beta,a,Z)(k,x)=0 for k>0; lim_(k->infinity) lim_(x->0+) R=0.",
                "Singular control: beta=1/2, a=1/2, Z(x)=1/sqrt(x).",
                "Here R(k,x)>0 for k,x>0; lim_(x->0+) R(k,x)=k; lim_(k->infinity) lim_(x->0+) R=+infinity.",
                "The singular control has no finite zero-momentum wavefunction limit.",
            ),
            "eq-inverse-regulator-order-control": (
                "Vanishing-normalization control: beta=2; a=1/2; Z(x)=x.",
                "R(k,x)>0 for k,x>0; lim_(x->0+) R(k,x)=k^4.",
                "Both infrared iterated limits of R equal 0, while the two limits of P are +infinity and 0.",
            ),
            "eq-totalized-zero-momentum": (
                "Lean's totalized evaluation gives P_(1,1/2)(1,0)=0.",
                "The physical positive-side limit is lim_(x->0+) P_(1,1/2)(1,x)=1, not 0.",
            ),
        },
        "BondColeEfstathiouKaiser1991": {
            "eq-pre-step-survival-law": (
                "P is normalized; each F_j is measurable; F_0<b almost surely.",
                "S_before(n)={initial: F_j<b for every j<n}; Pi_n=(F_n)_*(P restricted to S_before(n)).",
                "Pi_n(A)=P(S_before(n) intersect {F_n in A}); Pi_n(Real)=P(S_before(n)).",
                "S_before(n+1)=S_before(n) intersect {F_n<b}.",
                "The killed law after step n is Pi_n restricted to (-infinity,b), not automatically a normalized probability law.",
            ),
            "eq-positive-resolution-history-density": (
                "For n>=1, H_n=(F_1,...,F_n)_*P; the fixed zero-resolution baseline is excluded from this density coordinate.",
                "If H_n=rho_n dF_1...dF_n with measurable rho_n, then",
                "Pi_n(A)=integral 1{F_1<b,...,F_(n-1)<b,F_n in A} rho_n dF_1...dF_n.",
                "This is the actual joint-law restriction in (3.10); no independent marginal product is substituted.",
                "An arbitrary finite-band history need not possess such a nondegenerate joint density.",
            ),
            "eq-continuous-survivor-conditioning": (
                "Under P, Z0,Z1 are independent N(0,1); F_a=a Z0+a^2 Z1 on 0<=a<=1.",
                "The resolution weight a is not cosmic time or the variance Lambda(a)=a^2+a^4.",
                "S={F_a<1 for every a in [0,1/2]} is measurable and P(S)>0; P_S=P[.|S] is normalized.",
                "The full past H contains all F_a with 0<=a<=1/2, not just a finite sample.",
                "F_1=-8 F_(1/4)+6 F_(1/2); full-past reconstruction is special to this two-band control.",
            ),
            "eq-positive-survivor-cohort-laws": (
                "C=F_(1/2); R=F_1-(12/5)C; under P, (C,R) has law N(0,5/16) times N(0,1/5).",
                "A_low={0<C<1/10,-1/2<R<-1/4}; A_high={0<C<1/10,2<R<3}.",
                "Both cohorts lie in S, are H-measurable, and have strictly positive P_S probability.",
                "Law(C|A_low)=Law(C|A_high)=N(0,5/16) conditioned on (0,1/10).",
                "These are equal actual conditional distributions, not equal means or values assigned at null histories.",
            ),
            "eq-opposite-survivor-crossing-outcomes": (
                "E={F_1>=1}; T={there exists a in [0,1] with F_a>=1}.",
                "On A_low, F_a<1 for every a in [0,1]; on A_high, F_1>1.",
                "P(E|A_low)=P(T|A_low)=0; P(E|A_high)=P(T|A_high)=1.",
                "Endpoint crossing E and ever-crossed T are not identified on the whole ensemble.",
                "Both indicators are integrable under P_S and measurable from the full observed past.",
            ),
            "eq-survivor-forecast-distinction": (
                "For Y=1_E and separately Y=1_T, E_PS[Y|H] and E_PS[Y|sigma(C)] are not equal almost surely.",
                "For Y=1_T, the two forecasts nevertheless have the same surviving-ensemble mean.",
                "A measurable k exists with E_PS[1_T|sigma(C)]=k(C) and 0<=k(C)<=1 almost surely.",
                "Thus a bounded current-averaged forecast exists without reproducing full-history prediction.",
                "This is not nonexistence of every one-time kernel or PDE.",
            ),
            "eq-continuous-count-realization": (
                "Finite readouts: N_i in Nat and N_i=nu_i((0,Lambda]) for i=up,down,first; latestField=F(Lambda).",
                "N_net=N_up-N_down; N_first is 0 or 1; N_first=0 iff N_up=0.",
                "A resolving mesh starts at 0, increases strictly, and equates each interval's actual up/down measure with its sampled transition flag.",
                "With F(0)<b and this resolving mesh, the continuous readouts inherit the sampled count contracts.",
                "Cubic control at shift 0: t_n=4n/5, n=0,...,5 gives (N_up,N_down,N_first)=(2,1,1) at Lambda=4.",
            ),
            "eq-actual-joint-gaussian-gradients": (
                "P is normalized; every finite collection of positive-resolution field values is jointly Gaussian.",
                "For Lambda>0: G=dF/dLambda almost surely; F~N(0,Lambda); mu>0; c>0.",
                "R=G-F/mu; R~N(0,Lambda/c^2) and R is independent of F.",
                "For every measurable q with q(F,G) in L1(P):",
                "E_P[q(F,G)|sigma(F)]=integral q(F,v) dN(F/mu,Lambda/c^2)(v) almost surely.",
                "This is an all-query conditional law, not an arbitrary conditional value on the null event F=b.",
            ),
            "eq-gaussian-rice-window-bridge": (
                "rho_Lambda is the density of N(0,Lambda); U(m,s2)=integral_(v>0) v dN(m,s2); D(m,s2)=integral_(v<=0) (-v) dN(m,s2).",
                "U(m,s2)-D(m,s2)=m; r_up=rho_Lambda(b) U(b/mu,Lambda/c^2); r_down=rho_Lambda(b) D(b/mu,Lambda/c^2).",
                "Explicit Gaussian crossing-window calculation: E_P[nu_i(A)]=integral_A r_i(Lambda) dLambda for every measurable A, i=up,down.",
                "The field, derivative, path regularity, probability law, and measurable random measures are the same throughout.",
                "A separate realized first intensity and selected continuity give r_first<=r_up at the selected variance.",
                "Gaussian laws alone do not discharge this crossing-window calculation.",
            ),
            "eq-gaussian-crossing-three-fourteen": (
                "phi is the N(0,1) density; Q(x)=N(0,1)([x,infinity)); erfc(x)=2 Q(sqrt(2)x).",
                "Lambda,mu,c>0; nu=b/sqrt(Lambda); lambda=c/mu; s=sqrt(Lambda)/c.",
                "Explicit half-moment calculation: D(m,s^2)=s phi(m/s)-m Q(m/s).",
                "r_down=phi(nu)/c [phi(lambda nu)-(lambda nu/2) erfc(lambda nu/sqrt(2))].",
                "r_net=phi(nu) nu/mu; r_up=r_net+r_down.",
                "These are the three (3.14) expressions under the stated Gaussian and integration inputs, not a closed formula for r_first.",
            ),
            "eq-gaussian-coherence-and-printed-sign": (
                "E_P[F^2]=Lambda; explicit derivative-interchange calculation: d E_P[F^2]/dLambda=2 E_P[FG].",
                "Hence E_P[FG]=1/2 and the positive regression scale is mu=2 Lambda.",
                "c^(-2)=E_P[G^2]/Lambda-(E_P[FG]/Lambda)^2.",
                "Literal (3.15a): mu_print^(-1)=-E_P[FG]/E_P[F^2]; printed residual DeltaG=G+F/mu_print.",
                "The literal minus/plus pair recovers the independent residual when mu_print^(-1)=-1/mu.",
                "The printed relation cannot simultaneously identify mu_print with the positive regression scale mu.",
            ),
            "eq-rotating-gaussian-gradient-control": (
                "Z0,Z1 are independent N(0,1); t>0; F_t=sqrt(t)[cos(t)Z0+sin(t)Z1].",
                "R_t=sqrt(t)[-sin(t)Z0+cos(t)Z1]; G_t=F_t/(2t)+R_t; F_0=0.",
                "F_t'=G_t; Var(F_t)=Var(R_t)=t; R_t is independent of F_t; Cov(F_t,G_t)=1/2.",
                "Every finite field vector is Gaussian; mu(t)=2t and c(t)=1.",
                "At t=1, Cov(F_1,G_1+F_1/2)=1, so this positive-scale printed residual is not independent of F_1.",
                "This is a constructed smooth Gaussian control, not a cosmological Fourier-window realization.",
            ),
            "eq-gaussian-barrier-density-version": (
                "p(x,v)=phi(x)phi(v); p_b(x,v)=2p(x,v) when x=b, and p(x,v) otherwise.",
                "Both are measurable nonnegative densities of the same normalized independent Gaussian joint law.",
                "The line x=b has joint Lebesgue measure zero.",
                "J(p,b)=integral_(v>0) v p(b,v) dv>0; J(p_b,b)=2 J(p,b)!=J(p,b).",
                "The modified density is not continuous at (b,0); equality of joint laws alone does not fix a barrier-slice flux.",
            ),
            "eq-sharp-k-conditioning-and-regulators": (
                "0<h<Lambda: A~N(0,Lambda-h), B~N(0,h), independent; F=A+B; V=B/h.",
                "Cov(F,V)=1; E[V|A]=0 while E[V|F]=F/Lambda almost surely; the conditional predictions differ.",
                "Var(V-F/Lambda)=1/h-1/Lambda -> infinity as h -> 0+.",
                "Q_b(t)=N(0,t)([b,infinity)); S_h=[P(up)-P(down)]/h=[Q_b(Lambda)-Q_b(Lambda-h)]/h.",
                "With the explicit Gaussian-tail derivative calculation: S_h -> rho_Lambda(b) b/(2 Lambda).",
                "The canonical current-conditioned velocity expression is rho_Lambda(b) b/Lambda, unequal to this limit for b>0.",
                "These exact two-time laws do not construct a consistent continuous Brownian path family or identify the two regulators.",
            ),
            "eq-reflected-gaussian-first-passage-rate": (
                "For all s near Lambda>0: F_s~N(0,s), C_s is the actual measurable ever-crossed event, and P is normalized.",
                "Actual first-hit path reflection identities hold P-almost surely; law preservation is a separate hypothesis.",
                "These nearby reflection hypotheses give P(C_s)=2 Q_b(s), not an assigned absorbed fraction.",
                "Explicit Gaussian-tail derivative calculation: Q_b'(Lambda)=rho_Lambda(b) b/(2 Lambda).",
                "Hence dP(C_Lambda)/dLambda=rho_Lambda(b) b/Lambda=sourceNetRate(Lambda,Lambda,b).",
                "This first-passage normalization does not identify the signed sampled-count limit with the absorbed-rate derivative.",
            ),
            "eq-actual-sampled-crossing-counts": (
                "u_n=1{F_n<b<=F_(n+1)}; d_n=1{F_(n+1)<b<=F_n}; N_up(n)=sum_(j<n) u_j; N_down(n)=sum_(j<n) d_j.",
                "I_n=1{exists j<=n: F_j>=b}; F_0<b.",
                "N_up(n)-N_down(n)=1{F_n>=b}; N_up(n)>=I_n>=N_up(n)-N_down(n).",
                "For m<=n: I_n-I_m<=N_up(n)-N_up(m).",
                "These are sampled counts; continuous crossing completeness is not assumed.",
            ),
            "eq-transverse-crossing-measures": (
                "U={t>0: F(t)=b and HasDerivAt F v t for some v>0}; D uses v<0.",
                "I={t in U: no s in U with s<t}.",
                "nu_up=count restricted to U; nu_down=count restricted to D; nu_first=count restricted to I.",
                "If tau is in I, nu_first=delta_tau; this nonzero point measure has no Lebesgue density.",
                "Smooth transverse regime: F(0)<b, continuous on t>=0, and every positive barrier root has nonzero derivative.",
            ),
            "eq-ensemble-crossing-intensity-bound": (
                "M_i(A)=E_P[nu_i(A)] for measurable random crossing measures.",
                "nu_first<=nu_up => M_first<=M_up on every measurable window.",
                "M_i=Lebesgue with measurable density r_i>=0 => r_first<=r_up almost everywhere.",
                "Continuity of both intensities at the selected variance gives the pointwise bound there.",
                "For normalized P: M_first(R)<=1. Finite ensemble rates use r_net=r_up-r_down.",
            ),
            "eq-repeated-crossing-ensemble": (
                "u~Uniform(0,1); F_u(t)=1+(t-u-1)(t-u-2)(t-u-3); b=1.",
                "Roots u+1,u+2,u+3 have slopes 2,-1,2; only u+1 is the first crossing.",
                "r_first=1_(1,2); r_down=1_(2,3); r_up=1_(1,2)+1_(3,4).",
                "At t=7/2: (r_first,r_up,r_down)=(0,1,0); at t=5/2: r_net=-1.",
                "Every path u>=0 retains the cumulative count bounds; this is a constructed control, not a cosmological Gaussian field.",
            ),
            "eq-crossing-limit-and-representative-scope": (
                "For u=0, samples t=0,5/2 see no crossing, but nu_first((0,5/2])=1.",
                "For u=0 at t=2: F_0(2)=b while N_up-N_down=0 with the endpoint included.",
                "Replacing r_first(7/2) by 2 leaves M_first unchanged but violates the selected pointwise bound.",
                "Up_n=n+c and Down_n=n both diverge; their regulated difference has limit c.",
                "The sharp-k singular limit needs a separate cancellation input; smooth transverse crossings do not construct it.",
            ),
            "eq-actual-surviving-path-law": (
                "C_t={omega: exists s in D with s<=t and F_s(omega)>=b}; S_t=C_t^c.",
                "mu_t(A)=P(S_t intersect {omega: F_t(omega) in A}).",
                "mu_t(R)=P(S_t); P(C_t)=1-P(S_t).",
                "P(C_t)=P(F_t>=b)+P(C_t and F_t<b).",
                "Measurable crossing event and current readout; P is a probability law.",
            ),
            "eq-law-preserving-first-hit-reflection": (
                "tau is the actual first hit of b; F_tau=b and F_s<b before tau.",
                "For a crossed path: F_s(R omega)=F_s(omega) up to tau, and 2b-F_s(omega) thereafter.",
                "Uncrossed paths are unchanged through t; these identities hold P-almost surely.",
                "R preserves P => P(C_t and F_t<b)=P(F_t>b).",
                "With F_t~N(0,Lambda), Lambda>0: P(C_t)=2 P(F_t>=b).",
            ),
            "eq-first-crossing-gaussian-comparison": (
                "Z0,Z1 independent N(0,1); observed indices n=0,1,2; barrier b=1.",
                "X=(0,Z0,Z0+Z1); Y=(0,Z0,sqrt(2) Z0).",
                "Law(X_n)=Law(Y_n)=N(0,n); both histories have nonvacuous Markov prediction.",
                "P(C_2^Y)=P(Y_2>=1)=P(X_2>=1)<P(C_2^X).",
                "2<Z0<3 and -4<Z1<-3 has positive probability: X crossed at 1 and returned below 1 at 2.",
            ),
            "eq-killed-density-and-diffusion": (
                "mu_Lambda=(Lebesgue restricted to F<b) with density p(Lambda,F).",
                "Integral_(F<b) p(Lambda,F) dF=P(S_Lambda); no normalization by P(S_Lambda).",
                "The same killed-law family is realized for Lambda in a neighborhood of the selected variance.",
                "HasDerivAt bindings retain actual partial_Lambda p and partial_F^2 p.",
                "partial_Lambda p=(1/2) partial_F^2 p and p(Lambda,b)=0 remain explicit calculation inputs.",
                "The killed law is not generally a probability law; the measure does not determine the density value at b.",
            ),
            "eq-three-nine": (
                "Positive reflection-derived differential mass abundance:",
                "A(M)=-(1/Omega) dOmega_v(M)/dlnM = (dlnLambda/dlnM)(Lambda/2)[partial Pi/partial F]_(F=-infinity)^(F=f_v)",
                "= -(1/sqrt(2 pi))(f_v/sqrt(Lambda)) exp[-f_v^2/(2 Lambda)] dlnLambda/dlnM.",
                "M>0; Omega>0; f_v>0; Lambda>0; dlnLambda/dlnM<0.",
            ),
            "eq-three-nine-printed": (
                "Literal final expression printed in (3.9):",
                "L(M)=-(1/sqrt(2 pi))(f_v^2/sqrt(Lambda)) exp[-f_v/(2 Lambda)] dlnLambda/dlnM.",
                "L(M) is recorded separately, not asserted equal to the positive abundance.",
            ),
            "eq-sharp-k-actual-density": (
                "V=Lambda>0; b=f_v>0; phi_V(x)=exp[-x^2/(2V)]/sqrt(2 pi V).",
                "H(b,V,x)=phi_V(x)-phi_V(2b-x).",
                "K(b,V,x)=H(b,V,x) for x<b; K(b,V,x)=0 for x>=b.",
                "K>=0; K(b,V,b)=0; partial_V K=(1/2) partial_x^2 K for x<b.",
                "H(b,V,2b-x)=-H(b,V,x); the unrestricted reflection extension is not a global nonnegative density.",
            ),
            "eq-sharp-k-survival-integral": (
                "Q_b(V)=N(0,V)([b,infinity)).",
                "Integral_(x<b) K(b,V,x) dx=1-2 Q_b(V).",
                "Density derivatives and this integral are computed from the same K, not independently assigned numbers.",
                "Identifying K with a path family's killed law remains a separate realization obligation.",
            ),
            "eq-sharp-k-one-sided-flux": (
                "D_-K(b,V,b)=-2b phi_V(b)/V<0; D_+K(b,V,b)=0.",
                "lim_(x->-infinity) partial_x H(b,V,x)=0.",
                "K is not two-sided differentiable at b; Lean's totalized deriv K(b) is zero.",
                "The physical boundary flux uses derivWithin K (-infinity,b] b, not that totalized two-sided derivative.",
            ),
            "eq-sharp-k-mass-chain": (
                "M>0; V(M)>0; ell=(M/V(M)) V'(M)<0; the variance slope is an actual derivative.",
                "C(M)=P{there exists r in [0,V(M)] with F_r>=b}.",
                "Use one normalized path law, actual Gaussian marginals, and law-preserving first-hit reflections at nearby variances.",
                "Explicit Gaussian calculus input: Q_b'(V)=phi_V(b) b/(2V).",
                "M C'(M)=ell b phi_V(b)<0; A(M)=-M C'(M)=-ell b phi_V(b)>0.",
                "A(M)=ell (V/2) D_-K(b,V,b).",
                "Only an explicit nearby identification Omega_v=Omega C, with Omega>0, transports these to halo mass.",
            ),
            "eq-three-nine-boundary-printed": (
                "Literal boundary expression printed in (3.9):",
                "B(M)=(dlnLambda/dlnM)(-Lambda/2)[partial Pi/partial F]_(F=-infinity)^(F=f_v).",
                "With the actual reflected derivative, B(M)=M C'(M)=-A(M), not positive abundance.",
                "The negative variance factor is preserved as printed, not silently changed in the transcription.",
            ),
            "eq-three-eight-printed": (
                "Literal (3.8) keeps an inner log-mass derivative and an additional variance slope:",
                "S(M)=1-C(M); L8(M)=-ell dS(M)/dlnM=-ell A(M).",
                "For a realized killed density, S is its surviving-density integral.",
                "The extra factor is not generally one; this expression is not silently identified with A(M).",
            ),
            "eq-sharp-k-nonunit-mass-control": (
                "Actual calibration: V(M)=M^(-2); at M=1, V=1, b=2, ell=-2.",
                "Let w=exp(-2)/sqrt(2 pi)>0.",
                "D_-K=-4w; positive boundary abundance A=4w; literal boundary expression B=-4w.",
                "The extra-slope expression is 8w; the literal final Gaussian expression is 8 exp(-1)/sqrt(2 pi).",
                "Neither literal expression equals A; the unit slope ell=-1 would hide the extra-slope error.",
            ),
            "eq-sharp-k-zero-variance": (
                "GaussianLaw(0,0)=Dirac(0), whereas gaussianPDFReal 0 0 is the zero function.",
                "The zero density defines the zero measure, not Dirac(0).",
                "The initial singular law must not be replaced by the positive-variance density formula at V=0.",
            ),
            "eq-actual-sharp-k-conditioning": (
                "H_s = sigma(F_r: r observed, r <= s).",
                "Delta F = F_t-F_s; Law(Delta F | H_s) = N(0,Lambda_t-Lambda_s) almost surely.",
                "E[q(F_t) | H_s] = integral q(F_s+x) dN(0,Lambda_t-Lambda_s)(x).",
                "Every measurable integrable query q; normalized initial law; Gaussian bands independent of the whole past.",
                "Finite band realizations do not supply continuous paths or an absorbing-barrier first-passage theorem.",
            ),
            "eq-actual-gaussian-filter-history": (
                "W(k,R)=exp(-k^2 R^2/2); R^2=-2 log(a); 0<a<=1; selected k^2=1,2.",
                "Z0,Z1 are independent N(0,1); F(a)=a Z0+a^2 Z1; Law(F(a))=N(0,a^2+a^4).",
                "F(1)=-8 F(1/4)+6 F(1/2).",
                "r=F(1)-(12/5)F(1/2)=-(1/5)Z0+(2/5)Z1; Var(r)=1/5.",
                "r is independent of F(1/2) but known from the observed past.",
                "This finite Gaussian-filter history is not Markov.",
            ),
            "eq-sharp-k-stochastic-closure": (
                "Z0,Z1,Z2 are independent N(0,1); S_n=sum_(j<n) Zj, n=0,1,2,3.",
                "The actual full-history process has nonvacuous Markov predictions.",
                "S_2(0,0,0)=S_2(0,0,1)=0; S_3(0,0,0)=0; S_3(0,0,1)=1.",
                "Markov prediction does not imply pointwise deterministic state closure.",
            ),
        },
        "Mori1965": {
            "eq-mori-markov-prediction": (
                "mu is a probability law; D is nonempty; X_t is measurable for t in D.",
                "H_t=sigma(X_s: s in D, s<=t); C_t=sigma(X_t).",
                "For every measurable g with g(X_u) in L1(mu), and t<=u in D:",
                "E_mu[g(X_u)|H_t]=E_mu[g(X_u)|C_t] almost surely.",
                "Nonvacuous prediction additionally requires an L2 observed query of strictly positive variance.",
            ),
            "eq-mori-position-not-markov": (
                "(q0,p0) has the unit independent Gaussian law; D=[0,infinity).",
                "q(0)=q0; q(pi/2)=p0; q(pi)=-q0.",
                "E[q(pi)|H_(pi/2)]=-q0; E[q(pi)|q(pi/2)]=0 almost surely.",
                "Var(q0)=1: position alone is not Markov; the full (q,p) state is Markov.",
                "q'(t)=p(t) does not close position alone.",
                "Complementary F(t)=p0 is Markov while the position memory kernel K(t)=1 does not decay.",
            ),
            "eq-mori-initial-law": (
                "Classical centered probability law mu: E[z]=0, Cov(z)=C, z in L2(mu).",
                "f(t)=U_perp(t)V; F(t,z)=f(t)^T z.",
                "E_mu[F(t)F(s)^T]=f(t)^T C f(s).",
                "Every joint force law is the pushforward of one initial z.",
            ),
            "eq-mori-linear-order-mean": (
                "m_j^(1)(t)=E_mu[F_j(t)]+beta sum_i B_i E_mu[A_i F_j(t)].",
                "Source orthogonality gives m_j^(1)(t)=0.",
                "This is a linear-order mean, not an exact nonequilibrium law or a typicality theorem.",
            ),
            "eq-mori-sampled-oscillator": (
                "q(t)=q0 cos(t)+p0 sin(t).",
                "q(0)=q0; q'(t)=p0-integral_0^t q(s) ds; F(t)=p0.",
                "Unit Gaussian preparation: E[F]=0, E[F^2]=1; F(t) and F(s) are not independent.",
                "Fixing (q0,p0) gives a Dirac joint force law.",
                "Four-phase law: same covariance, but P(F=0)=1/2 instead of 0.",
            ),
            "eq-rotating-abel-memory": (
                "M(t) = integral_0^t K(s) A(t-s) ds.",
                "The finite-memory equation requires integrability on [0,t].",
                "U(s) = exp(-i Omega s); C(t) = integral_0^t K(s) U(s) ds.",
                "Gamma = lim_{epsilon -> 0+} integral_0^infinity exp(-epsilon s) K(s) U(s) ds.",
                "The matrix order K(s) U(s) is retained; Gamma can be complex.",
                "For K(s)=exp(-s)/100 and Omega=1: Gamma=(1-i)/200, not 1/100.",
            ),
            "eq-rotating-memory-error": (
                "M(t)-Gamma A(t) = integral_0^t K(s)[A(t-s)-U(s)A(t)] ds + (C(t)-Gamma)A(t).",
                "For the scalar rotating channel: g(s)=U(-s)A(t-s), P'=K U, P(0)=0.",
                "||M(t)-Gamma A(t)|| <= endpointError ||A(0)|| + rate integratedError.",
                "Each bound is an explicit input on [0,t]; rate controls g', not Omega.",
            ),
            "eq-abel-cutoff-control": (
                "K(s)=1, Omega=1: Abel Gamma=-i != 0.",
                "C(2 pi n)=0 for every natural n.",
                "The Abel coefficient alone does not give C(t) -> Gamma.",
            ),
        },
        "Zwanzig1973": {
            "eq-conditional-bath-law": (
                "theta=kT > 0; K is positive definite; X0 is fixed.",
                "d=Y0-a(X0); H_b(Y0)=d^T K d/2.",
                "rho_X0(Y0)=Z_X0^(-1) exp[-H_b(Y0)/theta]; 0 < Z_X0 < infinity.",
                "E[d]=0; Cov(d)=theta K^(-1).",
                "Gaussian integration and these moments are explicit mathematical inputs.",
            ),
            "eq-bath-force-state-sufficiency": (
                "d has the unit independent Gaussian law; D=[0,infinity).",
                "U(t)=[[cos(t),sin(t)],[-sin(t),cos(t)]]; F(t)=-U(t)d.",
                "d=-U(-t)F(t): the full force has closed, nonvacuous Markov predictions.",
                "f(t)=F_1(t); f(0)=-d0; f(pi/2)=-d1; f(pi)=d0.",
                "E[f(pi)|H_(pi/2)]=d0; E[f(pi)|f(pi/2)]=0 almost surely.",
                "Var(d0)=1: the scalar force is not Markov.",
            ),
            "eq-markov-force-not-independent": (
                "The full force is Markov with stationary Gaussian finite-dimensional laws.",
                "F_1(2 pi)=F_1(0); Cov(F_1(0),F_1(2 pi))=1.",
                "These recurrent samples are not independent, despite full-force Markov prediction.",
                "No universal reduced-particle Markov classification or white-noise limit is inferred.",
            ),
            "eq-common-initial-bath-noise": (
                "F(t,Y0)=-K U(t)[Y0-a(X0)].",
                "Law(F(t_1),...,F(t_n)) is one joint pushforward, not a product of fresh draws.",
                "With the canonical Gaussian input and the source propagation identities:",
                "E[F(t)]=0; E[F(t)F(s)^T]=theta L(t-s).",
                "All finite joint laws are Gaussian and stationary; at least one force variance is positive.",
            ),
            "eq-bath-law-counterexamples": (
                "Unit Gaussian oscillator: Cov(F_1(t),F_1(s))=cos(t-s).",
                "Times 0 and pi/2 are independent; times 0 and pi are not.",
                "Center (2,0): correctly centered force mean 0; unshifted force mean -2.",
                "Noncanonical four-phase law: same stationary covariance, but P(F_1(0)=0)=1/2 and P(F_1(pi/4)=0)=0.",
                "Stationary two-point data alone do not give stationary joint laws.",
                "These are finite-dimensional laws, not a Markov or white-noise-limit theorem.",
            ),
            "eq-nonlinear-coupling-history": (
                "d(t)=Da(X(t)) X'(t)=d[a(X(t))]/dt, with differentiability assumed.",
                "Both the history and coupling are differentiable along [0,t]; the actual force-memory integral is integrable.",
                "M_X(t)=integral_0^t A(X(t)) W(X(t)) L(s) W(X(t-s))^T X'(t-s) ds.",
                "W=Da^T; the final gradient is evaluated at the past state.",
                "X'=V + A W F + M_X.",
                "Unit-kernel control, q=t and a(q)=q^2: velocity=1, bath memory at t=1 is 1, frozen-current-gradient memory is 2.",
                "For q=1-t at t=1: bath memory=-1, current coupling gradient=0, actual momentum force=0.",
            ),
            "eq-debye-primitive-memory": (
                "zeta(t)=(3 gamma^2/OmegaD) sinc(OmegaD t).",
                "P(t)=(3 gamma^2/OmegaD^2) Si(OmegaD t); Si(R)=integral_0^R sinc(u) du.",
                "Supplied Dirichlet limit: Si(R) -> pi/2 as R -> infinity.",
                "Therefore Gamma=3 pi gamma^2/(2 OmegaD^2), for OmegaD > 0.",
                "The original printed normalization is retained; no half-line absolute-integrability premise is used.",
            ),
            "eq-particle-two-error-budgets": (
                "v(t)=p(t)/m; q'=v; m > 0.",
                "The particle derivatives and the finite-memory integral have explicit existence conditions.",
                "p'=-U'(q)-M_discrete+eta; delta_bath=M_Debye-M_discrete.",
                "r_local=p'-(-U'(q)-Gamma v+eta)=delta_bath-(M_Debye-Gamma v).",
                "|r_local| <= bathError + endpointError |v(0)| + rate integratedError.",
                "The derivative-rate, primitive, and continuum-replacement budgets are explicit inputs.",
                "This is an equation residual along a supplied history, not global trajectory closeness or a white-noise law.",
                "Initial-time control: OmegaD=2, gamma=1, constant v=3; M(0)=0 but Gamma v=9 pi/8.",
            ),
        },
        "KaplanSavageWise1998": {
            "eq-stable-pds-amplitude": (
                "f(K,k) = 1/(K - i k) = M A/(4 pi); K = k cot(delta).",
                "|f(K1,k) - f(K2,k)| = |K1 - K2|/(|K1 - i k| |K2 - i k|).",
                "k >= k_min > 0 and |K1 - K2| <= e imply |f(K1,k) - f(K2,k)| <= e/k_min^2.",
                "The PDS formula, real nonzero contact, amplitude normalization, and supplied phase-remainder bound are distinct inputs.",
            ),
        },
        "BedaqueHammerVanKolck1998": {
            "eq-leading-amplitude-error": (
                "f0(k) = 1/(-1/a2 - i k).",
                "k >= k_min > 0 and |-1/a2 - K_target| <= e",
                "imply |f0(k) - 1/(K_target - i k)| <= e/k_min^2.",
                "External-line attachment and leading recovery are required; neither a dressed propagator nor leading-order power counting supplies the quantitative remainder bound.",
            ),
        },
        "Kadanoff1966": {
            "eq-subexponential-tail-control": (
                "C_s(r) = a e(r) C_t(r/L) eventually; a != 0; L > 0.",
                "e(r) != 0 eventually; lim_{r->infinity} log|e(r)|/r = 0.",
                "FiniteExponentialLength(C_t,xi) implies FiniteExponentialLength(C_s,L xi).",
                "|C_s(r)-C_t(r)| <= delta |C_t(r)| eventually, 0 <= delta < 1, preserves the same finite length.",
                "The target has an eventually nonzero connected tail and positive finite exponential length. Two-sided bounds away from zero suffice; r^p is subexponential for every real p. The source's quantitative error bounds and critical-isotherm continuation remain additional inputs.",
            ),
            "eq-raw-relative-length-control": (
                "g_a(r) = 1/4 + (1/400) exp(-r/a); C_a(r) = g_a(r)-1/4.",
                "|g_1(r)-g_2(r)| <= (1/100) |g_2(r)| eventually.",
                "FiniteExponentialLength(C_1,1) and FiniteExponentialLength(C_2,2), but not FiniteExponentialLength(C_1,2).",
                "Scalar ordered-state correlation controls with mean 1/2 and variance 1/400; not normalized unit-spin correlators or constructed microscopic critical Ising measures.",
            ),
            "eq-connected-length": (
                "C(r) = g(r) - m^2; xi > 0; C(r) != 0 eventually.",
                "lim_{r->infinity} [-log |C(r)|/r] = 1/xi.",
                "C0(r) = a C1(r/L) eventually implies xi0 = L xi1.",
                "Both finite-length interpretations, a != 0, L > 0, and exact connected-tail scaling are required. This is a declared exponential-length convention, not the source's definition or a consequence of (27) on the critical isotherm.",
            ),
            "eq-composed-cell-transport": (
                "a1 = L1^(-2 psi1); a2 = L2^(-2 psi2).",
                "D12 = {r in D1 : r/L1 in D2}.",
                "For r in D12: g0(r) = a1 a2 g2((r/L1)/L2).",
                "With supplied residuals: E12 = E1 + |a1| E2.",
                "D12 must be inhabited; transformed temperature and field and the common intermediate correlation readout are explicit. The paper does not supply the residual budgets.",
            ),
            "eq-critical-correlation-window": (
                "0 < theta < 1; 0 < delta < 1; L > 0; r > 0; xi(epsilon,h) > 0.",
                "1/L <= theta; L/xi(epsilon,h) <= theta; L/r <= theta.",
                "epsilon > 0; nu != 0; y = s - psi.",
                "|epsilon| <= delta; |h| <= delta; |epsilon L^(1/nu)| <= delta; |h L^y| <= delta.",
                "g(epsilon,h,r) = L^(-2 psi) g(epsilon L^(1/nu),h L^y,r/L).",
                "The comparison domain is inhabited. The tolerances are declared inputs, not source-supplied numerical thresholds or error estimates.",
            ),
            "eq-field-power-compatibility": (
                "Printed (30): xi(0,h) = |h|^(-y), with y = s - psi.",
                "Separate covariance premise: xi(0,h) = L xi(0,h L^y).",
                "For xi(0,h) = A h^p, A != 0, h > 0, L > 1: covariance requires y p = -1.",
                "For y > 0: p = -1/y.",
                "For y > 0 and y != 1, the printed power and inhabited length covariance cannot both hold.",
                "This is a compatibility audit, not a corrected quotation or a deduction from (27) alone.",
            ),
            "eq-actual-cell-probability-law": (
                "mu_cell = q_* mu; mu is a probability law and q is measurable.",
                "sigma_c is in {-1,1}; O_lr(sigma) = sigma_l sigma_r.",
                "(O_lr)_* mu_cell = (O_lr o q)_* mu.",
                "With integrability: integral O_lr dmu_cell = integral (O_lr o q) dmu.",
                "Projection alone establishes neither nearest-neighbor model closure nor the microscopic-spin replacement in equation (11).",
            ),
        },
        "WittenDynamicalBreaking1981": {
            "eq-actual-scalar-normalizability": (
                "U is the function called W in the 1981 paper; S' = U and hbar > 0.",
                "psi_s' = (s U/hbar) psi_s; psi_s(x) = psi_s(0) exp(s [S(x)-S(0)]/hbar).",
                "A normalizable zero mode requires a nonzero solution and integral_R |psi_s|^2 < infinity.",
                "An actual nondecaying tail on a half-line excludes square integrability; a tail label alone does not.",
                "For the constructed U(x) = x^2 - 1 and S(x) = x^3/3 - x, neither spin component has a nonzero normalizable zero mode.",
                "The general primitive-tail bound is an explicit calculation input; the constructed polynomial satisfies it.",
            ),
            "eq-actual-charge-energy": (
                "H = c sum_alpha Q_alpha^2; c > 0; <Q_alpha x,y> = <x,Q_alpha y>.",
                "E(psi) = Re <psi,H psi> = c sum_alpha ||Q_alpha psi||^2.",
                "E(psi) = 0 iff Q_alpha psi = 0 for every alpha.",
                "A physical vacuum additionally has ||psi|| = 1.",
                "Witten 1981 equation (1): c = 1 and four charges; this does not assert the rest of the super-Poincare algebra.",
            ),
            "eq-actual-attained-vacuum": (
                "If E0 is attained by a normalized ground state, E0 = 0 iff a normalized common-kernel state exists.",
                "No normalized common-kernel state implies E0 > 0 only with that attainment premise.",
                "For H_shift = H + a I: E_shift(psi) = E(psi) + a ||psi||^2.",
                "Domain symmetry is not essential self-adjointness; the global criterion is not a supergravity criterion.",
            ),
            "eq-zero-infimum-no-vacuum": (
                "On l2(N) plus l2(N), A e_n = e_n/(n+1); Q(b,f) = (A f,A b); Gamma(b,f) = (b,-f).",
                "E_n = 1/(n+1)^2 > 0.",
                "For every epsilon > 0 an actual normalized state has 0 < E < epsilon.",
                "Every normalized state has positive energy, yet inf E = 0 and no ground energy is attained.",
                "This constructed boundary violates finite-energy-sublevel finiteness; it is not asserted to be a finite-volume SYM model.",
            ),
        },
        "WittenIndex1982": {
            "eq-actual-scalar-deformation": (
                "For m > 0: U_g(x) = m x - g x^2; V_g(x) = U_g(x)^2; S_g(x) = m x^2/2 - g x^3/3.",
                "For each epsilon > 0 and field bound R, there are 0 < g < epsilon and x > R with V_g(x) = 0.",
                "The additional classical minimum is x = m/g; pointwise continuity in g does not give uniform low-energy field containment.",
                "An escaping classical minimum is not itself a constructed normalizable quantum state.",
            ),
            "eq-actual-normalizable-kernel-index": (
                "With hbar = 1, K_s(g) is the complex space of square-integrable differentiable solutions of psi' = s U_g psi.",
                "Delta_ker(g) = dim_C K_-(g) - dim_C K_+(g).",
                "At g = 0: (dim_C K_-, dim_C K_+) = (1,0), so Delta_ker = 1.",
                "For g > 0: (dim_C K_-, dim_C K_+) = (0,0), so Delta_ker = 0.",
                "The kernel dimensions are calculated from actual solution spaces, not independently assigned.",
                "This one-dimensional diagnostic does not construct a self-adjoint Hilbert-space closure, regulated trace, or four-dimensional SYM spectrum.",
            ),
            "eq-four-rest-charges": (
                "On the common P = 0 domain: Q_i^2 = H for i = 1,2,3,4; Q_i Q_j + Q_j Q_i = 0 for i != j.",
                "Each Q_i is symmetric and Gamma Q_i = -Q_i Gamma; {Q_i,Q_j} = 2 delta_ij H.",
                "H = (1/4) sum_i Q_i^2 = sum_i (Q_i/2)^2.",
                "The normalization comparison is restricted to rest; it does not fix individual global charge squares away from rest.",
            ),
            "eq-four-charge-vacuum": (
                "ker H = ker Q_i = intersection_j ker Q_j for every rest charge i.",
                "A nonzero, convergent represented index gives ||psi|| = 1, H U psi = 0, and Q_i psi = 0 for all four i.",
                "Neither HR = RH nor momentum-rotation covariance is a premise of this vacuum-existence deduction.",
                "The common domains, complete spectral basis, and selected trace and energy interpretations remain explicit inputs.",
            ),
            "eq-four-charge-multiplet": (
                "Rest basis (v,b1,b2,f1,f2): H = diag(0,1,1,1,1); Gamma = diag(1,1,1,-1,-1).",
                "Four explicit Hermitian Clifford charges annihilate v and satisfy the full rest anticommutator.",
                "For beta > 0, I(beta) = 1; each charge gives a normalized positive-energy pair.",
                "Two additional moving states have energy 2, so the five-state rest sector is proper.",
                "Four copies of one charge preserve pairing but fail off-diagonal anticommutation; the unrescaled charge-square sum is 4H, not H.",
            ),
            "eq-dynamical-vacuum-orbit": (
                "With the additional input HR = RH: H psi = 0 and ||psi|| = 1 imply H R^n psi = 0 and ||R^n psi|| = 1.",
                "Every finite rotation power preserves the four-charge vacuum sector and commutes with Gamma = R^4.",
                "Spin cover, correct grading, and momentum covariance do not imply HR = RH.",
                "A kinematic-only candidate maps the normalized vacuum v to b1 with energy 1.",
                "Even with HR = RH, a rotation may mix degenerate vacua: R v != v can hold.",
            ),
            "eq-actual-momentum-restriction": (
                "Joint basis: H e_a = E_a e_a; P_j e_a = p_(a,j) e_a; ||p_a|| <= E_a.",
                "H psi = 0 implies P_j psi = 0 for every spatial component j.",
                "Zero expected momentum alone does not imply membership in the joint momentum kernel.",
                "The complete joint basis and common invariant domain are explicit representation inputs.",
            ),
            "eq-finite-rotation-grading": (
                "R is the selected finite z-axis quarter turn; R^8 = I; Gamma = R^4.",
                "P_x R = -R P_y; P_y R = R P_x; P_z R = R P_z.",
                "Gamma^2 = I and Gamma is symmetric; bosonic and fermionic states have eigenvalues +1 and -1.",
                "A spinorial quarter turn can have R^4 = -I; no infinitesimal J_z is assumed.",
                "The chosen spatial geometry and boundary conditions must admit this rotation.",
            ),
            "eq-physical-rest-index": (
                "U is a norm-preserving linear bijection onto the actual joint momentum kernel.",
                "H U = U Q^2; Gamma U = U Gamma_rest; the reduced charge is odd under the physical grading.",
                "The restriction preserves the full zero-mode space and each finite bosonic or fermionic zero-mode multiplicity.",
                "A nonzero convergent represented index yields a normalized full-space zero-energy ground state.",
                "The selected full-space energy infimum is then attained; attainment is not a premise.",
            ),
            "eq-rest-sector-trace-boundary": (
                "Constructed five-state system: rest energies (0,1,1), moving energies (2,2).",
                "Z_full(beta) = Z_rest(beta) + 2 exp(-2 beta).",
                "At beta = log(2): Z_full = 5/2 while Z_rest = 2.",
                "Both sectors retain the same zero modes, not the same heat trace.",
                "In this model Gamma and -Gamma obey the abstract algebra, but only Gamma matches R^4.",
            ),
            "eq-actual-charge-pair": (
                "H = Q^2; Q and Gamma are symmetric; Gamma^2 = I; Gamma Q = -Q Gamma.",
                "For ||b|| = 1, H b = E b, Gamma b = b, and E > 0: f = Q b/sqrt(E).",
                "||f|| = 1; H f = E f; Gamma f = -f; Q f = sqrt(E) b; <b,f> = 0.",
                "At E = 0, Q psi = 0; positive-energy normalization does not pair zero modes.",
            ),
            "eq-convergent-index-trace": (
                "For beta > 0 with sum_s exp(-beta E_s) < infinity:",
                "I(beta) = sum_s Gamma_s exp(-beta E_s) = n_B(0) - n_F(0).",
                "I(beta1) = I(beta2) requires both traces to be defined.",
                "Complete spectral-basis representation and a common invariant operator domain are explicit inputs.",
                "A nonzero represented index gives an actual normalized zero state and an attained zero ground energy.",
            ),
            "eq-trace-convergence-boundary": (
                "E_n = log(n+2): positive pairs and finitely many levels below every finite energy cutoff.",
                "sum_n exp(-beta E_n) converges iff beta > 1.",
                "I(beta) = 1 on that convergence domain; beta = 1 is excluded.",
                "Pair-by-pair cancellation does not make the unregulated parity sum summable.",
                "This is a constructed spectral boundary, not a density-of-states claim for N=1 SYM.",
            ),
            "eq-index-not-thermal-mean": (
                "For beta > 0, one bosonic zero mode and one pair at E = 1:",
                "I(beta) = 1; Z(beta) = 1 + 2 exp(-beta); <Gamma>_beta = I(beta)/Z(beta).",
                "<Gamma>_log(2) = 1/2; <Gamma>_(2 log(2)) = 2/3.",
                "The complete three-state Hilbert basis and its actual Q and Gamma operators are realized explicitly.",
                "The index is an unnormalized supertrace, not the Gibbs expectation of parity.",
            ),
        },
        "Kitaev2001": {
            "eq-actual-fermion-majorana": (
                "a^2 = 0; {a, a_dag} = 1.",
                "c1 = a + a_dag; c2 = -i (a - a_dag).",
                "c1_dag = c1; c2_dag = c2; c1^2 = c2^2 = 1; {c1,c2} = 0.",
                "P = -i c1 c2 = 1 - 2 a_dag a; P^2 = 1; P c_j P = -c_j.",
                "finite canonical Fock algebra; localization remains a separate physical input",
            ),
            "eq-actual-finite-pair-parity": (
                "H_t = (i t/2) c1 c2 = t (N - 1/2) = -(t/2) P.",
                "Pi_plus = (1 + P)/2 != 0; Pi_minus = (1 - P)/2 != 0.",
                "H_t Pi_plus = -(t/2) Pi_plus; H_t Pi_minus = (t/2) Pi_minus.",
                "[H_t,P] = 0; [H_t,c1] = -i t c2; [H_t,c2] = i t c1.",
                "Nonzero t prevents exact zero modes despite parity conservation.",
                "P is pair occupation parity; the full wire parity needs the source's bulk factor.",
            ),
        },
        "FuKane2009": {
            "eq-majorana": (
                "explicit self-conjugate representative",
                "the selected zero-mode operator equals its conjugate.",
                "existence is imported; self-conjugacy is derived separately in the paper-local bridge",
            ),
            "eq-actual-half-majorana-normalization": (
                "gamma1 = (a + a_dag)/2; gamma2 = -i (a - a_dag)/2.",
                "gamma1^2 = gamma2^2 = 1/4.",
                "H = 2 i epsilon gamma1 gamma2 = epsilon (a_dag a - 1/2).",
                "Pi_plus and Pi_minus carry the actual empty and occupied branch energies.",
                "the source's half-sized operators are not silently given Kitaev's unit-square normalization",
            ),
            "eq-actual-parity-selection": (
                "[V,P] = 0 implies Pi_plus V Pi_minus = Pi_minus V Pi_plus = 0.",
                "For H_dag = H, real E, and Q != 0: [H,Q] = E Q implies [H,Q_dag] = -E Q_dag.",
                "A nonzero self-conjugate eigenoperator has E = 0; E = 0 alone does not fix a selected operator's adjoint.",
                "For H_dag = H and Q != 0 with [H,Q] = 0: a nonzero self-conjugate zero component is selected from Q + Q_dag and -i (Q - Q_dag).",
                "Local pair parity is not inferred from total parity conservation.",
            ),
        },
        "OregRefaelVonOppen2010": {
            "eq-actual-spin-majorana-operator": (
                "Gamma = (a_up - i a_down + i a_down_dag + a_up_dag)/2.",
                "Gamma_dag = Gamma follows from the actual conjugate coefficients.",
                "For canonically normalized wavepacket orbitals: Gamma^2 = 1/2.",
                "Finite CAR does not replace a point-field delta function or prove spatial normalization.",
            ),
            "eq-printed-second-crossing-phase": (
                "Q_plus = (a_up + i a_down - i a_down_dag + a_up_dag)/2.",
                "Literal v1 second crossing: L = -i Q_plus.",
                "L_dag = -L; L_dag != L for nonzero Q_plus.",
                "i L = Q_plus; Q_plus_dag = Q_plus.",
                "The phase choice is explicit; the archived original expression is unchanged.",
                "This algebra does not rederive the interface wavefunction or its localization.",
            ),
        },
        "Jarzynski1997": {
            "eq-sampling": (
                "Y_N = (1/N) sum_i exp(-beta W_i); mu = E[exp(-beta W)].",
                "q_N = P(|Y_N-mu| > epsilon*mu).",
                "Reliable(N): N > 0 and q_N <= delta.",
                "0 < epsilon < 1; 0 < delta < 1; affordable budget B > 0.",
                "q_N > delta for every 1 <= N <= B excludes only affordable reliable counts.",
                "The budget-risk conclusion does not require the exact work identity.",
            ),
            "eq-finite-estimator-consistency": (
                "Fhat_N = -log(Y_N)/beta; positive inverse temperature: 0 < beta.",
                "IID repetitions + E[exp(-2 beta W)] < infinity give Var(Y_N) = Var(exp(-beta W))/N.",
                "P(|Y_N-mu| > a) <= Var(exp(-beta W))/(N*a^2), for N > 0 and a > 0.",
                "Y_N converges in probability to mu; mu = exp(-beta DeltaF) > 0.",
                "Continuity of the logarithm gives convergence in probability of Fhat_N to DeltaF.",
            ),
            "eq-finite-estimator-error": (
                "For the selected nonempty sample: |Y_N-mu| <= epsilon*mu, with 0 < epsilon < 1.",
                "DeltaF-log(1+epsilon)/beta <= Fhat_N <= DeltaF-log(1-epsilon)/beta.",
            ),
            "eq-rare-quench-sampling": (
                "beta = 1; H_0(false)=0; H_0(true)=log(99).",
                "H_1(false)=0; H_1(true)=log(99)-100.",
                "P(false)=99/100; P(true)=1/100; W(false)=0; W(true)=-100.",
                "E[W]=-1; Var(W)=99; mu=(99+exp(100))/100.",
                "B=10; epsilon=1/2; delta=1/100.",
                "P(no rare draw in N independent trials)=(99/100)^N.",
                "The exact identity, rare-tail dominance, finite-budget obstruction, and eventual consistency hold together.",
            ),
            "eq-finite-canonical-path-law": (
                "Z_i = sum_x exp(-beta E_i(x)) > 0.",
                "pi_i(x) = exp(-beta E_i(x)) / Z_i.",
                "P_F(h) = pi_0(x_0) product_i K_i(x_i,x_{i+1}).",
                "K_i(x,y) >= 0; sum_y K_i(x,y) = 1.",
                "sum_x pi_{i+1}(x) K_i(x,y) = pi_{i+1}(y).",
                "finite nonempty state space; any finite protocol length",
            ),
            "eq-finite-controlled-work-and-heat": (
                "W(h) = sum_i [E_{i+1}(x_i) - E_i(x_i)].",
                "Q(h) = sum_i [E_{i+1}(x_{i+1}) - E_{i+1}(x_i)].",
                "W(h) + Q(h) = E_N(x_N) - E_0(x_0).",
                "controlled work and stochastic heat are computed from the same history",
            ),
            "eq-finite-composed-work-identity": (
                "sum_h P_F(h) exp(-beta W(h)) = Z_N/Z_0 = exp(-beta DeltaF).",
                "F_i = -log(Z_i)/beta; DeltaF = F_N - F_0; beta > 0.",
                "DeltaF <= sum_h P_F(h) W(h).",
                "No assumption of actual final equilibration or detailed balance is needed for this forward identity.",
                "finite Gibbs-preserving stochastic updates, not a general reservoir derivation",
            ),
        },
        "Crooks1999": {
            "eq-finite-reversed-work-schedule": (
                "beta > 0; finite nonempty state space.",
                "pi_{i+1}(x) K_i(x,y) = pi_{i+1}(y) K_i(y,x).",
                "P_F(h) = exp(beta (W_F(h) - DeltaF)) P_R(h_rev).",
                "For P_F(h) > 0: W_R(h_rev) = -W_F(h); Q_R(h_rev) = -Q_F(h).",
                "Fresh canonical reverse preparation: pi_N.",
                "Time-even states; pure control changes and fixed-energy heat updates are separate events.",
                "Reversing combined control-then-update steps alone does not supply odd work.",
            ),
            "eq-finite-endpoint-entropy-correction": (
                "rho_N(y) = sum_{h : x_N = y} P_F(h).",
                "omega_ref = log(pi_0(x_0)) - log(pi_N(x_N)) - beta Q(h).",
                "omega_ref = beta (W(h) - DeltaF).",
                "omega_actual = log(pi_0(x_0)) - log(rho_N(x_N)) - beta Q(h).",
                "omega_actual = beta (W(h) - DeltaF) + log(pi_N(x_N)/rho_N(x_N)).",
                "Positive endpoint probability is required for this entropy interpretation.",
                "Actual final equilibration removes the correction; it is not inferred from the work identity.",
            ),
            "eq-independent-three-event-protocol": (
                "beta = 2; E_A = (0, log(3)/2); E_M = (0, log(2)/2); E_B = (log(2)/2, 0).",
                "A-to-M quench; K = [[3/4, 1/4], [1/2, 1/2]] at M; M-to-B quench.",
                "pi_A = (3/4, 1/4); pi_B = (1/3, 2/3); rho_N = (11/16, 5/16).",
                "<exp(-beta W)> = 9/8; DeltaF = -log(9/8)/2.",
                "One below-free-energy work path has forward probability 1/8 and canonical reverse probability 1/3.",
                "Preparing the reverse process with rho_N gives probability 5/32 for that reversed path and violates the canonical work ratio.",
                "independent finite specialization, not the numerical potential in Crooks's Figure 1",
            ),
        },
        "Prandtl1904": {
            "eq-physical-suction-family": (
                "epsilon>0; U>0; rho=1; y>=0.",
                "k=epsilon^2; u=U*(1-exp(-y/epsilon)); v=-epsilon; p=0.",
                "Both full steady momentum balances and continuity hold with actual derivatives.",
                "0<=u<U; u(0)=0; v(0)=-epsilon is nonzero.",
                "tangential wall adherence does not imply normal impermeability",
            ),
            "eq-physical-singular-limit": (
                "As epsilon tends to zero from above, k tends to zero and u(y) tends to U for each fixed y>0;",
                "uniformly for y>=a>0, but not uniformly on y>0.",
                "At y=epsilon: |u(epsilon)-U|=U*exp(-1)>0.",
                "k*u_y(0)=U*epsilon tends to zero; k*u_yy(epsilon)=-U*exp(-1).",
            ),
            "physical-suction-limit-scope": (
                "does not reconstruct Prandtl's impermeable-wall wake or prove its flow-pattern transfer",
                "The normal boundary data vary with epsilon; no fixed-data inviscid-limit theorem is asserted.",
                "The source's separated-flow-pattern transfer remains an explicit independent input.",
            ),
            "eq-actual-flat-plate-force": (
                "x > 0; k > 0; b > 0; L > 0.",
                "u(x,y)=f(y/sqrt(x)); f(0)=0; v(x,0)=0.",
                "C=k*f'_+(0) > 0; tau(x)=k*D_y^+u(x,0)=C/sqrt(x).",
                "D_one=b*integral_0^L tau(x) dx=2*b*C*sqrt(L).",
                "D_identical_two=2*D_one.",
                "k is dynamic viscosity; derivatives and the force integral are actual Lean operations.",
                "Field realization and profile regularity remain explicit calculation inputs.",
                "Doubling requires identically loaded faces, not an arbitrary second wall.",
                "The printed 1,1... has no assigned exact value or invented error interval.",
            ),
            "eq-wall-force-sensitivity": (
                "e > 0; k=3; b=2; L=5.",
                "f_e(y)=1-exp(-y)+e*sin(y/e^2)*exp(-y); f_0(y)=1-exp(-y).",
                "u_e(x,y)=f_e(y); v_e(x,y)=0.",
                "For y >= 0: |u_e-u_0| <= e, and both outer limits are 1.",
                "tau_e=3*(1+1/e); |D_one(e)-D_one(0)|=30/e.",
                "e=1/100 gives velocity error at most 1/100 and force error 3000.",
                "Both actual wall forces are positive and finite.",
                "smooth incompressible snapshots, not asserted steady Prandtl solutions",
                "Uniform velocity accuracy does not supply wall-derivative or force accuracy.",
            ),
            "eq-actual-boundary-residual": (
                "A_u = u_t + u u_x + v u_y.",
                "R_full = rho A_u + p_x - k (u_xx + u_yy).",
                "R_ret = rho A_u + P_x - k u_yy.",
                "R_ret = R_full + k u_xx + (P_x - p_x).",
                "R_full = 0, |u_xx| <= M, |p_x - P_x| <= delta",
                "imply |R_ret| <= |k| M + delta.",
                "This is a residual bound, not an exact reduced equation.",
            ),
            "eq-pressure-gradient-control": (
                "0 <= y <= epsilon; k = epsilon^2 mu; mu >= 0.",
                "|partial_y p_x| <= B throughout the transverse strip;",
                "|p_x(epsilon) - P_x| <= delta_edge.",
                "|R_ret| <= epsilon^2 mu M + epsilon B + delta_edge.",
                "For epsilon > 0, p = epsilon y sin(x/epsilon^2), P = epsilon^2 sin(x/epsilon^2):",
                "|p - P| <= epsilon^2, but |p_x - P_x| = 1 at x = y = 0.",
                "requires actual differentiability along the whole strip and separate edge-gradient calibration",
                "The pressure-only counterexample is not asserted to solve the full equations.",
            ),
            "eq-local-residual-countermodel": (
                "epsilon > 0;",
                "rho = 1; k = epsilon^2 > 0.",
                "u = x^2 - y^2; v = -2 x y;",
                "p = -(x^2 + y^2)^2/2; P = -(x^2 + epsilon^2)^2/2.",
                "Both full planar momentum equations and continuity hold.",
                "At x = 0, y = epsilon: R_ret = 2 epsilon^2 != 0.",
                "This local diagnostic does not supply complete wall and far-field matching.",
            ),
        },
        "Blasius1908": {
            "eq-actual-similarity-velocities": (
                "xi=sqrt(rho*U/k)*y/(2*sqrt(x)); x > 0.",
                "psi=sqrt(k*U/rho)*sqrt(x)*zeta(xi).",
                "u=(U/2)*zeta'(xi).",
                "v=sqrt(k*U/rho)/(2*sqrt(x))*(xi*zeta'(xi)-zeta(xi)).",
                "u=partial_y psi; v=-partial_x psi; u_x+v_y=0.",
                "Positive density, dynamic viscosity, and outer speed.",
                "The same fields enter the actual reduced momentum equation.",
                "One-sided profile regularity is explicit; the stream-function identities, field regularity, and continuity are derived.",
                "Selection, momentum balance, physical wall conditions, and outer matching remain inputs.",
            ),
            "eq-derived-similarity-momentum": (
                "R_ret=rho*(u*u_x+v*u_y)-k*u_yy.",
                "R_ret=-(rho*U^2/(8*x))*(zeta(xi)*zeta''(xi)+zeta'''(xi)).",
                "For x > 0 and y > 0: R_ret=0 iff zeta*zeta''=-zeta''' at the same xi.",
                "Positive density, dynamic viscosity, and speed; actual one-sided profile regularity. The exact residual identity is derived, not supplied as an equation-result premise.",
            ),
            "eq-derived-similarity-boundaries": (
                "For every x > 0: u(x,0)=v(x,0)=0 iff zeta(0)=zeta'(0)=0.",
                "u(x,y) tends to U as y tends to infinity iff zeta'(xi) tends to 2.",
                "The interior ODE extends to xi=0 by the actual one-sided derivative limit.",
                "The same profile and positive physical coefficients occur on both sides. No separately assumed wall ODE or continuity of the third derivative is needed.",
            ),
            "eq-selected-similarity-scaling": (
                "lambda > 0; x > 0; y >= 0.",
                "xi(lambda^2*x,lambda*y)=xi(x,y).",
                "u(lambda^2*x,lambda*y)=u(x,y).",
                "psi(lambda^2*x,lambda*y)=lambda*psi(x,y).",
                "lambda*v(lambda^2*x,lambda*y)=v(x,y).",
                "These are consequences of the selected ansatz. They are not inferred for every solution merely because the equations admit this scaling.",
            ),
            "eq-local-equation-selection-control": (
                "rho=3; k=2; u_a(x,y)=a*y; v_a=0; p=P=0.",
                "Every shear satisfies both full planar momentum equations, continuity, the retained equation, and u_a(x,0)=v_a(x,0)=0.",
                "Source scaling maps rate a to lambda*a and stays in this local solution family.",
                "At a=1 and lambda=2: u_1(4,2)=2 differs from u_1(1,1)=1.",
                "The selected shear is not self-similar. It fails constant outer matching and is not a counterexample to uniqueness of the full Blasius boundary-value problem.",
            ),
            "eq-nonunit-trial-momentum": (
                "rho=3; k=2; U=6; zeta(s)=2*s+2*(exp(-s)-1).",
                "sqrt(k*U/rho)=2; sqrt(rho*U/k)=3; xi(1,4/3)=2.",
                "u(x,0)=v(x,0)=0; u(x,infinity)=6; u_x+v_y=0.",
                "The actual fields are regular, but R_ret(1,4/3) < 0.",
                "This is a trial profile with correctly coupled physical coefficients, not a solution of the momentum equation.",
            ),
            "eq-actual-drag-report": (
                "Source calculation input: 1.326 <= alpha <= 1.327.",
                "Calibration: alpha=zeta''_+(0).",
                "tau(x)=k*D_y^+u(x,0)=(alpha/4)*sqrt(k*rho*U^3)/sqrt(x), for x > 0.",
                "D_one=b*integral_0^L tau(x) dx=(alpha/2)*b*sqrt(k*rho*L*U^3).",
                "D_identical_two=2*D_one=alpha*b*sqrt(k*rho*L*U^3).",
                "D_report=1.327*b*sqrt(k*rho*L*U^3); D_identical_two <= D_report.",
                "conditional on the source's bracket, not a certification of its numerical accuracy",
                "Positive geometry and identically loaded faces are required.",
                "Wall stress and one-face force are computed, not independently assigned readout fields.",
                "The rounded report is not asserted to equal the exact force.",
            ),
            "eq-profile-not-solved-control": (
                "a > 0; k=rho=U=1; b=2; L=9.",
                "zeta_a(s)=2*s+(4/a)*(exp(-a*s/2)-1).",
                "zeta_a(0)=zeta_a'(0)=0; zeta_a'(infinity)=2; zeta_a''(0)=a.",
                "The actual similarity velocities satisfy u_x+v_y=0 and recover u(infinity)=1.",
                "D_one=3*a; D_identical_two=6*a.",
                "At s=0: zeta_a*zeta_a''=0, but -zeta_a'''=a^2/2 > 0.",
                "a=1.3265 lies in the reported bracket yet does not solve the profile equation.",
                "Constructed analytic controls, not numerical Blasius solutions.",
                "A separately reported 1.3265 does not calibrate a profile with a=2.",
                "For a=1.3265 the actual two-face force is 7.959, whereas the rounded report is 7.962.",
            ),
            "eq-leading-edge-force": (
                "For the same controls with a > 0:",
                "tau(x)=(a/4)/sqrt(x) tends to +infinity as x tends to 0 from above.",
                "D_one=2*integral_0^9 tau(x) dx=3*a is finite and positive.",
                "No finite bound controls tau(x) throughout 0 < x <= 9.",
                "Integrability at the leading edge is not boundedness.",
                "The totalized value at x=0 does not remove the one-sided singular limit.",
            ),
            "eq-reported-separation-comparison": (
                "C_early = -2.34; C_corr = -2.08; |C_early - C_corr| = 0.26.",
                "0.26/2.08 = 1/8; 0.26/2.34 = 1/9.",
                "For g = w'(x) < 0: t_early^2 = C_early/g; t_corr^2 = C_corr/g; t_early^2/t_corr^2 = 9/8.",
                "If |C_corr - C_target| <= e, then |t_early^2 - t_target^2| <= (0.26 + e)/|g|.",
                "These compare rounded reported coefficients; the original about-ten-percent appraisal is not a certified error bound against the exact flow.",
            ),
            "eq-unsteady-boundary-equations": (
                "rho (u_t + u u_x + v u_y)",
                "= rho (U_t + U U_x) + k u_yy.",
                "u_x + v_y = 0.",
                "rho (U_t + U U_x) + P_x = 0.",
                "selected inhabited patch, with positive density and viscosity and genuine derivatives",
                "the separate outer Euler input, not a consequence of inner momentum balance",
            ),
            "eq-curvature-pressure-orders": (
                "N = rho (v_t + u v_x + v v_y) - k (v_xx + v_yy).",
                "N + p_y + rho kappa u^2 = 0.",
                "|rho kappa u^2| <= K and |N| <= epsilon N0 throughout 0 <= y <= epsilon",
                "imply |p(y) - p(epsilon)| <= epsilon (K + epsilon N0).",
                "K = 0 gives epsilon^2 N0; nonzero K can leave first-order variation.",
                "Actual transverse differentiability and the explicit signed-curvature normal balance are inputs.",
                "This is not a general curvilinear Navier-Stokes derivation.",
            ),
            "eq-controlled-boundary-truncation": (
                "R_ret = R_steady + rho u_t.",
                "0 <= y <= epsilon; k = epsilon^2 mu; mu >= 0.",
                "|u_xx| <= M; |partial_y p_x| <= B throughout the strip;",
                "|p_x(epsilon) - P_x| <= delta_edge.",
                "Actual mixed-derivative regularity throughout the strip is required for the estimate.",
                "With full balance and the stated derivative and edge bounds:",
                "|R_ret| <= epsilon^2 mu M + epsilon B + delta_edge.",
                "For rho = 1, k = 1/100, u = 1000 y^3 + 60 t y, v = p = P = 0:",
                "at t = x = 0, y = 1/10, u_t = k u_yy = 6;",
                "R_ret = 0, but R_steady = -6.",
                "The analytic flow satisfies both full planar momentum equations, continuity, and a stationary no-slip wall.",
                "a local unsteady control, not a complete matched outer-flow solution",
            ),
        },
        "Dirac1950": {
            "eq-canonical-first-order": (
                "S = {x in U : phi_i(x) = 0 for every i}.",
                "f =_1 g iff f|S = g|S and {F,f}|S = {F,g}|S for every F.",
                "On S = {q=0}: q approximately equals 0, but {p,q} = -1.",
                "q^2 =_1 0, although q^2 is not zero everywhere.",
                "all brackets are computed before restriction",
            ),
            "eq-canonical-source-closure": (
                "FC(f) means f|S = 0 and {f,phi_i}|S = 0 for every i.",
                "Completeness: f|S = 0 implies, at each x in S,",
                "f =_(1,x) sum_i a_i phi_i for a finite selected constraint family.",
                "{c,{f,g}} = {{c,f},g} - {{c,g},f}.",
                "Poisson laws + completeness + FC(f) + FC(g) imply FC({f,g}).",
                "The coefficients may be chosen locally",
                "retains the value and every bracket action at that point",
            ),
            "eq-singular-constraint-control": (
                "phi = q^2 + p^2; S = {(0,0)}.",
                "{q,phi}|S = (2p)|S = 0;",
                "{p,phi}|S = (-2q)|S = 0, but {q,p} = 1.",
                "Both generators pass the constraint-bracket test, yet their bracket is not a weak constraint",
            ),
        },
        "AndersonBergmann1951": {
            "eq-canonical-action-commutator": (
                "delta_G F = {F,G}.",
                "(delta_G' delta_G - delta_G delta_G')F|S",
                "= {F,{G,G'}}|S.",
                "Invariant action commutators + Poisson laws",
                "imply invariant action of the generator {G,G'}.",
                "Nested brackets are evaluated before restriction to S",
            ),
            "eq-quadratic-primary-action": (
                "G_alt = G + sum_i a_i phi_i psi_i,",
                "with each phi_i and psi_i a selected primary constraint.",
                "G_alt|S = G|S;",
                "{F,G_alt}|S = {F,G}|S for every F.",
                "Quadratic primary additions preserve the value and first-order canonical action, not the generator everywhere",
            ),
            "eq-surface-action-substitution-control": (
                "On S = {q=0}, q^2 and 0 have equal values and bracket actions.",
                "{q^2,p} = 2q, but {p,{q^2,p}} = -2.",
                "Thus {q^2,p} and {0,p} do not have equal first-order actions on S.",
                "The generator p moves points off S",
                "equality on S does not license substitution in arbitrary further brackets",
            ),
        },
        "ScottSrednickiWhite1993": {
            "eq-actual-field-estimator": (
                "A = ∫patch dΩ > 0",
                "ΔA(s) = A−1 ∫patch T̃(n,s)2 dΩ",
                "Cij = ∫ T̃(ni,s) T̃(nj,s) dμ(s).",
            ),
            "eq-fourth-moment-defect": (
                "Dij = E[T̃i2T̃j2] − CiiCjj − 2Cij2",
                "Var(ΔA) = A−2 ∫∫patch (2Cij2 + Dij) dΩidΩj.",
                "Separate Wick input: Dij = 0 almost everywhere.",
                "explicit convergence",
            ),
            "eq-finite-sign-field-control": (
                "T̃ = −1 or +1 with equal probabilities",
                "E[T̃] = 0, E[T̃2] = 1, E[T̃4] = 1",
                "Δ = 1 on both realizations, so Var(Δ) = 0, not 2.",
                "An actual non-Gaussian control",
            ),
        },
        "Knox1995": {
            "eq-actual-harmonic-estimator": (
                "n = 2ℓ+1 real modes",
                "Signal temperature-variance contribution = n Cℓ Wℓ/(4π).",
                "b = ℓ2σb2",
                "Xi = exp(−b/2) Si + Di",
                "Ĉℓ = exp(b) [n−1 ΣiXi2 − N].",
                "The noise-free sky ensemble is the sky marginal of the joint experiment measure.",
            ),
            "eq-calibrated-negative-estimator": (
                "Independent finite signal S and detector D",
                "E[S] = E[D] = 0, E[S2] = E[D2] = 1.",
                "Ĉ = (S+D)2 − 1 has E[Ĉ] = 1",
                "Ĉ(−1,+1) = −1.",
                "A calibrated finite detector diagnostic, not a Gaussian full-sky ensemble.",
            ),
            "eq-knox-chi-square-source": (
                "n = 2ℓ+1, ℓ ≥ 2",
                "V = n(Ĉℓ+Nb)/(Cℓ+Nb)",
                "Ĉℓ ≥ −Nb.",
                "p(Ĉℓ) = n Vn/2−1 exp(−V/2) / [(Cℓ+Nb) 2n/2 Γ(n/2)] for V > 0",
                "p = 0 at the lower endpoint.",
                "including the Jacobian",
            ),
            "eq-general-negative-likelihood": (
                "ℓ = 3, n = 7, Cℓ = 1, Nb = 1",
                "Ĉℓ = −1/2 gives V = 7/4.",
                "inside the printed support, with seven rather than five degrees of freedom.",
            ),
        },
        "Bethe1949": {
            "eq-proton-fit": (
                "E_lab=2*hbar^2*k^2/M, D=2*hbar^2/(M*e^2), eta=1/(k*D).",
                "f_j=g(eta_j)+2*pi*cot(delta_j)/(exp(2*pi*eta_j)-1).",
                "L(E_lab)=A+B*E_lab; alpha_hat=-A/D; r_hat=4*hbar^2*B/(D*M).",
                "L(E_lab)=D*(-alpha_hat+k^2*r_hat/2).",
                "E_lab>0, k>0, D>0, sin(delta_j)!=0; f_j is dimensionless.",
                "The source energy convention supplies the factor four in the slope-to-range conversion.",
                "(8)",
            ),
            "eq-proton-finite-samples": (
                "S_cal and S_val are finite; S_val is nonempty; S_cal intersect S_val is empty.",
                "Two points in S_cal have different laboratory energies.",
                "|f_j-L(E_j)|<=epsilon_j, epsilon_j>0, for j in S_cal union S_val.",
                "Therefore |f_j-D*(-alpha_hat+k_j^2*r_hat/2)|<=epsilon_j on those same samples.",
                "Calibration and validation are distinct data selections, not a claim of statistical independence.",
            ),
            "eq-proton-range-uncertainty": (
                "C_fit=4*hbar^2/(D*M)>0; r_hat=C_fit*B; delta_r=C_fit*delta_B.",
                "0<delta_B<=B/20 implies 0<delta_r<=r_hat/20.",
                "|B_star-B|<=delta_B and |r_report-r_hat|<=epsilon_round imply",
                "|C_fit*B_star-r_report|<=delta_r+epsilon_round.",
                "A candidate slope and reporting error do not assert an exact physical range.",
            ),
            "eq-proton-high-energy": (
                "R_j=f_j-L(E_j).", "|R_W|<=epsilon_W; epsilon_D<R_D; 0<R_square<R_D.",
                "E_W and E_D exceed every selected low-energy sample energy.",
                "W and D are distinct experiments; the D discrepancy remains unexplained.",
            ),
            "eq-proton-curve-controls": (
                "L(E)=2+E; f_plus(E)=L(E)+E^2/10; f_minus(E)=L(E)-E^2/10.",
                "For 0<E<=1, |f_plus-L| and |f_minus-L| are at most 1/10.",
                "Actual second derivatives: f_plus''=1/5 and f_minus''=-1/5.",
                "f_plus(4)-L(4)=8/5>1/10.",
                "P(E)=(E-1/4)^2*(E-1/2)^2*(E-1)^2; f_sample(E)=L(E)+1024*P(E).",
                "f_sample=L at calibration energies 1/4 and 1 and validation energy 1/2,",
                "but f_sample(3/4)-L(3/4)=1.",
                "At M=2, hbar=1, e^2=1, B=1: the laboratory range is 2, not the relative-energy value 1.",
                "Actual phase/source-function controls replace independently assigned curvature and low/high-energy residual flags.",
            ),
            "eq-radial-boundary-control": (
                "u_i(r)=s_i*r+integral_0^r (r-t)*(V(t)-k_i^2)*u_i(t) dt, r>=0.",
                "u_i(0)=0, psi_i(0)=1; radial derivatives are actual one-sided derivatives.",
                "W[f](R)=f_1(R)*f_0'(R)-f_0(R)*f_1'(R); B(R)=W[psi](R)-W[u](R).",
                "F_1-F_0=(k_1^2-k_0^2)*integral_0^R (psi_0*psi_1-u_0*u_1) dr-B(R).",
                "An integrable overlap and B(R)->0 give the exact infinite-radius comparison.",
                "V=0, k_0^2=0, k_1^2=1, u_0=r, u_1=sin(r), psi_0=1, psi_1=cos(r).",
                "B(R)=R*cos(R) does not tend to zero.",
                "The free-wave control deliberately lacks exterior matching; it is not Bethe's selected scattering solution.",
            ),
            "eq-effective-range-law": (
                "F(k)=k*cot(delta)=-alpha+k^2*rho(0,E)/2.",
                "F_ERE(k)=-alpha+k^2*r0/2.",
                "F(k)-F_ERE(k)=k^2*(rho(0,E)/2-r0/2).",
                "|F(k)-F_ERE(k)|<=k^2*epsilon, with epsilon>=0.",
                "At k!=0, exact phase agreement is equivalent to rho(0,E)=r0.",
                "not a numerical bound supplied by the paper or an exact all-energy phase law.",
            ),
            "eq-interior-integral-control": (
                "J(r)=psi_0(r)*(psi_k(r)-psi_0(r))-u_0(r)*(u_k(r)-u_0(r)).",
                "rho(0,E)/2-r0/2=integral_0^infinity J(r) dr.",
                "J is integrable, epsilon>=0, and integral_0^infinity |J(r)| dr<=epsilon.",
                "Therefore |rho(0,E)/2-r0/2|<=epsilon and |F(k)-F_ERE(k)|<=k^2*epsilon.",
            ),
            "eq-quartic-rate-control": (
                "One R>0 and C>=0 work for every 0<k<R:",
                "|rho(0,E)/2-r0/2|<=C*k^2 implies |F(k)-F_ERE(k)|<=C*k^4.",
                "rho(k)=2+2*k is continuous, rho(0)=2, and F(k)=-1+k^2+k^3.",
                "Its phase error k^3 has no uniform C*k^4 bound near k=0.",
                "A nonzero quartic remainder, F(k)=-1+k^2+k^4, can satisfy the controlled approximation without exact equality.",
                "These rate controls are not asserted to arise from a fixed nuclear potential.",
            ),
            "eq-independent-elastic-control": (
                "F(k)=-3+2*k^2+2*k^4, rho(k)=4+4*k^2, F_ERE(k)=-3+2*k^2.",
                "S(k)=(F(k)+i*k)/(F(k)-i*k) has |S(k)|^2=1 for k>0.",
                "At k=1/2 the actual phase residual is 1/8, not zero.",
                "The shared approximation rule combines a 1/16 readout error with the 1/8 phase budget to give 3/16.",
                "not a proved fixed-potential inverse-scattering realization or empirical error estimate.",
            ),
            "eq-shared-effective-range-expansion": (
                "F_ERE(k)=-alpha+(r0/2)*k^2; F(k)=k*cot(delta(k)).",
                "Uniform contract: R>0, C>=0, and |F(k)-F_ERE(k)|<=C*k^4 for every 0<k<R.",
                "lim_(k->0+) F(k)=-alpha; lim_(k->0+) (F(k)+alpha)/k^2=r0/2.",
                "Any second controlled expansion of this same F has the same alpha and r0.",
                "The same potential V and zero-energy reference are used at every momentum; the L1 control is an explicit sufficient input.",
            ),
            "eq-shared-independent-scattering": (
                "Separate consumer: F(k)=-7+3*k^2+5*k^4; G(k)=F(k)+2*k^4.",
                "Both have alpha=7 and r0=6, but f_F(1/2)!=f_G(1/2), where f_H(k)=1/(H(k)-i*k).",
                "At k=1/2: F(k)-F_ERE(k)=5/16; for k>0, |f_F(k)-f_ERE(k)|<=5*k^2.",
                "Resonant control: H(k)=k^4 versus H0(k)=0; at k=1/2 their phase error is 1/16.",
                "The squared amplitude error is 4/65, so the amplitude error exceeds 1/16.",
                "Dimensionless on-shell diagnostics, not fixed-potential reconstructions or measured error estimates. No general fourth-order amplitude bound is ruled out.",
            ),
            "eq-bound-radial-comparison": (
                "psi_g(r)=exp(-gamma*r), gamma>0; psi_g(0)=1 and psi_g'(0)=-gamma.",
                "k_bound^2=-gamma^2, k_zero^2=0, K_zero=-alpha.",
                "psi_g'(0)-K_zero=(k_bound^2-k_zero^2)*rho/2.",
                "Therefore alpha=gamma-gamma^2*rho/2.",
                "The exact overlap identity is an explicit input; the comparison is not the regular interior wave u with u(0)=0.",
            ),
            "eq-bound-range-replacement-residual": (
                "delta=gamma-alpha-r0*gamma^2/2=gamma^2*(rho-r0)/2.",
                "The exact comparison does not set rho=r0.",
                "Positive-energy scattering accuracy does not itself control this bound-energy range replacement.",
            ),
            "eq-coulomb-basis": (
                "phi = C0(G + F cot delta), C02 = 2 pi eta / [exp(2 pi eta) - 1].",
                "normalized regular/irregular pure-Coulomb basis; original equations (42)-(43)",
            ),
            "eq-coulomb-source-function": (
                "g(eta) = -2 log eta + 2 eta2 ∑nu=1infinity 1/[nu(nu2+eta2)],",
                "f = g + 2 pi cot delta/[exp(2 pi eta)-1],",
                "f/D = g/D + C02 k cot delta.",
                "the source series converges; f is dimensionless, f/D is not k cot delta",
            ),
            "eq-coulomb-origin-log": (
                "phi'E(r) = (2/D)[log(2r/D)+Euler's constant] + f(E)/D + o(1).",
                "phi'E(r)-phi'0(r) → [f(E)-f0]/D.",
                "Each derivative diverges; only the same-radius difference has a finite limit.",
                "f0 is the zero-energy intercept, not the finite-momentum formula evaluated at k=0.",
            ),
            "eq-coulomb-identity": (
                "limr → 0+[phi'E(r)-phi'0(r)] = k2 ∫0infinity [phi0 phiE-w0 wE] dr,",
                "f = D[-alpha' + k2 rho(0,E)/2].",
                "exact charged comparison and dimensionless source formula, before range replacement (6)",
            ),
            "eq-coulomb-law": (
                "|f/D - [-alpha' + k2 rC/2]| ≤ k2 epsilonE,",
                "|rC/2-rN/2| ≤ epsilonN,",
                "|f/D - [-alpha' + k2 rN/2]| ≤ k2(epsilonE+epsilonN).",
                "the dimensionless f error has an additional factor D; no exact replacement is inferred (7)",
            ),
            "eq-coulomb-threshold": (
                "k cot delta = (f-g)/(D C02),",
                "|fN|2 = 1/[k2+(k cot delta)2] = sin2 delta/k2 → 0.",
                "conditional nuclear partial-wave conclusion, not a vanishing total charged cross section",
            ),
            "eq-coulomb-amplitude-transfer": (
                "K=(f-g)/(D C02), aN(f)=1/(K-i k).",
                "|delta f| ≤ epsilon implies |delta aN| ≤ epsilon/(D C02 k2).",
                "At D=1, k=1/4, K1=0, K2=1/4: |delta f| ≤ 1/4 but |delta aN|2=8.",
                "The shared g cancels; these unitary on-shell data do not reconstruct a nuclear potential.",
            ),
            "eq-charge-weighted": (
                "W[a,b](r)=a(r)*b'(r)-b(r)*a'(r), D>0, R>=r1>0.",
                "W[u,w](R)-W[u,w](0)=(2/D)*integral_0^R u(r)*w(r)/r dr.",
                "W[psi,phi](R)-W[psi,phi](r1)=(2/D)*integral_r1^R psi(r)*phi(r)/r dr.",
                "integral_r1^infinity (psi*phi-u*w)/r dr=integral_0^r1 u*w/r dr.",
                "B(R)=W[psi,phi](R)-W[u,w](R) tends to zero.",
                "Therefore W[psi,phi](r1)=0.",
                "Finite identities, integrability, weighted balance, and the actual boundary limit are distinct inputs.",
                "(57-59)",
            ),
            "eq-charge-comparison": (
                "psi(r)=1-alpha_P*r; psi'(r)=-alpha_P.",
                "At nonzero psi(r1) and phi(r1), psi'(r1)/psi(r1)=phi'(r1)/phi(r1).",
                "F(r)=-phi'(r)/(phi(r)-r*phi'(r)); alpha_P=F(r1).",
                "The weighted Wronskian relation and phi(r1)!=0 imply the readout denominator is nonzero.",
                "(59-60)",
            ),
            "eq-charge-radius-reference": (
                "Square reference: u0(r)=sin(pi*r/(2*b)) inside b, and u0(r)=1 outside b.",
                "r_star=b*exp(-integral_0^b u0(r)^2/r dr).",
                "Yukawa trial reference: u0(r)=1-exp(-beta*r); r_star=2/(beta*exp(gamma_E)).",
                "r_hat=r_star*(1+c), with c>-1 and the source-series remainder retained.",
                "c_square=0.114*alpha_P*b+0.471*alpha_P^2*b^2+R_square.",
                "c_tail=-0.245*s/beta-0.051*s^2/beta^2+R_tail.",
                "|log(r1)-log(r_hat)|<=e_r; |F(r)-F(t)|<=C*|log(r)-log(t)| on a common positive-radius band.",
                "Therefore |F(r1)-F(r_hat)|<=C*e_r.",
                "b is the actual square-well intrinsic range, not an interchangeable finite-length effective range. The tail is a supplied trial profile, not an exact Yukawa solution.",
                "(62-72a)",
            ),
            "eq-charge-tail-sign": (
                "u_trial(r)=1+s*r-exp(-beta*r); psi(r)=1-alpha_P*r.",
                "u_trial(r)-psi(r)=(s+alpha_P)*r-exp(-beta*r).",
                "For beta>0, u_trial-psi tends to zero at infinity if and only if s=-alpha_P.",
                "This preserves the literal plus sign in (72) and minus sign in (60). It does not declare an author-approved erratum or identify one nonzero parameter in both formulas.",
                "(60,72)",
            ),
            "eq-charge-estimate": (
                "q=(2/D)*(log(2*r_hat/D)+gamma_E)+f_obs/D.",
                "v=1+r_hat*(q-2/D); s_phi=q+(2*r_hat/D)*(q-4/D).",
                "alpha_first=-(q+(4*r_hat/D)*(q-2/D)).",
                "-s_phi/(v-r_hat*s_phi)=alpha_first+R.",
                "R=r_hat^2*(16/D^3-2*q^2/D-r_hat*(8*q^2/D^2-48*q/D^3+64/D^4))/(v-r_hat*s_phi).",
                "eV=e_v+|r_hat/D|*e_f; eS=e_s+|(1+2*r_hat/D)/D|*e_f.",
                "m>0; m+eV+|r_hat|*eS<=|v-r_hat*s_phi|.",
                "E=C*e_r+(|s_phi|*eV+|v|*eS)/(m*|v-r_hat*s_phi|)+|R|.",
                "|alpha_P-alpha_first|<=E.",
                "The true intercept is the same zero-energy Coulomb source. Wave errors are controlled against its expansion; e_f separately controls the fitted intercept. These are reconstructed sufficient bounds, not certified numerical error budgets from the paper.",
                "(55-61)",
            ),
            "eq-charge-error-gap": (
                "|alpha_N-alpha_N_obs|<=e_N; E+e_N<|alpha_first-alpha_N_obs|.",
                "Therefore alpha_P!=alpha_N.",
                "|alpha_P-alpha_N|<=|alpha_first-alpha_N_obs|+E+e_N<=q_small/b_P, 0<q_small<=1/20.",
                "The reference inverse range is 1/b_P for the actual selected proton nuclear potential. A non-strict separation margin can still permit equal true lengths.",
                "(gap)",
            ),
            "eq-charge-potential-bound": (
                "V_i(r)=-g_i*P_i(r/b_i), r>0, g_i>0, b_i>0.",
                "Normalized radial admissibility and same-potential readout uniqueness:",
                "alpha_P!=alpha_N implies the nuclear potentials are not identical on all positive radii.",
                "b_P=b_N, P_P=P_N, and |g_P-g_N|<=epsilon_V*g_N imply",
                "|V_P(r)-V_N(r)|<=epsilon_V*|V_N(r)| for every r>0, 0<=epsilon_V<=3/100.",
                "The depth bound is a separate cited calculation. Small inverse-length response is not itself a pointwise potential bound. Common range and shape are unestablished inputs, not negated physical facts.",
                "(scope)",
            ),
            "eq-charge-shape-bracket": (
                "Reported coordinates, in units of 10^12 inverse centimeters:",
                "square uncorrected=-0.585; tail uncorrected=-0.517; neutron singlet=-0.421.",
                "square corrected=-0.582; tail corrected=-0.529; corrected gaps=0.161 and 0.108.",
                "The exponential/Gaussian expectation is the uncorrected bracket [-0.585,-0.517].",
                "A bracketed estimate has a gap in [0.096,0.164] from the reported singlet value.",
                "Additional model calibration and total errors below 0.096 times the inverse-length unit preserve a true gap.",
                "The extra shapes are actual exponential/Gaussian potential profiles, but their bracket is an author expectation, not a computed or corrected result. The normalized-model conclusion remains conditional on calibration.",
                "(reported)",
            ),
            "eq-parameter-amplitude-transfer": (
                "K(k)=-alpha+(r0/2)*k^2; f(k)=1/(K(k)-i*k), k>0.",
                "|delta_alpha|<=e_alpha and |delta_r0|<=e_range imply",
                "|delta_f|<=(e_alpha+(k^2/2)*e_range)/k^2.",
                "At k=1, r0=0, alpha=1 and alpha=-1 give different amplitudes (-1+i)/2 and (1+i)/2.",
                "Both have the same S-wave cross section 4*pi*|f|^2=2*pi.",
                "The source-only consumer imports public frameworks, not Bethe or production countermodels. These are dimensionless on-shell tests of the two-parameter response, not fixed-potential reconstructions or empirical fits.",
                "(reuse)",
            ),
            "eq-charge-physical-controls": (
                "J_a(r)=(r/a)^2*(1-r/a)^2 on [0,a], zero outside: integral |J_a|=a/30, integral |J_a/r|=1/12.",
                "For a=1/120 the unweighted 1/120 bound holds and the weighted one fails.",
                "phi_e(r)=1+(1-e)*r^2: at r=1, e=1/100 versus 1/50 changes value by 1/100 and slope by 1/50, but F by 100.",
                "At D=2, r_hat=1/10, q=0: the rational readout is 5/23 while alpha_first=1/5.",
                "Dimensionless, explicitly constructed norm and inversion diagnostics. They test missing controls without claiming a fixed-potential scattering realization.",
                "(test)",
            ),
        },
        "BlattJackson1949": {
            "eq-interpolation-accuracy": (
                "|q(x)−s| ≤ εs", "ε=1/5000=0.02%", "s>0",
                "q(x)/(1+ε) ≤ s ≤ q(x)/(1−ε)",
                "The error estimate is an explicit input, not a newly proved numerical accuracy result.",
            ),
            "eq-literal-yukawa-interpolation": (
                "(1−3.5093x+2.0354x2)/(1−4.1348x+3.7072x2)",
                "qY,I(9/25) = −2749/50468 < 0.",
                "9/25 lies inside the printed interval and the denominator is nonzero.",
            ),
            "literal-table-accuracy-scope": (
                "Lean rejects the unrestricted positive-depth accuracy claim over the whole printed interval.",
                "No coefficient is silently corrected, and no author-approved erratum or physical realizability of this input is asserted.",
                "Selected physical accuracy remains an explicit condition of the application",
                "These are numerical inference tests, not reconstructed nuclear potentials.",
            ),
            "eq-schwinger-functional": (
                "W = -2*mu*V/hbar^2, with hbar>0 and mu>0.",
                "G_k(r,s) = sin(k*min(r,s))*cos(k*max(r,s))/k.",
                "L_k[u] = (1/k) integral_0^infinity (W u)(r)*sin(k*r) dr.",
                "Q_k(u,v) = integral (W u)*v - integral integral (W u)(r)*G_k(r,s)*(W v)(s) dr ds.",
                "F_k[u] = Q_k(u,u)/L_k[u]^2, with L_k[u]!=0.",
                "A local potential multiplies u(r); a nonlocal one acts through its integral kernel.",
            ),
            "eq-stationarity": (
                "dF[u+t*v]/dt at t=0 = 2*(Q(u,v)*L[u]-Q(u,u)*L[v])/L[u]^3.",
                "F[u+e]-F[u] = (Q(e,e)-F[u]*L[e]^2)/L[u+e]^2.",
                "The error identity uses the Euler pairing at u and nonzero trial overlap.",
            ),
            "eq-normalized-variational-control": (
                "u_0(0)=0, -u_0''=W u_0, and u_0(r)+alpha*r tends to 1 as r tends to infinity.",
                "Regular integral meaning: u_0(r)=s*r-integral_0^r (r-t)*(W u_0)(t) dt, for one slope s and locally integrable W u_0.",
                "The integral equation allows finite potential steps without pointwise second differentiability at the step.",
                "u_normalized = u_exact/L_k[u_exact]; e_k=u_0-u_normalized.",
                "E_k = sqrt(integral |W e_k|^2).",
                "For all 0<k<R: |L_k[u_0]|>=b>0, |Q_k(e_k,e_k)-F_k[u_normalized]*L_k[e_k]^2|<=C*E_k^2, and E_k<=A*k^2.",
                "Therefore |F_k[u_0]-F_k[u_exact]|<=(C*A^2/b^2)*k^4.",
                "explicit sufficient analytic obligations, not a proof that all short-range potentials satisfy them.",
            ),
            "eq-zero-energy-regularity-control": (
                "u_bad(0)=0 and u_bad(r)=1 for r>0; its first and second derivatives vanish at every positive radius, and W u_bad=0.",
                "The far-field limit is 1, but a regular free radial solution would require u_bad(r)=s*r for one slope s.",
                "At r=1 and r=2 this would require s=1 and 2*s=1, a contradiction.",
                "An unphysical radial candidate, not an admissible scattering solution.",
            ),
            "eq-schwinger-operator-controls": (
                "L(x)=x0, Q_ind(x,x)=x0^2+x1^2-x2^2.",
                "F(1,0,0)=1; F(1,t,0)=1+t^2; F(1,0,t)=1-t^2.",
                "Q_plus=x0^2+x1^2+x2^2 gives F>=1; Q_minus=x0^2-x1^2-x2^2 gives F<=1, for x0!=0.",
                "F(lambda*(1,1,0))-F(lambda*(1,0,0))=1 for lambda!=0, although absolute wave error tends to zero as lambda tends to zero.",
                "Computed method-level operator controls, not microscopic nuclear potential fits.",
            ),
            "eq-effective-range": (
                "lim(k->0+) phase(k)=-alpha; lim(k->0+) (phase(k)+alpha)/k^2=r0/2.",
                "A uniform quartic remainder is retained, not all-orders equality.",
            ),
            "eq-shared-effective-range-expansion": (
                "F_ERE(k)=-alpha+(r0/2)*k^2; F(k)=k*cot(delta(k)).",
                "Uniform contract: R>0, C>=0, and |F(k)-F_ERE(k)|<=C*k^4 for every 0<k<R.",
                "lim_(k->0+) F(k)=-alpha; lim_(k->0+) (F(k)+alpha)/k^2=r0/2.",
                "Any second controlled expansion of this same F has the same alpha and r0.",
                "The physical-to-trial and trial-to-polynomial bounds are composed; a positive overlap lower bound remains an explicit input.",
            ),
            "eq-schwinger-quartic-control": (
                "A computed stationary family has exact phase=1+k^4 and fixed-trial phase=1+2*k^4.",
                "The actual first two coefficients are 1 and 0, while trial error=k^4 and exact phase!=1 for k>0.",
                "The quartic term is computed from the same bilinear functional, not assigned as an independent error field.",
            ),
            "eq-radial-decay-to-source-zero": (
                "u_ext(r)=A exp(-gamma*r)+B exp(gamma*r), gamma>0.",
                "u_ext tends to zero at infinity iff B=0.",
                "Source convention: k=-i*gamma, A=1, B=-S(-i*gamma).",
                "The actual wave is nonzero, regular at r=0, and decaying; its matched growing coefficient therefore vanishes.",
                "This exact step uses neither the effective-range approximation nor the later iterative formula.",
            ),
            "eq-guarded-cotangent-continuation": (
                "S=(cot(delta)+i)/(cot(delta)-i), with cot(delta)-i!=0.",
                "S(-i*gamma)=0 implies cot(delta)=-i.",
                "k*cot(delta)=-alpha+r0*k^2/2-delta_bind at k=-i*gamma.",
                "Therefore gamma=alpha+r0*gamma^2/2+delta_bind.",
                "The phase remainder and its control are retained; a totalized quotient at a pole is not a physical S zero.",
            ),
            "eq-bound-range-inference-error": (
                "delta_bind=gamma-alpha-r0*gamma^2/2.",
                "r_inferred=2*(gamma-alpha)/gamma^2, gamma>0.",
                "r_inferred-r0=2*delta_bind/gamma^2.",
                "|r_inferred-r0|<=2*C*r0^3*gamma^2.",
                "A controlled residual is not a zero residual; positive roots of the truncated quadratic are not automatically physical bound states.",
            ),
            "eq-bound-iteration-control": (
                "alpha>0, r0>=0, 0<gamma<=2*alpha, r0*alpha<=1/2, C>=0.",
                "|delta_bind|<=C*r0^3*gamma^4.",
                "0<=theta<1, C*(r0*gamma)^3<=theta implies |delta_bind|<=theta*gamma.",
                "R55=gamma-(alpha+r0*alpha^2/2+r0^2*alpha^3/2).",
                "|R55|<=(5+48*C)*r0^3*alpha^4.",
                "sufficient quantitative reconstruction bounds, not numerical error estimates printed by the authors.",
                "R55 is computed, not an independent data field.",
                "The uniform family theorem requires one common C on a positive parameter interval.",
            ),
        },
        "CallenWelton1951": {
            "eq-periodic-cycle-power": (
                "F=-i V0; U=F/Zimp; V(t)=Re(F exp(i omega t)); u(t)=Re(U exp(i omega t)).",
                "V(t)=V0 sin(omega t); omega>0 and Zimp!=0.",
                "P_cycle=integral_0^(2*pi/omega) V(t) u(t) dt / (2*pi/omega).",
                "P_cycle=V0^2 Re(Zimp)/(2 |Zimp|^2).",
            ),
            "eq-canonical-absorption-power": (
                "Gamma_abs=pi V0^2 C_forward/(2 hbar).",
                "Gamma_emit=pi V0^2 C_backward/(2 hbar).",
                "Gamma_emit=exp(-hbar*omega/(kT)) Gamma_abs.",
                "P_abs=hbar*omega*(Gamma_abs-Gamma_emit)=pi V0^2 omega Cminus/2.",
                "P_cycle=P_abs and V0!=0 imply Re(Zimp)=pi omega |Zimp|^2 Cminus.",
            ),
            "eq-commutator-velocity-readout": (
                "Qdot_ij=(i/hbar)(E_i-E_j) Q_ij is the derivative of Q_ij(t) at t=0.",
                "Energy-diagonal entries have Qdot_ii=0.",
                "At gap hbar*omega, each ordered Qdot spectrum equals omega^2 times its Q spectrum.",
                "For a finite positive-gap integral: integral f(Delta) dDelta=hbar integral f(hbar*omega) domega.",
            ),
            "eq-measured-frequency-integral": (
                "The readout uses an actual measure mu; pushforward by omega is Lebesgue measure on (0,infinity).",
                "N_total=integral N(omega) domega; N_classical_total=integral (2/pi) R(omega) kT domega.",
                "N, R*E, and R are integrable in the finite readout.",
                "N_total=(2/pi) integral R(omega) E(omega) domega is derived from the pointwise relation.",
            ),
            "eq-classical-error-control": (
                "tau=kT>0; Delta=hbar*omega>0; E=tau plus a controlled quantum correction.",
                "|E-tau| <= Delta/2.",
                "Delta <= 2 epsilon tau and R>=0 imply |N-N_classical| <= epsilon N_classical.",
            ),
            "eq-integrated-classical-control": (
                "epsilon>=0; almost everywhere with R(omega)!=0, hbar*omega <= 2 epsilon kT.",
                "Together with finite integrals, |N_total-N_classical_total| <= epsilon N_classical_total.",
                "The exact quantum route does not require this classical regime.",
            ),
            "eq-zero-probe-control": (
                "Two-level Gibbs weights are (2/3,1/3); hbar=kT=1; omega=log(2).",
                "R0=3/(pi log(2)); choose Zimp=2R0 and V0=0.",
                "P_cycle=P_abs=0, but N=36/pi^2 while (2/pi) Re(Zimp) E=18/pi^2.",
            ),
            "eq-reactance-and-peak-control": (
                "Force phasor i and velocity phasor 1 have zero average power, although |i|^2=1.",
                "Force and velocity phasors both 1 have average power 1/2, not 1.",
                "Dissipation uses the in-phase response and the peak-amplitude cycle coefficient.",
            ),
            "eq-finite-classical-controls": (
                "A finite bin with kT=1, hbar*omega=log(2), R=pi has N_total=3 log(2) and N_classical_total=2.",
                "It satisfies the epsilon=1/2 comparison but these two values are unequal.",
                "At kT=1/2 the quantum formula still holds, while the same selected classical criterion fails.",
                "The bin uses a Dirac measure; it is not Lebesgue angular-frequency measure.",
            ),
            "eq-selected-band-error-control": (
                "Two finite bins have kT=hbar=R=1 and frequencies log(2), 8 log(2).",
                "The first bin satisfies the epsilon=1/2 small-gap condition.",
                "The actual summed noise violates the epsilon=1/2 integrated classical bound.",
            ),
            "eq-nonintegrable-quantum-control": (
                "On the actual positive angular-frequency continuum, take hbar=kT=R=1.",
                "N(omega)=(2/pi) E(omega) satisfies the pointwise quantum relation.",
                "This N is not integrable: the relation alone does not define a finite total force variance.",
            ),
            "eq-positive-canonical-response": (
                "At the selected positive gap Delta=hbar*omega, C_full=K_beta(Delta) J!=0.",
                "K_beta(Delta)=(1-exp(-beta Delta))/Delta; C_full=f at nonzero gap.",
                "This shared-kernel corollary does not extend the force-noise formula to zero gap.",
            ),
            "eq-positive-atomic-density-control": (
                "E=(0,log(2)), beta=1, Q=sigma_x: the positive spectral atom has mass 2/3.",
                "An ordinary integrable energy-gap density gives every singleton mass zero.",
                "The finite line cannot itself realize the source's continuous density-of-states model.",
            ),
            "eq-canonical-band-reconstruction": (
                "For every measurable band B inside W: F_resolved(B)=F_canonical(B) and B_resolved(B)=B_canonical(B).",
                "Canonical weights integrate p_i Q_ij Q_ji and p_j Q_ij Q_ji over E_j-E_i in B.",
                "Both kernels are integrable; the resulting complex spectral measures agree on W.",
                "The source J uses an energy-gap reference: dDelta=hbar*domega.",
            ),
            "eq-full-coordinate-band": (
                "B lies in the positive energy window W.",
                "Cplus_canonical(B) = 2 integral_{Delta in B} E_beta(Delta) f(Delta) dnu.",
                "The energy factor stays inside the integral; the weighted integrand is integrable.",
                "This is coordinate spectral weight, not the force-noise variance.",
            ),
            "eq-band-multiplicity-control": (
                "Fixed H, beta, Q=sigma_x: canonical total forward weight=1.",
                "Replacing only the reference measure nu by 2nu gives total forward weight=2.",
                "Every local nonzero-gap FDT survives; canonical band reconstruction fails.",
            ),
            "eq-fixed-hamiltonian-coordinate": (
                "All frequency slices share E_n, beta, and Q_ij.",
                "Q_ij(t) = exp(i(E_i-E_j)t/hbar) Q_ij.",
                "The selected hbar and k match the generalized-Nyquist readout.",
            ),
            "eq-fixed-coordinate-reversal-control": (
                "Same H and p=(2/3,1/3), Q=sigma_x: F_positive=2/3, F_negative=1/3.",
                "Replacing Q by 2Q only on the negative slice gives F_negative=4/3.",
                "Its local thermal FDT still holds, but the original fixed-Q line matching fails.",
            ),
            "eq-canonical-transition-weights": (
                "Z = integral exp(-beta E(s)) dmu(s).",
                "p(s) = exp(-beta E(s))/Z; integral p(s) dmu(s) = 1.",
                "Integrable Boltzmann weight; Z > 0; beta = 1/(kT) > 0.",
            ),
            "eq-canonical-spectral-balance": (
                "Delta = E(final)-E(initial) = hbar omega > 0 almost everywhere.",
                "J = integral p(initial)|Q_initial,final|^2 dnu.",
                "r = exp(-beta Delta); Cminus = (1-r)J; Cplus = (1+r)J.",
                "Hermiticity and integrability are explicit; J > 0 selects an active frequency.",
            ),
            "eq-source-matrix-prefactors": (
                "R = pi omega |Zimp|^2 Cminus.",
                "N = |Zimp|^2 hbar omega^2 Cplus.",
            ),
            "eq-derived-force-noise": (
                "N = (2/pi) R E_beta(Delta).",
                "E_beta(Delta) = Delta/2 + Delta/(exp(beta Delta)-1).",
                "Classical comparison is separate, not exact at finite gap.",
            ),
            "eq-full-versus-symmetrized-control": (
                "Two-level Gibbs probabilities: (2/3, 1/3); Delta = log(2).",
                "For Q = sigma_x: Cplus = 1, but the symmetrized half-sum is 1/2.",
                "This finite control is not a dense-spectrum golden-rule realization.",
            ),
        },
        "Kubo1957": {
            "eq-shared-imaginary-time-trace": (
                "C_full(t)=integral_0^beta Tr(rho exp(lambda H) A exp(-lambda H) B(t)) d lambda.",
                "The shared finite operator model uses the same H, rho, and U(t).",
                "dC_full/dt=-phi_AB(t).",
                "Force-removal relaxation remains Phi(t)=C_full(t)-beta*I_AB.",
                "Nakano's current kernel uses the full integral; these physical roles are not identified.",
                "This common canonical correlation does not establish a continuum spectrum, ordinary DC convergence, or macroscopic relaxation.",
            ),
            "eq-static-separation": (
                "F_epsilon(s)=a exp(epsilon*s) for s<=0, and 0 for s>0.",
                "T_epsilon(phi,t)=integral_t^infinity phi(u) exp(-epsilon*u) du.",
                "delta B_epsilon(t)=a exp(epsilon*t) T_epsilon(phi,t), for t>=0.",
                "Phi(t)=lim_{epsilon->0+} T_epsilon(phi,t).",
                "A nonzero a and the actual density-limit readout identify Phi.",
            ),
            "eq-abel-relaxation-normalization": (
                "C_full'(t)=-phi(t), from the same canonical operators.",
                "T_epsilon(phi,t)=C_full(t) exp(-epsilon*t)-epsilon*T_epsilon(C_full,t).",
                "epsilon*T_epsilon(C_full,t) -> beta*I_AB.",
                "Therefore Phi(t)=C_full(t)-beta*I_AB.",
                "I_AB retains all equal-energy blocks, including degenerate off-diagonal entries.",
            ),
            "eq-relaxation-admittance": (
                "L_epsilon(f)=integral_0^infinity f(t) exp(-epsilon*t-i*omega*t) dt.",
                "chi_epsilon=(phi(0)+L_epsilon(phi'))/(epsilon+i*omega).",
                "chi_epsilon=Phi(0)-(epsilon+i*omega)*L_epsilon(Phi).",
                "omega!=0: finite chi derives L(Phi)=(Phi(0)-chi)/(i*omega).",
                "omega=0: the Abel tail gives chi(0)=Phi(0).",
                "A finite half-line transform of Phi is not required at zero frequency.",
            ),
            "eq-finite-cutoff-density": (
                "nu_ij=(E_j-E_i)/hbar; c_ij=A_ij*(p_j-p_i).",
                "delta rho_ij(t)=(i/hbar)*a*c_ij*exp(i*nu_ij*t)",
                "*exp((epsilon-i*nu_ij)*min(t,0))/(epsilon-i*nu_ij).",
                "Fixed epsilon>0: the density perturbation vanishes in the remote past.",
                "After cutoff t>0 it obeys the free weak Hamiltonian equation.",
                "Finite matrices prove the source integral, trace interchange, and fixed-time Abel readout.",
            ),
            "eq-abel-nonsettling-control": (
                "Same canonical system: beta=1, hbar=2, E=(0,log 2), A=sigma_x, B=sigma_y.",
                "Phi(t)=-2*sin(log(2)*t/2)/(3*log 2).",
                "Its actual density has an Abel relaxation readout at every fixed t>=0.",
                "Two diverging time sequences give different values: no ordinary late-time limit exists.",
            ),
            "eq-isolated-gibbs-preparation-control": (
                "H_0=0; rho_0=I/2; beta=1; A=B=sigma_z.",
                "C_full(t)=1; phi(t)=0; Phi(t)=0.",
                "Isolated cutoff preparation: delta B_1=0.",
                "Same force Hamiltonian H'=-a*sigma_z, but perturbed-Gibbs equilibration:",
                "rho_a=diag(exp(a),exp(-a))/(exp(a)+exp(-a)).",
                "B_Gibbs(a)=(exp(a)-exp(-a))/(exp(a)+exp(-a)); B_Gibbs'(0)=1.",
                "Both states are normalized and positive; their susceptibilities differ.",
            ),
            "eq-zero-removal-probe": (
                "a=0: every reported curve gives the same zero density-limit readout.",
                "In the degenerate canonical model the true Phi is 0, not the reported constant 1.",
                "The nonzero-probe condition is necessary for identifying the time curve.",
            ),
            "eq-response-setup": (
                "H_lambda(t) = H_0 - lambda*A*F(t).",
                "F(t), delta f_1(t), and weak delta rho_1(t) tend to zero in the remote past.",
                "The physical setup selects a weak force and a first-order coefficient.",
            ),
            "eq-density-evolution": (
                "d(delta f_1)/dt = {H_0,delta f_1} - F(t){A,f_0}.",
                "i*hbar*d(delta rho_1)/dt = [H_0,delta rho_1] - F(t)[A,rho_0].",
                "{A,B}=sum(A_q B_p-A_p B_q); [A,B]=AB-BA.",
            ),
            "eq-density-probability": (
                "integral {A,f_0} dGamma = 0, with integrable density and measured sources.",
                "Therefore integral delta f_1 dGamma = 0; Tr(delta rho_1)=0.",
                "No net probability flux does not remove every observable-weighted boundary term.",
            ),
            "eq-after-effect-formula": (
                "delta B_1(t) = -integral_{s<=t} integral {A,f_0} B(t-s) dGamma F(s) ds.",
                "phi_classical(tau) = -integral {A,f_0} B(tau) dGamma.",
                "delta B_1(t) = integral_{s<=t} phi_classical(t-s) F(s) ds.",
            ),
            "eq-quantum-after-effect": (
                "B(tau)=U(-tau) B U(tau); U(0)=1.",
                "d Tr(U(t) C)/dt=-(i/hbar) Tr(H_0 U(t) C) for separating admitted evolution probes.",
                "phi_quantum(tau)=-Tr([A,rho_0] B(tau))/(i*hbar).",
                "delta B_1(t)=Tr(delta rho_1(t) B)=integral_{s<=t} phi_quantum(t-s) F(s) ds.",
                "Hermitian data and admitted trace operations make the real-force response real.",
            ),
            "eq-response-result": (
                "Lower density solutions + phase-volume and trace domains",
                "imply first-order mean formulas and probability preservation.",
                "This time-domain result needs neither finite periodic gain nor a nonzero selected response.",
            ),
            "eq-evolution-probe-domains": (
                "Density tests include 1; evolution probes C are a separate domain.",
                "Tr(U(t) C) and Tr(H U(t) C) must both be admitted.",
                "Equal Tr(X C) for every admitted evolution probe implies equal X.",
                "The weak generator fixes H for a given U, not existence of U from H.",
            ),
            "eq-infinite-trace-domain-control": (
                "n=0,1,...: E_n=n+1; beta=log(2); p_n=2^(-n-1); sum p_n=1.",
                "|U_n(t)|=1, so the unweighted diagonal series is not absolutely summable.",
                "Rank-one diagonal probes give finite sums and separate diagonal operators.",
                "The candidate H=sigma_z, U=1 passes the identity-only trace test but fails separation.",
            ),
            "eq-common-operator-representation": (
                "One linear coefficient map represents H, rho, U(t), A, and B.",
                "It is injective, sends 1 to delta_ij, and respects adjoints; state measure is counting.",
                "(H X)_ij=E_i X_ij; (X H)_ij=X_ij E_j.",
                "(rho X)_ij=p_i X_ij; (X rho)_ij=X_ij p_j; p_i=exp(-beta E_i)/Z.",
                "(U(t) X)_ij=exp(-i E_i t/hbar) X_ij.",
                "(X U(t))_ij=X_ij exp(-i E_j t/hbar).",
                "Admitted products have integrable double sums and Tr(XY)=sum_ij X_ij Y_ji.",
            ),
            "eq-operator-to-spectral-response": (
                "Delta_ij=E_j-E_i.",
                "phi(t)=(1/(i*hbar)) sum_ij exp(i Delta_ij t/hbar)(p_i-p_j) A_ij B_ji.",
                "Removing full equal-energy blocks leaves this response unchanged.",
                "C_full(t)=sum_ij exp(i Delta_ij t/hbar) K_beta(Delta_ij) p_i A_ij B_ji.",
                "Derivative-sum interchange implies d C_full(t)/dt=-phi(t).",
                "Finite matrix systems prove the representation and interchange.",
            ),
            "eq-physical-canonical-operator-control": (
                "E=(0,log 2); beta=1; hbar=2; A=sigma_x; B=sigma_y.",
                "rho=diag(2/3,1/3); U(t)=diag(1,exp(-i log(2)t/2)).",
                "phi(t)=[exp(i log(2)t/2)+exp(-i log(2)t/2)]/6; phi(0)=1/3.",
                "Keeping U,rho,A,B but replacing declared H by 2H preserves that kernel.",
                "The changed candidate fails the common Hamiltonian representation.",
            ),
            "eq-abel-readout": (
                "chi_epsilon(omega)=integral_0^infinity phi(tau) exp(-epsilon*tau-i*omega*tau) d tau.",
                "epsilon>0: actual integrability; chi=lim_{epsilon->0+} chi_epsilon.",
                "F_epsilon(t)=a exp((epsilon+i*omega)t), reconstructed from two real forces.",
                "At every fixed t, the complexified density mean tends to a exp(i*omega*t) chi.",
                "The real force has the real part of that mean. No uniform-in-time convergence is asserted.",
            ),
            "eq-retarded-resonance-control": (
                "H_0=0; rho_0=diag(1,0); A=sigma_y; B=sigma_x; hbar=1.",
                "F(t)=exp(t): delta B_1(t)=-2 exp(t); phi(tau)=-2.",
                "chi_epsilon(omega)=-2/(epsilon+i*omega).",
                "At omega=1 the Abel gain is 2i; at omega=0 no finite Abel gain exists.",
                "The unregulated omega=1 integrand is not absolutely integrable.",
            ),
            "eq-finite-amplitude-control": (
                "Same driven Hamiltonian and retarded unitary preparation:",
                "exact Delta B(0)=-sin(2 lambda); first-order prediction=-2 lambda.",
                "They differ for every lambda>0, including arbitrarily small finite lambda.",
                "A trace-one first-order truncation can have a negative quadratic expectation.",
            ),
            "eq-full-canonical-response": (
                "K_beta(Delta) = integral_0^beta exp(-lambda Delta) d lambda.",
                "K_beta(0)=beta; for Delta!=0, K_beta(Delta)=(1-exp(-beta Delta))/Delta.",
                "C_full(Delta)=K_beta(Delta) F; g=E_beta(Delta) C_full(Delta), for beta>0.",
                "At zero gap, C_full=beta*F and commutator=0.",
            ),
            "eq-static-invariant-covariance": (
                "chi_iso(0)=C_full(all gaps)-beta*I_AB.",
                "chi_T=C_full(all gaps)-beta*<A><B>.",
                "I_AB=<A_invariant B_invariant>=F_canonical({0}).",
                "chi_T-chi_iso(0)=beta*(I_AB-<A><B>).",
            ),
            "eq-bath-bridge": (
                "beta>0: chi_iso(0)=chi_T iff I_AB=<A><B>.",
                "The separate ergodic-and-bath bridge supplies exact invariant factorization.",
                "A large finite bath alone does not prove exact equality.",
            ),
            "eq-static-spectral-atom-control": (
                "H=0; beta=1; p=(1/2,1/2); A=B=sigma_z.",
                "I_AB=1; C_full(all gaps)=1; <A>=<B>=0.",
                "chi_iso(0)=0, while chi_T=1.",
                "The zero-gap spectral atom has mass 1, not an ordinary integrable density.",
            ),
            "eq-driving-zero-not-internal-gap-zero": (
                "omega_drive=0: chi_iso(0)=C_full({Delta: Delta!=0}).",
                "For E=(0,log(2)), beta=1, A=B=sigma_x: F_canonical({0})=0.",
                "Nevertheless chi_iso(0)=2/(3 log(2))!=0.",
                "Zero driving frequency is not the zero internal transition gap.",
            ),
            "eq-canonical-band-reconstruction": (
                "For every measurable B inside W, both resolved ordered weights equal the canonical state-pair integrals.",
                "Kernels: p_i A_ij B_ji and p_j A_ij B_ji; selected pairs have E_j-E_i in B.",
                "Measurability and integrability are explicit; countably additive complex measures agree on W.",
            ),
            "eq-weighted-band-theorem-three": (
                "B is measurable, lies inside W, and excludes zero gap.",
                "(F_canonical(B)+B_canonical(B))/2 = integral_{Delta in B} E_beta(Delta) f_BA(omega) dnu.",
                "Delta=hbar*omega; the energy-dependent factor remains inside the integral.",
                "An ordinary Fourier-density reading additionally uses angular-frequency volume as reference.",
            ),
            "eq-band-multiplicity-control": (
                "Same H, beta, and operators: the canonical total forward weight is 1.",
                "Doubling only the reference measure gives weight 2, with every local nonzero-gap FDT unchanged.",
                "Fixed-system pointwise FDT therefore does not establish canonical spectral multiplicity.",
            ),
            "eq-fixed-correlation-system": (
                "One Hamiltonian energy function, beta, and observable pair serve every frequency.",
                "A_dynamic = A-A_invariant; B_dynamic = B-B_invariant.",
                "InvariantPart(A_dynamic) = InvariantPart(B_dynamic) = 0.",
            ),
            "eq-fixed-hamiltonian-time-phase": (
                "p_i A_ij(t1) B_ji(t2) = exp(i Delta (t2-t1)/hbar) p_i A_ij B_ji.",
                "A common time shift leaves this integrand unchanged.",
                "Delta=hbar omega and hbar!=0: exp(-i omega t) p_i A_ij B_ji(t) = p_i A_ij B_ji.",
            ),
            "eq-invariant-energy-dynamics": (
                "[H,A]_ij = (E_i-E_j) A_ij; [H,A]=0 iff A_invariant=A.",
                "H=0 and A=sigma_x: A(t)=A for all t, but A_01=1.",
                "At nonzero gap, invariant subtraction leaves F and B unchanged.",
            ),
            "eq-undamped-thermal-line": (
                "For the active two-level sigma_x line, |line(t)|=2/3 for every real t.",
                "Its thermal FDT holds, but line is not in L1(Real,dt).",
                "A discrete spectral coefficient is not an ordinary integrable Fourier transform.",
            ),
            "eq-canonical-complex-spectrum": (
                "F = integral p(initial) A_initial,final B_final,initial dnu.",
                "B = integral p(final) A_initial,final B_final,initial dnu.",
                "E(final)-E(initial) = Delta almost everywhere; B = exp(-beta Delta) F.",
            ),
            "eq-derived-section-four-fdt": (
                "beta > 0; Delta = hbar omega != 0.",
                "f = (F-B)/Delta; g = (F+B)/2.",
                "g = E_beta(Delta) f; E_beta(Delta) = (Delta/2)coth(beta Delta/2).",
                "No reality or positivity is assumed for a cross spectrum.",
            ),
            "eq-hermitian-cross-control": (
                "p = (2/3, 1/3); A = sigma_x; B_operator = sigma_y.",
                "F = 2i/3; B = i/3; g = i/2.",
                "Both observables are Hermitian, but this cross spectrum is not real.",
            ),
            "eq-invariant-zero-frequency": (
                "H = 0; p = (1/2, 1/2); A = sigma_z; Tr(rho A) = 0.",
                "Static fluctuation = 1; commutator = 0; totalized (F-B)/0 = 0.",
                "E_1(0) = 1 does not turn 1 into 1*0.",
                "A_invariant(i,j) = A(i,j) when E_i = E_j, including degenerate off-diagonal entries.",
                "Mean centering is weaker than invariant subtraction.",
            ),
            "eq-fourier-sign-control": (
                "(4.7): exp(-i omega t); last integral printed in (4.14): exp(+i omega t).",
                "Consistent self-spectrum: f_minus = ((1-r)/Delta) F.",
                "Literal mixed-sign reading: f_minus = ((1-r)/Delta) B.",
                "For the two-level control, F = 2/3 and B = 1/3, so these readings differ.",
                "The checked route uses the consistent negative-sign spectral representation, not the literal mixed-sign equality.",
            ),
        },
        "Nakano1956": {
            "eq-canonical-operator-trace": (
                "H and the current operators share one faithful energy representation.",
                "G=exp(-beta H); Z=Tr(G)>0; <X>=Tr(G X)/Z.",
                "j_mu(t)=exp(+i H t/hbar) j_mu exp(-i H t/hbar).",
                "C_mu_nu(t,lambda)=Tr(G exp(lambda H) j_nu exp(-lambda H) j_mu(t))/Z.",
                "phi_mu_nu(t)=integral_0^beta C_mu_nu(t,lambda) d lambda.",
                "Common-Hamiltonian and trace-product domains, imaginary-time interchange, and spectral summability are explicit. The spectral answer is derived, not supplied.",
            ),
            "eq-equal-energy-canonical-weight": (
                "q_mn=integral_0^beta exp(-beta E_m) exp(-lambda*(E_n-E_m)) d lambda.",
                "E_m!=E_n: q_mn=(exp(-beta E_n)-exp(-beta E_m))/(E_m-E_n).",
                "E_m=E_n: q_mn=beta*exp(-beta E_m).",
                "Diagonal and degenerate off-diagonal entries retain the equal-energy term.",
                "The equal-energy value follows from equation (2), not totalized division by zero.",
            ),
            "eq-physical-polarization-current": (
                "H=diag(0,log 2); beta=1; hbar=log 2; P=sigma_x.",
                "j=(i/hbar)[H,P]=sigma_y; dP(t)/dt=j(t).",
                "rho=diag(2/3,1/3).",
                "phi_jj(t)=2*cos(t)/(3*log 2); phi_jj(0)>0.",
                "This is a finite Hamiltonian current diagnostic, not a thermodynamic conductor or a measured conductivity.",
            ),
            "eq-current-dc-boundary": (
                "integral_0^T phi_jj(t) dt=2*sin(T)/(3*log 2).",
                "Neither phi_jj(t) nor its primitive has an ordinary limit at +infinity.",
                "The positive-time current kernel is not absolutely integrable.",
                "The spectral formula alone supplies neither DC convergence nor the separately assumed late-time relaxation.",
            ),
            "eq-degenerate-observable-boundary": (
                "H=0; rho=I/2; beta=1; hbar=1; A=sigma_x; <A>=0.",
                "Full imaginary-time correlation=1.",
                "Naive zero-gap quotient=0; invariant-subtracted correlation=0.",
                "For every finite P, (i/hbar)[H,P]=0: this A is not a polarization current.",
                "A positive Gibbs state and a Hermitian observable do not establish electrical-current semantics.",
            ),
            "eq-regular-pulse-response": (
                "With only past force component nu: J_mu(t)=integral_{s<=t} F_nu(s) phi_mu_nu(t-s) ds.",
                "Equal past fields almost everywhere and equal kernels give equal current.",
                "With the same kernels and integrable histories: J(F1+F2)=J(F1)+J(F2).",
                "delta J_mu(a;t,s)=a integral_{u<=t} phi_mu_nu(t-u) d delta_s(u).",
                "For s<t this is a phi_mu_nu(t-s); for s>t it is 0.",
                "The amplitude derivative at a=0 is the computed impulse kernel.",
                "Control: phi(tau)=exp(-tau), F(s)=1 only at s=0.",
                "J(1)=0, but the unit Dirac impulse gives exp(-1) != 0.",
                "Regular linearized response, with integrability and nonzero readout required for a nonvacuous ordinary convolution. Physical impulse witnesses exclude equal times. A point-height function is not an impulse area; the control is not a microscopic conductor or a derived relaxation approximation.",
            ),
            "eq-static-kernel-readout": (
                "R_phi(omega)=integral_0^infinity exp(+i omega tau) phi_mu_mu(tau) d tau.",
                "Equation (5): R_phi(0)=integral_0^infinity phi_mu_mu(tau) d tau=sigma_mu.",
                "Integrability and sigma_mu != 0 give a nonvacuous zero-frequency response.",
                "The exact static-conductivity formula is an input. No Markovian approximation, fluid noise normalization, or equality of finite-frequency and static response is supplied by this specialization.",
            ),
        },
        "ForsterNelsonStephen1977": {
            "eq-force-probe-fdt": (
                "v_old(a) = zeta v_new((b/zeta) a), locally at a=0; b=exp(alpha).",
                "G_R,old = d v_old/da at 0 = b G_R,new; zeta != 0.",
                "chi=D0/nu0; G=chi (G_R+conjugate(G_R))=2 chi Re(G_R).",
                "G(k,omega;lambda0)=b G(exp(l) k,b omega;lambda(l)).",
                "Both force derivatives, the velocity/force map, and Model-A FDT at both arguments are explicit inputs. The shell is positive, the infrared comparison domain is inhabited, and the reduced coupling is updated.",
            ),
            "eq-bare-causal-kernel": (
                "K0(tau)=exp(-nu0 k^2 tau); tau > 0.",
                "G_R0(k,omega)=integral_0^infinity exp(+i omega tau) K0(tau) d tau",
                "=1/(nu0 k^2-i omega).",
                "G0(k,omega)=2 D0 k^2/(omega^2+nu0^2 k^4).",
                "A nonzero impulse at s<t gives delta v(t)=a K0(t-s).",
                "Regular bare Gaussian transverse channel, nu0 > 0 and k > 0. The integral is convergent and its response nonzero. Different D0 values may retain the same response. No interacting-fluid solution or equal-time contact rule is inferred.",
            ),
            "eq-remainder-leading-log": (
                "nu'(k)=-chi/(16 pi k nu(k))+r(k); nu(Lambda)=nu0.",
                "B(k)=nu(k)^2+chi log(k)/(8 pi); B'(k)=2 nu(k) r(k).",
                "With r=0: nu(k)=nu0 sqrt(1+chi log(Lambda/k)/(8 pi nu0^2)).",
                "If |2 nu(x) r(x)| <= M for x in [k,Lambda),",
                "|nu(k)^2-[nu0^2+chi log(Lambda/k)/(8 pi)]| <= M (Lambda-k).",
                "0 < k <= Lambda; positive viscosity, nu0 > 0, and continuity up to the cutoff are required. The exact square root belongs to the explicitly truncated problem. The uniform budget M >= 0 is an additional input, not a consequence of the printed higher-order term.",
            ),
            "eq-complex-viscosity-response": (
                "R(k,omega;nu) = chi/(-i omega + k^2 nu); S(k,omega;nu) = 2 Re R(k,omega;nu).",
                "S = 2 chi k^2 Re(nu)/[(k^2 Re(nu))^2 + (k^2 Im(nu)-omega)^2].",
                "nu_s = (c^2/b) nu_t implies R_s(k,omega) = b R_t(c k,b omega), hence S_s = b S_t.",
                "chi > 0, k > 0, Re(nu_s) > 0, b > 0. The reverse viscosity inference requires full complex-response equality and a finite target denominator, not just equal real spectra.",
            ),
            "eq-coupled-zero-frequency": (
                "r0 = lambdaBar0^2/(16 pi); A = 1+2 r0 l; lambdaBar_l = lambdaBar0/sqrt(A).",
                "alpha = 2 l-log(A)/2; nu_R(k,0;lambdaBar0) = nu0 sqrt(1+2 r0 log(1/k)).",
                "nu_R(k,0;lambdaBar0) = exp(2 l-alpha) nu_R(exp(l) k,0;lambdaBar_l).",
                "S(k,0;lambdaBar0) = exp(alpha) S(exp(l) k,0;lambdaBar_l).",
                "d=2 one-loop zero-frequency ansatz; UV cutoff=1; l > 0, 0 < k < exp(-l), chi > 0, nu0 > 0. No finite-frequency or all-order equality, exact Navier-Stokes solution, or quantitative truncation bound is claimed.",
            ),
            "eq-two-shell-transport": (
                "k1 = exp(l1) k; omega1 = exp(alpha1) omega.",
                "G(k,omega;lambda0) = exp(alpha1+alpha2) G(exp(l1+l2) k,exp(alpha1+alpha2) omega;lambda2).",
                "With supplied residuals: E12 = E1 + exp(alpha1) E2.",
                "Both source formulas and the transformed second domain are required. lambda1 is the second bare coupling; alpha2 and lambda2 use that updated state. Both readouts use the same correlation family.",
            ),
            "eq-one-loop-running-state": (
                "At d=2: r = A_d lambdaBar^2; dr/dl = -2 r^2; dalpha/dl = 2-r.",
                "r(l;r0) = r0/(1+2 r0 l); alpha(l;r0) = 2 l-log(1+2 r0 l)/2.",
                "r(l2;r(l1;r0)) = r(l1+l2;r0).",
                "alpha(l1;r0) + alpha(l2;r(l1;r0)) = alpha(l1+l2;r0).",
                "For r0,l1,l2 > 0: alpha(l1;r0) + alpha(l2;r0) < alpha(l1+l2;r0).",
                "This is the explicit nonnegative two-dimensional one-loop flow, not an exact interacting-fluid solution or a bound on omitted couplings.",
            ),
            "eq-actual-regulated-mode-law": (
                "Lambda > 0; ell > 0; 0 < Lambda exp(-ell) < Lambda.",
                "Retained modes satisfy 0 < |k| < Lambda exp(-ell).",
                "sum_j k_j v_j(k,omega) = 0;",
                "v_j(-k,-omega) = conjugate(v_j(k,omega)); v_j(k,omega) = 0 for |k| > Lambda.",
                "q restricts the regulated field; mu_low = q_* mu.",
                "O(v) = Re(conjugate(v_i(k,omega)) v_j(k,omega)).",
                "O_* mu_low = (O o q)_* mu.",
                "With integrability, the two expectations are equal.",
                "A normalized regulated field law is required; no closed effective dynamics or unregulated spectral density is inferred.",
            ),
            "eq-computed-projector": (
                "Pij(k) = deltaij - kikj/|k|2,",
                "C = A P, A > 0, |k|2 > 0.",
                "sumi kiCij = 0,",
                "vTCv = (A/|k|2) sumi<j(kivj-kjvi)2 >= 0.",
                "The present paper adapter checks the three-dimensional realization.",
                "The shared Fourier contraction supports any finite dimension; it does not supply new RG results.",
            ),
        },
        "KolmogorovLocalStructure1941": {
            "eq-conditional-version-scope": (
                "mu = Law(U0); J_q = Law(U0,W_q).",
                "J_q = mu.compProd K_q = mu.compProd H_q implies K_q(u)=H_q(u) for mu-almost every u.",
                "For countably many probes, one probability-one set of actual samples supports agreement for every probe.",
                "The source's pointwise Definition 1 is preserved. LawClassLocallyHomogeneous is a separate weaker, version-invariant property. Per-probe almost-everywhere agreement is not silently made simultaneous over an uncountable family.",
            ),
            "eq-pointwise-version-access": (
                "Positive atom: mu({u}) > 0 implies K_q(u)=H_q(u).",
                "Alternatively, u in supp(mu) and K_q,H_q weakly continuous at u imply K_q(u)=H_q(u).",
                "Weak continuity: every bounded continuous f has continuous u -> integral f dK_q(u) at the selected velocity.",
                "Both kernels reconstruct the same actual joint law. Support and continuity of both versions are required in the second branch. These are explicit mathematical access qualifications; the source supplies no version-selection regularity.",
            ),
            "eq-finite-velocity-cell": (
                "C and A measurable; 0 < mu(C) < infinity.",
                "F_C(A)=J_q(C x A)/mu(C)=(1/mu(C)) integral_C K_q(u,A) dmu(u).",
                "F_C is normalized and independent of the reconstructing conditional version.",
                "mu(C)=0: actualCellDistribution(C)=None.",
                "This is conditioning on the actual measured velocity cell, not a zero measure assigned to a null event. No cell-to-point approximation or convergence rate is inferred.",
            ),
            "eq-local-velocity-cell": (
                "Physical cell: for mu|_C-almost every u, every moving sampled event X_i(u) lies in G.",
                "Then for P|_{U0 in C}-almost every sample, every actual moving event lies in G.",
                "Open G + finitely many admissible sampled points + u0 in supp(mu)",
                "imply some radius rho > 0 with a positive, physically admissible cell C=ball(u0,rho).",
                "Admissibility is checked under the restricted base-velocity law, not just at the nominal center. The same actual sample measure and velocity-dependent coordinates are retained.",
            ),
            "eq-qualified-moment-version": (
                "K and H reconstruct the same joint law and satisfy the pointwise access guard.",
                "Given the selected K/retained squared-moment correspondence with eta >= 0,",
                "the squared readout remains integrable under H(u0), and",
                "M_ret-eta <= integral W_i,j^2 dH(u0) <= M_ret+eta.",
                "The transfer uses equality of the selected measures and the existing integrability and moment-error premises. Weak continuity alone does not control unbounded second moments.",
            ),
            "eq-supported-null-control": (
                "z uniform on [-1/2,1/2]; U_z(x,t)=z e0; every actual increment is zero.",
                "u=0 lies in supp(mu), but mu({0})=0.",
                "K_q(u)=Dirac(0); H_q(u)=K_q(u) unless u=0, where H_q is the sign-shear joint law.",
                "At q=(e0,0), integral W_1^2 dK_q(0)=0 and integral W_1^2 dH_q(0)=1.",
                "The actual drift is regular and incompressible. Both kernel families reconstruct its actual joint laws. H is law-class homogeneous but not pointwise homogeneous; its null modification is not weakly continuous at zero.",
            ),
            "eq-off-support-control": (
                "Actual U(x,t)=e0, mu=Dirac(e0); q=(e0,0).",
                "K(u)=Dirac(0); H(u)=Dirac((u_0-1)e1).",
                "K(e0)=H(e0)=Dirac(0), but K(0) != H(0).",
                "Both versions are weakly continuous and reconstruct the same regular incompressible field's joint law. Zero is outside the actual velocity support. Continuity without support does not fix the off-support conditional value.",
            ),
            "eq-cell-point-controls": (
                "Sign shear U_z(x,t)=z x0 e1, P(z=+1)=P(z=-1)=1/2; q=(e0,0).",
                "At b=(e0,0), mu({e1})=1/2 and K_q(e1){W_1=1}=1.",
                "For C=all velocities, F_C{W_1=1}=1/2, so F_C != K_q(e1).",
                "Uniform-drift singleton: K_q(0)=Dirac(0) is normalized and weakly continuous, but F_{ {0} }=None.",
                "A finite-resolution law need not equal even a uniquely fixed atomic point law. A supported weakly continuous point value need not define a positive-probability singleton cell.",
            ),
            "eq-cell-geometry-control": (
                "Uniform drift, G={x_0 < 1/4}, b=(0,0), q=(0,1), nominal u0=0.",
                "The nominal sampled point lies in G; C=all velocities has probability 1.",
                "P(z in [1/4,1/2])=1/4; all these samples leave G.",
                "A smaller positive local ball is admissible, but the whole velocity cell is not.",
                "The actual moving point has x_0=z. An admissible center and positive cell probability do not preserve the source's local-region qualification.",
            ),
            "eq-uncountable-version-control": (
                "Uniform drift; q_r=(r e0,0), r real; K_r is the zero-increment kernel.",
                "H_r differs from K_r only at u=r e0, using the sign-shear law at q_r.",
                "For each real r, H_r and K_r reconstruct J_r and agree almost surely at realized U0.",
                "There is no probability-one sample set on which H_r(U0)=K_r(U0) for every real r.",
                "At nonzero sample z, choose r=z: the H_r second moment is z^2, while the K_r moment is 0.",
                "Each exceptional velocity is null. Per-probe disintegration does not supply a common regular conditional process over all configurations. The countable-probe theorem does not extend by exchanging these uncountable quantifiers.",
            ),
            "eq-physical-locality": (
                "R = L U / nu; L > 0, U > 0, nu > 0; R > R_cut > 1.",
                "dist(x,y) <= alpha_x L; |t-s| <= alpha_t T; 0 < alpha_x, alpha_t < 1.",
                "The selected region is nonempty and lies in the flow interior.",
                "A positive spatial/temporal tube lies inside the flow and its actual local-regularity region.",
                "Cutoffs and margins are selected parameters, not universal thresholds supplied by the source.",
                "The printed T=U/L and the explicitly corrected crossing time T=L/U remain different choices.",
            ),
            "eq-first-similarity": (
                "Only for nonnegative admissible local separations.",
            ),
            "eq-joint-law-rescaling": (
                "q_i=(y_i,s_i); eta > 0, sigma > 0; a=sigma/eta.",
                "w^u(omega,q_i)=a w(omega,(eta y_i,sigma s_i)).",
                "F_n^u(q)=(v_i -> a v_i)_* F_n(eta y_i,sigma s_i).",
                "nu^u=nu sigma/eta^2; epsilon^u=epsilon sigma^3/eta^2.",
                "All sampled physical events must lie in the ensemble's local domain.",
                "The velocity pushforward and actual gradient/strain transformation are checked.",
                "These are complete joint laws, not products of independently assigned marginal laws.",
            ),
            "eq-supported-universal-law": (
                "S(q)={in-scope flows representing every point of q in their normalized local domain}.",
                "S(q) nonempty: Fbar_n(q)=F_n^u(q), independently of the chosen representing flow.",
                "S(q) empty: universalJointLaw(q)=None.",
                "nu^u=epsilon^u=1 + first similarity imply representative independence and consistent marginals.",
                "beta(r)=integral v_0,0^2 dFbar_1((r e0,0)) on represented configurations.",
                "No single bounded reference flow is presumed to represent all separations.",
                "zero-totalized outside its domain as a programming convention, not a physical zero-variance prediction.",
                "A nonzero profile value forces an in-scope representative.",
            ),
            "eq-finite-point-inertial": (
                "Every i: m lambda < |y_i|; every i != j: m lambda < |y_i-y_j|; m > 1.",
                "eta=k^3, sigma=k^2, k > 0 give w''=w'/k, nu''=nu'/k^4, epsilon''=epsilon'.",
                "Equal dissipation + second similarity give equality of the full rescaled joint laws.",
                "The spatial offsets are physical offsets for the relevant view.",
                "Both source and rescaled configurations must lie in their local inertial windows.",
                "Every distinct pair is checked; large individual offsets alone do not suffice.",
                "The retained equality does not establish a uniform finite-Reynolds approximation.",
            ),
            "eq-two-thirds": (
                "an admissible physical-limit family",
                "The dimensionless limit uses r' tending to infinity.",
                "The physical limit uses the selected family below.",
                "C > 0 is a nontrivial leading coefficient",
            ),
            "eq-physical-inertial-path": (
                "lambda_n = nu_n^(3/4) / epsilon_n^(1/4); R_n = L_n U_n / nu_n.",
                "R_n -> infinity; r_n/lambda_n -> infinity; r_n/L_n -> 0.",
                "B_LL,n(r_n) = sqrt(nu_n epsilon_n) beta(r_n/lambda_n).",
                "beta(q)/q^(2/3) -> C > 0 implies B_LL,n(r_n)/(epsilon_n^(2/3) r_n^(2/3)) -> C.",
                "Every selected point is admissible; probability laws are normalized",
                "epsilon_n is actual strain dissipation with guarded partial derivatives",
                "The family is an explicit formalization choice.",
                "Fixed L with r tending to infinity cannot satisfy r/L tending to zero.",
            ),
            "eq-ratios": (
                "along the same admissible inertial family",
            ),
            "eq-differentiated-asymptotic": (
                "r_n B_LL,n'(r_n) = 2(B_NN,n(r_n)-B_LL,n(r_n)).",
                "Additional calculation: r_n B_LL,n'(r_n)/B_LL,n(r_n) -> 2/3.",
                "Positive leading variance implies B_LL,n(r_n) > 0 eventually.",
                "Therefore B_NN,n(r_n)/B_LL,n(r_n) -> 1 + (2/3)/2 = 4/3.",
                "The derivative is the actual profile derivative.",
                "Value asymptotics alone are not differentiated.",
            ),
            "eq-inertial-derivative-control": (
                "f_k(s) = k s + (3-2k)s^2 + (k-2)s^3; w_z(x,t) = z f_k(x0+x1)(e0-e1).",
                "P(z=-1)=P(z=1)=1/2; div w_z=0; f_k(0)=0; f_k'(0)=k; f_k(1)=1; f_k'(1)=0.",
                "k_n=n+4; nu_n=1/(4k_n^2); epsilon_n=4 nu_n k_n^2=1; L_n=k_n; U_n=r_n=1.",
                "R_n=4k_n^3 -> infinity; r_n/lambda_n -> infinity; r_n/L_n -> 0.",
                "B_LL,n(1)=B_NN,n(1)=1; B_LL,n'(1)=0; the selected radial identity holds.",
                "the normalized derivative limit is 0 and the transverse ratio is 1, not 4/3",
                "They do not satisfy full local isotropy and do not refute the full Kolmogorov hypotheses.",
            ),
            "eq-locality-controls": (
                "G: dist(x,(15/8)e0) < 1/32 and |t| < 1/32; flow: |x| < 2.",
                "G is nonempty, spatially and temporally small, and lies in the flow interior.",
                "Its tube with spatial and temporal margins 1/4 contains (2e0,0), outside the flow.",
                "For L=4, U=2, alpha_t=1/4, the time interval [0,1/4] fits T=L/U but not T=U/L.",
                "Smallness and interior membership do not supply a positive boundary buffer.",
            ),
            "eq-definitions": (
                "the increment law is independent of base position, base time, and base velocity;",
                "Local increment laws require time stationarity; Taylor's whole-velocity isotropy need not.",
                "Constraining only differences is weaker in velocity scope, so no blanket strength ordering is asserted.",
            ),
            "eq-actual-increments": (
                "U0(omega) = U(omega,b); b = (x0,t0); q_i = (y_i,s_i).",
                "X_i(omega) = (x0+y_i+s_i U0(omega), t0+s_i).",
                "W_i(omega) = U(omega,X_i(omega)) - U0(omega).",
                "Law(U0,W) = Law(U0).compProd K_q.",
                "Under U0(omega) = u0, X_i(omega) = (x0+y_i+s_i u0, t0+s_i).",
                "The named increments use the sample-dependent moving points.",
                "The fixed source-point identity retains its conditioning premise.",
                "Finite Markov kernels reconstruct the actual joint measure",
            ),
            "eq-retained-correspondence": (
                "mu_actual = K_q(u0); mu_ret = Law(w(q)); both are probability measures.",
                "0 <= delta < 1; for every measurable A, |mu_actual(A)-mu_ret(A)| <= delta.",
                "mu_ret(A) > delta implies mu_actual(A) > 0.",
                "Exact isotropy belongs to the retained increment ensemble.",
                "additional inputs, not a quantitative estimate supplied by the original paper",
            ),
            "eq-actual-moments": (
                "B_ij(y,z) = integral w_i(y) w_j(z) dP_ret.",
                "L(r) = integral w_0(r e0,0)^2 dP_ret.",
                "T(r) = integral w_1(r e0,0)^2 dP_ret.",
                "One retained joint ensemble supplies the tensor and both profiles",
            ),
            "eq-actual-radial": (
                "r L'(r) = 2(T(r)-L(r)); L'(r) is the actual derivative of L.",
                "a^2 = integral (partial_0 w_0(0))^2 dP_ret.",
                "epsilon = (nu/2) sum_(i,j) integral (partial_j w_i(0)+partial_i w_j(0))^2 dP_ret",
                "= 15 nu a^2.",
                "Positive admissible radius, radial differentiability, and guarded spatial partials are retained.",
                "explicit mathematical inputs",
            ),
            "eq-moment-transfer": (
                "q_k = (r e0,0); eta >= 0; squared components are integrable under both selected laws.",
                "|E_actual[W_k,0^2]-E_ret[w_0(q_k)^2]| <= eta",
                "implies L(r)-eta <= E_actual[W_k,0^2] <= L(r)+eta.",
                "The coordinate match and squared-moment error are separate premises.",
                "Event-probability accuracy alone does not supply this unbounded-moment estimate.",
            ),
            "eq-gradient-source-consistency": (
                "epsilon = 15 nu a^2; inverse-gradient fragment: lambda = sqrt(nu/a), sigma = 1/a.",
                "nu' = nu sigma/lambda^2; epsilon' = epsilon sigma^3/lambda^2.",
                "nu=1, epsilon=15, a=1, lambda=1, sigma=1 gives nu'=1 and epsilon'=15.",
                "This inverse-gradient fragment does not give unit normalization.",
                "not a complete transcription of equation (18)",
                "not silently asserted together",
            ),
            "eq-time-source-readings": (
                "Archived typography: sigma = (1/a) sqrt(nu/epsilon), with no visible equals sign before the root.",
                "Literal product: sigma = (1/a)*sqrt(nu/epsilon).",
                "Equality chain: sigma = 1/a and sigma = sqrt(nu/epsilon).",
                "For positive nu, epsilon, a with epsilon=15 nu a^2, the equality-chain reading is inconsistent.",
                "Literal-product control: nu=1, epsilon=15, a=1, lambda=1, sigma=sqrt(1/15).",
                "It gives nu'=epsilon'=sqrt(1/15), not 1.",
                "Positive scales and nu'=epsilon'=1 imply sigma = sqrt(nu/epsilon).",
                "not from inserting a missing symbol into the archived expression",
            ),
            "eq-printed-outer-scale": (
                "T_printed(L,U) = U/L; T_cross(L,U) = L/U.",
                "Selected change t'=2t, L=4, U=2, U'=1:",
                "T_cross changes from 2 to 4; T_printed changes from 1/2 to 1/4.",
                "a checked selected unit-change control, not a silent correction of the archived text",
            ),
            "eq-moving-point-control": (
                "U_z(x,t) = z(-x1 e0+x0 e1); P(z=-1)=P(z=1)=1/2; div U_z=0.",
                "b=(e0,0), q=(0,1), selected u0=e1.",
                "W_moving(z) = -z^2 e0; W_fixed(z) = -z e0.",
                "P(U0=e1)=1/2; P(W_moving != W_fixed)=1/2.",
                "does not preserve the unconditional random variable, even almost surely",
                "an incompressible kinematic control",
            ),
            "eq-conditioning-control": (
                "U_z(x,t) = z x0 e1; P(z=-1)=P(z=1)=1/2; div U_z=0.",
                "Unconditioned moving-increment laws are base-independent.",
                "At q=(e0,0), the event W_1=1 has conditional probability 1/2 at b=(0,0), U0=0,",
                "and conditional probability 1 at b=(e0,0), U0=e1.",
                "The conditioning events have masses 1 and 1/2.",
                "Both conditional kernels reconstruct the same field's actual joint laws",
            ),
            "eq-probability-moment-control": (
                "mu = (99/100) Dirac(0) + (1/100) Dirac(100); rho = Dirac(0).",
                "For every measurable A, |mu(A)-rho(A)| <= 1/100.",
                "integral v^2 dmu = 100; integral v^2 drho = 0.",
                "Both laws are normalized.",
                "not a turbulent field model",
            ),
            "eq-derivative-control": (
                "U_z(x,t) = z(x0-x1)(e0+e1); div U_z=0; L(r)=T(r)=r^2.",
                "At r=1, an assigned derivative 0 satisfies r*0=2(T-L).",
                "The actual derivative L'(1)=2 does not satisfy that equation.",
                "This field is anisotropic.",
                "does not refute Kolmogorov's isotropic moment deduction",
            ),
            "eq-covariance-law-control": (
                "w_z(x,t)=z x0 e1; mu_1=(1/2)Dirac(-1)+(1/2)Dirac(1).",
                "mu_2=(3/4)Dirac(0)+(1/8)Dirac(-2)+(1/8)Dirac(2).",
                "E_1[z]=E_2[z]=0; E_1[z^2]=E_2[z^2]=1; E_1[z^4]=1, E_2[z^4]=4.",
                "Both ensembles are regular and incompressible, with nu=epsilon=1 and identical first and every two-point second moment.",
                "Their probability laws differ.",
                "These anisotropic controls do not refute the full K41 hypotheses.",
            ),
            "eq-marginal-joint-control": (
                "w_z=z x0 e1; v_z=z(x0+x0^2-x0^3)e1; P(z=-1)=P(z=1)=1/2.",
                "At +e0 and -e0, each selected one-point law agrees.",
                "E[w_1(+e0)w_1(-e0)]=-1; E[v_1(+e0)v_1(-e0)]=1.",
                "Both fields are jointly measurable and incompressible.",
                "Matching these two marginals does not determine their joint dependence.",
                "No statistical independence or full isotropy is assumed.",
            ),
            "eq-similarity-window-controls": (
                "nu=epsilon=lambda=1; y_0=100e0, y_1=101e0, m=10: both offsets exceed m lambda, but their distance is 1.",
                "eta=2, sigma=1: the complete unit change preserves the linear shear; coordinates alone change the selected variance from 1 to 4.",
                "eta=8, sigma=8: the spatial dilation matches k=2, but the transformed dissipation is 8, not 1.",
                "The pairwise restriction and the velocity and time factors each carry physical content.",
                "Coordinate rescaling alone is not the full similarity transformation.",
            ),
            "eq-supported-domain-control": (
                "G={|x| < 1, |t| < 1}; w_z=z x0 e1; nu=epsilon=1.",
                "One in-scope local ensemble: (e0/2,0) is represented and has a universal law.",
                "(2e0,0) is unsupported: universalJointLaw=None.",
                "A nonempty regular incompressible local realization does not supply a law outside its represented domain.",
                "Absence of a law is not a zero-variance physical prediction.",
            ),
        },
        "Guth1981": {
            "eq-light-front-nucleation": (
                "r(s,t) = integral_s^t du/R(u); V(s,t) = (4 pi/3) r(s,t)^3.",
                "Real and fictitious bubbles use the same light-front geometry.",
                "A fictitious birth inside a real bubble remains inside that bubble at every later time.",
                "Euclidean sphere volume, not a sup-metric cube",
            ),
            "eq-poisson-survival": (
                "mu(x,t) = integral_0^t lambda(s) R(s)^3 V(s,t) ds.",
                "p(x,t) = Prob(N(x,t) = 0) = exp(-mu(x,t)); 0 < p(x,t) <= 1.",
                "Rate per physical volume per time.",
                "normalized Poisson law", "measurable actual counts", "local finiteness",
                "explicit cone-intensity integration",
                "Independence is for disjoint birth cells, not overlapping point-survival events.",
            ),
            "eq-late-nucleation": (
                "R_ret(t) = R_0 exp(chi t); lambda_ret(t) = lambda_0.",
                "tau = 3 chi^3/(4 pi lambda_0); Z_tau = exp(chi tau) = exp(3 chi^4/(4 pi lambda_0)).",
                "p_ret(x,t) = exp(-t/tau + c_ret(x,t)).",
                "c_ret(x,t) = t/tau - mu_ret(x,t); c_ret(x,t) tends to 22 pi lambda_0/(9 chi^4).",
                "exact retained-model integral evaluation is an explicit input",
                "not exact finite-time pure exponential decay",
            ),
            "eq-tunneling-expansion": (
                "lambda_0 = A rho_0 exp(-B).",
                "Z_tau = exp([3 chi^4/(4 pi A rho_0)] exp(B)).",
                "does not guarantee huge expansion for every positive parameter choice",
                "enormous expansion remains an author plausibility assessment",
            ),
            "eq-nucleation-spatial-transfer": (
                "mu_actual(0,t) - mu_ret(0,t) tends to a finite constant.",
                "Controlled actual survival therefore tends to zero.",
                "At t_n = n+1 for n in Nat, selected-history spatial density = 1 - p_actual(0,t_n).",
                "For every epsilon > 0, some positive time has converted density > 1-epsilon.",
                "Integrated error and selected-history spatial averaging are separate inputs, not percolation conclusions.",
                "Almost-sure averaging at countably many times does not select an arbitrary history as typical.",
            ),
            "eq-converted-geometry": (
                "C_t subset R^3; C_0 = empty; 0 <= s <= t implies C_s subset C_t.",
                "Percolates(C_t) iff some x in C_t has an unbounded connected component.",
                "FiniteClusters(C_t) iff every x in C_t has a bounded connected component.",
                "no assigned fraction, cluster size, or connectivity verdict",
            ),
            "eq-spatial-density": (
                "W_N = union_(n in Z^3, |n_i| <= N) (n + (-1/2,1/2)^3).",
                "f_N(C) = Vol(C intersect W_N)/Vol(W_N); 0 < Vol(W_N) < infinity.",
                "SpatialDensity(C,f): C measurable, 0 <= f <= 1, and f_N(C) tends to f as N tends to infinity.",
                "not a point survival probability or a quotient of infinite volumes",
            ),
            "eq-growing-separated-regions": (
                "r(t) = t/[2(t+1)]; C_t = union_(n in Z^3) (n + (-r(t),r(t))^3).",
                "t > 0: f_N(C_t) = (2r(t))^3 = [t/(t+1)]^3 for every N.",
                "For every epsilon > 0, some positive time has density > 1-epsilon.",
                "Every connected component stays bounded, while C_t is unbounded.",
                "A deterministic geometric inference control, not a stochastic spherical-bubble nucleation model.",
            ),
            "eq-percolation-boundaries": (
                "An unbounded union of bounded components need not percolate.",
                "A bounded open cube has infinitely many points and does not percolate.",
                "C = {x in R^3 | x_0 != 0} percolates but is not connected.",
                "distinct from total extent, point cardinality, and whole-phase connectedness",
            ),
            "eq-percolation": (
                "presumed placement below the critical ratio",
                "imported percolation calculation",
                "no spanning new-phase cluster",
                "Large converted spatial fraction is derived separately from survival, integrated approximation control, and selected-history averaging.",
            ),
            "eq-exit": (
                "qualified assessment of the original scenario, not an impossibility theorem for every inflationary model",
            ),
        },
        "EinsteinBrownian1905": {
            "eq-mesoscopic-clock": (
                "tau = timeValueAt(step); t_obs = timeValueAt(observation).",
                "0 < t_dec <= tau <= epsilon t_obs < t_obs; 0 < epsilon < 1.",
                "t_obs = M tau; M > 1.",
                "selected formal parameters, not numerical values supplied by the source",
                "Clock ordering does not derive increment independence.",
            ),
            "eq-mesh-process": (
                "Delta q_(i,j) = q_i((j+1) tau) - q_i(j tau).",
                "Jointly independent increments: Law(Delta q_(i,j)) = kappa for every particle i and step j.",
                "mu_(i,0) = Dirac(0); mu_(i,j+1) = mu_(i,j) * kappa.",
                "same histories and probability law",
                "Independence between particles is separate from temporal independence.",
            ),
            "eq-process-boundaries": (
                "q(t) = t Z: every unit increment has Law(Z), but successive increments repeat Z.",
                "q(t) = sqrt(t) Z: Law(q(t)) = Gaussian(0,t) for every t > 0.",
                "Delta q_0 = Z; Delta q_1 = (sqrt(2)-1) Z; these increments are not independent.",
                "one shared standard Gaussian variable",
                "even all diffusive Gaussian one-time laws do not determine independent dynamics.",
            ),
            "eq-paired-population": (
                "nu_step(t) = sum_(i in S) Law(X_step_i(t)) = f_step(x,t) dx.",
                "nu_ret(t) = sum_(i in S) Law(X_ret_i(t)) = f_ret(x,t) dx.",
                "nu_step(0) = nu_ret(0) = sum_(i in S) Dirac(a_i).",
                "nu_step(t)(R) = nu_ret(t)(R) = card(S).",
                "positive mesh times for the finite model",
                "later laws are not assumed equal.",
            ),
            "eq-density-transfer": (
                "E_density(t_obs) = integral |f_step(x,t_obs)-f_ret(x,t_obs)| dx.",
                "|nu_step(t_obs)(B)-nu_ret(t_obs)(B)| <= E_density(t_obs).",
                "E_density(t_obs) <= e implies nu_ret(t_obs)(B)-e <= nu_step(t_obs)(B) <= nu_ret(t_obs)(B)+e.",
                "Both nonnegative densities must be integrable.",
                "additional input, not a consequence of the instantaneous rate-residual bound",
            ),
            "eq-density-error-boundary": (
                "f_step = 1; f_ret = 2 on R: the absolute difference is not integrable.",
                "Lean_totalized_integral(|f_step-f_ret|) = 0; nu_step((0,1)) = 1 and nu_ret((0,1)) = 2.",
                "not a zero L1 distance",
                "not a finite-population point-source model",
            ),
            "eq-finite-bin-transfer": (
                "p_B = mu_ret(t_obs)(B) > 0; e_B = |mu_step(t_obs)(B)-mu_ret(t_obs)(B)|.",
                "e_B <= p_B/2 implies P_step(q_selected(t_obs) in B) > 0.",
                "actual relative-coordinate laws and finite-model history events",
                "satisfying its error bound remains an additional hypothesis",
            ),
            "eq-finite-mesh-inference": (
                "E[Delta q] = 0; E[Delta q^2] = 2 D tau; independent stationary increments.",
                "E_step[q_i(M tau)^2] = M E[Delta q^2] = 2 D t_obs.",
                "E_step[M_S(t_obs)] = 2 D t_obs; N = C(t_obs)/(2 D t_obs).",
                "readouts of finite-step histories",
                "not an assumption of a Gaussian finite-step law or a proof of a continuum limit",
                "Calibration and sampling accuracy remain separate inputs.",
            ),
            "eq-prediction": (
                "D > 0, t > 0; B_i = (a_i,b_i), a_i < b_i; B_1 intersect B_2 = empty.",
                "E_i = {omega | q_selected(t,omega) in B_i}.",
                "P(E_i) = mu_t(B_i); 0 < P(E_i) < 1.",
                "positive interval probabilities are derived, not supplied as an independent hypothesis",
                "not positive mass at exact points",
            ),
            "eq-finite-sample-moments": (
                "n = card(S) > 0; M_S(omega,t) = sum_(i in S) q_i(t,omega)^2 / n.",
                "E[M_S] = m(t) = 2 D t; RMS_S(omega,t) = sqrt(M_S(omega,t)).",
                "M_hat = sum_(i in S) r_i^2 / n; recorded_RMS = sqrt(M_hat).",
                "without requiring independence for linearity",
                "not identified with its ensemble expectation",
            ),
            "eq-calibrated-inference": (
                "C(t) = R T t / (3 pi k P); N = C(t)/m(t); N_hat = C(t)/M_hat.",
                "e_meas >= 0, e_sample >= 0;",
                "|M_hat - M_S| <= e_meas; |M_S - m(t)| <= e_sample.",
                "e = e_meas + e_sample < M_hat.",
                "0 < M_hat - e <= m(t) <= M_hat + e.",
                "C(t)/(M_hat + e) <= N <= C(t)/(M_hat - e).",
                "N_hat = N if and only if M_hat = m(t).",
                "not error bounds supplied by the original paper",
                "no confidence level, realized record, or guaranteed finite-sample precision is inferred",
            ),
            "eq-sampling-boundaries": (
                "C = N = m = 1; noiseless x in (0,1/2) gives M_hat = x^2 < 1/4 and N_hat > 4.",
                "For x in (1,2), e_meas = 0 and e_sample = x^2 - 1 give a valid interval but N_hat < 1.",
                "positive-probability Gaussian family",
                "fixed-time sampling probes, not continuous Brownian constructions",
                "perfect instrument calibration is not exact ensemble recovery",
            ),
            "eq-finite-step-residual": (
                "R_t = f_step(x,t+tau) - f_step(x,t) - tau d_t f_step(x,t).",
                "- (Delta^2/2) d_xx f_step(x,t).",
                "d_t f_step - D d_xx f_step = (integral R_s(Delta) phi(Delta) dDelta - R_t) / tau.",
                "Exact finite-step diffusion requires integral R_s phi = R_t.",
                "not an error estimate quoted from the source",
            ),
            "eq-controlled-rate-boundary": (
                "|integral R_s phi| <= tau e_s, |R_t| <= tau e_t",
                "|d_t f_step - D d_xx f_step| <= e_s + e_t.",
                "f_step(x,t) = 2 + a sin(2 pi t)",
                "tau = D = 1.",
                "d_t f_step(0,1) = 2 pi a and d_xx f_step(0,1) = 0.",
                "extra bounds on a nonempty positive-time region",
                "not a finite-particle point-source solution",
            ),
            "eq-relative-origin": (
                "q_i(t,omega) = X_i(t,omega) - X_i(0,omega).",
                "q_i(0,omega) = 0; Law(q_i(0)) = Dirac(0).",
                "X_i(t,omega) -> X_i(t,omega) + a_i leaves q_i and its law unchanged.",
                "individual origins, not physical co-location",
                "homogeneous diffusion transfer are explicit inputs",
            ),
            "eq-expected-population": (
                "n = card(P) > 0;",
                "C_B(omega,t) = sum_(i in P) 1_B(q_i(t,omega)).",
                "E[C_B] = sum_(i in P) P(q_i in B) = n mu_t(B) = integral_B f_relative(x,t) dx.",
                "E[C_{1}] = 1; history (false,false) has probability 1/4 and observed count 0.",
                "not an exactly Gaussian realized finite histogram",
            ),
            "eq-actual-gaussian-moments": (
                "mu_t = Gaussian(0, 2 D t), t > 0, D > 0.",
                "integral p(x,t) dx = 1; f(x,t) = n p(x,t).",
                "E_mu_t[x^2] = 2 D t; RMS_mu_t(x) = sqrt(2 D t).",
                "central variance = 2 D t > 0",
                "the PDE solution remains an explicit input",
            ),
            "eq-point-source-boundary": (
                "mu_t({x}) = 0 despite p(x,t) > 0 for t > 0.",
                "mu_0 = Dirac(0); the zero-time density substitution has total mass 0, not 1.",
            ),
        },
        "SmoluchowskiBrownian1906": {
            "eq-finite-flight-moments": (
                "n collisions join n+1 segments",
                "E[|S_(n+1)|^2] = l^2 J_n.",
                "J_n = n(1+q)/(1-q) + (1-2q-q^2+2q^(n+2))/(1-q)^2.",
                "J_0 = 1; J_(n+1) = J_n + 1 + 2q(1-q^(n+1))/(1-q).",
                "The angular integration remains an explicit mathematical input",
            ),
            "eq-fixed-loss-limit": (
                "delta_exact = 1-q, 0 <= q < 1.",
                "lim_(n->infinity) J_n / (2 n / delta_exact) = (1+q)/2 = 1 - delta_exact/2 < 1.",
                "J_n = 33/4, but 2n/delta_exact = 12",
                "raw mean-square displacement = l^2, central dispersion = 0",
            ),
        },
        "Haldane1988": {
            "eq-hall": (
                "Delta n = nu e B0/h",
                "Delta rho = e Delta n = nu e2 B0/h",
                "sigmaxy = d rho/dB0",
                "2 nu = sgn(m-) - sgn(m+)",
            ),
        },
        "TKNN1982": {
            "eq-weak-hall": ("σxy = (e2/h)(tν + N - 1)", "N ≥ 1"),
            "eq-kubo": ("sigma_H = i (e^2 / (A hbar)) S_dH", "i (e^2 hbar / A) S_v"),
        },
        "NiuThoulessWu1985": {
            "eq-fixed-twist": ("i (e^2 / (A hbar)) S_2.6(theta, phi)",),
            "eq-averaging": ("C = (1/(2 pi i)) integral [-B(theta, phi)] dtheta dphi",),
        },
        "CalderbankShor1996": {
            "eq-reference-recovery": (
                "Σr,l|arl|2 = 1",
                "(IR ⊗ V)|ΨRL>",
                "(IR ⊗ R2R1DEV)|ΨRL> = |ΨRQ> ⊗ |ηA1A2E>",
                "||ηA1A2E||2 = 1",
                "ρRQout = TrA1A2E|output><output| = ρRQin",
                "Separable(ρRQout) ↔ Separable(ρRQin)",
                "One fixed recovery and common environment",
                "arbitrary finite reference",
                "no reference-separability premise",
            ),
            "eq-reference-marginal-control": (
                "B|b> = |b> ⊗ |b>, b = 0,1, is an isometry",
                "ρRQout = (|00><00| + |11><11|)/2",
                "ρRout = ρRin = I/2",
                "ρQout = ρQin = I/2",
                "The input is nonseparable; the output is separable",
                "the joint quantum state is not restored",
            ),
            "eq-noise-reference-separation": (
                "ρRQA = |Φ+><Φ+| ⊗ |0><0|A",
                "is a normalized density matrix",
                "TrAρRQA = |Φ+><Φ+|",
                "not separable across R:Q",
                "The auxiliary factor A is exactly decoupled while reference-code entanglement remains",
            ),
            "eq-exact": ("R_2 R_1 D_E Enc(c) = Enc(c) tensor eta_E,",
                         "for every logical amplitude c", "||eta_E||^2 = 1",
                         "rho_recovered = rho_encoded"),
        },
        "Steane1996": {
            "eq-reference-recovery": (
                "Σr,l|arl|2 = 1",
                "(IR ⊗ V)|ΨRL>",
                "(IR ⊗ R2R1DEV)|ΨRL> = |ΨRQ> ⊗ |ηA1A2E>",
                "||ηA1A2E||2 = 1",
                "ρRQout = TrA1A2E|output><output| = ρRQin",
                "Separable(ρRQout) ↔ Separable(ρRQin)",
                "One fixed recovery and common environment",
                "arbitrary finite reference",
                "no reference-separability premise",
            ),
            "eq-reference-marginal-control": (
                "B|b> = |b> ⊗ |b>, b = 0,1, is an isometry",
                "ρRQout = (|00><00| + |11><11|)/2",
                "ρRout = ρRin = I/2",
                "ρQout = ρQin = I/2",
                "The input is nonseparable; the output is separable",
                "the joint quantum state is not restored",
            ),
            "eq-noise-reference-separation": (
                "ρRQA = |Φ+><Φ+| ⊗ |0><0|A",
                "is a normalized density matrix",
                "TrAρRQA = |Φ+><Φ+|",
                "not separable across R:Q",
                "The auxiliary factor A is exactly decoupled while reference-code entanglement remains",
            ),
            "eq-normalized-cij": ("P_j |C_i> = 2^(-x) sum_l (-1)^(wt(j and l)) Z_l |C_i>",),
            "eq-exact-recovery": ("R_2 R_1 D_E Enc(c) = Enc(c) tensor eta_E,",
                                  "for every logical amplitude c", "||eta_E||^2 = 1",
                                  "rho_recovered = rho_encoded"),
        },
        "LandauDamping1946": {
            "eq-operational-formulas": (
                "Raw transform domain: Re(p) > 0; sigma > 0; t > 0 for inversion; g(v)=f(v,0) separately.",
                "Actual time/velocity integrability and nonzero displayed denominators are required.",
            ),
            "eq-operational-domain": (
                "physical_time(label(tau)) = tau for tau >= 0.",
                "g_bar(u) = integral g(u,v_y,v_z) dv_y dv_z, with integrable transverse profiles.",
                "B_R(t) = (2 pi i)^(-1) integral_-R^R F(sigma+i y) exp((sigma+i y)t) i dy.",
                "R -> infinity: B_R(t) -> f(t), for t > 0 and sigma > 0.",
            ),
            "eq-operational-derivation": (
                "L[dt f](p) = p F(p) - g; (p+i k v_x) F = g + c Phi df0/dv_x.",
                "k^2 Phi = 4 pi e integral F(v) dv; alpha = 4 pi e/k^2; c = i k e/m.",
                "Actual integral linearity gives integral F = N + c Phi J.",
                "D = 1 - alpha c J; D != 0 implies Phi = alpha N/D.",
                "supplies lower integrated equations and analytic domains, not the quotient conclusions (8)-(10).",
            ),
            "eq-operational-controls": (
                "f(t)=1 on future time: F(p)=1/p for Re(p)>0.",
                "At p=-1 the time integrand is not integrable; the analytic continuation is F(-1)=-1.",
                "B_R(0)=arctan(R)/pi -> 1/2, while f(0)=1.",
                "The symmetric contour limit exists although the whole-line contour integrand is not absolutely integrable.",
                "A zero functional ignores the past but gives 0 instead of the actual Laplace value 1 at p=1.",
                "Scalar transform diagnostics, not full kinetic/Poisson solutions or an endpoint claim printed in the original paper.",
            ),
            "eq-entire-data": ("g_bar(u) = integral f(v,0) dv_y dv_z",
                               "analytic at every complex point", "G(u) = g_bar(u) for every real u"),
            "eq-mode-reconstruction": (
                "Same input: g(v), df0/dv_x, k, e, m, physical time and Cartesian coordinates, sigma.",
                "D(sigma+i y) != 0 for every real y; sigma > 0.",
                "Equations (8)-(9) imply Phi_1(p)=Phi_2(p) and F_1(p,v)=F_2(p,v) on that contour.",
                "Common inverse limits imply f_1(v,t)=f_2(v,t) for every v and t > 0.",
                "At t=0, equality follows from g(v), not from an endpoint inverse formula.",
                "SameInitialValueProblemAt, ZeroFreeInverseContourAt, and source_reconstruction_determines_the_actual_mode_state.",
                "Input agreement contains no evolved-output equality.",
                "(2e)",
            ),
            "eq-mode-state": (
                "s_k(t) = (f_k(v,t), phi_k(t)); phi_k(t) = (4 pi e/k^2) integral f_k(v,t) dv.",
                "k != 0; both initial and selected-time charge-density moments are integrable.",
                "E_k(t) = -i k phi_k(t), identified with the selected physical field.",
                "Evolution means an admissible readout with the same source inputs and this actual final mode.",
                "FourierModeState, modeDynamics, InitialDensityDefinedAt, and ModeDensityDefinedAt.",
                "No arbitrary state label or supplied evolution predicate.",
                "(2f)",
            ),
            "eq-evolution": (
                "Actual source equations + admissible operational readout + common zero-free inverse contour",
                "+ prescribed initial endpoint + defined charge-density moments + selected time t >= 0",
                "⇒ an actual selected Fourier-mode continuation exists and every admissible competitor equals it.",
                "Separate represented, past-supported initial-data dependence ⇒ retarded field response.",
                "laplace_formulas_establish_nonvacuous_deterministic_evolution and initial_value_result_retains_the_actual_selected_mode_and_field.",
                "No independent global-determinism premise, arbitrary-data PDE well-posedness, or determination of unrepresented modes.",
                "(2)",
            ),
            "eq-sampled-inverse-control": (
                "f(t)=exp(-t); h(t)=2exp(-t)-3exp(-2t)+2exp(-3t).",
                "Both are smooth, real, and positive; f(0)=h(0)=1.",
                "Both actual Laplace integrals at p=1 exist and equal 1/2.",
                "f(log 3)=1/3, while h(log 3)=11/27.",
                "one_laplace_sample_and_the_initial_value_do_not_determine_the_history.",
                "One transform sample is not a whole inverse contour.",
                "These are operational signals, not kinetic/Poisson solutions.",
                "(2g)",
            ),
            "eq-selected-mode-control": (
                "G(v)=exp(-pi |v|^2), integral G(v) dv=1; a=1/(4 pi); b=0 or 1.",
                "phi_b(x)=cos x+(b/4)cos(2x); E_b(x)=sin x+(b/2)sin(2x).",
                "f_b(x,v)=G(v)[1-a cos x-b a cos(2x)] >= 0.",
                "e=-1; E_b'(x)=4 pi e integral [f_b(x,v)-G(v)] dv; E_b=-phi_b'.",
                "The selected k=1 mode agrees, but E_1(pi/4)-E_0(pi/4)=1/2.",
                "one_selected_fourier_mode_does_not_determine_the_complete_physical_field.",
                "Actual initial electrostatic data with integrable densities, not a claimed full time-dependent kinetic solution.",
                "(2h)",
            ),
            "eq-zero-mode-gauge": (
                "k=0 and zero disturbance density: k^2 phi=4 pi e integral 0 dv=0.",
                "phi=0 and phi=1 both obey Poisson; both have E=-i k phi=0.",
                "zero_wave_poisson_does_not_fix_the_constant_potential_but_the_fields_agree.",
                "Potential gauge freedom is not electric-field nonuniqueness.",
                "(2i)",
            ),
            "eq-independent-inverse-client": (
                "F(p)=(3+2i)/(p+2+4i); R(p)=(3+2i)(p+2-4i)/[(p+2)^2+16].",
                "On Re(p)=1 both equal the actual Laplace transform of the independent damped signal.",
                "At p=-2+4i the totalized R is zero while F is nonzero.",
                "Agreement on the common contour and explicit positive-time inverse limits suffice for uniqueness.",
                "The internal client constructs its own signal and rationalized expression.",
                "No global complex-function equality or automatic inversion theorem is assumed.",
                "(2j)",
            ),
            "eq-plasma-scales": ("omega_0 = sqrt(4 pi n e^2 / m)",
                                 "a = sqrt(Theta / (4 pi n e^2))", "omega_0 a = sqrt(Theta / m)"),
            "eq-wavelength-transfer": ("gamma_est > 0",
                                       "||E(t) - E_est(t)|| <= B exp(-gamma_est t) eventually",
                                       "not an error estimate supplied by the original paper"),
            "eq-rate-gap": ("epsilon > 0", "Their actual logarithmic decay rates differ by epsilon",
                            "no finite C bounds ||E(t)|| by C exp(-(1+epsilon)t) eventually",
                            "does not assert that these arbitrary modes solve the plasma equations"),
            "eq-long-wave": ("k -> 0+: omega_L(k) -> omega_0, gamma_L(k) -> 0, gamma_L(k)/omega_L(k) -> 0.",
                             "gamma_L(k)/k^n -> 0 for every natural n as k -> 0+"),
            "eq-short-wave": ("xi(k) exp(xi(k)^2/2) = (ka)^2/sqrt(2 pi)",
                              "omega_S(k)/k -> 0, gamma_S(k)/k -> infinity",
                              "omega_S(k) < gamma_S(k) eventually as k -> infinity",
                              "gamma_S(k)/(omega_S(k) log(ka)) -> 4/pi",
                              "not an exact dispersion-root theorem or a literal source quotation"),
            "eq-short-phase": ("-exp(i theta) = 1", "theta = (2r+1) pi satisfies the congruence for every natural r",
                               "Separate nearest-root selection: theta = pi"),
            "eq-finite-short-point": ("omega_S(k) < gamma_S(k) iff xi(k)^2 > pi",
                                      "ka > 1 and the modulus equation holds, but omega_S > gamma_S"),
            "eq-frequency-comparison": ("epsilon > 0, delta = min(1/a, sqrt(2 epsilon/3)/a) > 0",
                                        "For every 0 < k < delta",
                                        "|omega_L(k) - omega_0| <= epsilon |omega_0|, yet omega_L(k) > omega_0",
                                        "not either estimate with the exact Vlasov solution"),
            "eq-wavelength-converses": ("gamma_L(k)/omega_L(k) -> 0 while ka -> infinity, not zero",
                                        "gamma(k) never dominates omega(k) for k > 0",
                                        "do not extend validity of the long-wave approximation"),
            "eq-field-damping": ("gamma = -Re(p_*) > 0", "||phi_k(t)|| <= C exp(-gamma t) eventually",
                                 "E_k(t) = -i k phi_k(t)"),
            "eq-marginal-residue": ("f_bar(u,t) = integral f(v,t) dv_y dv_z", "p_v = -i k u",
                                    "A(u) = g_bar(u) + i k (e/m) phi_p(p_v) d f0_bar/du",
                                    "numerator analytic near p_v",
                                    "f_bar(u,t) - A(u) exp(-i k u t) -> 0, A(u) != 0"),
            "eq-separation": ("ku != 0 is required for oscillation; ku = 0 gives a constant leading phase.",),
        },
    }
    exact_equation_blocks = {
        "Berry1984": ("eq-berry-spectral-projectors", "eq-berry-actual-spectral-curvature", "eq-berry-real-circuit-eigenframes", "eq-berry-independent-off-axis-client", "eq-berry-operator-readout-deduction"),
        "Hubble1929": (
            "eq-distance-scale-family", "eq-distance-calibration-anchor", "eq-distance-scale-control",
        ),
        "AbrahamsAndersonLicciardelloRamakrishnan1979": (
            "eq-actual-log-trajectory", "eq-continued-negative-bound",
        ),
        "MacKinnonKramer1981": (
            "eq-resolvent-rate-signs", "eq-resolvent-attenuation", "eq-resolvent-sign-controls",
            "eq-longitudinal-orders", "eq-uniform-longitudinal-tail", "eq-common-rate-delayed-onset",
            "eq-calibrated-transport-curve", "eq-actual-two-length-chain",
        ),
        "HawkingOpenUniverses1965": (
            "eq-metric-normals",
            "eq-normal-area",
            "eq-screen-normalization",
            "eq-trapping",
            "eq-density-threshold",
            "eq-stability",
            "eq-point-dependent-perturbation",
            "eq-geometric-controls",
            "eq-independent-normal-reuse",
        ),
        "Penrose1965": (
            "eq-reference-metric",
            "eq-reference-area",
            "eq-general-null-surface",
            "eq-controlled-area-departure",
            "eq-point-dependent-control",
            "eq-actual-geometry-controls",
            "eq-initial-convergence-identification",
            "eq-uniform-normal-margin",
            "eq-all-normal-focusing",
            "eq-uniformity-controls",
            "eq-family-profile-control",
            "eq-independent-normal-bound",
        ),
        "LandauDamping1946": (
            "eq-mode-reconstruction", "eq-mode-state", "eq-evolution",
            "eq-sampled-inverse-control", "eq-selected-mode-control",
            "eq-zero-mode-gauge", "eq-independent-inverse-client",
        ),
        "PoundRebka1960": (
            "eq-gated-counts",
            "eq-resonant-response",
            "eq-quarter-cycle-gates",
            "eq-calibration",
            "eq-calibration-residual",
            "eq-recoil-free-energy",
            "eq-temperature-coefficient",
            "eq-thermal-correction",
            "eq-count-estimator",
            "eq-weighted-reversal",
            "eq-gravity-error",
            "eq-partial-area",
            "eq-prediction",
            "eq-sampling-rms",
            "eq-statistical-controls",
            "eq-four-day-table",
            "eq-final-report",
            "eq-printed-row-rounding",
            "eq-independent-gravity-decoder",
            "eq-independent-ambiguous-records",
        ),
        "KohnSham1965": (
            "eq-ground-orbital-domain", "eq-local-functional", "eq-fixed-number-variation", "eq-local-functional-domain",
            "eq-local-system", "eq-local-energy", "eq-slater-comparison", "eq-nonlocal-fock",
            "eq-nonlocal", "eq-nonlocal-energy", "eq-exact-derivative", "eq-formal-exact",
            "eq-exact-orbital-energy", "eq-explicit-obligation", "eq-orbital-logic-controls",
            "eq-hartree-cycle-model", "eq-hartree-cycle", "eq-hartree-energy-control",
            "eq-functional-and-gauge-controls", "eq-independent-density-consumer",
            "eq-thermal",
            "eq-thermal-gibbs",
            "eq-thermal-spectrum",
            "eq-thermal-variation",
            "eq-thermal-entropy",
            "eq-thermal-printed-signs",
            "eq-thermal-dos",
            "eq-thermal-caloric-remainders",
            "eq-thermal-caloric-domain",
            "eq-thermal-ensemble-controls",
            "eq-thermal-fixed-mu-control",
            "eq-thermal-zero-limit-control",
            "eq-thermal-sign-control",
            "eq-thermal-slope-control",
            "eq-independent-thermal-consumer",
        ),
        "FermiPastaUlam1955": (
            "eq-linear-periods", "eq-perron-direction", "eq-quadratic-occupation",
            "eq-conewise-uniform-quantifiers", "eq-quadratic-quantifier-control",
        ),
        "Bethe1949": (
            "eq-proton-fit", "eq-proton-finite-samples", "eq-proton-range-uncertainty",
            "eq-proton-high-energy", "eq-proton-curve-controls",
            "eq-shared-effective-range-expansion", "eq-shared-independent-scattering",
            "eq-coulomb-basis", "eq-coulomb-source-function", "eq-coulomb-origin-log",
            "eq-coulomb-identity", "eq-coulomb-law", "eq-coulomb-threshold", "eq-coulomb-amplitude-transfer",
            "eq-charge-weighted",
            "eq-charge-comparison",
            "eq-charge-radius-reference",
            "eq-charge-tail-sign",
            "eq-charge-estimate",
            "eq-charge-error-gap",
            "eq-charge-potential-bound",
            "eq-charge-shape-bracket",
            "eq-parameter-amplitude-transfer",
            "eq-charge-physical-controls",
        ),
        "BlattJackson1949": ("eq-shared-effective-range-expansion",),
        "Rabi1939": (
            "eq-rabi-magnetic-sublevels",
            "eq-rabi-majorana-kernel",
            "eq-rabi-ray-transport",
            "eq-rabi-deflection",
            "eq-rabi-aperture-and-counts",
            "eq-readout",
            "eq-rabi-mean-and-observed",
            "eq-rabi-baseline-law",
            "eq-rabi-readout-controls",
            "eq-rabi-multiplet-controls",
            "eq-rabi-independent-multiplet",
            "eq-rabi-electronic-sector",
            "eq-rabi-molecular-spectrum",
            "eq-rabi-valid-field-family",
            "eq-rabi-molecular-pulse-boundary",
            "eq-rabi-independent-molecular-regime",
            "eq-rabi-molecular-force",
            "eq-rabi-joint-population-readout",
            "eq-rabi-molecular-reduction",
            "eq-rabi-force-error-margin",
            "eq-rabi-force-controls",
            "eq-rabi-independent-force-readout",
        ),
        "Friedmann1922": ("eq-actual-radius-history", "eq-cosmic-compatibility", "eq-actual-dust-controls"),
        "Lemaitre1927": ("eq-field-system", "eq-lemaitre-conservation", "eq-expansion", "eq-matter-radiation-scaling", "eq-actual-cosmic-controls",
                         "eq-mean-photometry", "eq-mean-estimators", "eq-mean-report-control", "eq-mean-loss-diagnostic",
                         "eq-calibration-magnitude-shift", "eq-calibration-weight-transport", "eq-calibration-scale-control"),
        "Mayer1949": ("eq-complete-result", "eq-source-spin-records", "eq-effective-spin-orbit", "eq-actual-shell-controls"),
        "HaxelJensenSuess1949": ("eq-hjs-effective-pair", "eq-hjs-actual-isolation", "eq-scope"),
        "Stanley1968": (
            "eq-stanley-functional-comparison",
            "eq-stanley-functional-transport",
            "eq-stanley-critical-potential",
            "eq-stanley-actual-critical-limits",
            "eq-stanley-derivative-transport-control",
        ),
        "EvansColeman1994": (
            "eq-mass-scaling", "eq-evans-calibration", "eq-evans-mass-limit",
            "eq-evans-finite-fit", "eq-evans-polar-estimator", "eq-collapse-framework-client",
            "eq-singularity", "evans-singularity-calibration", "evans-measure-scope",
            "eq-bound-central-clock", "eq-bound-boundary-lapse", "evans-clock-field-scope",
            "evans-clock-field-countermodels",
            "eq-bound-metric-curvature", "evans-metric-curvature-countermodels",
            "eq-intermediate", "eq-critical-continuation", "evans-intermediate-scope",
            "evans-intermediate-countermodels",
            "evans-metric-only-scope", "evans-unobserved-fluid", "evans-departure-location",
            "eq-actual-center-regularity", "eq-actual-boundary-regularity", "eq-actual-sonic-regularity",
            "eq-fluid-principal-jacobians", "eq-acoustic-characteristics", "eq-selected-sonic-characteristic",
            "evans-acoustic-scope", "evans-acoustic-countermodels", "eq-independent-acoustic-client",
            "evans-regularity-scope", "evans-regularity-countermodels",
            "evans-local-expectation-scope", "evans-comparison-not-dynamics",
            "eq-selected-local-field-limit", "evans-local-field-scope", "evans-local-field-countermodel",
            "eq-similarity", "eq-actual-reduced-system", "eq-calibrated-similarity-geometry",
            "evans-construction-scope", "evans-calibrated-geometry-countermodel",
            "eq-observed-redshift", "evans-observer-scope", "evans-observer-countermodels",
            "eq-actual-photon-transport", "eq-photon-continuation", "evans-photon-controls", "evans-photon-scope",
            "evans-photon-independent",
        ),
        "Choptuik1993": (
            "eq-vanishing-mass", "eq-choptuik-physical-family",
            "eq-choptuik-finite-fit", "eq-choptuik-boundary-controls",
            "eq-choptuik-independent-client", "eq-collapse-framework-client", "eq-onset",
        ),
        "MerminWagner1966": (
            "eq-mw-corrected-small-field",
            "eq-mw-actual-susceptibility",
            "eq-mw-response-boundaries",
            "eq-mw-source-domain",
            "eq-mw-finite-mode-normalization",
            "eq-mw-independent-response",
            "eq-common-magnetic-limits",
            "eq-two-phase-magnetic-control",
            "eq-magnetic-order-certification",
            "eq-assigned-magnetic-limit-failure",
        ),
        "LandauSuperfluidity1941": (
            "eq-landau-microscopic-operators",
            "eq-landau-equal-time-algebra",
            "eq-landau-potential-sector",
            "eq-landau-spectral-state-domain",
            "eq-ordering",
            "eq-landau-operator-controls",
            "eq-landau-spectral-controls",
            "eq-landau-free-energy-entropy",
            "eq-landau-thermodynamic-conventions",
            "eq-hydrodynamics",
            "eq-landau-coupled-sound",
            "eq-landau-actual-sound-limits",
            "eq-landau-sound-family-controls",
            "eq-landau-coupling-and-lambda-controls",
            "eq-landau-viscous-wave-controls",
            "eq-landau-excitation-response",
            "eq-landau-thermal-families",
            "eq-landau-derived-heat",
            "eq-landau-normal-mass-fraction",
            "eq-landau-statistics-error",
            "eq-landau-thermal-boundary-controls",
            "eq-landau-current-laws",
            "eq-landau-current-frames",
            "eq-landau-small-counterflow",
            "eq-landau-rotating-response",
            "eq-landau-thermal-controls",
            "eq-landau-phonon-partition",
        ),
        "FeynmanTwoFluid1954": (
            "eq-shared-excitation-reuse",
            "eq-bose-printed-and-response",
            "eq-bose-current-tensor",
            "eq-bose-density-difference",
            "eq-bose-six-mode-controls",
        ),
        "Wetterich1993": (
            "eq-inverse",
            "eq-connected-flow",
            "eq-quadratic-flow-control",
            "eq-flow-domain-controls",
            "eq-endpoints",
            "eq-regulator",
            "eq-actual-preferred-regulator",
            "eq-actual-sharper-regulator",
            "eq-actual-softer-regulator",
            "eq-inverse-regulator-order-control",
            "eq-totalized-zero-momentum",
        ),
        "BondColeEfstathiouKaiser1991": (
            "eq-sharp-k-actual-density",
            "eq-sharp-k-survival-integral",
            "eq-sharp-k-one-sided-flux",
            "eq-sharp-k-mass-chain",
            "eq-three-nine-boundary-printed",
            "eq-three-eight-printed",
            "eq-sharp-k-nonunit-mass-control",
            "eq-sharp-k-zero-variance",
            "eq-pre-step-survival-law",
            "eq-positive-resolution-history-density",
            "eq-continuous-survivor-conditioning",
            "eq-positive-survivor-cohort-laws",
            "eq-opposite-survivor-crossing-outcomes",
            "eq-survivor-forecast-distinction",
            "eq-actual-sharp-k-conditioning",
            "eq-actual-gaussian-filter-history",
            "eq-sharp-k-stochastic-closure",
            "eq-three-nine",
            "eq-three-nine-printed",
            "eq-actual-surviving-path-law",
            "eq-law-preserving-first-hit-reflection",
            "eq-first-crossing-gaussian-comparison",
            "eq-killed-density-and-diffusion",
            "eq-actual-sampled-crossing-counts",
            "eq-transverse-crossing-measures",
            "eq-ensemble-crossing-intensity-bound",
            "eq-repeated-crossing-ensemble",
            "eq-crossing-limit-and-representative-scope",
            "eq-continuous-count-realization",
            "eq-actual-joint-gaussian-gradients",
            "eq-gaussian-rice-window-bridge",
            "eq-gaussian-crossing-three-fourteen",
            "eq-gaussian-coherence-and-printed-sign",
            "eq-rotating-gaussian-gradient-control",
            "eq-gaussian-barrier-density-version",
            "eq-sharp-k-conditioning-and-regulators",
            "eq-reflected-gaussian-first-passage-rate",
        ),
        "Mori1965": ("eq-rotating-abel-memory", "eq-rotating-memory-error", "eq-abel-cutoff-control",
                     "eq-mori-initial-law", "eq-mori-linear-order-mean", "eq-mori-sampled-oscillator",
                     "eq-mori-markov-prediction", "eq-mori-position-not-markov",),
        "Zwanzig1973": ("eq-nonlinear-coupling-history", "eq-debye-primitive-memory", "eq-particle-two-error-budgets",
                        "eq-conditional-bath-law", "eq-common-initial-bath-noise", "eq-bath-law-counterexamples",
                        "eq-bath-force-state-sufficiency", "eq-markov-force-not-independent",),
        "Blasius1908": ("eq-reported-separation-comparison",),
        "KaplanSavageWise1998": ("eq-stable-pds-amplitude",),
        "BedaqueHammerVanKolck1998": ("eq-leading-amplitude-error",),
        "Kadanoff1966": (
            "eq-connected-length",
            "eq-subexponential-tail-control",
            "eq-raw-relative-length-control",
            "eq-composed-cell-transport",
            "eq-critical-correlation-window",
            "eq-field-power-compatibility",
            "eq-actual-cell-probability-law",
        ),
        "ForsterNelsonStephen1977": ("eq-two-shell-transport", "eq-one-loop-running-state", "eq-actual-regulated-mode-law", "eq-complex-viscosity-response", "eq-coupled-zero-frequency", "eq-force-probe-fdt", "eq-bare-causal-kernel", "eq-remainder-leading-log"),
        "Nakano1956": ("eq-regular-pulse-response", "eq-static-kernel-readout",
                       "eq-canonical-operator-trace", "eq-equal-energy-canonical-weight",
                       "eq-physical-polarization-current", "eq-current-dc-boundary", "eq-degenerate-observable-boundary"),
        "WittenDynamicalBreaking1981": ("eq-actual-charge-energy", "eq-actual-attained-vacuum", "eq-zero-infimum-no-vacuum", "eq-actual-scalar-normalizability"),
        "WittenIndex1982": ("eq-actual-charge-pair", "eq-convergent-index-trace", "eq-trace-convergence-boundary", "eq-index-not-thermal-mean", "eq-actual-momentum-restriction", "eq-finite-rotation-grading", "eq-physical-rest-index", "eq-rest-sector-trace-boundary", "eq-four-rest-charges", "eq-four-charge-vacuum", "eq-four-charge-multiplet", "eq-dynamical-vacuum-orbit", "eq-actual-scalar-deformation", "eq-actual-normalizable-kernel-index"),
        "Kitaev2001": (
            "eq-actual-fermion-majorana",
            "eq-actual-finite-pair-parity",
        ),
        "FuKane2009": (
            "eq-actual-half-majorana-normalization",
            "eq-actual-parity-selection",
        ),
        "OregRefaelVonOppen2010": (
            "eq-actual-spin-majorana-operator",
            "eq-printed-second-crossing-phase",
        ),
    }
    errors: list[str] = []
    for element_id, required in contracts.get(stem, {}).items():
        displayed = " ".join("".join(parser.element_parts.get(element_id, [])).split())
        for formula in required:
            if formula not in displayed:
                errors.append(f"#{element_id}: missing reviewed source equation {formula}")
        if (
            element_id in exact_equation_blocks.get(stem, ())
            and displayed != " ".join(required)
        ):
            errors.append(f"#{element_id}: altered complete reviewed operator equation")
    if stem == "Kadanoff1966":
        derived = " ".join("".join(parser.element_parts.get("eq-correlation-exponents", [])).split())
        if "xi(0,h)" in derived:
            errors.append("#eq-correlation-exponents: printed equation (30) is not a derived scaling output")
    return errors


def active_papers() -> list[str]:
    return sorted(path.stem for path in PAPERS_ROOT.glob("*.lean"))


def source_text(stem: str) -> str:
    paths = source_paths(stem)
    # Name lookup includes paper-local helpers; the three counted source
    # inventories remain separate in source_paths/required_semantic_identifiers.
    paths.extend(sorted(
        path for path in (PAPERS_ROOT / stem).rglob("*.lean")
        if path not in paths
    ))
    return "\n".join(path.read_text() for path in paths)


def source_paths(stem: str) -> list[Path]:
    return [
        PAPERS_ROOT / f"{stem}.lean",
        PAPERS_ROOT / stem / "SourceMap.lean",
        PAPERS_ROOT / stem / "Coverage.lean",
    ]


def public_theorem_identifiers(source: str) -> list[str]:
    return [
        match.group("name")
        for match in lean_declaration_matches(source)
        if match.group("kind") in {"theorem", "lemma"}
        and match.group("name")
        and "private" not in match.group("modifiers").split()
    ]


def inductive_constructor_identifiers(
    source: str,
    enum_name: str,
    *,
    comments_stripped: bool = False,
) -> list[str]:
    visible = source if comments_stripped else strip_lean_comments_and_strings(source)
    declaration = re.search(
        rf"(?ms)^\s*inductive\s+{re.escape(enum_name)}\s+where"
        r"(?P<body>.*?)(?=^\s*deriving\b)",
        visible,
    )
    if declaration is None:
        return []
    return re.findall(
        r"\|\s*([A-Za-z_][A-Za-z0-9_]*)",
        declaration.group("body"),
    )


@cache
def required_semantic_identifiers(stem: str) -> dict[str, list[str]]:
    primary, source_map, coverage = source_paths(stem)
    source_map_text = strip_lean_comments_and_strings(source_map.read_text())
    groups = {
        "primary theorems": public_theorem_identifiers(primary.read_text()),
        "coverage theorems": public_theorem_identifiers(coverage.read_text()),
        "source-map theorems": public_theorem_identifiers(source_map.read_text()),
    }

    for enum_name in SEMANTIC_ENUMS:
        groups[enum_name] = inductive_constructor_identifiers(
            source_map_text, enum_name, comments_stripped=True
        )
    return groups


def fidelity_boundary_identifiers(source: str) -> list[str]:
    visible = strip_lean_comments_and_strings(source)
    if (
        re.search(r"(?m)^\s*inductive\s+BoundaryId\s+where\b", visible)
        is None
    ):
        raise ValueError("missing independent fidelity BoundaryId declaration")
    boundaries = inductive_constructor_identifiers(
        visible, "BoundaryId", comments_stripped=True
    )
    if not boundaries:
        raise ValueError("independent fidelity BoundaryId has no inhabited boundaries")
    return boundaries


@cache
def paper_semantic_inventory(stem: str) -> dict[str, int]:
    identifiers = required_semantic_identifiers(stem)
    fidelity_path = PAPERS_ROOT / stem / "Fidelity.lean"
    if not fidelity_path.is_file():
        raise ValueError(f"{stem}: missing independent Fidelity.lean module")
    inventory = {
        field: len(identifiers[group])
        for field, group in SEMANTIC_INVENTORY_FIELDS.items()
    }
    inventory["fidelityBoundaryCount"] = len(
        fidelity_boundary_identifiers(fidelity_path.read_text())
    )
    return inventory


def ambiguous_inventory_scope_errors(metadata_values: list[str]) -> list[str]:
    return [
        f"ambiguous displayed non-implication total {match.group('count')}: "
        "use 'independent fidelity boundaries' for the certified Lean inventory; "
        "keep selected or supplemental illustrations separately scoped"
        for value in metadata_values
        for match in AMBIGUOUS_NONIMPLICATION_TOTAL_PATTERN.finditer(value)
    ]


def displayed_inventory_errors(
    headings: list[str],
    metadata_values: list[str],
    inventory: dict[str, int],
) -> list[str]:
    errors = ambiguous_inventory_scope_errors(metadata_values)
    for heading in headings:
        match = re.fullmatch(r"(?P<label>.+?)\s*\((?P<count>[0-9]+)\)", heading)
        if match is None:
            continue
        field = SEMANTIC_HEADING_FIELDS.get(match.group("label"))
        if field is not None and int(match.group("count")) != inventory[field]:
            errors.append(
                f"displayed {match.group('label')} count is "
                f"{match.group('count')}, Lean source count is {inventory[field]}"
            )

    architecture_fields = (
        (ARCHITECTURE_ROUTE_PATTERN, "sourceRouteCount", "argument routes"),
        (ARCHITECTURE_CLAIM_PATTERN, "sourceClaimCount", "source claims"),
        (ARCHITECTURE_STEP_PATTERN, "sourceStepCount", "source-ordered steps"),
        (ARCHITECTURE_PRIMARY_THEOREM_PATTERN, "primaryTheoremCount", "primary theorems"),
        (ARCHITECTURE_COVERAGE_THEOREM_PATTERN, "coverageTheoremCount", "coverage theorems"),
        (ARCHITECTURE_SOURCE_MAP_THEOREM_PATTERN, "sourceMapTheoremCount", "source-map theorems"),
        (
            ARCHITECTURE_BOUNDARY_PATTERN,
            "fidelityBoundaryCount",
            "independent fidelity boundaries",
        ),
    )
    for value in metadata_values:
        for pattern, field, description in architecture_fields:
            for match in pattern.finditer(value):
                if int(match.group("count")) != inventory[field]:
                    errors.append(
                        f"displayed {description} count is {match.group('count')}, "
                        f"Lean source count is {inventory[field]}"
                    )
    return errors


def catalog_inventory_errors(
    stem: str,
    recorded: object,
    expected: dict[str, int],
) -> list[str]:
    if not isinstance(recorded, dict):
        return [f"{stem}: missing structured source-derived semantic inventory"]
    errors: list[str] = []
    for field, count in expected.items():
        actual = recorded.get(field)
        if isinstance(actual, bool) or not isinstance(actual, int) or actual != count:
            errors.append(
                f"{stem}: catalog {field} is {actual!r}, Lean source count is {count}"
            )
    unexpected = sorted(set(recorded) - set(expected))
    if unexpected:
        errors.append(
            f"{stem}: catalog contains ungoverned semantic inventory fields: "
            + ", ".join(unexpected)
        )
    return errors


def identifier_occurs(text: str, name: str) -> bool:
    return re.search(
        rf"(?<![A-Za-z0-9_]){re.escape(name)}(?![A-Za-z0-9_])",
        text,
    ) is not None


def concept_targets(text: str) -> set[str]:
    patterns = [
        r'\btarget\s*:\s*"([^"]+)"',
        r'"target"\s*:\s*"([^"]+)"',
    ]
    return {match for pattern in patterns for match in re.findall(pattern, text)}


def concept_map_errors(text: str) -> list[str]:
    match = re.search(
        r'<script\b(?=[^>]*\bid="concept-map")[^>]*>(.*?)</script>',
        text,
        re.DOTALL,
    )
    if not match:
        return []
    try:
        destinations = json.loads(match.group(1))
    except json.JSONDecodeError as error:
        return [f"invalid concept-map JSON: {error}"]
    if not isinstance(destinations, list):
        return ["concept-map JSON is not a list"]

    errors: list[str] = []
    targets: list[str] = []
    for index, destination in enumerate(destinations):
        if not isinstance(destination, dict):
            errors.append(f"concept-map item {index} is not an object")
            continue
        target = destination.get("target")
        terms = destination.get("terms")
        if not isinstance(target, str) or not target:
            errors.append(f"concept-map item {index} has no target")
        else:
            targets.append(target)
        if (
            not isinstance(terms, list)
            or not terms
            or any(not isinstance(term, str) or not term for term in terms)
        ):
            errors.append(f"concept-map item {index} has invalid terms")
    duplicate_targets = sorted(
        target for target, count in Counter(targets).items() if count > 1
    )
    if duplicate_targets:
        errors.append(
            "duplicate concept-map targets: " + ", ".join(duplicate_targets)
        )
    return errors


def lean_code_names(parser: EditionParser, stem: str) -> set[str]:
    """Plain single-identifier spans are references; expressions and paths are snippets."""
    names: set[str] = set()
    ignored = {"PhysicsLogic", "Papers", stem, "SourceMap", "Coverage", "Unit"}
    for fragment in parser.code_fragments:
        reference = re.fullmatch(
            r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*",
            fragment,
        )
        if reference and not fragment.endswith(".lean") and fragment not in ignored:
            names.add(fragment)
    return names


def lean_source_code_names(sources: str) -> set[str]:
    """Index exact code tokens, including qualification, not comments or substrings.

    This is a lexical source check, not elaborated Lean name resolution.
    Index once per edition instead of rescanning large sources for each name.
    """
    visible = strip_lean_comments_and_strings(sources)
    names: set[str] = set()
    for token in re.findall(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", visible):
        parts = token.split(".")
        for start in range(len(parts)):
            for end in range(start + 1, len(parts) + 1):
                names.add(".".join(parts[start:end]))
    for declaration in LeanSourceIndex(sources).declarations:
        parts = declaration.name.split(".")
        for start in range(len(parts)):
            names.add(".".join(parts[start:]))
    return names


def audit_edition(stem: str, html_name: str, *, meaning_inventory: dict | None = None) -> list[str]:
    errors: list[str] = []
    path = EDITIONS_ROOT / html_name
    if not path.is_file():
        return [f"{stem}: missing {html_name}"]

    text = path.read_text()
    if meaning_inventory is not None:
        errors.extend(f"{stem}: {error}" for error in inventory_errors(text, meaning_inventory))
    parser = EditionParser()
    parser.feed(text)
    if parser.stack:
        parser.errors.append("unclosed tags: " + ", ".join(parser.stack))
    errors.extend(f"{stem}: {error}" for error in parser.errors)
    errors.extend(f"{stem}: {error}" for error in paper_boilerplate_errors(parser))
    errors.extend(f"{stem}: {error}" for error in displayed_equation_errors(stem, parser))
    errors.extend(f"{stem}: {error}" for error in selected_state_scope_errors(stem, parser))
    errors.extend(f"{stem}: {error}" for error in symmetry_role_scope_errors(stem, parser))
    errors.extend(f"{stem}: {error}" for error in conditioned_typicality_scope_errors(stem, parser))
    errors.extend(f"{stem}: {error}" for error in nebular_radial_shared_scope_errors(stem, parser))
    errors.extend(f"{stem}: {error}" for error in lemaitre_calibration_scale_scope_errors(stem, parser))
    errors.extend(f"{stem}: {error}" for error in lemaitre_actual_mean_scope_errors(stem, parser))
    errors.extend(f"{stem}: {error}" for error in hubble_distance_calibration_scope_errors(stem, parser))
    errors.extend(f"{stem}: {error}" for error in bethe_empirical_fit_scope_errors(stem, parser))
    errors.extend(f"{stem}: {error}" for error in longitudinal_limit_scope_errors(stem, parser))
    errors.extend(f"{stem}: {error}" for error in resolvent_normalization_scope_errors(stem, parser))
    errors.extend(f"{stem}: {error}" for error in actual_localization_flow_scope_errors(stem, parser))
    errors.extend(f"{stem}: {error}" for error in finite_work_sampling_scope_errors(stem, parser))
    errors.extend(f"{stem}: {error}" for error in concept_map_errors(text))
    groups = required_semantic_identifiers(stem)
    errors.extend(f"{stem}: {error}" for error in semantic_list_errors(text, groups))
    try:
        inventory = paper_semantic_inventory(stem)
    except ValueError as error:
        errors.append(f"{stem}: {error}")
        inventory = None
    if inventory is not None:
        errors.extend(
            f"{stem}: {error}"
            for error in displayed_inventory_errors(
                parser.headings, parser.metadata_values, inventory
            )
        )

    duplicates = sorted(name for name, count in Counter(parser.ids).items() if count > 1)
    if duplicates:
        errors.append(f"{stem}: duplicate ids: {', '.join(duplicates)}")

    ids = set(parser.ids)
    missing_static = sorted(
        href[1:] for href in parser.hrefs
        if href.startswith("#") and href[1:] not in ids
    )
    if missing_static:
        errors.append(f"{stem}: missing static targets: {', '.join(missing_static)}")

    missing_dynamic = sorted(concept_targets(text) - ids)
    if missing_dynamic:
        errors.append(f"{stem}: missing concept targets: {', '.join(missing_dynamic)}")

    missing_files = []
    for href in parser.hrefs:
        if href.startswith(("#", "http:", "https:", "mailto:")):
            continue
        target = (path.parent / href.split("#", 1)[0]).resolve()
        if not target.exists():
            missing_files.append(href)
    if missing_files:
        errors.append(f"{stem}: missing local links: {', '.join(sorted(missing_files))}")

    sources = source_text(stem)
    # The companion inventory contains elaborated imported and generated names,
    # checked against Lean above rather than the paper's lexical source tokens.
    extracted_names = {item["name"] for item in meaning_inventory["nodes"]} if meaning_inventory else set()
    missing_names = sorted(lean_code_names(parser, stem) - lean_source_code_names(sources) - extracted_names)
    if missing_names:
        errors.append(f"{stem}: code names absent from Lean sources: {', '.join(missing_names)}")

    missing_semantics = {
        group: [
            name for name in names
            if not identifier_occurs(text, name)
        ]
        for group, names in groups.items()
    }
    missing_semantics = {
        group: names for group, names in missing_semantics.items() if names
    }
    if missing_semantics:
        count = sum(len(names) for names in missing_semantics.values())
        summary = "; ".join(
            f"{group}: {', '.join(names[:8])}"
            + (f" (+{len(names) - 8} more)" if len(names) > 8 else "")
            for group, names in missing_semantics.items()
        )
        errors.append(
            f"{stem}: {count} required semantic identifiers absent: {summary}"
        )
    return errors


def abstract_content_errors(document: str | EditionParser) -> list[str]:
    """Paper companions expose substance directly, without a separate abstract."""
    if isinstance(document, str):
        parser = EditionParser()
        parser.feed(document)
    else:
        parser = document
    if parser.abstract_containers or any(heading.casefold() == "abstract" for heading in parser.headings):
        return ["paper abstracts are omitted; keep definitions and arguments in the main text"]
    return []


def paper_boilerplate_errors(document: str | EditionParser) -> list[str]:
    """Reject abstract/boilerplate boxes while retaining ordinary physical prose."""
    if isinstance(document, str):
        parser = EditionParser()
        parser.feed(document)
    else:
        parser = document
    errors = abstract_content_errors(parser)
    if parser.source_discipline_containers:
        errors.append("source-discipline boxes are omitted; retain physical qualifications in the main text")
    return errors


def main() -> int:
    argument_parser = argparse.ArgumentParser()
    argument_parser.add_argument(
        "--require-complete",
        action="store_true",
        help="fail unless every active Lean paper has a catalogued HTML edition",
    )
    args = argument_parser.parse_args()

    catalog = json.loads(CATALOG_PATH.read_text())
    papers = active_papers()
    try:
        meaning_inventories = load_paper_inventories(papers)
    except (OSError, ValueError) as error:
        print(f"Cannot derive complete paper meaning inventories: {error}", file=sys.stderr)
        return 1
    editions = {entry["paper"]: entry for entry in catalog["editions"]}
    errors: list[str] = []
    inventory_totals: Counter[str] = Counter()

    for stem in papers:
        for companion in ("SourceMap.lean", "Coverage.lean"):
            if not (PAPERS_ROOT / stem / companion).is_file():
                errors.append(f"{stem}: missing {companion}")

    extra = sorted(set(editions) - set(papers))
    if extra:
        errors.append("catalog entries without active papers: " + ", ".join(extra))

    for stem, entry in sorted(editions.items()):
        errors.extend(audit_edition(stem, entry["html"], meaning_inventory=meaning_inventories.get(stem)))
        edition_path = EDITIONS_ROOT / entry["html"]
        if edition_path.is_file():
            errors.extend(f"{stem}: {error}" for error in route_detail_errors(
                edition_path.read_text(), entry.get("routeDetails")
            ))
        try:
            inventory = paper_semantic_inventory(stem)
        except (OSError, ValueError) as error:
            errors.append(f"{stem}: cannot derive source inventory: {error}")
            continue
        errors.extend(
            catalog_inventory_errors(stem, entry.get("semanticInventory"), inventory)
        )
        inventory_totals.update(inventory)

    missing = sorted(set(papers) - set(editions))
    expected = catalog["inventory"]["activePaperCount"]
    if expected != len(papers):
        errors.append(f"catalog census is {expected}, active census is {len(papers)}")
    if catalog["inventory"].get("papersWithFidelity") != len(papers):
        errors.append(
            "catalog independent-fidelity census does not match active paper census"
        )
    for field, expected_count in sorted(inventory_totals.items()):
        actual_count = catalog["inventory"].get(field)
        if (
            isinstance(actual_count, bool)
            or not isinstance(actual_count, int)
            or actual_count != expected_count
        ):
            errors.append(
                f"catalog aggregate {field} is {actual_count!r}, "
                f"independent source sum is {expected_count}"
            )
    if catalog["summary"]["complete"] != len(editions):
        errors.append("catalog complete count does not match edition entries")
    if catalog["summary"]["remaining"] != len(missing):
        errors.append("catalog remaining count does not match active census")

    print(f"HTML paper coverage: {len(editions)}/{len(papers)} complete; {len(missing)} remaining")
    if missing:
        print("Missing editions:")
        for stem in missing:
            print(f"  {stem}")

    if args.require_complete and missing:
        errors.append(f"repository-wide completion requested with {len(missing)} editions missing")

    if errors:
        print("Audit errors:", file=sys.stderr)
        for error in errors:
            print(f"  {error}", file=sys.stderr)
        return 1

    print(
        "All catalogued editions pass structural, link, Lean-name, "
        "semantic-completeness, source-derived theorem/route/claim counts, "
        f"displayed route-record fields, and independent fidelity inventory checks "
        f"({inventory_totals['fidelityBoundaryCount']} physical boundaries)."
    )
    print("Paper editions contain no abstract or source-discipline boxes.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
