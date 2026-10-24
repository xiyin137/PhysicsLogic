#!/usr/bin/env python3
"""Build a local, reproducible semantic-review graph from elaborated Lean declarations."""

from __future__ import annotations

import argparse
from copy import deepcopy
from dataclasses import dataclass
import hashlib
from html import escape
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
VIEW = ROOT / "docs/review"
MODULE = "PhysicsLogic.Papers.Guth1981.RadiationHorizon"
DECLARATION = MODULE + ".the_actual_physical_horizon_bounds_all_regular_radial_signals"
CHALLENGE_MODULE = "RadiationSemanticChallenges"
CHALLENGE_DIRECTORY = "tests/semantic_review"
REVIEW_EXERCISES = [
    {
        "id": "zero-emission", "title": "Emission at the limiting boundary",
        "question": "Does allowing emission at cosmic time zero leave the reachable set unchanged? Compare the two emission predicates before revealing the checked distinction.",
        "inspect": [MODULE + ".SignalFrom", CHALLENGE_MODULE + ".BoundaryEmissionAllowed"],
        "roots": [CHALLENGE_MODULE + ".zero_time_changes_the_reachable_boundary"],
    },
    {
        "id": "endpoint-only", "title": "Endpoints versus the entire trajectory",
        "question": "Does a causal endpoint separation guarantee that a particular trajectory respects the speed bound between every pair of points?",
        "inspect": [MODULE + ".CausalOn", CHALLENGE_MODULE + ".EndpointOnly"],
        "roots": [CHALLENGE_MODULE + ".endpoint_tests_admit_a_noncausal_excursion"],
    },
    {
        "id": "quantifier-order", "title": "One time for each source, or one time for all?",
        "question": "Can the emission time be chosen once for every source inside the horizon, or may it depend on the source? Compare the order of the quantifiers.",
        "inspect": [MODULE + ".Reachable", MODULE + ".SignalFrom"],
        "roots": [CHALLENGE_MODULE + ".each_interior_source_has_an_emission_time",
                  CHALLENGE_MODULE + ".no_single_regular_emission_time_covers_the_whole_interior"],
    },
    {
        "id": "common-past-versus-worldline-signal", "title": "A Common Past Is Not a Signal Across the Whole Region",
        "question": "At cosmic time one, the interval from -3/2 to 3/2 has a common event at time 1/16 and coordinate zero. Yet neither extreme comoving worldline can have sent a regular signal to the other by time one. Inspect the actual curves and distinguish a particle-horizon radius from the full interval width.",
        "inspect": [MODULE + ".SignalBetween", MODULE + ".CommonPastFor"],
        "roots": [MODULE + ".a_regular_signal_between_worldlines_exists_iff_its_displacement_is_reachable",
                  MODULE + ".a_closed_interval_has_a_common_past_iff_its_physical_width_is_below_four_times_age",
                  CHALLENGE_MODULE + ".one_regular_event_reaches_the_whole_selected_interval",
                  CHALLENGE_MODULE + ".a_common_past_does_not_require_a_signal_between_the_extreme_worldlines"],
    },
    {
        "id": "common-past-boundary", "title": "Strict Margin and a Nonempty Region",
        "question": "The closed interval [-2,2] at time one would require its common emission at the excluded time-zero boundary. An empty target set also does not count as a witnessed common past. Inspect the quantifiers, domain restriction, and both exclusions.",
        "inspect": [MODULE + ".CommonPastFor", MODULE + ".SignalBetween"],
        "roots": [CHALLENGE_MODULE + ".the_closed_particle_horizon_has_no_regular_common_past",
                  CHALLENGE_MODULE + ".an_empty_region_is_not_a_common_past_witness"],
    },
    {
        "id": "entropy-common-event", "title": "The Rescaled Region and One Shared Event",
        "question": "Under the same positive radius, entropy scale and subhorizon comparison, can one regular past event reach every point in the selected closed radial region? The conclusion is geometric access only: it contains no equilibration, interaction-rate or inflationary-evolution assertion.",
        "inspect": [MODULE + ".CommonPastFor", MODULE + ".scaleFactor"],
        "roots": [MODULE + ".entropy_rescaling_places_the_selected_closed_region_in_one_common_past"],
    },
    {
        "id": "local-speed-and-expansion", "title": "Local Light Speed Is Not Proper-Distance Recession",
        "question": "For an incoming ray, the comoving rate is -1/a and the locally scaled rate is -1. Its proper distance instead changes as H D - 1. Derive H from the scale factor: its inverse equals the particle horizon here, but that equality is specific to the radiation law, not a definition of a future event horizon.",
        "inspect": [MODULE + ".scaleFactor", MODULE + ".conformalTime", MODULE + ".physicalHorizon"],
        "roots": [MODULE + ".the_radiation_hubble_length_equals_its_particle_horizon",
                  MODULE + ".the_incoming_null_ray_has_distinct_local_and_proper_distance_rates"],
    },
    {
        "id": "receding-light-arrives", "title": "An Initially Receding Light Ray Still Arrives",
        "question": "Inspect the same conformal trajectory 8 - eta and its proper distance. At cosmic time 1 its distance is 6, outside the Hubble radius 2, and its proper-distance rate is +2 while its local radial speed is -1. It reaches the origin at time 16. The example assumes the radiation law throughout this interval; it is not an observed distance or a full inflationary history.",
        "inspect": [MODULE + ".CausalOn", MODULE + ".SignalFrom", MODULE + ".Reachable"],
        "roots": [MODULE + ".an_explicit_incoming_null_ray_is_causal_and_arrives",
                  CHALLENGE_MODULE + ".an_initially_receding_light_ray_outside_the_hubble_sphere_still_arrives"],
    },
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REVIEW_SCOPE = "project-meaning-with-listed-external-boundaries"
INTERPRETATION_FIELDS = ("filename", "title", "subtitle", "scope", "source_label", "source_link", "source_note")


@dataclass(frozen=True)
class ReviewPage:
    filename: str
    title: str
    subtitle: str
    scope: str
    source_label: str
    source_link: str
    source_note: str
    module: str
    directory: str
    contract: str
    display_namespace: str
    primary: str
    exercises: list[dict]
    build_modules: tuple[str, ...]
    definition_contract: str | None = None
    additional_contracts: tuple[str, ...] = ()
    inspection_import: str | None = None
    display_open_namespaces: tuple[str, ...] = ()


def interpretation_context(page: ReviewPage) -> dict:
    source = urlsplit(page.source_link)
    if source.scheme or source.netloc:
        raise ValueError("Review interpretation requires a local paper edition")
    source_file = (VIEW / unquote(source.path)).resolve().relative_to(ROOT).as_posix()
    return {**{field: getattr(page, field) for field in INTERPRETATION_FIELDS},
            "source_file": source_file, "exercises": deepcopy(page.exercises)}


GUTH_PAGE = ReviewPage(
    "GuthRadiationHorizon.html", "Radiation Horizon",
    "Inspect one complete causal argument, from its specification to its checked inference.",
    "This is flat-radiation radial kinematics, not the whole paper, a complete inflationary history, or a thermalization argument.",
    "PhysicsLogic / Guth 1981", "../papers/Guth1981.html",
    "Original paper: Guth, preprint pp. 8-9, equations (2.18)-(2.20) and (3.1)-(3.3). The common-past, worldline-signal, and incoming-ray recession distinctions are checked consequences of the selected radial geometry, not additional calculations or errors attributed to Guth. Hubble length is the inverse expansion rate; its equality with the particle horizon is derived only for this radiation scale factor. The receding-ray numbers are a constructed diagnostic, not observational claims. The edition retains the source dossier.",
    CHALLENGE_MODULE, CHALLENGE_DIRECTORY, "tests/semantic_review/CheckRadiationChallenges.lean",
    MODULE, DECLARATION, REVIEW_EXERCISES, (MODULE,),
    definition_contract="tests/semantic_review/CheckRadiationDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckRadiationCommonPast.lean",
        "tests/semantic_review/CheckRadiationKinematics.lean"),
)
FORECAST_MODULE = "PhysicsLogicConsumer.ClassicalDynamics"
FORECAST_NAMESPACE = FORECAST_MODULE + ".ForecastFromIntervals"
DYNAMICS = "PhysicsLogic.Paradigm.Dynamics"
FINITE_INFORMATION = "PhysicsLogic.Paradigm.Dynamics.FiniteInformation"
FORECAST_EXERCISES = [
    {
        "id": "nominal-versus-uniform", "title": "One failed forecast versus every forecast",
        "question": "If the nominal trajectory misses the tolerance, could a shifted forecast still cover all compatible outcomes? What happens when pair separation equals twice the allowed error?",
        "inspect": [FORECAST_MODULE + ".reliable", FINITE_INFORMATION + ".HasUniformForecastAt",
                    FINITE_INFORMATION + ".UniformForecastAt"],
        "roots": [FORECAST_NAMESPACE + ".nominal_failure_does_not_exclude_another_accurate_forecast"],
    },
    {
        "id": "empty-information", "title": "Does an empty possibility set count as success?",
        "question": "A universal accuracy condition holds vacuously when there are no compatible evolutions. Does the actual definition admit that as a successful forecast?",
        "inspect": [FINITE_INFORMATION + ".UniformForecastAt", FINITE_INFORMATION + ".PossibleOutcomeAt"],
        "roots": [FORECAST_NAMESPACE + ".empty_information_does_not_count_as_a_successful_forecast"],
    },
    {
        "id": "exact-information", "title": "What does unique evolution actually guarantee?",
        "question": "Does exact initial information restore existence of an exact forecast for this dynamics? Is that existence statement also an algorithm or a practical prediction procedure?",
        "inspect": ["PhysicsLogic.Paradigm.Dynamics.Dynamics.UniqueForwardEvolutionAt",
                    FINITE_INFORMATION + ".HasUniformForecastAt"],
        "roots": [FORECAST_NAMESPACE + ".exact_initial_information_allows_an_exact_forecast"],
    },
]
FORECAST_EXERCISES += [
    {
        "id": "existence-versus-stability", "title": "Existence and Uniqueness Do Not Supply Stability",
        "question": "Read the global contract as an explicit unique-successor statement. No topology appears. The discontinuous threshold map has a unique iterate for every time and initial state, yet arbitrarily small initial changes cause a unit jump after one step. It is our diagnostic, not Lorenz's smooth dynamics.",
        "inspect": [DYNAMICS + ".Dynamics.TotalDeterministicEvolution", FORECAST_NAMESPACE + ".thresholdDynamics", FORECAST_NAMESPACE + ".thresholdStep"],
        "roots": [DYNAMICS + ".total_deterministic_evolution_iff_unique_successors",
                  FORECAST_NAMESPACE + ".unique_threshold_evolution_does_not_supply_continuous_dependence"],
    },
    {
        "id": "fixed-time-versus-uniform-time", "title": "Continuous at Each Time, but No Radius Works Forever",
        "question": "The exponential flow is continuous in its initial state at every fixed finite time. Nevertheless no positive initial radius keeps the error below one for all future times. Distinguish the time-dependent input tolerance from one tolerance chosen before every future time.",
        "inspect": [FORECAST_MODULE + ".flow"],
        "roots": [FORECAST_NAMESPACE + ".continuous_dependence_at_each_fixed_time",
                  FORECAST_NAMESPACE + ".no_initial_radius_controls_all_future_times"],
    },
]
FORECAST_PAGE = ReviewPage(
    "UniformForecast.html", "Determinism and Forecast Accuracy",
    "Follow an information-limited prediction obstruction through the paradigm, metric framework, and an actual flow.",
    "The main example is the unstable linear mode dx/dt = x, not Lorenz's bounded nonperiodic flow or an atmospheric forecast horizon. The discontinuous threshold iterate is a separate definition diagnostic. Accuracy feasibility does not assert an algorithm, computational efficiency, or error probability.",
    "PhysicsLogic / Lorenz 1963", "../papers/Lorenz1963.html",
    "Source motivation: Lorenz 1963, p. 133, distinguishes uniqueness, continuity, boundedness and long-time stability; Miller 1964, pp. 255-256, distinguishes a true trajectory from error-induced changes of the calculated phase point. The interval examples, factor-two metric obstruction and discontinuous threshold map are our diagnostics, not numerical results attributed to those papers. TotalDeterministicEvolution means only existence and uniqueness. The earlier WellPosedForwardEvolution name survives as deprecated compatibility, not a claim of continuous dependence.",
    FORECAST_MODULE, "tests/consumer", "tests/semantic_review/CheckUniformForecast.lean",
    FORECAST_MODULE, FORECAST_NAMESPACE + ".unique_evolution_can_exclude_every_uniform_half_unit_forecast",
    FORECAST_EXERCISES,
    ("PhysicsLogic.Framework.FinitePrecisionTrajectoryPredictability",
     "PhysicsLogic.Framework.CanonicalGeneratorBracketClosure",
     "PhysicsLogic.Framework.StochasticStatePrediction",
     "PhysicsLogic.Paradigm.EntropyAndIrreversibility", "PhysicsLogic.Philosophy.Symmetry"),
    definition_contract="tests/semantic_review/CheckDynamicsReadback.lean",
)
DENSITY_MODULE = "PhysicsLogicConsumer.CondensedMatter.DensityVariational"
DENSITY_NAMESPACE = DENSITY_MODULE
GROUND_DENSITY_MODEL = "PhysicsLogic.Framework.GroundDensityModel"
DENSITY_EXERCISES = [
    {
        "id": "primitive-readback", "title": "What does the complete library result actually require?",
        "question": "Compare the library's compound predicate with its checked expansion into a normalized wave, a zero-energy eigenvector, an admissible fixed-number density, exact energy attainment, and a universal candidate bound. The equivalence covers arbitrary selected waves and number sectors.",
        "inspect": ["PhysicsLogic.Framework.GroundDensityModel.NonvacuousGroundDensityVariationalAt",
                    DENSITY_NAMESPACE + ".context", DENSITY_NAMESPACE + ".kineticMatrix"],
        "roots": [DENSITY_NAMESPACE + ".the_density_minimum_has_an_explicit_fixed_number_readback"],
    },
    {
        "id": "density-versus-wave-energy", "title": "Does density determine every wave's kinetic energy?",
        "question": "A constrained kinetic functional assigns one value to a density. Must every normalized wave with that density have this energy, or only the minimizing representatives?",
        "inspect": [DENSITY_NAMESPACE + ".density", DENSITY_NAMESPACE + ".kineticEnergy",
                    DENSITY_NAMESPACE + ".constrainedKinetic", DENSITY_NAMESPACE + ".phaseChangedWave"],
        "roots": [DENSITY_NAMESPACE + ".the_same_density_does_not_assign_the_constrained_value_to_every_wave"],
    },
    {
        "id": "global-phase-uniqueness", "title": "A unique physical state, or one literal wavefunction?",
        "question": "The zero eigenspace is one complex line. Do normalization and nondegeneracy pick one vector, or a whole orbit under a single unit-modulus phase? Compare the global sign change with the earlier site-dependent phase change. A different vector need not have higher energy.",
        "inspect": [DENSITY_NAMESPACE + ".GlobalPhaseEquivalent", DENSITY_NAMESPACE + ".globallyNegatedWave",
                    DENSITY_NAMESPACE + ".NormalizedAt", DENSITY_NAMESPACE + ".kineticMatrix"],
        "roots": [DENSITY_NAMESPACE + ".normalized_ground_vectors_are_exactly_one_global_phase_orbit",
                  DENSITY_NAMESPACE + ".global_phase_freedom_refutes_literal_ground_wave_uniqueness"],
    },
    {
        "id": "particle-number-domain", "title": "Which candidates does the minimum compare?",
        "question": "Does a lower functional value outside the fixed-particle-number domain refute the selected minimum? Inspect the actual admissibility condition, not just the word minimum.",
        "inspect": [DENSITY_NAMESPACE + ".AdmissibleAt", DENSITY_NAMESPACE + ".constrainedKinetic"],
        "roots": [DENSITY_NAMESPACE + ".a_lower_value_outside_the_particle_number_domain_does_not_refute_the_minimum"],
    },
    {
        "id": "potential-representability", "title": "A state's density versus a potential's eigenstate density",
        "question": "If a normalized wave realizes a density, must some finite local scalar potential make a wave with that density an eigenstate of the fixed hopping Hamiltonian? Check the zero-density sites in the actual equation.",
        "inspect": [DENSITY_NAMESPACE + ".localizedDensity", DENSITY_NAMESPACE + ".localizedWave",
                    DENSITY_NAMESPACE + ".LocalPotentialEigenstateAt", DENSITY_NAMESPACE + ".kineticMatrix"],
        "roots": [DENSITY_NAMESPACE + ".the_uniform_density_has_an_actual_local_potential_eigenstate",
                  DENSITY_NAMESPACE + ".an_actual_normalized_density_has_no_local_potential_eigenstate"],
    },
    {
        "id": "functional-coverage", "title": "Self-Coverage Is Not Physical Validation",
        "question": "The completeness adapter compares a candidate's energy functional against a reference on the reference's declared density domain. Expand the same potential, number sector, candidate-domain coverage and pointwise energy equality. A model compared with itself needs only an inhabited domain in its selected number sector: no ground-state equation or variational calculation is used. This does not certify the reference, constrain extra candidate densities, or establish completeness of all physical observables.",
        "inspect": [GROUND_DENSITY_MODEL + ".toAdmissibleDensityCompletenessContext",
                    "PhysicsLogic.Philosophy.DescriptiveCompleteness.CompletenessContext.CompleteAt"],
        "roots": [GROUND_DENSITY_MODEL + ".density_completeness_iff_domain_coverage_and_energy_agreement",
                  GROUND_DENSITY_MODEL + ".self_density_completeness_iff_inhabited_selected_domain",
                  DENSITY_NAMESPACE + ".self_completeness_holds_for_every_functional_penalty"],
    },
    {
        "id": "same-minimum-different-functional", "title": "The Correct Minimum Does Not Fix the Functional",
        "question": "Add coupling times (density at site 0 - 1/3) squared to the computed constrained kinetic functional, leaving the Hamiltonian, physical ground energy and density domain unchanged. Every nonnegative coupling preserves the uniform ground density and exact minimum. At the strictly positive normalized density (1/2, 1/4, 1/4), the candidate energy differs by coupling/36. For positive coupling the candidate is self-complete but incomplete relative to the exact reference. This is an independent finite-model diagnostic, not an error formula attributed to Kohn-Sham or a continuum representability claim.",
        "inspect": [DENSITY_NAMESPACE + ".penalizedDensityModel", DENSITY_NAMESPACE + ".constrainedKinetic",
                    DENSITY_NAMESPACE + ".AdmissibleAt", GROUND_DENSITY_MODEL + ".NonvacuousGroundDensityVariationalAt"],
        "roots": [DENSITY_NAMESPACE + ".a_nonnegative_penalty_preserves_the_actual_ground_density_minimum",
                  DENSITY_NAMESPACE + ".a_strictly_positive_density_realizes_the_functional_error",
                  DENSITY_NAMESPACE + ".an_exact_ground_minimum_and_self_coverage_do_not_certify_the_functional"],
    },
    {
        "id": "fixed-functional-route", "title": "The Selected Route Retains the Actual Functional",
        "question": "Relative completeness holds exactly when the added penalty vanishes. The stronger context-owned route also rejects every nonzero penalty, even when it preserves the selected minimum: its selected-model equality retains all energy maps, not just the ground-state output. Inspect that protection separately from the weaker minimum and self-coverage predicates.",
        "inspect": ["PhysicsLogic.Framework.DensityFunctionalContext.SelectedGroundDensitySemanticsAt",
                    "PhysicsLogic.Framework.DensityFunctionalContext.EstablishedGroundDensityVariationalAt",
                    DENSITY_NAMESPACE + ".context", DENSITY_NAMESPACE + ".penalizedDensityModel"],
        "roots": [DENSITY_NAMESPACE + ".candidate_functional_completeness_iff_zero_penalty",
                  DENSITY_NAMESPACE + ".the_selected_route_rejects_a_nonzero_functional_penalty"],
    },
]
DENSITY_PAGE = ReviewPage(
    "DensityVariational.html", "Density Functionals and Their Domain",
    "Read a library minimum as explicit quantum-state constraints, then test what density does and does not determine.",
    "This is an exact one-particle, three-site hopping model, not a continuum Coulomb system or a proof of general potential representability. The obstructed boundary density has zero-density sites; this is not a counterexample for strictly positive continuum densities. These constructed examples are not calculations attributed to the original papers.",
    "PhysicsLogic / Kohn-Sham 1965", "../papers/KohnSham1965.html",
    "Source motivation: Hohenberg-Kohn 1964, B865, equations (5)-(13), nondegeneracy and footnote 12; Kohn-Sham 1965, A1133-A1134, equations (2.1)-(2.4) and footnote 5. The HK paper module's exact equality contracts require physical-ray or consistently phase-fixed state labels, not all normalized wavefunction representatives. This finite orbit test exposes that representation obligation; the separate HK quotient review supplies conditional transport, while a concrete continuum model remains open. The papers' potential-representability restrictions are not replaced by unrestricted density claims. The read-back is a checked equivalence, not an independent human reconstruction or approval.",
    DENSITY_MODULE, "tests/consumer", "tests/semantic_review/CheckDensityVariational.lean",
    DENSITY_NAMESPACE, DENSITY_NAMESPACE + ".the_library_retains_a_nonvacuous_density_minimum",
    DENSITY_EXERCISES,
    ("PhysicsLogic.Framework.DensityFunctional", "Mathlib.Analysis.Matrix.Hermitian", "Mathlib.Tactic"),
    definition_contract="tests/semantic_review/CheckDensityDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckDensityCompletenessDefinitions.lean",
                          "tests/semantic_review/CheckDensityCompletenessReadback.lean",
                          "tests/semantic_review/CheckCandidateDensityFunctional.lean"),
)
DENSITY_GAUGE_PAGE = ReviewPage(
    "DensityPotentialGauge.html", "What a Ground-State Density Determines",
    "Follow the variational comparison and the eigenvalue equations to an actual potential-gauge classification.",
    "This is an exact one-particle, three-site hopping diagnostic of the Hohenberg-Kohn argument, not a continuum Coulomb proof or a time-dependent Runge-Gross result. Potentials are arbitrary real functions on the sites, waves are complex, and density is their squared modulus. Admissibility requires normalization, the eigenvalue equation and a minimum unique up to one global phase. Nonzero amplitude at every site follows from these conditions for this specific hopping matrix; it is no longer an extra premise. A checked equivalence proves that the simpler domain is identical to the explicitly supported domain. This is not continuum unique continuation. The domain is inhabited by a computed ground state. No surjectivity onto arbitrary densities is claimed. Human semantic review remains pending.",
    "PhysicsLogic / Hohenberg-Kohn 1964", "../papers/HohenbergKohn1964.html",
    "Original paper B865, equations (5)-(8), the nondegenerate-ground-state assumption and the additive-constant qualification. The two variational bounds plus uniqueness of the minimizing ray supply the strict-comparison logic. Full support allows sitewise cancellation in the eigenvalue equations and is now derived from the chosen finite Hamiltonian. The finite counterexamples, their potentials and energies are independent tests, not results attributed to the original paper. They reject replacing ground states by arbitrary eigenstates and show that a nodal eigenstate cannot constrain a potential on its unoccupied site. They do not refute the Hohenberg-Kohn conclusion.",
    DENSITY_MODULE, "tests/consumer", "tests/semantic_review/CheckDensityGaugeResults.lean",
    DENSITY_NAMESPACE, DENSITY_NAMESPACE + ".the_philosophy_library_classifies_actual_ground_potentials_up_to_gauge", [
        {"id": "ground-domain", "title": "A Minimum of the Actual Hamiltonian",
         "question": "Read the ground-state predicate as normalization, the local-potential eigenvalue equation, and a variational minimum whose equality case is one global phase orbit. The positive-amplitude representative has the same density and no greater kinetic energy. Uniqueness puts it in the same ray; a zero-amplitude site would make the eigenvalue equation force its positive amplitudes to sum to zero, contradicting normalization. Full support is therefore derived, and the domain equivalence pins the old supported meaning. The uniform zero-potential state witnesses the domain.",
         "inspect": [DENSITY_NAMESPACE + ".PotentialState", DENSITY_NAMESPACE + ".NondegenerateGroundAt", DENSITY_NAMESPACE + ".totalEnergy", DENSITY_NAMESPACE + ".potentialDetermination"],
         "roots": [DENSITY_NAMESPACE + ".nondegenerate_ground_state_iff_explicit_normalization_eigenstate_and_variation",
                   DENSITY_NAMESPACE + ".the_uniform_state_is_a_fully_supported_nondegenerate_ground_state",
                   DENSITY_NAMESPACE + ".a_nondegenerate_ground_state_has_full_site_support",
                   DENSITY_NAMESPACE + ".the_ground_domain_is_equivalent_to_the_explicitly_supported_domain"]},
        {"id": "variational-comparison", "title": "Equal Densities Force the Same Ground-State Ray",
         "question": "Use each state as a trial state for the other Hamiltonian. Equal densities cancel the corresponding potential contributions, so the opposite variational bounds force equal kinetic energies. The nondegenerate equality case then fixes the ray. The eigenvalue equations and the derived support property belong to the next step, not this cancellation.",
         "inspect": [DENSITY_NAMESPACE + ".NondegenerateGroundAt", DENSITY_NAMESPACE + ".GlobalPhaseEquivalent", DENSITY_NAMESPACE + ".totalEnergy"],
         "roots": [DENSITY_NAMESPACE + ".the_variational_comparisons_force_equal_density_ground_states_into_one_ray"]},
        {"id": "potential-recovery", "title": "Recover a Constant Difference, Not Literal Equality",
         "question": "Subtract the two eigenvalue equations after aligning their global phases. Nonzero amplitude at each site gives W(site) - V(site) = F - E, with one constant shared by all sites. The isolated eigenstate lemma still needs support; the ground-state classification derives it and takes only the two ground-state hypotheses. A normalized eigenvector proportional to (1,-1,0) remains the same ray when the potential changes only on the empty third site. The potentials are not gauge equivalent, and this eigenstate is not a ground state.",
         "inspect": [DENSITY_NAMESPACE + ".LocalPotentialEigenstateAt", DENSITY_NAMESPACE + ".ConstantShiftEquivalent"],
         "roots": [DENSITY_NAMESPACE + ".one_fully_supported_eigenstate_ray_fixes_the_potential_difference",
                   DENSITY_NAMESPACE + ".ground_density_equality_iff_constant_potential_shift",
                   DENSITY_NAMESPACE + ".a_nodal_eigenstate_ray_does_not_determine_unoccupied_site_potentials"]},
        {"id": "gauge-action", "title": "Check What Adding a Constant Actually Does",
         "question": "At fixed unit normalization, adding c to every potential value adds c to every trial energy and to the eigenvalue. The minimizing ray is preserved. Conversely, two nondegenerate ground states of potentials differing by c have equal densities. Unequal constant functions therefore give an actual counterexample to literal potential uniqueness, while satisfying gauge-qualified uniqueness.",
         "inspect": [DENSITY_NAMESPACE + ".ConstantShiftEquivalent", DENSITY_NAMESPACE + ".totalEnergy", DENSITY_NAMESPACE + ".NormalizedAt"],
         "roots": [DENSITY_NAMESPACE + ".constant_potential_shifts_change_normalized_energies_by_the_same_constant",
                   DENSITY_NAMESPACE + ".constant_shift_preserves_the_actual_ground_state",
                   DENSITY_NAMESPACE + ".constant_shift_equivalent_ground_potentials_have_the_same_density",
                   DENSITY_NAMESPACE + ".unequal_constant_potentials_share_the_actual_ground_density"]},
        {"id": "scope-and-reuse", "title": "Eigenstates Are Not Enough; Equivalence Laws Are Derived",
         "question": "The phase-changed wave is an eigenstate with energy zero for potential (-2,-4,-2), and has the same density as the uniform zero-potential ground state. The potentials are not constant shifts. A normalized uniform trial wave has energy -8/3 in the altered potential, so that eigenstate is not a ground state. Finally, the shared philosophy API derives the equivalence laws from the actual two-way density classification; they are not supplied as extra physical assumptions.",
         "inspect": [DENSITY_NAMESPACE + ".excitedPotential", DENSITY_NAMESPACE + ".phaseChangedWave", DENSITY_NAMESPACE + ".potentialDetermination",
                     "PhysicsLogic.Philosophy.Determination.EquivalenceQualifiedDeterminationContext.ReducedClassifiesFullUpToAt"],
         "roots": [DENSITY_NAMESPACE + ".arbitrary_eigenstates_with_equal_density_need_not_have_gauge_equivalent_potentials",
                   DENSITY_NAMESPACE + ".gauge_equivalence_laws_follow_from_the_actual_density_classification"]},
    ], (*DENSITY_PAGE.build_modules, "PhysicsLogic.Philosophy.Determination"),
    definition_contract="tests/semantic_review/CheckDensityDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckDeterminationDefinitions.lean",),
)
RESIDUAL_PAPER = "PhysicsLogic.Papers.PenziasWilson1965"
RESIDUAL_RECORD = RESIDUAL_PAPER + ".ResidualRecord"
FOREGROUND_ERRORS = RESIDUAL_PAPER + ".ForegroundErrors"
RADIO_SPECTRUM = RESIDUAL_PAPER + ".RadioSourceSpectrum"
RESIDUAL_MODULE = "ResidualInferenceChallenges"
RESIDUAL_EXERCISES = [
    {
        "id": "interval-specification", "title": "What does a record constrain?",
        "question": "Read the record predicate as a nonnegative error width and a property holding for every value in the full interval. Does it assert a probability, a particular value, or compatibility of the actual sky?",
        "inspect": ["PhysicsLogic.Philosophy.Measurement.RecordAccessContext.RecordConstrainsValueAt",
                    RESIDUAL_RECORD + ".recordAccess", RESIDUAL_RECORD + ".Estimate"],
        "roots": [RESIDUAL_RECORD + ".record_constraint_iff_interval"],
    },
    {
        "id": "positive-versus-exact", "title": "A positive interval versus an exact temperature",
        "question": "Can every compatible residual be positive while different exact temperatures remain possible? Compare the reported-width model with the diagnostic zero-width limit.",
        "inspect": ["PhysicsLogic.Philosophy.Measurement.RecordAccessContext.RecordDeterminesValueAt",
                    RESIDUAL_RECORD + ".recordAccess"],
        "roots": [RESIDUAL_RECORD + ".the_reported_positive_interval_does_not_determine_exact_temperature",
                  RESIDUAL_MODULE + ".zero_error_width_determines_the_recorded_value"],
    },
    {
        "id": "model-compatibility", "title": "The displayed number does not validate the error budget",
        "question": "Can the same displayed residual arise from a configuration outside the stated error budget? Which conjunct prevents applying the interval conclusion to that configuration?",
        "inspect": ["PhysicsLogic.Philosophy.Measurement.RecordAccessContext.RecordFiberAt",
                    RESIDUAL_RECORD + ".recordAccess"],
        "roots": [RESIDUAL_MODULE + ".a_matching_readout_does_not_supply_its_error_budget"],
    },
    {
        "id": "component-compatibility", "title": "From component errors to a compatible residual record",
        "question": "When does the full component-error box fit the residual-record model? A change of center must enter the budget. The chosen 0.05 K backlobe is diagnostic; the resulting 1.05 K radius is not a correction to the paper's reported uncertainty.",
        "inspect": [FOREGROUND_ERRORS + ".Readout.ComponentErrorsBounded",
                    FOREGROUND_ERRORS + ".Readout.actualSubtraction",
                    FOREGROUND_ERRORS + ".Readout.toResidualEstimate"],
        "roots": [FOREGROUND_ERRORS + ".component_box_fits_residual_record_iff",
                  RESIDUAL_MODULE + ".source_component_box_at_reported_center_has_exact_budget",
                  RESIDUAL_MODULE + ".bounded_source_components_still_give_positive_actual_subtraction"],
    },
    {
        "id": "spectral-exclusion", "title": "Excluding a whole explanation is not excluding every contribution",
        "question": "A known-source candidate is independently steeper than the two-frequency bound. Why can it not supply the whole high-frequency residual? Does equality at the bound suffice for exclusion, and can a smaller steep contribution remain within both temperature budgets?",
        "inspect": [RADIO_SPECTRUM + ".AccountsForWholeResidual", RADIO_SPECTRUM + ".SteeperThanReadoutBound",
                    RESIDUAL_PAPER + ".ProofStageSpectrumFormulaReadout.NoSteeperThanWavelengthPowerAt"],
        "roots": [RADIO_SPECTRUM + ".a_steeper_spectrum_cannot_account_for_the_whole_residual",
                  RESIDUAL_MODULE + ".equality_at_the_spectral_bound_does_not_exclude_a_whole_explanation",
                  RESIDUAL_MODULE + ".a_steep_partial_contribution_survives_the_whole_explanation_test"],
    },
    {
        "id": "origin-bound", "title": "What extra premise forces a cosmological remainder?",
        "question": "An upper bound on all other unassigned contributions is an additional assumption. Does comparing that bound with the readout suffice, or must the error budget also enter the strict inequality?",
        "inspect": [RESIDUAL_MODULE + ".boundedOrigin", RESIDUAL_MODULE + ".UncertainComponents"],
        "roots": [RESIDUAL_MODULE + ".an_other_contribution_bound_and_error_budget_force_a_positive_remainder",
                  RESIDUAL_MODULE + ".the_sum_bound_must_be_strict_even_when_the_other_bound_is_below_the_readout"],
    },
]
RESIDUAL_PAGE = ReviewPage(
    "ResidualInference.html", "Residual Detection and Interpretation",
    "Follow component-error bounds through record compatibility, then distinguish spectral exclusion of a whole explanation from conditional origin inference.",
    "This slice uses a bounded-error interpretation of the scalar residual, not a sampling distribution or a confidence level. Treating component errors as simultaneous hard bounds is a conditional model; its constructed backlobe value and recentered radius are not new observations or revised historical error bars. The spectral contradiction is checked, but calibration, the source-reported two-frequency bound, and known-source classification and spectra remain inputs. It does not establish actual-sky compatibility or a cosmological origin. The additional bound on other contributions is a diagnostic assumption, not a result of the paper.",
    "PhysicsLogic / Penzias-Wilson 1965", "../papers/PenziasWilson1965.html",
    "Original letter: pp. 419-420, the component estimates, reported excess and its uncertainty, and the explicitly possible companion-letter explanation; p. 421, the separate two-frequency spectral exclusion. The exact uniform-box budget characterizes the conditional model, not the authors' historical error prescription. The 2 K spectral controls are constructed, not the reported 16 K and 3.5 K values. No broadband power law or exclusion of every partial radio contribution is inferred. Constructed alternatives are not additional observations or full cosmological models.",
    RESIDUAL_MODULE, CHALLENGE_DIRECTORY, "tests/semantic_review/CheckResidualInference.lean",
    RESIDUAL_RECORD, RESIDUAL_RECORD + ".a_resolved_record_constrains_positive_residual",
    RESIDUAL_EXERCISES, (RESIDUAL_PAPER,),
    definition_contract="tests/semantic_review/CheckSpectralDefinitions.lean",
)
HK_QUOTIENT = "PhysicsLogic.Papers.HohenbergKohn1964.GroundStateQuotient"
HK_QUOTIENT_MODULE = "HKQuotientChallenges"
HK_QUOTIENT_EXERCISES = [
    {
        "id": "class-versus-representative", "title": "What is actually determined?",
        "question": "Compare exact equality of quotient classes with the relation concluded for representatives. Which source premises have changed from literal inequality to inequivalence? No injectivity of the representative map is assumed.",
        "inspect": [HK_QUOTIENT + ".StrictVariationUpTo", HK_QUOTIENT + ".NonconstantSeparationUpTo",
                    HK_QUOTIENT + ".NondegenerateUniquenessUpTo"],
        "roots": [HK_QUOTIENT + ".density_determines_ground_state_up_to_equivalence"],
    },
    {
        "id": "readouts-and-domain", "title": "Does taking classes change density, energy, or admissible densities?",
        "question": "Inspect all five state-dependent invariance requirements and the complete framework constructor. Which readouts descend, and is a density representable before exactly when it is representable afterwards?",
        "inspect": [HK_QUOTIENT + ".Invariant", HK_QUOTIENT + ".onClasses"],
        "roots": [HK_QUOTIENT + ".representative_readouts_are_preserved", HK_QUOTIENT + ".density_representability_is_unchanged"],
    },
    {
        "id": "variational-transport", "title": "Does the original variational argument still apply?",
        "question": "Follow the exact ground energy, fixed-number universal functional, and ordinary variational premise into the paper's original theorem. Quotienting does not make every positive normalized density potential-representable.",
        "inspect": [HK_QUOTIENT + ".onClasses", "PhysicsLogic.Papers.HohenbergKohn1964.DensityFunctionalFramework.GroundDensityVariationalPrinciple"],
        "roots": [HK_QUOTIENT + ".class_ground_density_realizes_variational_principle"],
    },
    {
        "id": "physical-phase", "title": "One global phase is not one phase at every site",
        "question": "The abstract relation becomes global phase only when this explicit setoid is chosen. Compare a global sign change with a relative sign change of normalized two-component amplitudes. Identical site probabilities need not identify physical classes.",
        "inspect": [HK_QUOTIENT + ".GlobalPhase", HK_QUOTIENT + ".phaseSetoid",
                    HK_QUOTIENT_MODULE + ".Normalized", HK_QUOTIENT_MODULE + ".probabilities"],
        "roots": [HK_QUOTIENT + ".phase_class_equality_iff_global_phase",
                  HK_QUOTIENT_MODULE + ".global_sign_changes_the_vector_but_not_the_physical_class",
                  HK_QUOTIENT_MODULE + ".site_probabilities_do_not_determine_the_physical_class"],
    },
]
HK_QUOTIENT_PAGE = ReviewPage(
    "HKGroundStateQuotient.html", "Ground-State Classes and Density Determination",
    "Follow the HK argument through an actual quotient, with invariance and representative-level source premises exposed.",
    "This is a conditional transport of the complete paper framework, not a construction of continuum Coulomb wavefunctions or a proof of the imported variational principles. The relation and domain must be physically justified. The two-component controls test global versus relative phase, not electron-gas dynamics.",
    "PhysicsLogic / Hohenberg-Kohn 1964", "../papers/HohenbergKohn1964.html",
    "Original source: B865, equations (5)-(13), nondegeneracy and the representable-density restriction. The adapter preserves all framework fields and the same representable densities while applying the existing density-determination and variational theorems on classes. Concrete continuum normalization, operator domains, and phase invariance remain obligations; no human semantic review is inferred.",
    HK_QUOTIENT_MODULE, "tests/semantic_review", "tests/semantic_review/CheckHKQuotient.lean",
    HK_QUOTIENT, HK_QUOTIENT + ".class_density_determination_is_nonvacuous", HK_QUOTIENT_EXERCISES,
    (HK_QUOTIENT, "Mathlib.Tactic"), definition_contract="tests/semantic_review/CheckHKQuotientDefinitions.lean",
)
HK_COMPARISON = "PhysicsLogic.Papers.HohenbergKohn1964.GroundStateComparison"
HK_COMPARISON_PAGE = ReviewPage(
    "HKExactDetermination.html", "The Exact HK Determination Argument",
    "Inspect the ten physical fields and explicit premises used by the paper's exact determination proof.",
    "This is the complete conditional density-determination argument, not the whole HK paper or a continuum Hamiltonian construction. The omitted response and approximation data are not supplied with placeholder values. State labels must represent physical states; the separate quotient review exposes the phase-class bridge. No human semantic approval is inferred.",
    "PhysicsLogic / Hohenberg-Kohn 1964", "../papers/HohenbergKohn1964.html",
    "Original source: B865, equations (5)-(8) and the following ground-state determination conclusion. The public paper proofs now invoke this smaller core. A checked read-back preserves the original energy, fixed-number domain, and every exact source premise; the full 51-field paper model remains inspectable through that bridge and the quotient review.",
    "PhysicsLogic.Papers.HohenbergKohn1964", ".", "tests/semantic_review/CheckHKComparisonResults.lean",
    HK_COMPARISON, HK_COMPARISON + ".same_density_determines_nondegenerate_ground_state", [
        {"id": "variational-reductio", "title": "The Two Strict Comparisons",
         "question": "Follow the fixed-number strict variation and external-energy difference into the two inequalities, then their contradiction. Which physical inputs make the inequalities strict?",
         "inspect": [HK_COMPARISON + ".StateEnergyUnder", HK_COMPARISON + ".StrictNondegenerateVariationalPrinciple",
                     HK_COMPARISON + ".NonconstantPotentialsGiveDistinctGroundStates"],
         "roots": [HK_COMPARISON + ".strict_variational_inequalities_for_common_density",
                   HK_COMPARISON + ".same_density_forces_potentials_to_differ_only_by_constant"]},
        {"id": "full-model-readback", "title": "The Full Paper Bridge",
         "question": "Check the ten projected fields and the equality or equivalence of every retained premise. The full record is still available here; omitting its unrelated fields from the core is not declaring them physically irrelevant elsewhere.",
         "inspect": ["PhysicsLogic.Papers.HohenbergKohn1964.DensityFunctionalFramework.toGroundStateComparison"],
         "roots": ["PhysicsLogic.Papers.HohenbergKohn1964.DensityFunctionalFramework.comparison_core_preserves_exact_source_conditions"]},
    ], ("PhysicsLogic.Papers.HohenbergKohn1964",),
    definition_contract="tests/semantic_review/CheckHKComparisonBridge.lean",
)
BELL_PROBABILITY = "PhysicsLogic.Papers.Bell1964.CommonProbabilityLaw"
BELL_SCALAR = "PhysicsLogic.Papers.Bell1964.ScalarCommonLaw"
BELL_PHYSICAL = "PhysicsLogic.Papers.Bell1964.BellFramework"
BELL_SOURCE = "PhysicsLogic.Papers.Bell1964.SemanticContext"
BELL_CHALLENGES = "BellProbabilityChallenges"
BELL_PROBABILITY_PAGE = ReviewPage(
    "BellCommonProbability.html", "Bell's Common Probability Law",
    "Read the complete local-spin no-go statement using one measure, unit three-vectors and real binary readouts, without project-defined physical predicates.",
    "This is the exact equations-(12)-(15) argument, not CHSH, the angular-averaged approximation argument, or the EPR inference of predetermined outcomes. The primary statement exposes a common setting-independent normalized law, measurable local readouts with values plus or minus one, and the negative dot-product singlet prediction. The constructive equivalence preserves the former spin-object representation; the five-readout theorem remains visible as its finite deductive core. Joint statistics are separately characterized by two marginal means and the correlation, and computed from the actual singlet density matrix. Agreement transfer, standard order consistency and the completion predicate's duplicated binary-range condition are derived, not separately supplied premises. These reductions are not an independent semantic count or a human approval. All wider interpretation obligations remain pending.",
    "PhysicsLogic / Bell 1964", "../papers/Bell1964.html",
    "Original source: pp. 196-198, equations (1)-(3) and (12)-(15); unit-vector geometry on p. 199. Mathlib's probability measure interprets the common normalized distribution. The joint-law characterization and Born traces clarify the scope of correlation reproduction; they are not additional derivations attributed to the paper. The interval, biased all-correlation, continuous-readout and setting-dependent-law examples are our diagnostic controls, not models attributed to Bell.",
    BELL_CHALLENGES, "tests/semantic_review", "tests/semantic_review/CheckBellProbabilityChallenges.lean",
    BELL_PROBABILITY, BELL_PROBABILITY + ".no_normalized_local_binary_spin_integral_model", [
        {"id": "scalar-specification", "title": "The Same Argument on Five Real Readouts",
         "question": "The primary statement uses only standard mathematical objects. Its constructive characterization builds the correspondence with the original paper-local model in both directions; it does not invoke impossibility to equate two empty classes. The former five-correlation theorem and its primitive scalar form remain checked deductive stages. Inspect the unit-vector geometry and unique binary encoding. Correlation reproduction is not asserted to reproduce full joint statistics, and no signalling, influence speed or frame law follows from the primary statement.",
         "inspect": [BELL_PROBABILITY + ".correlation", "PhysicsLogic.Papers.Bell1964.bellDirectionA",
                     "PhysicsLogic.Papers.Bell1964.bellDirectionB", "PhysicsLogic.Papers.Bell1964.bellDirectionC"],
         "roots": [BELL_PROBABILITY + ".common_law_exists_iff_explicit_local_spin_readouts",
                   BELL_PROBABILITY + ".no_common_probability_law_matches_five_singlet_correlations",
                   BELL_SCALAR + ".no_common_dichotomic_law_matches_five_correlations",
                   BELL_PROBABILITY + ".scalar_readout_is_uniquely_outcome_encoded_iff_dichotomic",
                   BELL_PROBABILITY + ".five_source_correlations_iff_scalar_readouts"]},
        {"id": "physical-dependence", "title": "What Changes at a Fixed Hidden State?",
         "question": "The direct probability theorem starts with unrestricted responses to both magnet settings and one normalized measure. Five actual singlet correlations imply that changing a distant setting changes a binary outcome at the same hidden state. Only the five selected readouts are required measurable. No abstract average-conversion or no-local-representation principle is an input. Separately, the original paper framework now derives the exact equivalence of no distant-setting change with local response factorization using the shared deterministic-response theorem; its formerly independent factorization principle and its premise in four physical conclusions and the source route are removed. The averaging interpretation, experimental separation and Lorentz causal-direction bridges remain visible obligations of the broader abstract conclusions. Fixed-hidden-state dependence alone is neither operational signalling nor an influence speed or frame law. All these physical interpretations remain unreviewed.",
         "inspect": ["PhysicsLogic.Papers.Bell1964.BipartiteResponses",
                     BELL_PHYSICAL + ".DistantSettingInfluencesRemoteOutcome"],
         "roots": [BELL_SCALAR + ".five_correlations_require_distant_setting_dependence",
                   BELL_PROBABILITY + ".five_singlet_correlations_require_distant_setting_dependence",
                   BELL_PHYSICAL + ".deterministic_correlation_supplement_iff_source_conditions",
                   BELL_PHYSICAL + ".no_distant_setting_influence_iff_local_response_dependence",
                   BELL_PHYSICAL + ".deterministic_supplement_without_distant_influence_is_local",
                   BELL_PHYSICAL + ".reproducing_completion_requires_distant_influence",
                   BELL_PHYSICAL + ".reproducing_completion_requires_instantaneous_influence",
                   BELL_PHYSICAL + ".reproducing_completion_is_not_lorentz_invariant"]},
        {"id": "outcome-encoding", "title": "Direct Spin Values, Preserved Meaning",
         "question": "The real spin response is now defined directly as plus or minus one. Inspect its equality with the original generic encoding; the generic arithmetic record remains visible in this preservation check, but is no longer needed to read the physical exclusion statement.",
         "inspect": ["PhysicsLogic.Papers.Bell1964.BellFramework.singleSpinOutcomeValue"],
         "roots": ["PhysicsLogic.Papers.Bell1964.BellFramework.singleSpinOutcomeValue_preserves_generic_encoding"]},
        {"id": "binary-spectrum", "title": "Matching Correlations Is Not Enough for a Spin Model",
         "question": "An equal-weight two-state positive probability law matches all five numerical singlet correlations using scalar readouts. At one state the b readout is zero, and at the other it is sqrt(2). Check the correlations and the rejected binary-range premise: this is a continuous-readout diagnostic, not a local model of spin measurements.",
         "inspect": [BELL_CHALLENGES + ".continuousReadoutLaw", BELL_CHALLENGES + ".continuousLeftB"],
         "roots": [BELL_CHALLENGES + ".continuous_readouts_match_all_five_correlations",
                   BELL_CHALLENGES + ".continuous_readouts_are_not_binary_spin_measurements"]},
        {"id": "probability-inference", "title": "From Perfect Anticorrelation to the Bound",
         "question": "Inspect normalization and the actual response integral. The selected-setting equivalence needs measurability only at that setting. The selected inequality uses left responses at a,b,c and opposition only at b,c. The concrete source adapter now derives the exact route's intermediate principles from one actual normalized measure, not unrestricted linearity on all hidden-state functions. Its single-response form explicitly requires measurable left readouts. Experiment, approximation and spacetime fields are retained from the template and remain review obligations; the physical route still requires the stronger instantaneous/Lorentz-direction bridges. No actual reproducing local candidate is assumed. These definitions and interpretations remain unreviewed.",
         "inspect": [BELL_PROBABILITY + ".Normalized", BELL_PROBABILITY + ".MeasurableResponses",
                     BELL_PROBABILITY + ".correlation", BELL_PROBABILITY + ".OppositeAlmostEverywhereAt",
                     BELL_PHYSICAL + ".BellResponseAverageLaws", BELL_PHYSICAL + ".withCommonProbabilityLaw"],
         "roots": [BELL_PROBABILITY + ".equal_setting_correlation_iff_opposite_ae_at",
                   BELL_PROBABILITY + ".equal_setting_correlation_iff_opposite_ae",
                   BELL_PROBABILITY + ".correlation_eq_single_response_integral",
                   BELL_PROBABILITY + ".bell_inequality_at",
                   BELL_PROBABILITY + ".common_probability_law_satisfies_bell_inequality",
                   BELL_PROBABILITY + ".integral_average_laws",
                   "PhysicsLogic.Papers.Bell1964.probability_integral_is_not_globally_subtractive",
                   BELL_SOURCE + ".common_probability_law_certifies_exact_source_route",
                   BELL_SOURCE + ".common_probability_law_certifies_physical_source_route"]},
        {"id": "quantum-realization", "title": "The Actual Singlet Density Matrix",
         "question": "Full unit-direction singlet agreement supplies the five correlations forbidden by the primary theorem. Follow that consequence through the actual two-spin density matrix and tensor-product observables; agreement at nonunit vectors is not required.",
         "inspect": [BELL_PROBABILITY + ".UnitSetting", "PhysicsLogic.Papers.Bell1964.FiniteSpinPair.correlation"],
         "roots": [BELL_PROBABILITY + ".no_common_probability_law_reproduces_singlet",
                   BELL_PROBABILITY + ".no_common_probability_law_reproduces_actual_singlet_density_matrix"]},
        {"id": "joint-statistics", "title": "Correlations Are Only Part of the Statistics",
         "question": "For binary readouts, all four joint probabilities are fixed by the two means and their product mean. Inspect this exact identity and its unbiased specialization, the actual singlet's zero marginal means and Born traces, and the consequent full-joint local no-go. Conversely, on one uniform interval law, A is always +1 and B changes sign at (1-a dot b)/2. This binary measurable model reproduces every unit-direction singlet correlation but has left mean +1, not zero, and fails the joint law. It changes a distant-setting response throughout the open interval, so it is not local and does not contradict the primary no-go. It is not Bell's section-III model, a full quantum completion, or a nonsignalling claim. The source's broader statistical requirement is not identified with its necessary correlation component.",
         "inspect": [BELL_PHYSICAL + ".DeterministicSupplementReproducesQuantumCorrelations",
                     BELL_CHALLENGES + ".biasedSingletResponses"],
         "roots": [BELL_SCALAR + ".binary_joint_probability_eq_moments",
                   BELL_SCALAR + ".unbiased_binary_joint_law_iff_marginals_and_correlation",
                   BELL_PROBABILITY + ".no_normalized_local_binary_spin_joint_model",
                   "PhysicsLogic.Papers.Bell1964.FiniteSpinPair.actual_singlet_single_spin_means_are_zero",
                   "PhysicsLogic.Papers.Bell1964.FiniteSpinPair.actual_singlet_binary_spin_probabilities",
                   BELL_CHALLENGES + ".biased_model_has_normalized_measurable_binary_readouts",
                   BELL_CHALLENGES + ".all_singlet_correlations_do_not_supply_the_singlet_joint_law",
                   BELL_CHALLENGES + ".biased_model_depends_on_the_distant_setting"]},
        {"id": "null-set-order", "title": "A Null Set for Each Setting",
         "question": "May the exceptional set depend on the setting? On the unit interval, the responses fail to be opposite exactly when the hidden state equals the setting. Check both quantifier orders and whether the original bound still holds.",
         "inspect": [BELL_CHALLENGES + ".intervalLaw", BELL_PROBABILITY + ".OppositeAlmostEverywhereAt"],
         "roots": [BELL_CHALLENGES + ".every_fixed_setting_has_opposite_responses_ae",
                   BELL_CHALLENGES + ".no_single_null_set_works_for_all_settings",
                   BELL_CHALLENGES + ".null_set_order_preserves_the_bell_bound",
                   BELL_CHALLENGES + ".interval_integral_realizes_the_original_average_argument"]},
        {"id": "common-law", "title": "Normalized Laws Are Not Necessarily One Common Law",
         "question": "Keep identical local response functions and perfect anticorrelation in every context, but change the hidden-state law with the setting pair. Does normalization alone then enforce the three-setting inequality?",
         "inspect": [BELL_CHALLENGES + ".contextLaw", BELL_CHALLENGES + ".contextCorrelation"],
         "roots": [BELL_CHALLENGES + ".each_context_retains_normalization_locality_and_anticorrelation",
                   BELL_CHALLENGES + ".context_dependent_laws_violate_the_bell_bound"]},
    ], (BELL_PROBABILITY, "PhysicsLogic.Papers.Bell1964.Coverage",
        "Mathlib.MeasureTheory.Measure.Lebesgue.Basic"),
    inspection_import="PhysicsLogic.Papers.Bell1964.Coverage",
    definition_contract="tests/semantic_review/CheckBellProbabilityDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckBellFiveCorrelations.lean",
                          "tests/semantic_review/CheckBellScalarCommonLaw.lean",
                          "tests/semantic_review/CheckBellPhysicalLogic.lean",
                          "tests/semantic_review/CheckBellContextualProbability.lean",
                          "tests/semantic_review/CheckBellScalarDependence.lean",
                          "tests/semantic_review/CheckBellExplicitSpinIntegral.lean",
                          "tests/semantic_review/CheckBellSpinReadoutRepresentation.lean",
                          "tests/semantic_review/CheckBellBinaryJointProbability.lean",
                          "tests/semantic_review/CheckBellJointStatistics.lean",
                          "tests/semantic_review/CheckBellSourceScope.lean"),
)
ORDERED_LIMITS = "PhysicsLogic.Paradigm.OrderedLimits"
MAGNETIC_LIMITS = "PhysicsLogic.Papers.MerminWagner1966.MagneticLimitControls"
ORDERED_CHALLENGES = "OrderedLimitChallenges"
MERMIN = "PhysicsLogic.Papers.MerminWagner1966"
MERMIN_SPECTRAL = "MerminSpectralBasisChallenges"
MERMIN_SPIN = "MerminSpinObservableChallenges"
ORDERED_LIMIT_PAGE = ReviewPage(
    "OrderedMagneticLimits.html", "What an Ordered Limit Requires",
    "Inspect spin observables, finite Gibbs coordinates, and the quantifiers behind infinite volume and vanishing field.",
    "The two-orientation example is a diagnostic, not a short-range Heisenberg model or a counterexample to Mermin-Wagner. The epsilon/delta equivalences characterize the library's iterated limits, not a joint limit or uniform convergence. Human semantic review remains pending.",
    "PhysicsLogic / Mermin-Wagner 1966", "../papers/MerminWagner1966.html",
    "Original source: pp. 1134-1135 define the field-dependent infinite-volume magnetization before its small-field behavior; equation (11) precedes the thermodynamic equation (12). The field/size quantifier diagnostics here are ours, not calculations attributed to that paper. Source certification is separate from existence of either mathematical limit. The complete Heisenberg argument and its erratum remain in the paper edition.",
    ORDERED_CHALLENGES, "tests/semantic_review", "tests/semantic_review/CheckOrderedLimitChallenges.lean",
    ORDERED_LIMITS, MAGNETIC_LIMITS + ".the_actual_two_phase_family_has_distinct_iterated_magnetizations", [
        {"id": "explicit-cutoffs", "title": "Which Cutoff May Depend on Which Parameter?",
         "question": "Read both equivalences from left to right and back. The volume cutoff in the volume-first order may depend on the fixed positive field. The field cutoff in the reverse order may depend on the fixed size. Inner limits need only exist near the outer limiting regime, not for every parameter value.",
         "inspect": [ORDERED_LIMITS + ".ObservableLimitFamily.RealizesFirstThenSecondAt"],
         "roots": [ORDERED_LIMITS + ".volume_then_field_limit_iff_explicit_cutoffs",
                   ORDERED_LIMITS + ".field_then_volume_limit_iff_explicit_cutoffs"]},
        {"id": "normalized-response", "title": "A Response Derived from Normalized Weights",
         "question": "Inspect the two positive Gibbs weights and the same size-dependent bias in the response. Are the two limiting answers assigned independently, or calculated from one family?",
         "inspect": [MAGNETIC_LIMITS + ".twoPhaseFamily", MAGNETIC_LIMITS + ".polarization"],
         "roots": [MAGNETIC_LIMITS + ".the_two_gibbs_weights_are_positive_and_normalized"]},
        {"id": "uniform-cutoff", "title": "A Pointwise Limit Is Not Uniform Near Zero Field",
         "question": "Can one size cutoff give half-unit accuracy to the ordered value one throughout a whole positive-field interval? Compare the quantifier order with the volume-first readback.",
         "inspect": [MAGNETIC_LIMITS + ".twoPhaseFamily"],
         "roots": [ORDERED_CHALLENGES + ".no_volume_cutoff_is_uniform_near_zero_field"]},
        {"id": "zero-field-value", "title": "The Endpoint Is Not the Limit",
         "question": "Changing every exactly-zero-field value to 37 leaves both iterated limits intact. Which strict inequality in the readbacks excludes this endpoint?",
         "inspect": [ORDERED_CHALLENGES + ".changedZeroField"],
         "roots": [ORDERED_CHALLENGES + ".the_zero_field_value_is_not_the_positive_field_limit"]},
        {"id": "empty-approach", "title": "No Vacuous Limit from an Empty Approach",
         "question": "The same response function with an improper size filter satisfies vacuous convergence tests. Does the full library contract still admit a realized limit?",
         "inspect": [ORDERED_CHALLENGES + ".emptyVolumeApproach", ORDERED_LIMITS + ".ObservableLimitFamily.NontrivialApproaches"],
         "roots": [ORDERED_CHALLENGES + ".an_empty_approach_does_not_certify_a_magnetic_limit"]},
        {"id": "source-versus-existence", "title": "Not Source-Certified Does Not Mean Nonexistent",
         "question": "A separate noninteracting control has commuting mathematical limits even though its paper adapter certifies only volume then field. Inspect the complete adapter and model here; no missing source certification is promoted into mathematical nonexistence.",
         "inspect": ["PhysicsLogic.Papers.MerminWagner1966.toOrderedMagnetizationLimitContext"],
         "roots": ["PhysicsLogic.Papers.MerminWagner1966.source_selected_magnetic_limit_does_not_certify_reversed_order"]},
        {"id": "selected-energy-basis", "title": "Energy Coordinates Depend on the Selected Hamiltonian",
         "question": "Original p. 1134 defines the thermal trace and spectral sum in energy eigenstates of the Hamiltonian in (7). It does not diagonalize every field-dependent Hamiltonian in one fixed basis. Inspect the full Gibbs contract: both completeness identities, the selected energy-coordinate Hamiltonian, Boltzmann weights, and the transformed observable. The two readbacks reconstruct the fixed-coordinate Hamiltonian and thermal trace. No spectral or infrared calculation is silently supplied.",
         "inspect": [MERMIN + ".SourceOperatorReadout", MERMIN + ".SourceOperatorReadout.inEnergyBasis",
                     MERMIN + ".SourceGibbsThermalStateAt"],
         "roots": [MERMIN + ".source_gibbs_energy_coordinates_reconstruct_the_hamiltonian",
                   MERMIN + ".source_gibbs_thermal_average_is_the_fixed_coordinate_trace"]},
        {"id": "noncommuting-gibbs-fields", "title": "Two Gibbs States Do Not Imply Commuting Hamiltonians",
         "question": "The finite diagnostic uses H(h)=24 sigma_x+h sigma_z at h=7 and h=-7. Its explicit rational unitary bases have energies 25 and -25 and positive normalized Gibbs weights. Both states meet the corrected contract although their Hamiltonians do not commute. The energy-coordinate off-diagonal element vanishes while the same fixed-coordinate element is 24. This is not a Heisenberg lattice or a no-order calculation.",
         "inspect": [MERMIN_SPECTRAL + ".hamiltonian", MERMIN_SPECTRAL + ".basis",
                     MERMIN_SPECTRAL + ".readout", MERMIN_SPECTRAL + ".model"],
         "roots": [MERMIN_SPECTRAL + ".complete_gibbs_states_do_not_force_different_fields_to_commute",
                   MERMIN_SPECTRAL + ".energy_basis_coordinates_are_not_fixed_operator_entries"]},
        {"id": "observable-energy-elements", "title": "Use the Same Basis for Both Expectation and Spectral Sum",
         "question": "The Z observable has thermal expectation (7/25)(w_0-w_1), not the raw-coordinate diagonal average w_0-w_1. The original spectral form omits equal-energy pairs and gives the Hamiltonian zero seminorm, even with a nonzero fixed-coordinate off-diagonal entry. Read the explicit matrix, weights and both transformations; this is a finite diagnostic of the source definitions, not a thermodynamic result.",
         "inspect": [MERMIN + ".SourceBogoliubovSpectralInnerProductAt",
                     MERMIN_SPECTRAL + ".readout", MERMIN_SPECTRAL + ".weight"],
         "roots": [MERMIN_SPECTRAL + ".ignoring_eigenvectors_changes_the_thermal_expectation",
                   MERMIN_SPECTRAL + ".the_hamiltonian_has_zero_source_spectral_seminorm"]},
        {"id": "spin-observable-adjoints", "title": "Spin Observables Must Respect the Inner Product",
         "question": "Original pp. 1134-1135 use adjoints in the Bogoliubov inequality and Cartesian spins in the Heisenberg Hamiltonian and spin-square bound. Read the full spin contract: Hermiticity applies to x, y and z, independently of whether another site exists. The ladder formulas then imply mutual adjoints, not that each ladder is Hermitian. A Hermitian observable has a real Gibbs average in any selected energy basis. The ordinary spin-half control satisfies the strengthened contract.",
         "inspect": [MERMIN + ".SourceFiniteSpinAlgebraAt", MERMIN_SPIN + ".physicalComponents"],
         "roots": [MERMIN + ".source_spin_ladders_are_mutual_adjoints",
                   MERMIN + ".source_gibbs_average_of_hermitian_observable_is_real",
                   MERMIN + ".source_spin_components_have_real_thermal_averages",
                   MERMIN_SPIN + ".physical_spin_components_satisfy_the_source_contract"]},
        {"id": "nonunitary-spin-algebra", "title": "Correct Commutators Do Not Make an Observable",
         "question": "Conjugating spin-half matrices by D=diag(2,1) preserves all three commutators, both ladder formulas and the Casimir, but not the original inner product. This one-site control still has a finite Bravais box and a valid zero-Hamiltonian Gibbs state with the selected Heisenberg formula. The repaired spin contract rejects it. These are diagnostic matrices, not a full Heisenberg Fourier construction or a no-order result.",
         "inspect": [MERMIN_SPIN + ".skewComponents", MERMIN_SPIN + ".operators", MERMIN_SPIN + ".model"],
         "roots": [MERMIN_SPIN + ".skew_components_retain_commutators_ladders_and_casimir",
                   MERMIN_SPIN + ".nonunitary_spin_algebra_is_rejected_despite_a_valid_gibbs_state"]},
        {"id": "nonreal-spin-expectation", "title": "An Explicit Normalized State Exposes the Failure",
         "question": "The state (3/5,4i/5) has norm squared one, but the rescaled x matrix has expectation 9i/25. Its raising and lowering matrices also fail to be mutual adjoints. Inspect the local state and the actual conjugated matrix sum. This is a pure-state diagnostic, not an assertion that every thermal expectation of a non-Hermitian matrix is nonreal; the control's maximally mixed Gibbs state does not detect this particular failure.",
         "inspect": [MERMIN_SPIN + ".skewComponents"],
         "roots": [MERMIN_SPIN + ".the_skew_x_component_has_a_nonreal_normalized_state_expectation"]},
    ], ("PhysicsLogic.Papers.MerminWagner1966",),
    definition_contract="tests/semantic_review/CheckOrderedLimitReadbacks.lean",
    additional_contracts=("tests/semantic_review/CheckMerminSpectralDefinitions.lean",
                          "tests/semantic_review/CheckMerminSpectralReadbacks.lean",
                          "tests/semantic_review/CheckMerminSpectralChallenges.lean",
                          "tests/semantic_review/CheckMerminSpectralChallengeDefinitions.lean",
                          "tests/semantic_review/CheckMerminSpinDefinitions.lean",
                          "tests/semantic_review/CheckMerminSpinReadbacks.lean",
                          "tests/semantic_review/CheckMerminSpinChallenges.lean",
                          "tests/semantic_review/CheckMerminSpinChallengeDefinitions.lean"),
    display_open_namespaces=(MERMIN, MERMIN_SPECTRAL, MERMIN_SPIN),
)
COHERENT_MEASUREMENT = "PhysicsLogic.Framework.CoherentRecordMeasurement"
MEASUREMENT_PROCESS = COHERENT_MEASUREMENT + ".Process"
MEASUREMENT_CHALLENGES = "MeasurementRecordChallenges"
MEASUREMENT_RECORD_PAGE = ReviewPage(
    "CalibratedMeasurementRecords.html", "Calibration, Linearity, and Records",
    "Inspect which assumptions transport amplitudes, which records determine a value, and what does not select one outcome.",
    "Finite-basis maps on initially ready apparatus and communication registers, within one specified description. This is not arbitrary-state cloning, a derivation of collapse or the Born rule, or a model of consciousness. Human semantic review remains pending.",
    "PhysicsLogic / Everett 1957", "../papers/Everett1957.html",
    "Original source: p. 458, equations (10)-(11) calibrate a good observation on eigenstates; equation (12) uses linearity to transport an arbitrary superposition. The memory interpretation begins on p. 457 and communication is discussed on pp. 461-462. Physical realization of the maps remains an input in the paper adapters. The nonlinear rule below is our diagnostic, outside linear quantum mechanics, not a dynamics attributed to Everett. Record-value determination means a nonempty compatible record fiber with a unique value, not selection of one global actual outcome.",
    MEASUREMENT_CHALLENGES, "tests/semantic_review", "tests/semantic_review/CheckMeasurementRecordChallenges.lean",
    COHERENT_MEASUREMENT,
    MEASUREMENT_CHALLENGES + ".calibrated_communication_retains_agreement_without_a_single_outcome", [
        {"id": "linearity-and-calibration", "title": "Calibration Uses a Linear Map",
         "question": "The Process field is a complex LinearMap, not an arbitrary function. Read its superposition law and the exact equivalence between basis calibration and transport of every complex amplitude. Which requirement would disappear if this field were only a function?",
         "inspect": [MEASUREMENT_PROCESS, MEASUREMENT_PROCESS + ".MeasurementCalibration"],
         "roots": [MEASUREMENT_PROCESS + ".measurement_preserves_superpositions",
                   MEASUREMENT_PROCESS + ".measurement_calibration_iff_amplitude_transport"]},
        {"id": "actual-coefficients", "title": "One Normalized Complex Input",
         "question": "The two amplitudes are 3/5 and 4i/5. Check the actual normalization and both calibration conditions, then the retained imaginary coefficient. Agreement of records does not erase either nonzero sector.",
         "inspect": [MEASUREMENT_CHALLENGES + ".coherentInput", MEASUREMENT_CHALLENGES + ".linearProcess"],
         "roots": [MEASUREMENT_CHALLENGES + ".the_input_is_normalized_and_both_maps_are_calibrated",
                   MEASUREMENT_CHALLENGES + ".the_imaginary_amplitude_is_preserved_in_the_compared_state"]},
        {"id": "nonlinear-calibration", "title": "Calibration Alone Does Not Fix Superpositions",
         "question": "This rule records the first nonzero sector and returns a unit basis vector. It calibrates every unit basis input and sends normalized inputs to normalized single-sector outputs. Does it preserve addition? Inspect the actual failure before treating it as admissible linear quantum dynamics.",
         "inspect": [MEASUREMENT_CHALLENGES + ".nonlinearRecording"],
         "roots": [MEASUREMENT_CHALLENGES + ".the_nonlinear_rule_calibrates_every_basis_input",
                   MEASUREMENT_CHALLENGES + ".the_nonlinear_rule_preserves_normalization_and_selects_a_sector",
                   MEASUREMENT_CHALLENGES + ".the_nonlinear_rule_does_not_preserve_superposition"]},
        {"id": "record-information", "title": "A Pointer Value Versus a Match-Only Record",
         "question": "Under calibration, a pointer record determines its supported value. A record that says only that system and pointer match determines a value exactly when only that value has nonzero amplitude. Inspect the two equivalences, including their nonempty-support requirements.",
         "inspect": [MEASUREMENT_PROCESS + ".toCorrelationAccessContext",
                     "PhysicsLogic.Philosophy.Measurement.RecordAccessContext.RecordDeterminesValueAt"],
         "roots": [MEASUREMENT_PROCESS + ".pointer_record_determination_iff_supported_value",
                   MEASUREMENT_PROCESS + ".correlation_record_determination_iff_single_support"]},
    ], ("PhysicsLogic.Framework.LinearRelativeStateMeasurement",),
    definition_contract="tests/semantic_review/CheckMeasurementReadbacks.lean",
)
REPRESENTATION = "PhysicsLogic.Philosophy.MathematicsAndNature"
REPRESENTATION_CONTEXT = REPRESENTATION + ".QuantityRepresentationContext"
OPERATIONAL_VALUE = "PhysicsLogic.Philosophy.OperationalValue"
OPERATIONAL_CONTEXT = OPERATIONAL_VALUE + ".OperationalValueContext"
REFERENCE_MODULE = "PhysicsLogicConsumer.MeasurementRecords"
REFERENCE_CORRECTION = REFERENCE_MODULE + ".ReferenceCorrection"
EXACT_TEMPERATURE = REFERENCE_MODULE + ".ExactTemperatureInformation"
RECORD_ACCESS = "PhysicsLogic.Philosophy.Measurement.RecordAccessContext"
RECORD_REFINEMENT = REFERENCE_MODULE + ".RecordRefinement"
RECORD_PROCESSING = REFERENCE_MODULE + ".RecordProcessing"
REVERSAL_CALIBRATION = REFERENCE_MODULE + ".ReversalCalibration"
REPRESENTATION_PAGE = ReviewPage(
    "RepresentationAndPhysicalValues.html", "Representation and Physical Values",
    "Read the physical soundness obligation, then test it on an explicit measurement model.",
    "The bounded-bias thermometer is an independent diagnostic, not Rabi's apparatus or the Penzias-Wilson radiometer. Exact reference subtraction is proved inside its stated response model; neither the model's truth in nature nor the experimental accuracy of a reference is established by Lean. The operational predicate records accessibility, performance, linkage and physical truth, not an agent's knowledge or a reconstruction of a particular run and apparatus.",
    "PhysicsLogic / Rabi 1939", "../papers/Rabi1939.html",
    "Source motivation: Rabi et al. 1939, pp. 532-533, separate reproducibility and relative calibration from uncertainty in the absolute magnetic standard. Penzias-Wilson 1965, p. 420, retain reference-calibration uncertainty and report an uncertain residual, not an exact physical temperature. The thermometer states and numbers here are constructed diagnostics. Rovelli 1996 v1, pp. 17-19, distinguishes the correlation-check observable M from reading the pointer outcome; the existing normalized three-outcome linear model tests that distinction within one description, not by identifying different observers' perspectives. FaithfullyRepresentsAt means nonempty sound assignments in the selected regime, not complete state coverage or empirical validation. Human semantic review remains pending.",
    REFERENCE_MODULE, "tests/consumer", "tests/semantic_review/CheckReferenceCorrection.lean",
    REFERENCE_MODULE, REPRESENTATION + ".faithful_representation_iff_nonempty_sound_assignments",
    [
        {"id": "shared-assignment", "title": "One Assignment, Two Different Physical Obligations",
         "question": "Both soundness and established values reuse the complete assignment predicate. Expand the two laws: soundness quantifies over every admitted assignment; an established value adds physical truth for one selected assignment. All six representation premises remain. Neither definition adds complete state coverage or empirical validation.",
         "inspect": [REPRESENTATION_CONTEXT + ".AssignedRepresentedValueAt",
                     REPRESENTATION_CONTEXT + ".AssignmentSoundAt",
                     REPRESENTATION_CONTEXT + ".EstablishedRepresentedValueAt"],
         "roots": [REPRESENTATION + ".assignment_soundness_iff_explicit_assignments",
                   REPRESENTATION + ".established_value_iff_explicit_assignment_and_physical_value"]},
        {"id": "operational-assignment", "title": "A Recorded Assignment Plus Physical Truth",
         "question": "A recorded measurement already contains the full represented assignment. The established-value definition adds only its physical-value conclusion. Compare the old-contract equivalence with the full expansion: both access and performance descriptions, the same procedure's record, and every representation relation remain. These supplied relations do not themselves certify an apparatus history or what the observer knows.",
         "inspect": [OPERATIONAL_CONTEXT, OPERATIONAL_CONTEXT + ".RecordedMeasurementAssignmentAt",
                     OPERATIONAL_CONTEXT + ".OperationallyEstablishedValueAt"],
         "roots": [OPERATIONAL_VALUE + ".recorded_measurement_contains_assigned_representation",
                   OPERATIONAL_VALUE + ".operational_value_iff_recorded_and_established_representation",
                   OPERATIONAL_VALUE + ".operational_value_iff_explicit_record_assignment_and_physical_value"]},
        {"id": "decoder-law", "title": "What Makes the Reference Correction Sound?",
         "question": "Unfold the representation into its full decoder equation for every admitted temperature and bias. The exact subtraction works when the second record contains that same bias. Does a record with a zero placeholder provide the same information?",
         "inspect": [REFERENCE_CORRECTION + ".representation", REFERENCE_MODULE + ".biasReferencedRecords"],
         "roots": [REFERENCE_CORRECTION + ".representation_faithful_iff_decoder_correct",
                   REFERENCE_CORRECTION + ".exact_reference_subtraction_is_faithful_iff_reference_is_available"]},
        {"id": "one-correct-value", "title": "One Correct Assignment Is Not Universal Soundness",
         "question": "A zero-bias run assigns and records the correct temperature 300. Does even that operationally established value certify the same representation at every admitted state? Inspect the state (299, 1), which has the same displayed value. The diagnostic supplies the actual state; it does not infer that state from the record alone.",
         "inspect": [REFERENCE_MODULE + ".EstimateAssignment.quantityRepresentation",
                     REPRESENTATION_CONTEXT + ".EstablishedRepresentedValueAt",
                     REPRESENTATION_CONTEXT + ".AssignmentSoundAt"],
         "roots": [REFERENCE_CORRECTION + ".one_correct_assignment_does_not_establish_sound_representation",
                   REFERENCE_CORRECTION + ".one_correct_recorded_value_does_not_certify_global_soundness"]},
        {"id": "partial-domain", "title": "Sound on Its Domain Does Not Mean Complete Coverage",
         "question": "Restrict the represented states to the correct calibration point without changing physical temperature. The representation becomes faithful in the library's precise sense. Does it now represent the other admitted state, or justify extrapolation to that state?",
         "inspect": [REFERENCE_CORRECTION + ".calibrationOnly", REPRESENTATION_CONTEXT + ".FaithfullyRepresentsAt"],
         "roots": [REFERENCE_CORRECTION + ".faithful_partial_representation_does_not_cover_other_admitted_states"]},
        {"id": "recorded-versus-physical", "title": "A Performed, Recorded Estimate Can Be Inexact",
         "question": "The performed and accessible measurement records 300, while the modeled temperature is 299. Which physical-value conjunct prevents the recorded assignment from being an established exact value?",
         "inspect": [REFERENCE_MODULE + ".EstimateAssignment.measurement",
                     "PhysicsLogic.Philosophy.OperationalValue.OperationalValueContext.OperationallyEstablishedValueAt"],
         "roots": [REFERENCE_MODULE + ".EstimateAssignment.the_library_does_not_identify_the_recorded_center_with_physical_temperature"]},
        {"id": "bounded-knowledge", "title": "Inexact Does Not Mean Uninformative",
         "question": "With nonnegative temperature and bias bounded by one, the record 300 supports a positive-temperature conclusion while leaving exact temperature undetermined. No probability distribution or confidence level is supplied by this deterministic bound.",
         "inspect": [REFERENCE_MODULE + ".biasedThermometers",
                     "PhysicsLogic.Philosophy.Measurement.RecordAccessContext.RecordConstrainsValueAt"],
         "roots": [REFERENCE_MODULE + ".IntervalConstraints.the_library_recovers_positive_temperature_without_exact_identification"]},
        {"id": "complete-temperature-fiber", "title": "Exactly Which Temperatures Fit This Reading?",
         "question": "Eliminate the unknown bias from the actual record relation. Every temperature in [max(0, reading - 1), reading + 1] is realized by a compatible configuration; these are not just outer bounds. A record is possible exactly when reading is at least -1. In this closed model domain the endpoint reading -1 fixes temperature zero. This is not a preparation or measurement claim about absolute zero, and a negative displayed estimate need not be a negative physical temperature.",
         "inspect": [REFERENCE_MODULE + ".biasedThermometers", RECORD_ACCESS + ".RecordFiberAt",
                     RECORD_ACCESS + ".RecordConstrainsValueAt"],
         "roots": [EXACT_TEMPERATURE + "." + name for name in (
             "compatible_temperature_iff_exact_interval", "record_constraint_iff_exact_interval",
             "exact_temperature_iff_lowest_possible_reading")]},
        {"id": "optimal-bounded-estimate", "title": "How Accurate Can Any Estimate Be?",
         "question": "For any realizable reading, test the estimate's absolute error at both attainable interval endpoints; this is equivalent to its uniform error bound, including the clipped interval near zero. For readings at least 1 it simplifies to |estimate - reading| + 1 being at most error. The display is then the unique estimate attaining the unit bound, and no estimate can do better on every compatible state. This does not assert a probability distribution, confidence level, experimental certification, or optimality after adding new reference information.",
         "inspect": [REFERENCE_MODULE + ".biasedThermometers", RECORD_ACCESS + ".RecordConstrainsValueAt"],
         "roots": [EXACT_TEMPERATURE + "." + name for name in (
             "uniform_error_iff_both_exact_endpoints",
             "uniform_absolute_error_iff_displacement_plus_bias",
             "the_display_is_the_only_estimate_with_unit_worst_case_error",
             "no_estimate_has_a_uniform_error_below_the_bias_bound")]},
        {"id": "record-refinement", "title": "Recover the Coarser Readout from the Finer One",
         "question": "Expand refinement as inclusion of compatible configurations, then as existence of one decoder for all admitted configurations. The decoder is not asserted computable or physically implemented; values on unrealized records are free, and refinement alone does not assert an inhabited domain or strict gain. In the thermometer, dropping the reference channel works, but the reverse fails on two admitted states.",
         "inspect": [RECORD_ACCESS, RECORD_ACCESS + ".RecordsRefineAt",
                     REFERENCE_MODULE + ".biasReferencedRecords"],
         "roots": [RECORD_ACCESS + ".records_refine_iff_fiber_inclusion",
                   RECORD_ACCESS + ".records_refine_iff_coarse_record_decoder",
                   RECORD_REFINEMENT + ".reference_access_recovers_coarse_readout_but_not_conversely"]},
        {"id": "information-scope", "title": "One Quantity Does Not Exhaust a Record's Information",
         "question": "Both thermometer records support exactly the same propositions about the displayed sum, yet one contains additional bias information. Compare this with the quantum pointer: it recovers the match-only record on the supported state, but that match does not recover which of two supported pointer values occurs. Neither result concerns conscious knowledge, selection of a quantum branch, or a physically implemented decoding algorithm.",
         "inspect": [REFERENCE_MODULE + ".displayedValueContext", RECORD_ACCESS + ".RecordDeterminesValueAt",
                     RECORD_ACCESS + ".RecordConstrainsValueAt", REFERENCE_MODULE + ".threeOutcomeProcess",
                     "PhysicsLogic.Framework.CoherentRecordMeasurement.Process.toCorrelationAccessContext"],
         "roots": [RECORD_REFINEMENT + ".identical_value_inferences_do_not_make_records_equivalent",
                   RECORD_REFINEMENT + ".pointer_access_is_strictly_finer_than_match_only_access"]},
        {"id": "record-processing", "title": "Process the Data, Keep the Physical Description Fixed",
         "question": "Inspect all three fields of mapRecords. Only recordAt is composed with the chosen function; admitted configurations and their physical values are unchanged. Processing cannot strengthen a constraint at a realized original record. Reflecting just the selected fiber on admitted configurations preserves every constraint, including realizability. No probability, physical implementation, or change of dynamics is asserted.",
         "inspect": [RECORD_ACCESS + ".mapRecords", RECORD_ACCESS + ".RecordFiberAt",
                     RECORD_ACCESS + ".RecordConstrainsValueAt"],
         "roots": [RECORD_ACCESS + "." + name for name in (
             "record_processing_cannot_strengthen_realized_constraints",
             "mapped_record_fiber_iff_of_reflection",
             "record_constraints_iff_of_record_fiber_reflection")]},
        {"id": "reencoded-pointer", "title": "Relabeling a Pointer Does Not Change Its Outcome",
         "question": "Everett 1957 p. 458, equations (10)-(12) and footnote 7, require distinct calibrated records for distinct eigenstates. In the existing normalized linear model, embed the finite pointer labels into natural numbers while retaining the correlation-check tag. Injectivity preserves every value constraint, not just a chosen decoder's answer. The record labeled 2 still identifies outcome 2; the quantum state is not collapsed or changed by this mathematical relabeling.",
         "inspect": [RECORD_ACCESS + ".mapRecords", REFERENCE_MODULE + ".threeOutcomeProcess"],
         "roots": [RECORD_ACCESS + ".injective_record_processing_preserves_constraints",
                   RECORD_PROCESSING + ".injective_pointer_relabeling_preserves_every_value_constraint",
                   RECORD_PROCESSING + ".the_reencoded_pointer_still_identifies_the_same_outcome"]},
        {"id": "scoped-encoding", "title": "Global Injectivity Is Stronger Than This Inference Needs",
         "question": "Squaring merges positive and negative displayed numbers. Yet a thermometer reading above 1 retains exactly its old temperature constraints after squaring: the other preimage is below -1 and is impossible under the admitted nonnegative-temperature, unit-bias domain. This is a theorem about this model and selected reading, not an experimental recalibration or a claim that squaring preserves all records.",
         "inspect": [REFERENCE_MODULE + ".biasedThermometers", RECORD_ACCESS + ".mapRecords"],
         "roots": [RECORD_PROCESSING + ".squaring_a_positive_display_preserves_its_value_constraints"]},
        {"id": "lost-thermometry", "title": "Keeping the Signal Does Not Keep Its Identification Power",
         "question": "Pound-Rebka's temperature companion, 1960 p. 275, calls for correction or control of temperature differences. In the existing affine mean-response diagnostic, zeroing both recorded temperatures retains signal and Doppler calibration but merges two admitted configurations with gravity parameters -1 and -2. The full record identifies -1; the processed record identifies no gravity value. The numbers are constructed inputs, not historical estimates, and exact mean-response inference is not a noise or confidence claim. A second diagnostic explains why realizability is required: constant processing has a realized output even though the original thermometer reading -2 is impossible.",
         "inspect": [REVERSAL_CALIBRATION + ".MeanResponseState", REVERSAL_CALIBRATION + ".Readout",
                     REVERSAL_CALIBRATION + ".records", REVERSAL_CALIBRATION + ".measurementContext",
                     REVERSAL_CALIBRATION + ".omitTemperature", RECORD_ACCESS + ".mapRecords"],
         "roots": [RECORD_PROCESSING + "." + name for name in (
             "discarding_thermometry_destroys_gravity_identification",
             "retained_gravity_constraints_were_already_supported_by_the_full_record",
             "processing_a_record_does_not_make_an_impossible_original_reading_real")]},
        {"id": "value-preserving-processing", "title": "Preserve the Quantity, Not Every Configuration",
         "question": "For an admitted actual configuration, processing preserves every constraint on the selected value exactly when every newly compatible alternative has a value already realized in the original record fiber. The witness need not be the same configuration. This compares possible values, not probability weights, statistical sufficiency, or the full physical description.",
         "inspect": [RECORD_ACCESS + ".mapRecords", RECORD_ACCESS + ".RecordFiberAt",
                     RECORD_ACCESS + ".RecordConstrainsValueAt"],
         "roots": [RECORD_ACCESS + ".record_processing_preserves_all_value_constraints_iff"]},
        {"id": "quantum-record-question", "title": "Which Question Survives Merging Pointer Labels?",
         "question": "Process the existing calibrated three-outcome record into the question whether the outcome is 1. Outcomes 0 and 2 now share a record. All constraints on the selected yes/no value survive, but the full outcome is no longer determined. Inspect the explicit local valueAt and encoding. The supported complex state, dynamics and probabilities are not changed by record processing.",
         "inspect": [REFERENCE_MODULE + ".threeOutcomeProcess", RECORD_ACCESS + ".mapRecords",
                     "PhysicsLogic.Framework.CoherentRecordMeasurement.Process.toCorrelationAccessContext"],
         "roots": [RECORD_PROCESSING + ".merging_pointer_outcomes_preserves_the_selected_yes_no_question",
                   RECORD_PROCESSING + ".the_same_merged_pointer_record_does_not_identify_the_full_outcome"]},
        {"id": "reversal-differences", "title": "Differences Retain Gravity While Discarding Common Offsets",
         "question": "Pound-Rebka 1960 pp. 339-340 separates reversal difference from the common shift, calibrates with opposite Doppler velocities, and retains thermal corrections. In the existing exact affine mean-response model, keep only signal, calibration and temperature differences. Every gravity constraint survives although distinct admitted full records merge. This does not justify discarding thermal differences or assert sufficiency for noisy counts, residual systematics or a sampling distribution.",
         "inspect": [REVERSAL_CALIBRATION + ".MeanResponseState", REVERSAL_CALIBRATION + ".Readout",
                     REVERSAL_CALIBRATION + ".records", REVERSAL_CALIBRATION + ".measurementContext"],
         "roots": [RECORD_PROCESSING + ".reversal_differences_preserve_every_gravity_value_constraint",
                   RECORD_PROCESSING + ".reversal_differences_merge_distinct_physical_records_with_the_same_gravity"]},
    ], ("PhysicsLogic.Framework.LinearRelativeStateMeasurement", "PhysicsLogic.Framework.Entanglement",
        "PhysicsLogic.Philosophy.OperationalValue", "PhysicsLogic.Framework.ControlledSymmetryFalsification"),
    definition_contract="tests/semantic_review/CheckRepresentationReadback.lean",
    additional_contracts=("tests/semantic_review/CheckRepresentationDefinitions.lean",
                          "tests/semantic_review/CheckOperationalValueDefinitions.lean",
                          "tests/semantic_review/CheckOperationalValueReadback.lean",
                          "tests/semantic_review/CheckRecordAccessDefinitions.lean",
                          "tests/semantic_review/CheckRecordRefinementReadback.lean",
                          "tests/semantic_review/CheckRecordProcessingReadback.lean",
                          "tests/semantic_review/CheckRecordProcessingDefinitions.lean",
                          "tests/semantic_review/CheckRecordProcessingResults.lean",
                          "tests/semantic_review/CheckBoundedThermometerDefinitions.lean",
                          "tests/semantic_review/CheckExactTemperatureInformation.lean"),
)
BOHM_PAPER = "PhysicsLogic.Papers.Bohm1952"
BOHM_OSCILLATOR = BOHM_PAPER + ".StationaryGaussianOscillator"
BOHM_OBSERVABLE = "BohmObservableChallenges"
BOHM_OBSERVABLE_PAGE = ReviewPage(
    "BohmKineticInterpretation.html", "Operator Values and Particle Motion",
    "Test a proposed interpretation on one actual normalized Schrodinger wave.",
    "An independent oscillator diagnostic in units hbar = mass = frequency = 1, not a momentum-measurement model. No pointer distribution or experimental discrepancy with quantum mechanics is derived.",
    "PhysicsLogic / Bohm 1952", "../papers/Bohm1952.html",
    "Bohm Part I p. 172, equation (11), includes the quantum potential in the ensemble energy; Part II pp. 183-184 distinguishes guiding momentum from the momentum observable. We use the already constructed Gaussian oscillator, not the box-release experiment. A positive operator kinetic quadratic form and a zero mean guiding kinetic energy concern different quantities. Their direct identification fails, while the quantum-potential contribution restores the total-energy comparison. The physical interpretation of every relation still requires human review.",
    BOHM_OBSERVABLE, "tests/semantic_review", "tests/semantic_review/CheckBohmObservableResults.lean",
    BOHM_OBSERVABLE, BOHM_OBSERVABLE + ".the_philosophy_library_rejects_direct_kinetic_identification",
    [
        {"id": "same-wave", "title": "One Normalized State and Its Actual Dynamics",
         "question": "The wave has a time-dependent phase but a stationary Gaussian Born measure. Does zero guidance velocity mean that its spatial derivative vanishes? Inspect the actual derivatives and the Schrodinger equation, not an assigned velocity label.",
         "inspect": [BOHM_OSCILLATOR + ".amplitude", BOHM_OSCILLATOR + ".wave", BOHM_OSCILLATOR + ".guidanceVelocity"],
         "roots": [BOHM_OSCILLATOR + "." + name for name in (
             "the_actual_wave_is_square_integrable", "the_actual_born_measure_is_the_stationary_gaussian",
             "the_actual_wave_satisfies_schrodinger_evolution", "the_actual_guidance_velocity_vanishes")]},
        {"id": "operator-domain", "title": "The Operator Quadratic Form Is Finite and Nonzero",
         "question": "The momentum action is -i times the actual spatial derivative, not mass times guiding velocity. Its square norm integrates to 1/2 and the kinetic quadratic form to 1/4. Check square integrability explicitly: a default value of an undefined integral would not establish a physical expectation.",
         "inspect": [BOHM_OBSERVABLE + ".momentumWave", BOHM_OBSERVABLE + ".operatorKineticExpectation"],
         "roots": [BOHM_OBSERVABLE + "." + name for name in (
             "the_momentum_operator_uses_the_actual_spatial_derivative",
             "the_momentum_norm_square_is_position_square_times_born_density",
             "the_born_position_second_moment_is_finite", "the_born_position_second_moment_is_one_half",
             "the_momentum_wave_is_square_integrable", "the_operator_kinetic_expectation_is_one_quarter")]},
        {"id": "ensemble-energy", "title": "Different Kinetic Averages, Equal Total Energy",
         "question": "Compare two ensemble quantities, not an expectation and a single trial. Every guiding velocity is zero, but the quantum potential has Born average 1/4. Adding the common external-potential average gives total energy 1/2 on both sides. This does not identify guiding kinetic energy with the operator quadratic form.",
         "inspect": [BOHM_OBSERVABLE + ".guidingKineticExpectation", BOHM_OSCILLATOR + ".quantumPotential", BOHM_OSCILLATOR + ".energy"],
         "roots": [BOHM_OBSERVABLE + "." + name for name in (
             "the_guiding_kinetic_expectation_is_zero",
             "the_quantum_potential_has_a_finite_nonzero_born_average",
             "kinetic_disagreement_is_compatible_with_equal_total_energy")]},
        {"id": "interpretation-law", "title": "An Assigned Number Is Not Yet the Physical Value",
         "question": "The interpretation uses the same time on both sides and literal equality of numerical values. It has complete assignments, but assigning 1/4 to the mean guiding kinetic energy fails. Inspect all seven representation relations. This is a counterexample to that identification, not to quantum mechanics or Bohm's empirical-equivalence claim.",
         "inspect": [BOHM_OBSERVABLE + ".kineticInterpretation", REPRESENTATION_CONTEXT + ".AssignmentSoundAt", REPRESENTATION_CONTEXT + ".UnfaithfullyRepresentsAt"],
         "roots": [BOHM_OBSERVABLE + ".the_operator_assignment_has_a_complete_representation_instance",
                   BOHM_OBSERVABLE + ".the_direct_kinetic_interpretation_is_actively_unfaithful"]},
    ], (BOHM_PAPER,),
    definition_contract="tests/semantic_review/CheckBohmObservableDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckBohmOscillatorDefinitions.lean",),
)
PROBABILITY_ROLES = "PhysicsLogic.Philosophy.ProbabilityRoles"
TYPICALITY_CONTEXT = PROBABILITY_ROLES + ".TypicalitySelectionContext"
STATMECH_MODULE = "PhysicsLogicConsumer.StatMech"
SIMULTANEOUS_TYPICALITY = STATMECH_MODULE + ".SimultaneousTypicality"
THERMAL_TYPICALITY = STATMECH_MODULE + ".TypicalityReuse"
TYPICALITY_PAGE = ReviewPage(
    "TypicalityAndJointClaims.html", "Typicality and Joint Claims",
    "Inspect the difference between likely individual properties and one state satisfying them together.",
    "The finite canonical ensembles are independent diagnostics, not a model of the Bohmian universe. A selected typical state and a sound selection bridge are separate requirements. Neither high measure nor nonempty selection makes the actual state satisfy every likely property.",
    "PhysicsLogic / Durr-Goldstein-Zanghi 1992", "../papers/DurrGoldsteinZanghi1992.html",
    "Original source: Section 7, the displayed agreement-set intersection and summed failure budget for a finite family of bounded test functions; joint agreement at multiple times likewise retains a restriction on the collection. Jarzynski 1997, equations (1)-(2), uses canonical ensemble averages, not the accuracy of every run. The 100-state degenerate Hamiltonian and two-level Gibbs diagnostics below are our constructions, not numerical results attributed to either paper. This page does not prove quantum equilibrium, independence from observed frequencies, a large-sample theorem, or human semantic approval.",
    STATMECH_MODULE, "tests/consumer", "tests/semantic_review/CheckTypicalityConsumer.lean",
    STATMECH_MODULE, PROBABILITY_ROLES + ".typical_property_bridge_iff_selected_state_soundness",
    [
        {"id": "common-state", "title": "One Selected State, Every Licensed Property",
         "question": "The witness for the state comes before the property quantifier. Which bridge makes a nonempty selected set supply simultaneous satisfaction, rather than a different state for each property? In the finite diagnostic, read that bridge as disjointness of the selected states and the excluded configurations.",
         "inspect": [TYPICALITY_CONTEXT + ".TypicalPropertyBridge", TYPICALITY_CONTEXT + ".TypicalStateScopeInhabitedFor",
                     SIMULTANEOUS_TYPICALITY + ".context"],
         "roots": [PROBABILITY_ROLES + ".sound_nonempty_selection_has_simultaneous_properties",
                   SIMULTANEOUS_TYPICALITY + ".the_selection_bridge_iff_no_selected_state_is_excluded",
                   SIMULTANEOUS_TYPICALITY + ".sound_nonempty_selection_requires_a_state_outside_the_test_family"]},
        {"id": "canonical-law", "title": "The Probability Comes from the Hamiltonian",
         "question": "The energy is zero for every configuration and beta is one. Inspect the canonical normalization: for any positive finite size, each configuration has weight one divided by that size. No empirical frequency or objective-chance interpretation is supplied by this calculation.",
         "inspect": [SIMULTANEOUS_TYPICALITY + ".law", STATMECH_MODULE + ".gibbsPMF"],
         "roots": [SIMULTANEOUS_TYPICALITY + ".each_configuration_has_the_computed_canonical_weight"]},
        {"id": "separate-likelihoods", "title": "100 Likely Tests with No Common Passing State",
         "question": "Each test excludes just one of 100 configurations and passes with probability 99/100. Can any state pass all tests? Does marking one state selected make the global bridge sound, even though each nonvacuity predicate then holds?",
         "inspect": [SIMULTANEOUS_TYPICALITY + ".context", TYPICALITY_CONTEXT + ".NonvacuousTypicalPropertyFor"],
         "roots": [SIMULTANEOUS_TYPICALITY + ".individually_likely_tests_need_not_have_a_common_passing_state",
                   SIMULTANEOUS_TYPICALITY + ".individual_nonvacuity_does_not_supply_a_sound_joint_selection"]},
        {"id": "restricted-family", "title": "A Common State Need Not Be a Likely Set",
         "question": "Drop only the test excluding configuration zero. The remaining 99 tests still each pass with probability 99/100, but their common passing set is exactly {0}, of measure 1/100. Soundness and inhabitedness do not assert high joint probability.",
         "inspect": [SIMULTANEOUS_TYPICALITY + ".context", SIMULTANEOUS_TYPICALITY + ".law"],
         "roots": [SIMULTANEOUS_TYPICALITY + ".a_restricted_family_has_a_sound_but_rare_common_passing_set"]},
        {"id": "selected-sample", "title": "Agreement, Exceptional Samples, and Exact Frequencies",
         "question": "For two independent two-level systems with excitation gap log 3 at beta one, the double excitation has probability 1/16 and fails the selected accuracy test. The mixed sample passes, but its frequency 1/2 differs from the ensemble mean 1/4. Distinguish typical agreement, universal truth, and exact equality.",
         "inspect": [THERMAL_TYPICALITY + ".context", THERMAL_TYPICALITY + ".Agreement", THERMAL_TYPICALITY + ".sampleLaw"],
         "roots": [THERMAL_TYPICALITY + ".high_gibbs_measure_does_not_force_every_actual_sample_to_agree",
                   THERMAL_TYPICALITY + ".typical_agreement_does_not_identify_a_finite_frequency_with_the_ensemble_mean"]},
    ], ("PhysicsLogic.Framework.NonequilibriumWorkIdentity", "PhysicsLogic.Framework.MemoryKernelReduction",
        "PhysicsLogic.Framework.StochasticStatePrediction", "PhysicsLogic.Framework.CoarseGrainedScaling",
        "PhysicsLogic.Framework.ReciprocalTransport", "PhysicsLogic.Framework.EquilibriumExcitationResponse",
        "PhysicsLogic.Paradigm.OrderedLimits", "PhysicsLogic.Paradigm.ReductionAndOntologyPositions", PROBABILITY_ROLES),
    definition_contract="tests/semantic_review/CheckTypicalityReadbacks.lean",
)
DGZ = "PhysicsLogic.Papers.DurrGoldsteinZanghi1992"
DGZ_TIME = DGZ + ".TimeAgreementData"
DGZ_EMPIRICAL = DGZ + ".EmpiricalAgreementData"
DGZ_TIME_CONTROLS = DGZ + ".TimeAgreementControls"
DGZ_TIME_CHALLENGES = "DGZTimeAgreementChallenges"
DGZ_TIME_PAGE = ReviewPage(
    "DGZFiniteTimeAgreement.html", "Finite-Time Empirical Agreement",
    "Inspect what one initial probability measure licenses about all times and most times.",
    "This is the finite-time inference in Section 7, not the whole quantum-equilibrium argument. Conditioned empirical bounds and their disintegration are explicit inputs. The three-cell examples are diagnostics, not a Bohmian flow or a claim that the actual universe passes a test.",
    "PhysicsLogic / Durr-Goldstein-Zanghi 1992", "../papers/DurrGoldsteinZanghi1992.html",
    "Original source: Section 7, the finite-family agreement-set intersection, its summed probe-failure budget, and equation (7.17) for a not-too-large collection of times. The quantitative most-times bound is our union/Markov reconstruction of the following qualitative sentence, not a displayed formula attributed to the authors. This inference assumes no independence between selected times. The full paper specialization below exposes the actual Born-law identification and all of its inherited project definitions; it does not discharge the per-time probability inputs or provide human semantic approval.",
    DGZ_TIME_CHALLENGES, "tests/semantic_review", "tests/semantic_review/CheckDGZTimeChallenges.lean",
    DGZ, DGZ_TIME + ".common_born_measure_controls_joint_and_most_time_agreement",
    [
        {"id": "empirical-errors", "title": "Read the Bounds as Actual Empirical Errors",
         "question": "For each time and test, subtract the reference-law integral from the finite sample mean. The union event fails if some test fails at some time for the same initial configuration. The most-times event counts failed times, not failed probes. Inspect both full formulas and their quantifiers.",
         "inspect": [DGZ_EMPIRICAL + ".empiricalMean", DGZ_EMPIRICAL + ".referenceMean",
                     DGZ_TIME + ".JointFailureBound", DGZ_TIME + ".MostTimesFailureBounds"],
         "roots": [DGZ_TIME + ".joint_failure_bound_iff_explicit_empirical_union",
                   DGZ_TIME + ".most_times_bound_iff_explicit_empirical_fraction"]},
        {"id": "strict-joint-budget", "title": "A Common Passer Is Not Every Configuration",
         "question": "A joint budget strictly below one supplies a configuration passing every selected time. In the two-time diagnostic the budget is 2/3, the common passer is exactly cell two, and cell zero still fails. Which hypothesis excludes the budget-one boundary?",
         "inspect": [DGZ_TIME + ".summedBudget", DGZ_TIME + ".anyDisagreement",
                     DGZ_TIME_CHALLENGES + ".twoTimes"],
         "roots": [DGZ_TIME + ".a_strict_joint_budget_exhibits_one_configuration_passing_every_selected_time",
                   DGZ_TIME_CHALLENGES + ".a_strict_joint_budget_exhibits_passers_without_certifying_every_configuration",
                   DGZ_TIME_CHALLENGES + ".the_same_initial_configuration_passes_both_times_iff_it_is_the_third_cell"]},
        {"id": "sum-versus-average", "title": "Most Times Does Not Mean All Times",
         "question": "For three times, each failure event is one of three equally weighted cells. Every configuration fails at exactly one time: the average budget is 1/3, but the summed budget is one and there is no common passer. Read the two conclusions separately.",
         "inspect": [DGZ_TIME + ".averageBudget", DGZ_TIME + ".summedBudget",
                     DGZ_TIME + ".disagreementFraction"],
         "roots": [DGZ_TIME_CONTROLS + ".the_joint_budget_and_average_budget_are_different",
                   DGZ_TIME_CONTROLS + ".most_times_agreement_does_not_supply_all_times_agreement"]},
        {"id": "closed-tail", "title": "The Tail Includes Its Threshold",
         "question": "At a bad-time fraction of exactly 1/3, the closed tail has measure one and the strict tail has measure zero. Check the inequality in the formula before interpreting its confidence bound.",
         "inspect": [DGZ_TIME + ".MostTimesFailureBounds"],
         "roots": [DGZ_TIME_CHALLENGES + ".the_bad_time_tail_includes_its_exact_threshold"]},
        {"id": "common-law", "title": "Changing the Measure Changes the Claim",
         "question": "A different Dirac measure can make the failure at each selected time have measure zero, while the union of failures has common initial measure one. Where is equality with the same initial law required?",
         "inspect": [DGZ_TIME + ".CommonInitialLaw", DGZ_TIME_CONTROLS + ".movingLaw"],
         "roots": [DGZ_TIME_CONTROLS + ".time_dependent_zero_failures_do_not_give_a_common_zero_failure"]},
        {"id": "conditioning", "title": "A Rare Environment Can Still Fail Completely",
         "question": "The full probability and disintegration conditions hold, yet an environment of probability 1/100 has conditional failure one. A small averaged failure does not supply a uniform conditional bound. Locate the per-environment bounds among the explicit inputs.",
         "inspect": [DGZ_EMPIRICAL + ".JointFailureBounds", DGZ_EMPIRICAL + ".AgreementDisintegration",
                     DGZ_EMPIRICAL + ".ProbabilityDomain", DGZ_TIME + ".PerTimeInputs"],
         "roots": [DGZ + ".EmpiricalAgreementControls.RareEnvironment.small_averaged_failure_does_not_control_every_admissible_environment"]},
        {"id": "nonempty-times", "title": "A Zero Fraction Is Not an Empty Experiment",
         "question": "An empty time selection has normalized initial law and a formally zero disagreement fraction. Why does it nevertheless fail the empirical domain?",
         "inspect": [DGZ_TIME + ".Domain", DGZ_TIME + ".disagreementFraction"],
         "roots": [DGZ_TIME_CONTROLS + ".empty_time_selection_does_not_realize_the_empirical_domain"]},
        {"id": "paper-specialization", "title": "The Actual Paper Specialization",
         "question": "The primary inference is a conditional probability statement. Expand this separate complete scope to inspect the paper's Born measures, universal and environment-relative wave data, and the exact retained per-time inputs. No physical field or inherited constraint is hidden by selecting the narrower primary scope.",
         "inspect": [DGZ + ".QuantumEquilibriumFramework.TimeCollectionSetup",
                     DGZ + ".QuantumEquilibriumFramework.PerTimeTypicalityInputs"],
         "roots": [DGZ + ".QuantumEquilibriumFramework.one_initial_born_measure_controls_joint_and_most_selected_times"]},
    ], (DGZ,), definition_contract="tests/semantic_review/CheckDGZTimeReadbacks.lean",
)
WITTEN = "PhysicsLogic.Papers.WittenIndex1982"
WITTEN_SPECTRUM = WITTEN + ".PairedSpectralData"
WITTEN_REPRESENTATION = WITTEN + ".SpectralOperatorData"
WITTEN_TRACE_CONTROLS = WITTEN + ".SpectralTraceCountermodels"
WITTEN_CARTAN = WITTEN + ".CartanFock"
CHARGE_ENERGY = "PhysicsLogic.Framework.SupersymmetricOperator.ChargeEnergyData"
GROUND_ATTAINMENT = "PhysicsLogic.Framework.SupersymmetricOperator.GroundAttainmentCountermodels"
WITTEN_SPECTRAL_PAGE = ReviewPage(
    "WittenSpectralIndex.html", "The Complete SU(N) Index Argument",
    "Follow the source's finite-volume reduction, gauge constraints and graded counting through protected transport to its conditional infinite-volume conclusion.",
    "The primary scope is the complete ordinary periodic SU(N) argument: actual U/V states, index magnitude N, at least N orthonormal finite-volume ground states and a conditional energetic limit. The conclusion is now a Fin N family of actual normalized charge-annihilated vectors, not one vacuum or N repeated labels. Exact integer transport retains the full magnitude; |b-f| <= b+f and the represented Hilbert basis give the independent family. Extra cancelling zero modes are allowed, so exactly N ground states is not claimed. The operator input consists of equations in the actual exterior algebra, not an independently stored support table. Nonzero candidates and distinct spin-component weights derive independence; full fixed-space span equality remains the further classification obligation. The bosonic Fourier count is derived from the printed Cartan Hamiltonian. Both spatial spin sectors are explicitly periodic. Approximate Cartan readout matching does not equate full quantum spectra. The same thirteen physics-input positions remain; physical SYM identification, trace convergence, gauge measure, approximation validity and transport remain obligations. Calculation and limit use the same cubic box. No full SYM construction, infinite-volume vacuum vector, chiral-vacuum identification or human approval is claimed.",
    "PhysicsLogic / Witten 1982", "../papers/WittenIndex1982.html",
    "Original source: pp. 255-260, equations (1)-(4), the zero-momentum restriction, normalized positive-energy pairing, unpaired zero modes, and the explicitly ill-defined unregulated trace; p. 254 selects a three-dimensional torus and p. 284, (45), uses equal length L in each direction. Hence the selected physical volume is L^3. The energetic limit on p. 255 does not identify total energy with density or assert a vacuum-vector limit. Pages 291-295 give the mode scales and printed Cartan Hamiltonian; pp. 293-296 the U/V constructions; pp. 299-300, (75)-(77), including the faithful-representation footnote, periodic flat connections and Cartan representatives. The Hermitian-potential convention neither identifies dimensionful potentials with dimensionless holonomy logarithms nor proves global classification. Page 294 reports the alternative rank-one index -2, but p. 296 prints (-1)^(r+1)(r+1), giving +2 there. The printed formula stays separate; no-breaking needs only magnitude N. The logarithmic spectrum, finite trace, accumulating pairs, noncommuting Pauli potentials and relabelled unit box are our diagnostics, not Yang-Mills spectra. Common-domain symmetry is not self-adjoint closure. Basis representation, trace convergence, physical interpretation and human review remain separate obligations. A zero index leaves two count alternatives open; it does not assert both occur in one theory.",
    WITTEN, ".", "tests/semantic_review/CheckWittenSpectralResults.lean", WITTEN,
    WITTEN + ".PeriodicIndexData.actual_cartan_states_give_normalized_periodic_vacua_and_unbroken_limit",
    [
        {"id": "trace-cancellation", "title": "The Trace Is the Zero-Mode Difference",
         "question": "Follow the signs and heat weights over the complete label type. The convergent graded sum equals the bosonic minus fermionic zero-mode count, not a count of positive-energy pairs. The complete primary route now uses the same explicit readout: level type, paired energy data and selected positive regulator. Bosonic and fermionic zero-state multiplicities are derived views of its finite zero-label sectors; they are not two independently assigned readout families. The exact comparison retains separately reported counts precisely when they match these multiplicities. It is not equivalence with unrestricted inconsistent records. The integer index is now a view of the same zero-state sectors, not a second freely assigned family. At every convergent positive-beta trace, a reported integer is admitted if and only if it equals this canonical index. The older selected report contract is exactly the canonical setup plus that matching equation; arbitrary inconsistent records are not preserved. Positive regulator and all-positive-beta convergence derive the numerical trace equation. Convergence is required at every positive beta for the source's arbitrary-positive-beta regularization; neither discreteness nor pairing supplies it. The checked cancellation theorem removes one independent theorem input, not the convergence or physical spectral-identification obligations. The readable setup exposes every volume, cutoff, heat weight and regulator quantifier. Positivity of paired energies belongs to the physical spectral representation, not to this numerical cancellation identity alone.",
         "inspect": [WITTEN_SPECTRUM + ".Label", WITTEN_SPECTRUM + ".energy", WITTEN_SPECTRUM + ".parity",
                     WITTEN_SPECTRUM + ".gradedWeight", WITTEN_SPECTRUM + ".index",
                     WITTEN + ".RegulatedSpectralReadout",
                     WITTEN + ".PeriodicIndexData.zeroEnergyBosons", WITTEN + ".PeriodicIndexData.zeroEnergyFermions",
                     WITTEN + ".PeriodicIndexData.index",
                     WITTEN + ".PeriodicIndexData.gradedTraceDefinesIndex"],
         "roots": [WITTEN_SPECTRUM + ".regulated_supertrace_is_the_unnormalized_integer_index",
                   WITTEN_SPECTRUM + ".a_convergent_trace_identifies_exactly_the_canonical_index",
                   WITTEN + ".PeriodicIndexData.canonical_trace_setup_iff_positive_regulator_and_convergent_heat_weights",
                   WITTEN + ".PeriodicIndexData.reported_index_trace_setup_iff_canonical_trace_and_matching_index",
                   WITTEN_REPRESENTATION + ".a_nonzero_convergent_supertrace_supplies_an_actual_normalizable_vacuum",
                   WITTEN + ".PeriodicIndexData.the_regulated_spectral_readout_derives_the_cancellation_principle",
                   WITTEN + ".PeriodicIndexData.periodic_trace_setup_iff_explicit_spectrum_and_convergent_heat_weights",
                   WITTEN + ".PeriodicIndexData.reported_count_trace_setup_iff_canonical_trace_and_matching_counts"]},
        {"id": "convergence-domain", "title": "Pairing Does Not Supply Convergence",
         "question": "Beta independence compares two points where the heat trace exists. A convergent positive-beta heat trace forces finitely many levels below every cutoff: each such level contributes at least exp(-beta*cutoff)>0. Pair positivity is already part of the operator representation. Under the representation required by the full primary argument, its older setup is therefore exactly equivalent to boundary setup, a positive regulator and all-positive-beta heat convergence. The primary no longer asks separately for finite sublevels, pair positivity or a numerical trace-value equation. The latter follows from the canonical integer-index view; physical spectral representation is still required. This removes two repeated input conditions, not two stored record fields or an independently established semantic count. The converse about convergence is false: for the diagnostic energies log(n+2), sublevels are finite and pairs positive, yet the trace exists exactly for beta>1. No finite Hilbert-space dimension, uniform gap or SYM construction follows.",
         "inspect": [WITTEN_SPECTRUM + ".HeatTraceDefinedAt", WITTEN_SPECTRUM + ".BetaIndependentRegularizationAt",
                     WITTEN_TRACE_CONTROLS + ".logarithmicTower"],
         "roots": [WITTEN_SPECTRUM + ".a_convergent_heat_trace_has_finite_energy_sublevels",
                   WITTEN + ".PeriodicIndexData.represented_periodic_setup_iff_boundary_and_trace_identification",
                   WITTEN + ".PeriodicIndexData.represented_periodic_setup_iff_boundary_and_convergent_heat_weights",
                   WITTEN_SPECTRUM + ".the_regulated_supertrace_is_beta_independent_on_its_convergence_domain",
                   WITTEN_SPECTRUM + ".all_positive_beta_convergence_supplies_beta_independent_regularization",
                   WITTEN_TRACE_CONTROLS + ".logarithmic_tower_heat_trace_exists_exactly_above_beta_one",
                   WITTEN_TRACE_CONTROLS + ".finite_energy_sublevels_and_positive_pairing_do_not_supply_every_heat_trace"]},
        {"id": "represented-operators", "title": "Spectral Labels Must Represent Actual States",
         "question": "This representation is now required at every periodic volume by the complete general-N primary theorem, not only by a separate spectral lemma. Inspect the exact basis equality, Q squared energy equation, parity equation and symmetric charge algebra. The zero-mode labels are finite, but the paired sector may be infinite; finite spatial volume does not mean finite Hilbert-space dimension. A selected common Hilbert space contains the basis vectors; their representatives lie in a volume-indexed invariant domain. For a positive level, Q psi divided by sqrt(E) is a normalized opposite-grading partner. This one-charge argument follows pp. 255-257; full four-charge and spacetime identification is a separate scope, not supplied by a name or by symmetry on this domain.",
         "inspect": [WITTEN_REPRESENTATION, WITTEN_REPRESENTATION + ".RepresentsSpectrumAt",
                     "PhysicsLogic.Framework.SupersymmetricOperator.GradedChargeData.NonvacuousPositivePairAt"],
         "roots": [WITTEN_REPRESENTATION + ".represents_spectrum_iff_explicit_basis_and_operators",
                   WITTEN_REPRESENTATION + ".a_represented_positive_level_realizes_an_actual_supersymmetric_pair"]},
        {"id": "normalized-kernel", "title": "At Least N Independent Physical Ground States",
         "question": "Original p. 297 says there are at least N degenerate finite-volume ground states. The primary now exposes this consequence: at every volume it returns Fin N actual vectors, orthonormal in the same Hilbert space, each normalized and annihilated by Q. The full integer index, not merely nonvanishing, is transported and matched to the represented spectrum. Its magnitude N is bounded by b+f; an injective selection from the actual zero-mode basis supplies the family. Independence follows from orthonormality, so repeating one vector cannot meet the conclusion. This is a lower bound: additional bosonic and fermionic zero modes can cancel in the index. The ground-energy input still quantifies over all unit-norm states in the same charge domain. Positivity makes each selected vacuum minimize energy, and the identified infimum is zero and attained; attainment is not assumed. Only then is the older candidate-label infimum derived. No equality with unrestricted candidate infima, exact degeneracy, infinite-volume vector limit or chiral-vacuum interpretation is asserted. The two finite spectra show why another spectrum's index is irrelevant; the accumulating-level control has zero infimum without attainment. Physical SYM interpretation remains an obligation.",
         "inspect": [WITTEN_REPRESENTATION + ".GroundEnergyInfimumAt",
                     WITTEN + ".PeriodicIndexData.PeriodicSpectralGroundEnergyIdentification",
                     WITTEN_TRACE_CONTROLS + ".oneVacuumAndOnePair",
                     WITTEN_TRACE_CONTROLS + ".onePairWithoutVacuum",
                     CHARGE_ENERGY + ".NonvacuousUnbrokenChargeVacuumAt", CHARGE_ENERGY + ".hamiltonian",
                     CHARGE_ENERGY + ".GroundStateAt", GROUND_ATTAINMENT + ".accumulatingPairs"],
         "roots": [WITTEN_REPRESENTATION + ".ground_energy_infimum_iff_explicit_normalized_state_bounds",
                   WITTEN_REPRESENTATION + ".an_actual_vacuum_identifies_and_attains_the_ground_energy",
                   WITTEN_REPRESENTATION + ".index_magnitude_supplies_an_orthonormal_family_of_actual_vacua",
                   WITTEN + ".PeriodicIndexData.periodic_spectral_index_equals_the_calculated_index",
                   WITTEN + ".PeriodicIndexData.periodic_spectral_index_is_nonzero",
                   WITTEN + ".PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_actual_cartan_states",
                   WITTEN_SPECTRUM + ".a_nonzero_index_supplies_a_zero_energy_label",
                   WITTEN_SPECTRUM + ".nonnegative_pairs_and_a_nonzero_index_attain_the_spectral_minimum",
                   WITTEN + ".PeriodicIndexData.spectral_ground_energy_identification_iff_explicit_bounds",
                   WITTEN + ".PeriodicIndexData.periodic_ground_energy_from_nonzero_index_and_identified_spectrum",
                   WITTEN_TRACE_CONTROLS + ".a_nonzero_index_of_another_spectrum_does_not_fix_ground_energy",
                   CHARGE_ENERGY + ".nonvacuous_charge_vacuum_iff_positive_symmetric_normalized_kernel",
                   GROUND_ATTAINMENT + ".actual_supersymmetry_and_zero_lower_bound_do_not_supply_an_attained_ground_state"]},
        {"id": "thermal-normalization", "title": "A Thermal Expectation Is a Different Quantity",
         "question": "For one zero mode and one positive pair, the regulated index stays one while division by the ordinary heat trace gives 1/2 and 2/3 at the two selected beta values. Locate the division in the definition before interpreting beta independence.",
         "inspect": [WITTEN_SPECTRUM + ".heatTrace", WITTEN_SPECTRUM + ".supertrace",
                     WITTEN_SPECTRUM + ".normalizedThermalParity"],
         "roots": [WITTEN_TRACE_CONTROLS + ".a_normalized_thermal_parity_expectation_is_not_the_regulated_index"]},
        {"id": "zero-index", "title": "Zero Index Leaves Two Count Alternatives",
         "question": "Both zero counts and equal nonzero counts give index zero. This arithmetic compatibility statement does not construct a Yang-Mills model realizing either alternative or decide which occurs in a selected theory.",
         "inspect": [WITTEN + ".indexFromZeroEnergyCounts", WITTEN + ".countsContainZeroEnergyState",
                     WITTEN + ".ZeroIndexIsLogicallyInconclusive"],
         "roots": [WITTEN + ".zero_index_is_logically_inconclusive"]},
        {"id": "unregulated-trace", "title": "Infinitely Many Cancelling Pairs Are Not a Trace",
         "question": "Each positive-sector parity pair adds to zero, but the parity function over infinitely many pairs is not summable. The total-sum notation in Lean has a value even outside its convergence domain; that value must not be read as a physical trace.",
         "inspect": [WITTEN_SPECTRUM + ".parity", WITTEN_SPECTRUM + ".HeatTraceDefinedAt"],
         "roots": [WITTEN_SPECTRUM + ".infinitely_many_parity_pairs_do_not_define_an_unregulated_trace"]},
        {"id": "physical-specialization", "title": "The Four-Charge Full-Space Specialization",
         "question": "This larger complete scope exposes the actual joint energy-momentum spectrum, relativistic bound, rest-space embedding, finite rotation grading, all four charges, represented trace, and selected ground-energy infimum. The nonzero index remains an input. It does not compute the SU(N) index or establish an infinite-volume vacuum.",
         "inspect": [WITTEN + ".IndexSystem", WITTEN + ".RestSectorData",
                     WITTEN + ".RestSectorData.FourChargeSourceSpectrumAt",
                     WITTEN + ".IndexSystem.SelectedRegulatedSpectralIndexAt"],
         "roots": [WITTEN + ".IndexSystem.four_charge_source_index_establishes_a_full_supersymmetric_vacuum"]},
        {"id": "compact-periodic-route", "title": "The Complete Argument Without Unrelated Extensions",
         "question": "PeriodicIndexData has 21 outer stored fields: its index is derived from the same zero-state sectors and its numerical trace equation follows from convergence. The consistent-report comparison preserves the older index contract exactly on matching reports; the gauge readout has eleven data and instance fields, all still in scope. Five arbitrary gauge propositions are typed views and two imported implication clauses are now derived. Quantum-to-Cartan covariance remains an explicit additional trace obligation, not a consequence of Gauss invariance. The U-tower is now a view of the finite candidate-label domain, not a freely assigned family. Its length is rank+1; a reported length is admitted exactly when it agrees at the selected color count. Candidate labels are not physical states: the dimension bridge retains complete classification of the actual U/V vectors. The separately assigned bosonic zero-mode count is also a view of the approximate Cartan-energy map. Positive coupling and an invertible period lattice give exactly one zero-energy Fourier label, with constant profile. The complete primary derives this fact instead of requesting it in calculationData; the rank clause is derived from SU(N) scope. The remaining fermionic, V geometry, actual U/V operator and character inputs remain explicit. Matching source and effective Cartan readouts corrects a missing approximate-model connection, not an equality of full quantum spectra or equivalence with unrestricted earlier records. Both spin phases are +1 on every spatial cycle; the common gauge/internal and quantum SUSY obligations remain. Spatial translation is x_i -> x_i+L, not c_i -> c_i+2*pi/L. The count-only compatibility theorem has eleven input positions, the candidate-spectrum route twelve and the represented-state primary thirteen. General U/V classification gives magnitude N; transport and trace cancellation give a nonzero index at every finite volume. A normalized charge-kernel vector attains zero ground energy, then the same-box energetic limit applies. Full dependencies remain visible. Removing a stored family and a repeated count premise does not establish minimal independent semantics, manageable complete review, a SYM construction or human approval.",
         "inspect": [WITTEN + ".PeriodicIndexData",
                     WITTEN + ".PeriodicIndexData.SupersymmetricFiniteVolumeSetup",
                     WITTEN + ".SpatialSpinBoundaryReadout.PeriodicSpatialSpinsAt",
                     WITTEN + ".SpatialSpinBoundaryReadout.PhaseBoundaryAt",
                     WITTEN + ".SpatialSpinBoundaryReadout.translatedCoordinate",
                     WITTEN + ".PeriodicIndexData.suRank",
                     WITTEN + ".PeriodicIndexData.invariantPairTower",
                     WITTEN + ".PeriodicIndexData.PeriodicZeroModeCalculationData",
                     WITTEN + ".PeriodicIndexData.PeriodicZeroModeFermionicData",
                     WITTEN + ".PeriodicIndexData.PeriodicZeroModeIndexEvaluation",
                     WITTEN + ".PeriodicIndexData.PeriodicZeroEnergyLimitPrinciple"],
         "roots": [WITTEN + ".PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_zero_mode_route",
                   WITTEN + ".PeriodicIndexData.periodic_ground_energy_from_zero_mode_route",
                   WITTEN + ".PeriodicIndexData.periodic_calculation_has_color_magnitude",
                   WITTEN + ".PeriodicIndexData.source_rank_equation_fixes_any_rank_readout",
                   WITTEN + ".PeriodicIndexData.pure_su_scope_derives_the_source_rank_relation",
                   WITTEN + ".PeriodicIndexData.source_count_equation_fixes_any_tower_readout",
                   WITTEN + ".PeriodicIndexData.classified_physical_dimension_agrees_with_the_candidate_count",
                   WITTEN + ".PeriodicIndexData.periodic_zero_mode_data_iff_remaining_source_inputs",
                   WITTEN + ".SpatialSpinBoundaryReadout.spatial_spin_boundary_iff_periodic_component_domains",
                   WITTEN + ".SpatialSpinBoundaryReadout.a_periodic_bosonic_component_does_not_fix_the_fermionic_spatial_spin",
                   WITTEN + ".PeriodicIndexData.setup_iff_explicit_spatial_spin_phases_and_quantum_obligations",
                   WITTEN + ".PeriodicIndexData.finite_volume_setup_identifies_periodic_spatial_component_domains"]},
        {"id": "actual-energy-limit", "title": "Actual Large Volumes and Ground Energies",
         "question": "The same physical box must enter the calculation and the limit. Original p. 284, equation (45), gives equal length L in three spatial directions; p. 255 discusses its large-volume energetic limit. The canonical primary input uses V=L^3, a proper filter, zero SUSY origin and actual total-energy convergence to the periodic readout. The existing finite-volume setup supplies positive L and hence positive V; no second positivity assumption or independent volume function is requested. Under that setup, the matched compatibility limit is exactly equivalent to equality with this volume function and the canonical limit. Adding that equality corrects the earlier unmatched definition; equivalence with the old arbitrary readout is not claimed. Inspect the explicit eventual bounds on L^3 and epsilon bounds on total ground energy. A real unit box with a periodic constant wavefunction stays noncofinal even when its assigned label n+1 grows. Separately V=n+1 and E=1/V demonstrates positive finite energies with zero limit. Neither diagnostic is a SYM spectrum or the Appendix A theory. No energy-density identification or vacuum-vector limit is asserted.",
         "inspect": [WITTEN + ".PeriodicIndexData.CofinalPeriodicBoxGroundEnergyLimit",
                     WITTEN + ".PeriodicIndexData.CofinalNormalizedPeriodicGroundEnergyLimit",
                     WITTEN + ".PeriodicIndexData.finiteSpatialVolume",
                     WITTEN + ".PeriodicIndexData.periodicSpatialVolume",
                     WITTEN + ".PeriodicCartanGaugeReadout.spatialVolume",
                     WITTEN + ".IndexSystem.ThermodynamicCountermodels.fixedUnitBox",
                     WITTEN + ".IndexSystem.ThermodynamicCountermodels.spatialVolume",
                     WITTEN + ".IndexSystem.ThermodynamicCountermodels.energyAt",
                     WITTEN + ".IndexSystem.ThermodynamicCountermodels.finiteBrokenInfiniteRestored"],
         "roots": [WITTEN + ".PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_zero_modes_and_cofinal_energy_limit",
                   WITTEN + ".PeriodicIndexData.cofinal_periodic_energy_limit_iff_explicit_eventual_bounds",
                   WITTEN + ".PeriodicIndexData.cofinal_periodic_energy_limit_derives_the_zero_energy_limit_principle",
                   WITTEN + ".PeriodicIndexData.periodic_setup_derives_positive_box_volumes",
                   WITTEN + ".PeriodicIndexData.matched_energy_limit_iff_canonical_box_limit",
                   WITTEN + ".PeriodicIndexData.canonical_box_limit_iff_explicit_eventual_bounds",
                   WITTEN + ".IndexSystem.ThermodynamicCountermodels.the_actual_volume_family_is_positive_and_cofinal",
                   WITTEN + ".IndexSystem.ThermodynamicCountermodels.growing_labels_do_not_make_a_fixed_box_cofinal",
                   WITTEN + ".IndexSystem.ThermodynamicCountermodels.every_finite_energy_is_positive_but_the_actual_energy_limit_is_zero",
                   WITTEN + ".IndexSystem.ThermodynamicCountermodels.finite_volume_breaking_can_be_restored_at_infinite_volume"]},
        {"id": "complete-periodic-route", "title": "Compatibility With the Full Legacy Record",
         "question": "The legacy IndexSystem inherits the 26 periodic fields and stores 36 other fields plus the parent record. Its U-tower delegates to the canonical candidate domain; its bosonic zero-mode count delegates to the approximate Cartan readout; exact bosonic/fermionic zero-state counts delegate to the regulated spectrum. These domains are not equated. All inherited types and extension fields remain visible. The larger operator route still identifies any independently supplied spectrum's multiplicities with the canonical exact counts. Periodic scalar spin factors are separate from common magnetic gauge transitions. Periodic predicates, box domain, approximate Cartan-energy matching, spectral traces, mode scales, flat connections and the derived SU(N) rank delegate to PeriodicIndexData. The compatibility conclusion retains eleven argument positions. The primary derives cancellation, the bosonic mode count and U-label count rather than requesting them independently. Twisted, flux, global-symmetry, chiral-vacuum and separate convergence data remain experimental. No equality with unrestricted earlier predicates or inconsistent count records, minimal independent count or human approval is claimed.",
         "inspect": [WITTEN + ".IndexSystem.PeriodicZeroModeCalculationData",
                     WITTEN + ".IndexSystem.PeriodicZeroModeIndexEvaluation",
                     WITTEN + ".PseudoInvariantMultiplet.RealizesVConstruction",
                     WITTEN + ".PseudoInvariantMultiplet.HasSpinParity",
                     WITTEN + ".IndexSystem.PeriodicZeroEnergyLimitPrinciple"],
         "roots": [WITTEN + ".IndexSystem.no_dynamical_supersymmetry_breaking_from_zero_mode_route",
                   WITTEN + ".IndexSystem.periodic_index_calculation_from_zero_modes",
                   WITTEN + ".InvariantPairTower.common_even_parity_evaluates_the_finite_supertrace",
                   WITTEN + ".PseudoInvariantMultiplet.the_printed_v_grade_disagrees_with_spin_but_preserves_magnitude"]},
        {"id": "rank-one-projector", "title": "The Actual SU(2) Gauge Projector in the Complete Argument",
         "question": "The two fermion creation matrices and their adjoints satisfy CAR; their number operator has occupations 0,1,1,2. Simultaneous reversal of all three Cartan coordinates and both fermions, not scalar periodicity alone, is the gauge constraint. The four-state trace is zero before projection and +2 or -2 after the identity-connected Weyl constraint. An odd coordinate profile can compensate an odd fermionic sign, so gauge invariance alone does not isolate the constant bosonic zero-energy sector. The complete SU(2) route derives a nonzero index from this projector only through the explicit physical trace identification, then retains all deformation, cancellation, energy, and infinite-volume inputs. It neither realizes the full SYM Hilbert space nor proves the proper gauge measure, general SU(N) quantization, or a normalizable infinite-volume vacuum. The two Weyl characters represent unresolved alternatives, not two freely selectable physical theories.",
         "inspect": [WITTEN + ".RankOneCartan.creator", WITTEN + ".RankOneCartan.numberOperator",
                     WITTEN + ".RankOneCartan.occupation", WITTEN + ".RankOneCartan.WeylInvariantAt",
                    WITTEN + ".RankOneCartan.SourceGaugeStateAt", WITTEN + ".RankOneCartan.physicalProjector",
                     WITTEN + ".RankOneCartan.pairOperator",
                     WITTEN + ".RankOneCartan.number_is_the_actual_occupation_operator",
                     WITTEN + ".RankOneCartan.the_projector_selects_exactly_the_gauge_invariant_states"],
         "roots": [WITTEN + ".PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_rank_one_projector",
                   WITTEN + ".RankOneCartan.the_two_creators_and_adjoints_satisfy_canonical_anticommutation",
                   WITTEN + ".RankOneCartan.number_is_the_actual_occupation_operator",
                   WITTEN + ".RankOneCartan.the_projector_selects_exactly_the_gauge_invariant_states",
                   WITTEN + ".RankOneCartan.the_gauge_projected_traces_are_computed_not_assigned",
                   WITTEN + ".RankOneCartan.the_pair_is_nonzero_but_its_second_power_vanishes",
                   WITTEN + ".RankOneCartan.nonzero_components_have_zero_mixed_products",
                   WITTEN + ".RankOneCartan.every_three_creator_word_vanishes_in_the_two_mode_sector",
                   WITTEN + ".RankOneCartan.v_products_depend_on_both_spin_components",
                   WITTEN + ".RankOneCartan.the_joint_gauge_constraint_allows_odd_fermions_with_odd_coordinate_dependence"]},
        {"id": "actual-cartan-states", "title": "The General U/V States, Not Just Their Counts",
         "question": "Inspect the actual complex exterior algebra on two Pauli-spin components per Cartan direction. U is the antisymmetric spin contraction; V retains every Cartan and spin index. SourceOperatorAlgebra exposes nonzero U powers and V components, U^(r+1)=0, both mixed products zero, every spin-resolved V product equal to a separately quantified complex coefficient times U^r, and zero cubic contractions for symmetric Cartan coefficients. The coefficient may be zero: a nonzero rank-one V component has zero self-product. The general algebraic results are still explicit inputs, not proved here. The source claims these constructions exhaust the invariant states, but the cubic example alone does not prove completeness. Nonvanishing is already part of the actual algebra input, and distinct second-component scaling weights derive independence. The primary therefore requests only exact span equality with the entire Weyl-fixed space as its further classification input. This consolidation is kernel-equivalent under the actual algebra input; replacement of freely assigned legacy support labels by equations is a fidelity repair, not an equivalence with arbitrary old records. Arbitrary complex scaling is an algebraic test, not physical unitarity or a new spin observable. The induced Weyl action and exterior parity remain; V parity (-1)^r is distinct from the inconsistent printed exponent. These definitions do not establish a full SU(2) spin representation or the physical SYM Hilbert space. The typed gauge readout exposes global Gauss invariance, connected representatives and shift pullback, from which Lean derives periodicity and quantum Weyl invariance. Its linear Cartan restriction needs a separate covariance equation to obtain the joint constraint; a nonzero incompatible SU(3) profile shows why. The representatives are not a stipulated homomorphic splitting. All readout fields, proper measure, approximation validity and physical trace identification remain in review scope. Human review is pending.",
         "inspect": [WITTEN_CARTAN + ".State", WITTEN_CARTAN + ".creator", WITTEN_CARTAN + ".parity",
                     WITTEN_CARTAN + ".uOperator", WITTEN_CARTAN + ".vOperator",
                     WITTEN_CARTAN + ".SymmetricCartanCubic", WITTEN_CARTAN + ".cubicOperator",
                     WITTEN_CARTAN + ".SourceOperatorAlgebra",
                     WITTEN_CARTAN + ".IsSUCartanFrame", WITTEN_CARTAN + ".weylOneParticle",
                     WITTEN_CARTAN + ".physicalSpace", WITTEN_CARTAN + ".physicalGrading",
                     WITTEN_CARTAN + ".Coordinates", WITTEN_CARTAN + ".translatedCoordinates",
                     WITTEN_CARTAN + ".weylCoordinates", WITTEN_CARTAN + ".jointGaugeProfiles",
                     WITTEN_CARTAN + ".constantGaugeProfiles", WITTEN_CARTAN + ".constantGaugeGrading",
                     WITTEN_CARTAN + ".GaugeActionReadout",
                     WITTEN_CARTAN + ".GaugeActionReadout.GaussLawAt",
                     WITTEN_CARTAN + ".GaugeActionReadout.PeriodicShiftsAt",
                     WITTEN_CARTAN + ".GaugeActionReadout.WeylRepresentativesConnectedAt",
                     WITTEN_CARTAN + ".GaugeActionReadout.WeylCartanCovarianceAt",
                     WITTEN_CARTAN + ".SourceStateClassification",
                     WITTEN_CARTAN + ".SourceNonzeroStateClassification",
                     WITTEN_CARTAN + ".spinComponentScaling",
                     WITTEN + ".PeriodicIndexData.PhysicalCartanZeroModeTraceAt"],
         "roots": [WITTEN + ".PeriodicIndexData.actual_cartan_state_classification_derives_color_magnitude",
                   WITTEN_CARTAN + ".GaugeActionReadout.gauss_law_derives_periodic_physical_profiles",
                   WITTEN_CARTAN + ".GaugeActionReadout.gauss_law_derives_weyl_invariant_physical_states",
                   WITTEN_CARTAN + ".GaugeActionReadout.gauss_law_and_cartan_covariance_derive_the_joint_profile_constraint",
                   WITTEN + ".PeriodicIndexData.gauge_shifts_and_gauss_law_derive_periodic_cartan_profiles",
                   WITTEN + ".PeriodicIndexData.connected_weyl_representatives_and_gauss_law_derive_physical_invariance",
                   WITTEN + ".PeriodicIndexData.gauge_data_iff_the_full_source_inference_contract",
                   WITTEN + ".PeriodicIndexData.gauge_data_and_covariance_derive_joint_cartan_profiles",
                   WITTEN_CARTAN + ".ThreeColorDiagnostic.nonzero_gauss_invariant_states_do_not_supply_cartan_covariance",
                   WITTEN + ".PeriodicIndexData.physical_cartan_trace_iff_fermionic_trace_identification",
                   WITTEN_CARTAN + ".constant_profile_obeys_joint_constraint_iff",
                   WITTEN_CARTAN + ".constant_joint_grading_is_pointwise_exterior_parity",
                   WITTEN_CARTAN + ".joint_constant_profile_trace_equals_the_fermionic_trace",
                   WITTEN_CARTAN + ".the_actual_creators_obey_fermionic_statistics",
                   WITTEN_CARTAN + ".the_empty_state_has_even_exterior_parity",
                   WITTEN_CARTAN + ".u_has_even_exterior_parity",
                   WITTEN_CARTAN + ".v_has_rank_exterior_parity",
                   WITTEN_CARTAN + ".the_state_classification_constructs_an_identified_physical_basis",
                   WITTEN_CARTAN + ".the_actual_state_classification_determines_the_gauge_fixed_supertrace",
                   WITTEN_CARTAN + ".spin_component_scaling_of_actual_candidate",
                   WITTEN_CARTAN + ".actual_candidates_are_independent_iff_each_is_nonzero",
                   WITTEN_CARTAN + ".source_state_classification_iff_nonzero_candidates_and_complete_span",
                   WITTEN_CARTAN + ".source_operator_algebra_derives_candidate_nonvanishing",
                   WITTEN_CARTAN + ".source_operator_algebra_reduces_classification_to_complete_span",
                   WITTEN_CARTAN + ".a_nonzero_rank_one_v_component_can_have_zero_square",
                   WITTEN + ".PeriodicIndexData.periodic_zero_mode_data_exposes_actual_operator_products",
                   WITTEN_CARTAN + ".ThreeColorDiagnostic.counting_the_same_nonzero_gauge_singlet_twice_does_not_give_two_states",
                   WITTEN_CARTAN + ".ThreeColorDiagnostic.the_frame_spans_the_actual_real_orthonormal_traceless_cartan",
                   WITTEN_CARTAN + ".ThreeColorDiagnostic.an_actual_weyl_transposition_is_not_a_cartan_label_permutation",
                   WITTEN_CARTAN + ".ThreeColorDiagnostic.a_nonzero_one_fermion_state_is_not_a_physical_weyl_singlet"]},
        {"id": "derived-tower-readouts", "title": "Derive Readouts From the States",
         "question": "The general U-tower record stores only a length, but the periodic argument no longer stores an arbitrary tower family: its view counts Fin(rank+1) candidate labels. Physical-space dimension agrees only under complete classification; the duplicate nonzero-singlet diagnostic explains why labels alone do not suffice. Successors and creation number are derived, and the axial readout uses the source's p. 297 normalization: a creator has charge +1 and the true-invariant empty state charge zero. Nonzero U^p has exterior scaling weight 2p, matching this readout. This is an algebraic grading and a normalized candidate charge, not an exact quantum U(1) symmetry or an identification of infinite-volume chiral vacua. Complete classification supplies nonzero candidates. The exact comparison with freely reported successor, number and charge functions is bounded to represented levels and the terminal endpoint; values outside that physical domain remain unrestricted. Derived label termination does not prove U^(r+1)=0. Actual operator algebra, full classification, SYM trace identification and the disputed printed V grade remain separate inputs. Three historical stored function families and the periodic tower family have been replaced by views, but independent physical meaning and human validation remain unestablished.",
         "inspect": [WITTEN + ".InvariantPairTower",
                     WITTEN + ".InvariantPairTower.pairCreationNextLevel",
                     WITTEN + ".InvariantPairTower.fermionNumberAt",
                     WITTEN + ".InvariantPairTower.chiralChargeAt",
                     WITTEN + ".InvariantPairTower.RealizesCartanPairPowers",
                     WITTEN_CARTAN + ".numberPhase", WITTEN_CARTAN + ".HasCreationNumber",
                     WITTEN_CARTAN + ".SourceOperatorAlgebra"],
         "roots": [WITTEN + ".InvariantPairTower.realizes_pair_powers_iff_the_full_source_constraints",
                   WITTEN + ".InvariantPairTower.legacy_readouts_satisfy_the_source_iff_they_match_the_derived_readouts",
                   WITTEN + ".InvariantPairTower.classified_u_states_realize_the_derived_fermion_number",
                   WITTEN + ".InvariantPairTower.classified_u_states_realize_the_normalized_chiral_charge",
                   WITTEN_CARTAN + ".the_classified_v_states_have_creation_number_equal_to_rank",
                   WITTEN_CARTAN + ".number_phase_at_minus_one_is_exterior_parity",
                   WITTEN_CARTAN + ".the_nonzero_empty_state_rejects_a_one_fermion_readout"]},
        {"id": "quantitative-mode-reduction", "title": "Only a Bounded Cartan Window Is Low-Energy",
         "question": "Spatial momentum is 2 pi n/L; Cartan periods (2 pi/L) B give conjugate momentum L B inverse-transpose n. The entire SU(N) cocharacter lattice and a nonsingular basis are required, not a rectangular guess. The printed approximate Hamiltonian is g^2/L^3 times the conjugate-momentum square sum. With positive L and g^2, its only zero-energy Fourier label is zero and the profile is constant. Thus the bosonic mode multiplicity is derived from the same energy map, not stored separately. Approximate source and effective Cartan energy maps and their boxes must match; the full quantum spectra and individual exact zero-state counts are not identified. Original pp. 257-258 allow approximate bosonic/fermionic zero states to lift together, preserving their difference. At g^2=0, a positive box and a retained nonempty hard gap still allow two distinct zero-energy profiles, with values +1 and -1 at the selected coordinate. No finite count is inferred from Nat.card outside its finite physical domain. The positive-coupling diagnostic still shows that not every Cartan excitation is below the hard threshold. At a finite cutoff K with tolerance*K<2 pi, the displayed scale bound separates retained energies from the selected hard modes. Proper measure (p. 293 footnote), completeness, physical quantization and Born-Oppenheimer validity remain external obligations. The tolerance is our chosen budget, not a source error bar; the diagnostics are not SYM spectra.",
         "inspect": [WITTEN + ".PeriodicModes.Spectrum",
                     WITTEN + ".PeriodicModes.Spectrum.WeakAt",
                     WITTEN + ".PeriodicModes.Spectrum.HasDiscardedMomentumGap",
                     WITTEN + ".PeriodicModes.Spectrum.RealizesPrintedCartanHamiltonian",
                     WITTEN + ".PeriodicModes.Spectrum.bosonicZeroModeCount",
                     WITTEN + ".PeriodicIndexData.bosonicZeroModeGroundStateCount",
                     WITTEN + ".PeriodicModes.cartanMomentum",
                     WITTEN + ".PeriodicModes.printedCartanEnergy",
                     WITTEN + ".PeriodicModes.IsSUCartanPeriodBasis",
                     WITTEN + ".PeriodicIndexData.PhysicalCartanZeroModeTraceAt",
                     WITTEN + ".PeriodicIndexData.PeriodicLowEnergyQuantization"],
         "roots": [WITTEN + ".PeriodicIndexData.periodic_reduction_iff_explicit_mode_and_box_conditions",
                   WITTEN + ".PeriodicIndexData.periodic_reduction_separates_a_bounded_cartan_window",
                   WITTEN + ".PeriodicModes.Diagnostic.small_coupling_does_not_put_every_cartan_level_below_the_hard_threshold",
                   WITTEN + ".PeriodicModes.printed_cartan_energy_vanishes_iff_zero_wave",
                   WITTEN + ".PeriodicModes.Spectrum.the_printed_hamiltonian_has_exactly_one_bosonic_zero_mode",
                   WITTEN + ".PeriodicModes.Spectrum.the_unique_zero_fourier_mode_has_constant_profile",
                   WITTEN + ".PeriodicIndexData.periodic_reduction_derives_the_bosonic_zero_mode_count",
                   WITTEN + ".PeriodicModes.Diagnostic.positive_box_and_hard_gap_do_not_make_zero_coupling_zero_mode_unique"]},
        {"id": "geometric-flat-connection-reduction", "title": "Flat Is Not the Same as Constant",
         "question": "The reduction input is no longer an independently assignable regime flag. It quantifies over all differentiable, strictly periodic, Hermitian traceless SU(N) matrix potentials with curvature dA-i[A,A] equal to zero, and requires a differentiable, strictly periodic SU(N) gauge transformation to constant real diagonal fields. The action is fixed by D=d-iA, with coupling absorbed into A. The classical matrix size is the quantized Cartan count plus one; the source's rank identification derives equality with N. The same retained box length is used throughout. Constant diagonal fields are checked to be flat; constant noncommuting Pauli fields are periodic SU(2) fields but have nonzero curvature. No purely zero representative is required, no center-quotient group is substituted, and classical periodicity does not assert identity-connectedness or quantum theta-sector invariance. The global classification is an imported geometric calculation, not a proved construction of (75)-(77). Dimensionful constant potentials are not identified by definition with dimensionless holonomy logarithms. Removing one free predicate field does not establish a smaller independent review burden.",
         "inspect": [WITTEN + ".PeriodicIndexData.flatConnectionsAreCommutingCartanConstants",
                     WITTEN + ".PeriodicConnections.curvature",
                     WITTEN + ".PeriodicConnections.IsPeriodicSUField",
                     WITTEN + ".PeriodicConnections.IsPeriodicSUGauge",
                     WITTEN + ".PeriodicConnections.gaugeTransform",
                     WITTEN + ".PeriodicConnections.FlatConnectionsHavePeriodicCartanRepresentatives"],
         "roots": [WITTEN + ".PeriodicIndexData.classical_reduction_uses_the_quantized_source_color_count",
                   WITTEN + ".PeriodicConnections.cartan_connections_are_flat",
                   WITTEN + ".PeriodicConnections.Diagnostic.periodic_noncommuting_constants_are_not_flat"]},
        {"id": "large-field-order-control", "title": "Source Order Control Is Not Quantum Index Protection",
         "question": "The complete route now uses a selected configuration space, field-size map, source energy and parameter path instead of an assigned asymptotic-preservation flag. Inspect both endpoints, pointwise energy continuity, an unbounded nonnegative field-size domain and one finite affine source-relative bound for every point of the path and every sufficiently large field. The coefficient is dimensionless; offset and radius carry energy and field-size units. Strictly positive versus nonnegative existential witnesses are kernel-equivalent, not additional physical inputs. The source potential at normalized m=1 fails the bound from g=0 to g=1. The reverse path satisfies it, yet its computed normalizable graded kernel index changes from zero to one. This proves insufficiency of directional classical order control plus pointwise graded continuity, not independence of every input in the full SYM argument or a claim about its self-adjoint quantum spectrum. Supersymmetry and quantum-state exclusion are still schematic physical obligations on the same selected path over 0 <= t <= 1. State exclusion is required forward and on its derived t -> 1-t reversal, reflecting the original exclusion of eigenvalues appearing or disappearing. A separately chosen target-to-source path cannot substitute for that reversal. The imported index-invariance principle remains separate.",
         "inspect": [WITTEN + ".LargeFieldDeformation.Readout",
                     WITTEN + ".LargeFieldDeformation.ParameterPath",
                     WITTEN + ".LargeFieldDeformation.reversePath",
                     WITTEN + ".LargeFieldDeformation.Readout.selectedPath",
                     WITTEN + ".LargeFieldDeformation.Readout.SharedLargeFieldDomain",
                     WITTEN + ".LargeFieldDeformation.Readout.SourcePathAt",
                     WITTEN + ".LargeFieldDeformation.Readout.HasSourceLargeFieldOrderBound",
                     WITTEN + ".PeriodicIndexData.deformationHasSourceLargeFieldOrderControl",
                     WITTEN + ".PeriodicIndexData.AdmissibleDeformation",
                     WITTEN + ".DeformationCountermodels.largeFieldReadout"],
         "roots": [WITTEN + ".LargeFieldDeformation.Readout.controlled_path_iff_explicit_parameter_path_and_large_field_bound",
                   WITTEN + ".LargeFieldDeformation.Readout.source_order_bound_iff_strictly_positive_witnesses",
                   WITTEN + ".LargeFieldDeformation.reversing_a_path_twice_is_the_same_path",
                   WITTEN + ".LargeFieldDeformation.Readout.the_selected_and_reversed_paths_have_the_same_source_endpoints",
                   WITTEN + ".PeriodicIndexData.admissible_deformation_iff_explicit_large_field_path",
                   WITTEN + ".DeformationCountermodels.the_quartic_endpoint_violates_every_source_quadratic_order_bound",
                   WITTEN + ".DeformationCountermodels.source_order_control_and_pointwise_grading_do_not_protect_the_kernel_index"]},
    ], (WITTEN,), definition_contract="tests/semantic_review/CheckWittenSpectralDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckWittenZeroModeCounting.lean",
                          "tests/semantic_review/CheckWittenCountingDefinitions.lean",
                          "tests/semantic_review/CheckWittenPeriodicInterface.lean",
                          "tests/semantic_review/CheckWittenPeriodicDefinitions.lean",
                          "tests/semantic_review/CheckWittenEnergyLimitResults.lean",
                          "tests/semantic_review/CheckWittenEnergyLimitDefinitions.lean",
                          "tests/semantic_review/CheckWittenRankOneResults.lean",
                          "tests/semantic_review/CheckWittenRankOneDefinitions.lean",
                          "tests/semantic_review/CheckWittenCartanResults.lean",
                          "tests/semantic_review/CheckWittenCartanDefinitions.lean",
                          "tests/semantic_review/CheckWittenJointGaugeDefinitions.lean",
                          "tests/semantic_review/CheckWittenGaugeDefinitions.lean",
                          "tests/semantic_review/CheckWittenGaugeResults.lean",
                          "tests/semantic_review/CheckWittenGaugeRoute.lean",
                          "tests/semantic_review/CheckWittenCanonicalIndex.lean",
                          "tests/semantic_review/CheckWittenStateIndependence.lean",
                          "tests/semantic_review/CheckWittenActualOperatorResults.lean",
                          "tests/semantic_review/CheckWittenActualOperatorRoute.lean",
                          "tests/semantic_review/CheckWittenRankOneProducts.lean",
                          "tests/semantic_review/CheckWittenOperatorBoundaries.lean",
                          "tests/semantic_review/CheckWittenCartanRoute.lean",
                          "tests/semantic_review/CheckWittenActualGroundEnergy.lean",
                          "tests/semantic_review/CheckWittenActualGroundEnergyDefinitions.lean",
                          "tests/semantic_review/CheckWittenCartanTraceDefinitions.lean",
                          "tests/semantic_review/CheckWittenTowerDefinitions.lean",
                          "tests/semantic_review/CheckWittenTowerConsolidation.lean",
                          "tests/semantic_review/CheckWittenModeDefinitions.lean",
                          "tests/semantic_review/CheckWittenModeResults.lean",
                          "tests/semantic_review/CheckWittenModeReduction.lean",
                          "tests/semantic_review/CheckWittenConnectionDefinitions.lean",
                          "tests/semantic_review/CheckWittenConnectionResults.lean",
                          "tests/semantic_review/CheckWittenClassicalColorCount.lean",
                          "tests/semantic_review/CheckWittenLargeFieldDefinitions.lean",
                          "tests/semantic_review/CheckWittenLargeFieldResults.lean",
                          "tests/semantic_review/CheckWittenLargeFieldRoute.lean",
                          "tests/semantic_review/CheckWittenLargeFieldModelDefinitions.lean",
                          "tests/semantic_review/CheckWittenSpectralConsolidation.lean",
                          "tests/semantic_review/CheckWittenSpatialSpinDefinitions.lean",
                          "tests/semantic_review/CheckWittenSpatialSpinResults.lean",
                          "tests/semantic_review/CheckWittenBosonicModeResults.lean",
                          "tests/semantic_review/CheckWittenBosonicReduction.lean"),
)
BETHE = "PhysicsLogic.Papers.Bethe1949"
BETHE_INTENSITY = BETHE + ".IntensityExtraction"
BETHE_BINDING = BETHE + ".BindingSensitivity"
BETHE_FRAMEWORK = BETHE + ".EffectiveRangeFramework"
BJ_THRESHOLD = "PhysicsLogic.Papers.BlattJackson1949.ThresholdExtraction"
BETHE_RANGE_PAGE = ReviewPage(
    "BetheTripletRange.html", "From Scattering Records to Triplet Range",
    "Inspect sign selection, binding-energy kinematics, and the separate range-replacement approximation.",
    "Ideal or central-value inference, not exact knowledge from finite-error data. Diagnostic pairs are not nuclear potentials.",
    "PhysicsLogic / Bethe 1949", "../papers/Bethe1949.html",
    "Original Bethe pp. 38-41, (2), (19)-(21), (25)-(27); Blatt-Jackson p. 28, (6.5)-(6.8). The printed plus sign in (25) is preserved and tested conditionally at fixed mass and hbar, not silently corrected or treated as an author-approved erratum. No weak-range regime is asserted for the ambiguous diagnostic pair.",
    BETHE, ".", "tests/semantic_review/CheckBetheRangeIntegration.lean", BETHE,
    BETHE_INTENSITY + ".selected_intensity_and_binding_residual_control_the_inferred_range",
    [
        {"id": "processed-readout", "title": "One Physical Domain, Then a Lossy Data Operation",
         "question": "The intensity record is now literally the signed-record context processed by (cross section, amplitude) mapped to (cross section, 4 amplitude squared). Inspect the unchanged channel signs and triplet-value function, and the checked equality with Bethe's original formula. Squared-data constraints already follow from signed data. Adding the nonpositive coherent-amplitude restriction to both domains makes every value constraint equivalent; the selected record must carry that sign too. The local signed context exposes this additional physical restriction rather than treating it as a consequence of the processing function. These are ideal-value statements, not a model of either apparatus or a finite-error inference.",
         "inspect": [BETHE_INTENSITY + ".intensityRecords", BETHE_INTENSITY + ".negativeAmplitudeRecords",
                     BJ_THRESHOLD + ".records", RECORD_ACCESS + ".mapRecords"],
         "roots": [BETHE_INTENSITY + "." + name for name in (
             "processed_intensity_records_retain_the_original_physical_description",
             "intensity_constraints_were_already_supported_by_signed_records",
             "the_negative_sign_makes_signed_and_squared_constraints_equivalent")]},
        {"id": "signed-and-squared", "title": "What Information Does Squaring Lose?",
         "question": "Bethe's quantity is (3 a_t + a_s)^2; Blatt-Jackson's amplitude is (3 a_t + a_s)/2. The channel signs and the coherent-amplitude sign are different restrictions. Which are needed for both lengths to be unique?",
         "inspect": [BJ_THRESHOLD + ".Lengths", BJ_THRESHOLD + ".crossSection", BJ_THRESHOLD + ".coherentAmplitude",
                     BJ_THRESHOLD + ".PhysicalSignBranch", BETHE_INTENSITY + ".parahydrogenIntensity"],
         "roots": [BETHE_INTENSITY + ".the_squared_readout_is_four_times_the_amplitude_squared",
                   BETHE_INTENSITY + ".same_intensity_records_determine_both_lengths_with_the_coherent_sign"]},
        {"id": "missing-sign", "title": "A Decoder Does Not Establish Its Branch",
         "question": "The pairs (1,-7) and (3,-5) have identical squared records and opposite coherent signs. Both obey the channel signs. Does choosing the negative square root establish that the actual pair lies on that branch?",
         "inspect": [BETHE_INTENSITY + ".intensityRecords", BETHE_INTENSITY + ".negativeAmplitudeRecords",
                     BETHE_INTENSITY + ".negativeBranchTriplet"],
         "roots": [BETHE_INTENSITY + ".Countermodels.squared_data_do_not_determine_a_triplet_on_the_channel_sign_branch",
                   BETHE_INTENSITY + ".Countermodels.choosing_the_negative_decoder_is_not_evidence_for_the_negative_sign"]},
        {"id": "range-replacement", "title": "Which Range Is Actually Recovered?",
         "question": "The exact relation gives rho at the bound energy, not automatically the zero-energy range r0. The primary statement propagates a residual bound. A separate diagnostic retains a common positive binding momentum and two positive inferred ranges without asserting the weak-range branch.",
         "inspect": ["PhysicsLogic.Framework.NeutralBoundState.extractedRange",
                     "PhysicsLogic.Framework.NeutralBoundState.effectiveRangeResidual"],
         "roots": [BETHE_INTENSITY + ".selected_intensity_recovers_the_bound_energy_range",
                   BETHE_INTENSITY + ".Countermodels.equal_squared_data_and_binding_momentum_can_give_different_positive_ranges"]},
        {"id": "paper-specialization", "title": "Join the Records to Bethe's Radial Calculation",
         "question": "The larger scope exposes every field of the paper model. Read the length identification, negative-energy radial comparison, deuteron relation, and replacement budget separately. This is conditional on the bound-state calculation and data interpretation, not a derivation of a deuteron from the readouts.",
         "inspect": [BETHE_FRAMEWORK, BETHE_FRAMEWORK + ".BoundStateRadialComparisonAt",
                     BETHE_FRAMEWORK + ".tripletBoundStateRelationCalculatedAt"],
         "roots": [BETHE_FRAMEWORK + ".equation_nineteen_and_signed_intensity_bound_the_triplet_range_error"]},
        {"id": "fixed-energy", "title": "Keep Mass and Planck's Constant Fixed",
         "question": "The positive binding energy is minus the bound-state energy. Its product with radius squared is fixed at unchanged mass and hbar. What derivative of the radius follows when energy is multiplied by 1+x?",
         "inspect": ["PhysicsLogic.Framework.NeutralBoundState.bindingEnergy", BETHE_BINDING + ".normalizedBindingInvariant"],
         "roots": [BETHE_BINDING + ".the_same_mass_and_hbar_give_the_normalized_binding_invariant",
                   BETHE_BINDING + ".a_local_fixed_mass_binding_law_requires_negative_radius_slope"]},
        {"id": "printed-sign", "title": "Preserve the Printed Formula and Test It",
         "question": "Equation (25) prints R0(1+x/2). That profile agrees with the fixed-mass radius at x=0 but has the opposite slope. The check is first-order and conditional; it neither erases the printed plus sign nor promotes an affine uncertainty formula to an exact finite-change law.",
         "inspect": [BETHE_BINDING + ".printedRadius", BETHE_BINDING + ".kinematicRadius"],
         "roots": [BETHE_BINDING + ".the_printed_radius_does_not_preserve_the_binding_law_to_first_order",
                   BETHE_BINDING + ".the_printed_and_kinematic_radius_profiles_agree_at_baseline_but_have_opposite_slopes"]},
        {"id": "range-sensitivity", "title": "Propagate the Radius Sign into the Range",
         "question": "At fixed triplet length, R=4.332 and a_t=5.28 give opposite range sensitivities for the two radius profiles. The fixed-mass result has the same sign as (27), but its exact diagnostic value is not equated to the printed rounded coefficient 2.7. Units here are 10^-13 cm.",
         "inspect": [BETHE_BINDING + ".printedTripletRange", BETHE_BINDING + ".printedRadius", BETHE_BINDING + ".kinematicRadius"],
         "roots": [BETHE_BINDING + ".the_printed_range_formula_has_positive_binding_sensitivity",
                   BETHE_BINDING + ".the_nominal_range_response_distinguishes_the_two_radius_signs"]},
    ], (BETHE,), definition_contract="tests/semantic_review/CheckBetheRangeDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckBetheIntensityResults.lean",),
)
OBSERVER = "PhysicsLogic.Philosophy.Observer"
OBSERVER_CONTROLS = OBSERVER + ".Countermodels"
EVERETT = "PhysicsLogic.Papers.Everett1957"
EVERETT_OBSERVER = EVERETT + ".RelativeStateFramework"
ROVELLI = "PhysicsLogic.Papers.Rovelli1996"
ROVELLI_OBSERVER = ROVELLI + ".RelationalFramework"
OBSERVER_PAGE = ReviewPage(
    "PhysicalObserverRoles.html", "Physical Roles and Recorded Observations",
    "Separate an occupied physical observer role from the interaction and record that realize an observation.",
    "The finite role assignments are interface diagnostics, not physical models of machines or theories of consciousness. Everett and Rovelli retain their full paper models and explicit calculation, interpretation, and coefficient-realization premises. Rovelli's coefficient state belongs to P's description, not O's conditioned account or the later comparison reference's account. A supported relative record is not a globally selected outcome. Human semantic review remains pending.",
    "PhysicsLogic / Everett 1957 and Rovelli 1996", "../papers/Everett1957.html",
    "Original sources: Everett pp. 455 and 457 model observers within the physical theory; p. 457 uses memory-bearing machines and event-dependent state changes without requiring a separate consciousness classification. Page 458, equations (10)-(12), separates eigenstate calibration from linear evolution of superpositions. The absence of a consciousness field neither declares observers unconscious nor establishes a theory of consciousness. Rovelli 1996 v1, pp. 7-9, distinguishes O's conditioned description (1), P's unmeasured coherent description (2), and later comparison. Calibration and linearity give the diagonal coefficients in P's description. These deterministic support claims do not infer Born probabilities, collapse, or one globally selected measurement outcome; the zero-vector diagnostic is not a normalized physical preparation.",
    EVERETT, ".", "tests/semantic_review/CheckEverettObserverResults.lean",
    OBSERVER, OBSERVER + ".PhysicalObserverRoleContext.nonvacuous_physical_observer_scope_exhibits_observer", [
        {"id": "occupied-role", "title": "A Universal Law Does Not Supply an Observer",
         "question": "The selected regime contains physical systems but no occupied observer role. Which existential requirement prevents the universal physical-observer law from being accepted as a nonvacuous commitment?",
         "inspect": [OBSERVER + ".PhysicalObserverRoleContext.ObserverScopeInhabitedAt", OBSERVER_CONTROLS + ".noObserverRoles"],
         "roots": [OBSERVER_CONTROLS + ".universal_physical_observer_law_is_vacuous_without_observer_role"]},
        {"id": "consciousness-classification", "title": "A Classification That Physical Roles Do Not Use",
         "question": "Change the consciousness relation arbitrarily while retaining the physical and observer-role relations. Which four predicates stay identical? The two finite completions illustrate independence, not an empirical claim about machine consciousness.",
         "inspect": [OBSERVER + ".ObserverRoleContext.toPhysicalObserverRoleContext", OBSERVER + ".ObserverRoleContext"],
         "roots": [OBSERVER + ".physical_observer_predicates_ignore_consciousness_reclassification",
                   OBSERVER_CONTROLS + ".identical_physical_observer_roles_allow_opposite_consciousness"]},
        {"id": "produced-record", "title": "The Selected Interaction Must Produce the Accessible Record",
         "question": "Compare a realized operational role, a merely declared role, and an interaction with unrelated stored information. Check all four relations and their shared interaction, record, target, and regime arguments.",
         "inspect": [OBSERVER + ".OperationalObserverContext.OperationalObserverOfAt", OBSERVER_CONTROLS + ".operationalObserverRoles"],
         "roots": [OBSERVER_CONTROLS + ".instrument_operationally_observes_target",
                   OBSERVER_CONTROLS + ".declared_physical_observer_status_does_not_supply_operational_role",
                   OBSERVER_CONTROLS + ".interaction_and_stored_information_do_not_by_themselves_make_observation"]},
        {"id": "everett-physical-role", "title": "The Paper Adapter Requires No Consciousness Classification",
         "question": "Read the adapter as exactly the declared role and physical-system predicates. Inspect every field of the full RelativeStateFramework: removing an unused consciousness relation does not remove the explicit external-observation setup.",
         "inspect": [EVERETT_OBSERVER + ".observerRoleContext", EVERETT_OBSERVER + ".ExternalObservationProblemSetup"],
         "roots": [EVERETT_OBSERVER + ".physical_observer_role_iff_declared_role_and_physical_system",
                   EVERETT_OBSERVER + ".closed_system_setup_realizes_physical_observer_role"]},
        {"id": "everett-operational-role", "title": "Calibration, Correlation, and a Branch-Relative Record",
         "question": "Follow both the direct paper route and its shared-framework bridge. The explicit realization premise ties the actual coefficient model to the paper's post-measurement state, calibrates the map, and requires nonzero first-record amplitude. Neither realization nor interpretation follows from the name observer.",
         "inspect": [EVERETT_OBSERVER + ".toOperationalObserverContext", EVERETT_OBSERVER + ".LinearMeasurementCalculation",
                     EVERETT_OBSERVER + ".RelativeRecordInterpretation", EVERETT_OBSERVER + ".FirstCoherentRecordRealizationInputs"],
         "roots": [EVERETT_OBSERVER + ".correlated_memory_record_realizes_operational_observer_role",
                   EVERETT_OBSERVER + ".first_shared_relative_record_realizes_operational_observer_bridge",
                   EVERETT_OBSERVER + ".shared_relative_measurement_realizes_operational_observer_role"]},
        {"id": "actual-record-support", "title": "An Actual Supported Pointer Fiber",
         "question": "An operational record must now determine its correlated value in a nonempty fiber of the same coefficient model. A zero-output map cannot realize a role. Even with calibration retained, a zero input has no record: this inadmissible state tests nonvacuity separately from calibration. No collapse or probability interpretation is inferred.",
         "inspect": [EVERETT_OBSERVER + ".recordProcess", EVERETT_OBSERVER + ".toOperationalObserverContext",
                     MEASUREMENT_PROCESS + ".toCorrelationAccessContext"],
         "roots": [EVERETT_OBSERVER + ".operational_observer_exposes_a_supported_pointer_record",
                   EVERETT_OBSERVER + ".zero_output_measurement_cannot_realize_an_operational_observer",
                   EVERETT_OBSERVER + ".zero_input_preserves_calibration_but_cannot_realize_a_record"]},
        {"id": "rovelli-selected-description", "title": "Which Observer Describes the Coherent Record?",
         "question": "Trace the direct role and shared-framework bridge. The three separate premises calibrate P's map, identify P's stored coefficient state with its output, and support the selected first record. They do not equate P's description with O's conditioned account or the later comparison reference. Keep calculation and relative-record interpretation explicit.",
         "inspect": [ROVELLI_OBSERVER + ".recordProcessAt", ROVELLI_OBSERVER + ".recordProcess",
                     ROVELLI_OBSERVER + ".toOperationalObserverContext"],
         "roots": [ROVELLI_OBSERVER + ".physical_correlation_realizes_operational_observer_role",
                   ROVELLI_OBSERVER + ".first_shared_relative_record_realizes_operational_observer_bridge",
                   ROVELLI_OBSERVER + ".shared_relative_measurement_realizes_operational_observer_role"]},
        {"id": "rovelli-record-support", "title": "Support Is Physical Data, Not a Role Label",
         "question": "The selected coefficient state must support a pointer record that determines its correlated value. Zero output or zero input excludes a role even when correlation predicates are retained. Changing coefficient descriptions away from the selected observer and state leaves this role unchanged; that is locality of this specification, not a claim that observers' descriptions agree.",
         "inspect": [ROVELLI_OBSERVER + ".toOperationalObserverContext", MEASUREMENT_PROCESS + ".toCorrelationAccessContext"],
         "roots": [ROVELLI_OBSERVER + ".operational_observer_exposes_a_supported_pointer_in_the_selected_description",
                   ROVELLI_OBSERVER + ".zero_output_measurement_cannot_realize_an_operational_observer",
                   ROVELLI_OBSERVER + ".zero_input_preserves_calibration_but_cannot_realize_a_record",
                   ROVELLI_OBSERVER + ".unselected_state_coordinates_do_not_change_the_operational_role"]},
    ], (EVERETT, ROVELLI), definition_contract="tests/semantic_review/CheckObserverDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckEverettRecordDefinitions.lean",
        "tests/semantic_review/CheckRovelliObserverDefinitions.lean", "tests/semantic_review/CheckRovelliObserverResults.lean"),
    inspection_import=ROVELLI,
)
COSMIC_INFERENCE = "PhysicsLogic.Paradigm.CosmologicalInference"
COSMIC_SAMPLING = "PhysicsLogicConsumer.CosmicVariance"
COSMIC_QUANTIFIERS = COSMIC_SAMPLING + ".InferenceQuantifiers"
COSMIC_INFERENCE_PAGE = ReviewPage(
    "CosmicInferenceQuantifiers.html", "Sampling Variance and Exact Inference",
    "Distinguish a fluctuating estimator, a decoder for an unknown model, and probability-one recovery.",
    "The primary result is a conditional full-sky quadratic-estimator calculation, with Gaussian moments supplied explicitly. The finite decoding examples and scalar Gaussian obstruction are separate diagnostics, not a full-sky optimality theorem, an infinite-data limit, or a claim that inference is impossible.",
    "PhysicsLogic / Knox 1995", "../papers/Knox1995.html",
    "Original manuscript pp. 3 and 5-8 distinguish ensemble targets from one observed sky; equation (4) gives the variance of the chosen estimator. The appendix specifies its affine Gaussian-square law. A variance calculation does not by itself quantify over alternative estimators. Our two-point counterexample has unbiased raw readings and variance one, yet admits an exact decoder. The scalar Gaussian contrast uses absolute continuity to exclude one rule that is almost surely exact under two different positive variances; it does not derive the finite-multipole optimal error bound.",
    COSMIC_SAMPLING, "tests/consumer", "tests/semantic_review/CheckCosmicSamplingResults.lean",
    COSMIC_SAMPLING, COSMIC_SAMPLING + ".full_sky_gaussian_estimator_logic", [
        {"id": "fixed-estimator", "title": "Which Estimator Fails Exact Recovery?",
         "question": "Inspect the estimator stored in the context. Positive variance and physical support give different possible estimates, and rule out exact recovery by that estimator. Where would a quantifier over other decoders have to occur?",
         "inspect": [COSMIC_INFERENCE + ".EnsembleSamplingContext.SamplingVariationAt",
                     COSMIC_INFERENCE + ".EnsembleSamplingContext.RecoversEnsembleTargetFromEveryRealization",
                     COSMIC_SAMPLING + ".samplingModel"],
         "roots": [COSMIC_SAMPLING + ".noise_free_cosmic_variance_is_nonvacuous",
                   COSMIC_INFERENCE + ".sampling_variation_excludes_exact_recovery_from_every_realization"]},
        {"id": "alternative-decoder", "title": "Varying Readings Can Still Identify the Target",
         "question": "The logical example has disjoint sets of numeric readings for two targets. The separate probability model has readings 1 or 3 around target 2, and 9 or 11 around target 10. Check unbiasedness, variance one, and the same threshold decoder on observed numbers alone. No unknown model is passed to the decoder.",
         "inspect": [COSMIC_INFERENCE + ".Countermodels.separatedReadingModels",
                     COSMIC_QUANTIFIERS + ".fairMeasure", COSMIC_QUANTIFIERS + ".reading",
                     COSMIC_QUANTIFIERS + ".decode"],
         "roots": [COSMIC_INFERENCE + ".Countermodels.varying_estimates_can_admit_a_uniform_exact_decoder",
                   COSMIC_INFERENCE + ".Countermodels.separated_readings_do_not_have_cross_model_overlap",
                   COSMIC_QUANTIFIERS + ".positive_unbiased_sampling_variance_does_not_exclude_exact_decoding"]},
        {"id": "model-quantifiers", "title": "A Rule After the Model, or One Rule Before Both Models?",
         "question": "A known target can always be returned by a constant rule. That does not infer an unknown target. Compare the order of model and decoder quantifiers, then inspect the shared accessible realization and distinct-target premises that exclude a rule working for both models on every possible realization.",
         "inspect": [COSMIC_INFERENCE + ".EnsembleSamplingContext"],
         "roots": [COSMIC_INFERENCE + ".each_fixed_model_admits_a_constant_exact_rule",
                   COSMIC_INFERENCE + ".shared_realization_excludes_uniform_exact_decoder"]},
        {"id": "almost-sure-recovery", "title": "A Shared Point Is Not a Probability-One Obstruction",
         "question": "The scalar Gaussian diagnostic transfers almost-sure equalities through absolute continuity. Inspect the actual positive-variance laws and the two model-relative almost-everywhere quantifiers. The zero-power boundary has a point mass and admits a common almost-surely exact decoder with a positive-power law. Positivity is not decorative, and the obstruction is not derived from the variance of a chosen estimator.",
         "inspect": [COSMIC_QUANTIFIERS + ".positive_gaussian_laws_exclude_a_common_almost_sure_exact_decoder"],
         "roots": [COSMIC_QUANTIFIERS + ".positive_gaussian_laws_exclude_a_common_almost_sure_exact_decoder",
                   COSMIC_QUANTIFIERS + ".zero_power_boundary_allows_almost_sure_exact_decoding"]},
        {"id": "moments-versus-law", "title": "Matching Moments Does Not Identify a Gaussian Law",
         "question": "The primary theorem keeps the full Gaussian law separate from the imported moment calculation. The three-point diagnostic matches the displayed moments and squared-mode variance but has an atom, so is not Gaussian. Inspect the actual measure, not the name of a distribution.",
         "inspect": [COSMIC_SAMPLING + ".GaussianModeLaw", COSMIC_SAMPLING + ".GaussianSquaredModeMoments",
                     COSMIC_SAMPLING + ".threePointDistribution"],
         "roots": [COSMIC_SAMPLING + ".matching_moments_do_not_identify_gaussian_law"]},
    ], ("PhysicsLogic.Framework.PowerSpectrumSamplingVariance",
        "PhysicsLogic.Framework.HomogeneousCosmicExpansion"),
    definition_contract="tests/semantic_review/CheckCosmicInferenceDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckCosmicInferenceResults.lean",
                          "tests/semantic_review/CheckCosmicSamplingDefinitions.lean"),
)
IMPERMEABLE_LAYER = "PhysicsLogicConsumer.ImpermeableLayer"
BOUNDARY_FIELDS = "PhysicsLogic.Framework.BoundaryLayerFieldReduction"
BOUNDARY_FRAMEWORK = "PhysicsLogic.Framework.ThinViscousBoundaryLayerReduction"
IMPERMEABLE_LAYER_PAGE = ReviewPage(
    "ImpermeableLayerLimit.html", "Fixed Wall Data and a Singular Layer",
    "Follow exact viscous balances without confusing residual control, outer recovery, and uniform convergence.",
    "This independently constructed nondimensional periodic flow has an impermeable wall, the same oscillating wall velocity for every positive viscosity parameter, and a fluid at rest at infinity. It is not Prandtl's steady flat plate or separated wake, and not a fixed-initial-data inviscid-limit theorem. Human semantic review remains pending.",
    "PhysicsLogic / Prandtl 1904", "../papers/Prandtl1904.html",
    "Original pp. 486-487 retain the actual wall velocity, second-order viscosity, and thin-layer viscous effects; the displayed momentum equation is steady. The periodic diagnostic tests the shared unsteady field operators and explicitly fails the steady balance. Unlike the separate suction example, its normal wall velocity is identically zero and its wall forcing does not vary with epsilon. No initial profile is fixed across the family. Uniform convergence is proved away from the wall and rejected on the entire open positive half-line, not just at the boundary point.",
    IMPERMEABLE_LAYER, "tests/consumer", "tests/semantic_review/CheckImpermeableLayerResults.lean",
    IMPERMEABLE_LAYER,
    IMPERMEABLE_LAYER + ".exact_equations_and_fixed_wall_data_do_not_supply_a_uniform_outer_limit", [
        {"id": "fixed-boundary-data", "title": "An Impermeable Wall with the Same Prescribed Forcing",
         "question": "Inspect the seven actual data fields. The wall velocity is cos(t), normal velocity is zero, and outer velocity and pressure are zero for every parameter. The separate far-field limit checks the actual profile, not merely the stored outer value. The flow is periodic; no common initial profile has been asserted.",
         "inspect": [IMPERMEABLE_LAYER + ".layer", IMPERMEABLE_LAYER + ".velocity", BOUNDARY_FIELDS + ".Data"],
         "roots": [IMPERMEABLE_LAYER + ".wall_and_outer_data_are_independent_of_viscosity",
                   IMPERMEABLE_LAYER + ".the_actual_flow_is_time_periodic",
                   IMPERMEABLE_LAYER + ".the_actual_outer_boundary_condition_holds"]},
        {"id": "actual-derivatives", "title": "Actual Derivatives, Not Assigned Gradient Labels",
         "question": "The profile and its first normal derivative are explicit exponential and trigonometric functions. Check the two derivative statements and every regularity condition required by FullPlanarFlowAt. A total derivative operator alone would not certify differentiability.",
         "inspect": [IMPERMEABLE_LAYER + ".gradient", BOUNDARY_FIELDS + ".FieldRegularAt",
                     BOUNDARY_FIELDS + ".Data.RegularAt"],
         "roots": [IMPERMEABLE_LAYER + ".velocity_has_actual_normal_derivative",
                   IMPERMEABLE_LAYER + ".velocity_has_actual_second_normal_derivative"]},
        {"id": "retained-unsteady-balance", "title": "Small Viscosity Does Not Remove the Time Balance",
         "question": "The selected interior point has a genuinely nonzero viscous acceleration and zero reduced-equation residual. Deleting time acceleration produces the nonzero residual exp(-1). This is why the diagnostic cannot be substituted into Prandtl's steady equation.",
         "inspect": [BOUNDARY_FIELDS + ".Data.NonvacuousControlledReductionAt",
                     BOUNDARY_FIELDS + ".Data.retainedTangentialResidual",
                     BOUNDARY_FIELDS + ".Data.steadyTangentialResidual"],
         "roots": [IMPERMEABLE_LAYER + ".library_recognizes_actual_inner_viscous_balance",
                   IMPERMEABLE_LAYER + ".deleting_time_acceleration_breaks_the_inner_balance"]},
        {"id": "limit-domain", "title": "Pointwise Recovery and a Fixed Distance from the Wall",
         "question": "Viscosity tends to zero, and every fixed positive observation height recovers the resting outer fluid. Uniform recovery holds on heights at least a fixed positive distance from the wall. Inspect the order of the small-parameter and observation-height quantifiers in TendstoUniformlyOn.",
         "inspect": [IMPERMEABLE_LAYER + ".velocity", IMPERMEABLE_LAYER + ".layer"],
         "roots": [IMPERMEABLE_LAYER + ".viscosity_tends_to_zero",
                   IMPERMEABLE_LAYER + ".outer_velocity_is_recovered_at_each_positive_point",
                   IMPERMEABLE_LAYER + ".outer_velocity_is_recovered_uniformly_away_from_wall"]},
        {"id": "moving-interior-observation", "title": "A Moving Interior Point Keeps a Finite Signal",
         "question": "At time one and height epsilon, the velocity is exp(-1) for every positive epsilon. This point is always inside the fluid. It obstructs uniform convergence even after the wall itself is excluded from the domain.",
         "inspect": [IMPERMEABLE_LAYER + ".velocity"],
         "roots": [IMPERMEABLE_LAYER + ".a_moving_interior_point_retains_nonzero_velocity"]},
        {"id": "shear-versus-diffusion", "title": "Vanishing Wall Shear, Persistent Inner Viscous Acceleration",
         "question": "Compare viscosity times the first derivative at the wall with viscosity times the second derivative at a shrinking interior height. The first tends to zero while the second remains nonzero. These are different observables with different small-parameter scalings.",
         "inspect": [BOUNDARY_FIELDS + ".dy", BOUNDARY_FIELDS + ".dyy", IMPERMEABLE_LAYER + ".layer"],
         "roots": [IMPERMEABLE_LAYER + ".wall_shear_vanishes_while_inner_viscous_acceleration_remains"]},
    ], (BOUNDARY_FRAMEWORK,),
    definition_contract="tests/semantic_review/CheckBoundaryFieldDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckImpermeableLayerDefinitions.lean",),
)
ONSAGER = "PhysicsLogic.Papers.Onsager1931"
ONSAGER_FUNCTIONAL = ONSAGER + ".DissipationFunctional"
ONSAGER_SPATIAL = ONSAGER + ".HeatDissipationReadout"
ONSAGER_VARIATION_PAGE = ReviewPage(
    "OnsagerFixedTemperatureVariation.html", "Onsager's Fixed-Temperature Variation",
    "Inspect the physical force, the varied functional, and the restrictions that change an extremum claim.",
    "This view covers the selected heat-flow variational argument in Part I, sections 5-6. Reciprocity, constitutive physics, spatial integral representations, and Green's identity have explicit roles. It is not a derivation of microscopic reversibility, a universal maximum-entropy-production principle, or a fitted continuum crystal. Human semantic review remains pending.",
    "PhysicsLogic / Onsager 1931", "../papers/Onsager1931.html",
    "Original pp. 420-425, equations (5.1)-(6.7). Equation (5.1) uses the normalized force -grad(T)/T, while (5.9) uses grad(1/T). At fixed temperature the entropy supply is linear and the dissipation is quadratic in trial flow. The warning on p. 422 forbids using the constitutive identity as an identity in all varied flows. Strict positivity supplies uniqueness; isolation and prescribed normal-flux comparisons restrict the trial flow as well as the physical flow. The finite matrices are constructed diagnostics, not source measurements or complete continuum realizations.",
    ONSAGER, ".", "tests/semantic_review/CheckOnsagerVariationalResults.lean", ONSAGER,
    ONSAGER_FUNCTIONAL + ".Data.an_active_constitutive_flow_has_a_nonvacuous_variational_maximum", [
        {"id": "temperature-force", "title": "Which Temperature Force Is Being Used?",
         "question": "The actual derivative of inverse temperature contains T squared in the denominator. The pointwise constitutive relation is equivalent to R times the heat flux equaling -grad(T)/T. Thus the source's L = inverse(R) is not the coefficient multiplying -grad(T) without its temperature factor. The finite pairing retains the additional 1/T in the entropy dissipation.",
         "inspect": [ONSAGER_SPATIAL + ".inverseTemperatureGradientAt", ONSAGER_SPATIAL + ".PointwiseConstitutiveAt",
                     ONSAGER_FUNCTIONAL + ".Data.ofResistance"],
         "roots": [ONSAGER_SPATIAL + ".the_inverse_temperature_gradient_has_its_actual_derivative",
                   ONSAGER_SPATIAL + ".the_constitutive_relation_uses_onsagers_normalized_temperature_force",
                   ONSAGER_FUNCTIONAL + ".Data.the_finite_pairing_retains_the_resistance_and_temperature"]},
        {"id": "spatial-interpretation", "title": "From Local Heat Physics to the Functional",
         "question": "Inspect all eight spatial readout fields and the two bilinear/linear functional fields. The source's inverse-matrix relations transfer reciprocity from transport to resistance. The resistance pairing and entropy supply must have their stated spatial integral representations. The local constitutive equation then determines the force on every variation, not merely a scalar equality at the chosen flow.",
         "inspect": [ONSAGER_SPATIAL, ONSAGER_FUNCTIONAL + ".Data",
                     ONSAGER_SPATIAL + ".PairingIntegralCalculationAt", ONSAGER_SPATIAL + ".EntropyIntegralCalculationAt"],
         "roots": [ONSAGER_SPATIAL + ".inverse_reciprocal_conductivity_has_reciprocal_resistance",
                   ONSAGER_SPATIAL + ".the_actual_spatial_resistance_pairing_inherits_reciprocity",
                   ONSAGER_SPATIAL + ".the_pointwise_heat_law_identifies_the_actual_entropy_force"]},
        {"id": "what-is-varied", "title": "A Constitutive Identity Is Not an Off-Solution Identity",
         "question": "The temperature-dependent data remain fixed while the flow varies. Reciprocity and the constitutive relation give an exact quadratic variation gap. At an active constitutive flow the entropy supply equals twice the dissipation, but the equality fails at twice that flow. Inspect the quantifiers before substituting the identity.",
         "inspect": [ONSAGER_FUNCTIONAL + ".Data.functional", ONSAGER_FUNCTIONAL + ".Data.ConstitutiveAt"],
         "roots": [ONSAGER_FUNCTIONAL + ".Data.reciprocity_and_the_constitutive_equation_give_the_exact_variation_gap",
                   ONSAGER_FUNCTIONAL + ".Data.the_physical_entropy_identity_is_not_an_identity_in_varied_flow"]},
        {"id": "positivity-and-reciprocity", "title": "What Positivity Does and Does Not Establish",
         "question": "A degenerate reciprocal resistance has an active maximum that is not unique. A nonsymmetric but strictly dissipative resistance has a constitutive flow that is not a variational maximum. These actual matrices separate nonnegativity, strict positivity, and reciprocity.",
         "inspect": [ONSAGER_FUNCTIONAL + ".Countermodels.degenerate", ONSAGER_FUNCTIONAL + ".Countermodels.skew",
                     ONSAGER_FUNCTIONAL + ".Data.StrictDissipationAt", ONSAGER_FUNCTIONAL + ".Data.UniqueMaximumAt"],
         "roots": [ONSAGER_FUNCTIONAL + ".Countermodels.a_positive_dissipating_physical_flow_need_not_have_a_unique_maximum",
                   ONSAGER_FUNCTIONAL + ".Countermodels.positive_dissipation_and_a_constitutive_flow_do_not_supply_a_variational_maximum"]},
        {"id": "boundary-restrictions", "title": "The Trial Flow Must Obey the Comparison's Restrictions",
         "question": "Isolation requires zero normal flux for both flows. A stationary entropy comparison also needs the power constraint on the trial. Least dissipation compares stationary flows with the same complete normal-flux profile, not just the same net flux. Green's identity remains an explicit spatial input.",
         "inspect": [ONSAGER_SPATIAL + ".GreenEntropyBalanceAt", ONSAGER_SPATIAL + ".IsolatedAt",
                     ONSAGER_SPATIAL + ".StationaryPowerConstraintAt", ONSAGER_SPATIAL + ".PrescribedNormalFluxAt"],
         "roots": [ONSAGER_SPATIAL + ".the_isolated_variation_keeps_the_boundary_constraint",
                   ONSAGER_SPATIAL + ".stationary_power_constraints_turn_the_variational_maximum_into_an_entropy_bound",
                   ONSAGER_SPATIAL + ".prescribed_normal_flux_gives_least_dissipation_among_stationary_trials"]},
        {"id": "not-entropy-maximization", "title": "The Extremum Is Not Unconstrained Entropy Maximization",
         "question": "The coupled finite model has a genuine variational maximum. Replacing the linear entropy supply by twice the quadratic dissipation destroys that maximum, and maximizing the entropy supply alone also fails. Neither stronger claim follows from the source's result.",
         "inspect": [ONSAGER_FUNCTIONAL + ".Countermodels.reciprocal", ONSAGER_FUNCTIONAL + ".Countermodels.physical",
                     ONSAGER_FUNCTIONAL + ".Data.MaximumAt"],
         "roots": [ONSAGER_FUNCTIONAL + ".Countermodels.replacing_the_linear_entropy_supply_by_twice_dissipation_changes_the_extremum",
                   ONSAGER_FUNCTIONAL + ".Countermodels.the_variational_maximum_is_not_an_unconstrained_entropy_maximum"]},
    ], (ONSAGER,), definition_contract="tests/semantic_review/CheckOnsagerVariationalDefinitions.lean",
)
COARSE_FRAMEWORK = "PhysicsLogic.Framework.CoarseGrainedScaling"
COARSE_DATA = "PhysicsLogic.Framework.StatisticalCoarseGraining.Data"
COARSE_CONSUMER = "PhysicsLogicConsumer.CoarseGraining"
COARSE_DECIMATION = COARSE_CONSUMER + ".MarkovDecimation"
COARSE_LIMIT = COARSE_DECIMATION + ".LimitingRegime"
COARSE_REVIEW_PAGE = ReviewPage(
    "CoarseGrainingAndClosure.html", "Coarse Graining and Model Closure",
    "Inspect what exact elimination preserves, what a model ansatz adds, and which information is lost.",
    "This is an independent finite Ising-star and one-dimensional decimation test of the elimination, closure, and reexpression distinctions used in renormalization. It is not Kadanoff's critical lattice, an interacting fluid, or a refutation of controlled RG truncations. Human semantic review remains pending.",
    "PhysicsLogic / Kadanoff 1966", "../papers/Kadanoff1966.html",
    "Original Kadanoff pp. 264-265 distinguish the two-valued cell variable from the nearest-neighbor closure assumption. Forster-Nelson-Stephen pp. 736-737 distinguish elimination and rescaling, and qualify the neglect of generated higher couplings. The finite star below is a constructed diagnostic at beta = 1 and K = log(2)/2, not a numerical example from either paper. Exact marginal laws do not supply their critical scaling or truncation assumptions. The atomic information-loss result concerns deterministic recovery from the retained state, not conditional probability prediction. The finite-chain conditional reconstruction is a further diagnostic, not a formula attributed to either paper: it requires the original bond as well as the retained law. At a zero-mass conditioning event the quotient does not select a normalized law; arbitrary choices on null events are not ruled out.",
    COARSE_CONSUMER, "tests/consumer", "tests/semantic_review/CheckCoarseGrainingConsumerResults.lean",
    COARSE_CONSUMER,
    COARSE_CONSUMER + ".computed_coarse_graining_preserves_predictions_but_not_pairwise_model_closure", [
        {"id": "retained-probabilities", "title": "Which Predictions Are Preserved?",
         "question": "A probability law and a measurable retention map preserve the law of each measurable retained observable. The output normalization and pushforward identity follow from those inputs. This does not preserve every microscopic observable or impose a closed energy ansatz. The pair mean in the finite star is computed, not supplied as a field.",
         "inspect": [COARSE_DATA, COARSE_DATA + ".retainedLaw", COARSE_DATA + ".NonvacuousRetainedPredictionAt", COARSE_CONSUMER + ".reduction"],
         "roots": [COARSE_DATA + ".nonvacuous_retained_predictions_iff_normalized_measurable_projection",
                   COARSE_CONSUMER + ".the_library_retains_every_outer_observable_law",
                   COARSE_CONSUMER + ".the_library_matches_the_computed_microscopic_pair_mean"]},
        {"id": "generated-interactions", "title": "Why Pairwise Model Closure Is Additional",
         "question": "The microscopic star contains only hidden-outer pair interactions. Summing over the hidden spin produces an effective energy with a nonzero four-spin coefficient, whereas every constant-plus-field-plus-pair energy has zero coefficient. The main conclusion compares normalized measures, so an additive energy constant cannot repair the failed closure.",
         "inspect": [COARSE_CONSUMER + ".star", COARSE_CONSUMER + ".reducedEnergy", COARSE_CONSUMER + ".pairwiseEnergy",
                     COARSE_CONSUMER + ".fourSpinCoefficient", COARSE_DATA + ".ClosedInModelFamilyAt"],
         "roots": [COARSE_CONSUMER + ".the_star_energy_contains_only_hidden_outer_pair_interactions",
                   COARSE_CONSUMER + ".every_pairwise_energy_has_zero_four_spin_coefficient",
                   COARSE_CONSUMER + ".exact_reduced_energy_has_the_computed_four_spin_coefficient"]},
        {"id": "information-loss", "title": "Pointwise Versus Almost-Sure Recovery",
         "question": "Two positive-mass microscopic states have the same retained state but opposite hidden spins. No deterministic decoder recovers the spin even almost surely. Both non-null hypotheses matter: in the separate Dirac control the contradictory microscopic state is impossible, so pointwise recovery fails while almost-sure recovery succeeds.",
         "inspect": [COARSE_DATA + ".RetainedObservableAt", COARSE_CONSUMER + ".nullHiddenControl", COARSE_CONSUMER + ".spin"],
         "roots": [COARSE_DATA + ".non_null_fiber_values_obstruct_almost_sure_observable_reconstruction",
                   COARSE_CONSUMER + ".positive_probability_hidden_spins_cannot_be_reconstructed_almost_surely",
                   COARSE_CONSUMER + ".a_null_fiber_disagreement_blocks_only_pointwise_recovery"]},
        {"id": "observable-reexpression", "title": "A Coordinate Change Also Changes the Observable",
         "question": "Doubling the magnetization coordinate preserves the reexpressed observable law, using the inverse coordinate map. Applying the old square function to the doubled coordinate instead changes its expectation. Inspect the maps, not just equality of symbols.",
         "inspect": [COARSE_CONSUMER + ".doubledMagnetization", COARSE_CONSUMER + ".magnetization"],
         "roots": [COARSE_CONSUMER + ".exact_reduced_magnetization_square_mean",
                   COARSE_CONSUMER + ".preserved_reexpressed_laws_do_not_fix_unreexpressed_observable_values"]},
        {"id": "successive-elimination", "title": "Composition Uses the Transformed Domain",
         "question": "Probability-law pushforwards compose. The spin-kernel composition identity is algebraic for any real bond; a probability kernel additionally requires -1 <= bond <= 1. Each decimation changes the retained separations and bond parameter. An even separation admissible after one step need not survive the second step; the comparison requires the actual intermediate domain.",
         "inspect": [COARSE_DATA + ".followedBy", COARSE_DECIMATION + ".transition", COARSE_DECIMATION + ".blockTwo"],
         "roots": [COARSE_CONSUMER + ".two_step_reduction_preserves_the_actual_magnetization_law",
                   COARSE_DECIMATION + ".the_actual_spin_transition_is_stochastic",
                   COARSE_DECIMATION + ".the_library_composes_two_actual_Ising_decimations",
                   COARSE_DECIMATION + ".the_first_even_separation_need_not_survive_a_second_decimation"]},
        {"id": "noninvertible-flow", "title": "Equal Reduced Laws Need Not Identify the Original Coupling",
         "question": "The ferro- and antiferromagnetic chains have equal decimated transition laws and equal decimated correlations, but opposite original nearest-neighbor correlations. This is loss of microscopic information, not a failure of retained prediction matching.",
         "inspect": [COARSE_DECIMATION + ".ferromagneticPairEnergy", COARSE_DECIMATION + ".antiferromagneticPairEnergy",
                     COARSE_DECIMATION + ".correlation"],
         "roots": [COARSE_DECIMATION + ".the_two_spin_kernels_are_normalized_Ising_boltzmann_weights",
                   COARSE_DECIMATION + ".equal_decimated_Ising_laws_do_not_reconstruct_the_nearest_neighbor_correlation"]},
        {"id": "conditional-reconstruction", "title": "A Conditional Model Can Restore Joint Predictions",
         "question": "The two-step transition is the retained endpoint law. Dividing the product of the original transitions by that endpoint probability gives a normalized conditional distribution only on a supported event in a stochastic model. Combining it with the retained law restores every three-spin observable mean, including indicators of joint events. This uses the original bond. The unit-bond, opposite-endpoint control exposes the zero denominator; Lean's zero quotient is not a normalized conditional distribution.",
         "inspect": [COARSE_DECIMATION + ".transition", COARSE_DECIMATION + ".conditionalMiddleProbability"],
         "roots": [COARSE_DECIMATION + ".conditioning_on_supported_endpoints_gives_a_probability_distribution",
                   COARSE_DECIMATION + ".the_conditional_model_restores_all_three_spin_predictions",
                   COARSE_DECIMATION + ".zero_mass_endpoints_do_not_define_a_normalized_conditional_law"]},
        {"id": "conditional-information", "title": "Predicting a Hidden Spin Is Not Recovering It",
         "question": "Bonds +1/2 and -1/2 have identical retained transition laws with positive mass at every endpoint pair, but assign probabilities 9/10 and 1/10 to the middle spin being up when both endpoints are up. The retained law alone therefore does not identify the conditional model. Even with the original positive bond known, both hidden values have positive probability; no deterministic endpoint decoder recovers every supported microscopic realization. This is a statement about fixed spin observables, not the impossibility of a spin-relabeling equivalence.",
         "inspect": [COARSE_CONSUMER + ".spin", COARSE_DECIMATION + ".conditionalMiddleProbability"],
         "roots": [COARSE_DECIMATION + ".equal_decimated_laws_do_not_identify_the_conditional_model",
                   COARSE_DECIMATION + ".conditional_prediction_does_not_recover_the_actual_eliminated_spin"]},
        {"id": "uniform-decimation", "title": "A Fixed Model Is Not a Uniform Family",
         "question": "Every strict bond has explicit positive normalized Ising transition weights conditional on the source spin. The two-spin joint probability additionally includes the uniform source weight 1/2. Repeated spatial decimation makes its retained nearest-neighbor correlation tend to zero. The cutoff may depend on the bond. Fixing |bond| <= radius < 1 supplies a common error cutoff, but no common cutoff works over all strict bonds: at every step some strictly admissible model still has correlation above 1/2. This is loss of correlation at increasing original separation, not time relaxation or a finite-temperature phase transition.",
         "inspect": [COARSE_CONSUMER + ".spin", COARSE_DECIMATION + ".transition",
                     COARSE_DECIMATION + ".iteratedTransition", COARSE_DECIMATION + ".correlation",
                     COARSE_LIMIT + ".alignmentApproach"],
         "roots": [COARSE_LIMIT + ".strict_bonds_are_normalized_Ising_transition_weights",
                   COARSE_LIMIT + ".fixed_strict_bond_correlations_decay_under_decimation",
                   COARSE_LIMIT + ".a_fixed_bond_margin_supplies_a_uniform_decimation_cutoff",
                   COARSE_LIMIT + ".arbitrarily_late_decimations_can_retain_large_correlations",
                   COARSE_LIMIT + ".no_uniform_cutoff_exists_over_all_strict_bonds"]},
        {"id": "alignment-order", "title": "Two Calculated Orders, Different Answers",
         "question": "The same correlation family has decimation depth as its first coordinate and a specified approach to bond = 1 as its second. Every finite index has 0 < bond < 1. Decimation first then alignment gives zero; alignment first then decimation gives one. Both limits are proved from the spin kernel and nontrivial approach filters, not asserted as candidate values. The shared ordered-limit theorem therefore excludes a common limit. The index is not physical temperature; this independent one-dimensional diagnostic is not Kadanoff's critical scaling law.",
         "inspect": [COARSE_LIMIT + ".alignmentApproach", COARSE_LIMIT + ".limitFamily",
                     "PhysicsLogic.Paradigm.OrderedLimits.ObservableLimitFamily",
                     "PhysicsLogic.Paradigm.OrderedLimits.ObservableLimitFamily.HasFirstThenSecondLimitAt",
                     "PhysicsLogic.Paradigm.OrderedLimits.ObservableLimitFamily.CommutingLimitsAt"],
         "roots": [COARSE_LIMIT + ".alignment_approach_stays_strict_and_reaches_the_boundary",
                   COARSE_LIMIT + ".decimation_and_alignment_have_distinct_calculated_limits",
                   COARSE_LIMIT + ".the_library_excludes_interchanging_decimation_and_alignment"]},
    ], (COARSE_FRAMEWORK, "PhysicsLogic.Framework.CanonicalGibbsNormalization"),
    definition_contract="tests/semantic_review/CheckCoarseGrainingDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckCoarseGrainingConsumerDefinitions.lean",
                          "tests/semantic_review/CheckCoarseGrainingCoreResults.lean",
                          "tests/semantic_review/CheckConditionalDecimation.lean",
                          "tests/semantic_review/CheckOrderedLimitDefinitions.lean",
                          "tests/semantic_review/CheckDecimationLimits.lean"),
)
HUBBLE = "PhysicsLogic.Papers.Hubble1929"
HUBBLE_CALIBRATION = HUBBLE + ".DistanceScaleCalibration"
HUBBLE_RADIAL = HUBBLE + ".RadialVelocityReadout"
NEBULAR_DATA = "PhysicsLogic.Framework.NebularRadialData"
NEBULAR_CONSUMER = "PhysicsLogicConsumer.NebularCalibration"
CALIBRATION_EVIDENCE = NEBULAR_CONSUMER + ".EvidenceComparison"
EVIDENCE_CORE = "PhysicsLogic.Philosophy.Evidence"
HUBBLE_CALIBRATION_PAGE = ReviewPage(
    "HubbleDistanceCalibration.html", "Hubble's Distance Calibration",
    "Inspect what a radial fit determines, what a distance anchor adds, and what the source leaves open.",
    "The absolute-scale route fixes the solar solution, sample, and weights. The joint-fit extension instead keeps distances fixed while varying the solar solution and coefficient. Actual angular geometry distinguishes sufficient pairwise comparisons from a projection-correlated sample that retains ambiguity. Bounded peculiar residuals give a coefficient interval, not an exact empirical value. A further evidence diagnostic distinguishes agreement on obtained records from every possible test: the same radial data support two positive scales, an accessible but unobtained absolute-distance result does not yet discriminate them, and obtaining that result removes this particular ambiguity. The support and access relations stay fixed; only the obtained record set changes. Support here means compatibility within the stated residual tolerance or exact distance equality, not likelihood, confirmation strength, truth or posterior probability. The readout ranges, tolerance three, candidate scales one and two, and exact anchor value one are independent synthetic choices. These are diagnostics of the source equation, not a refit of the historical catalog, a Cepheid calibration, reconstruction of a least-squares procedure, or proof of cosmic expansion. None of the synthetic two- or three-object samples is Hubble's catalog. Human semantic review remains pending.",
    "PhysicsLogic / Hubble 1929", "../papers/Hubble1929.html",
    "Original p. 168 locates the absolute distance scale in the Cepheid zero point. Page 170 fits rK together with the angular solar-reflex terms; the individual and grouped solutions reuse the observations. Pages 171-172 distinguish corrected velocities from peculiar residuals. Page 173 treats the relation as a restricted first approximation and the de Sitter interpretation as possible, not established. The anchor-error inequalities below are conditional reconstructions, not quoted probable errors. Positive rescaling preserves the radial fit but need not respect the independent stellar calibration or a regrouping procedure.",
    NEBULAR_CONSUMER, "tests/consumer", "tests/semantic_review/CheckNebularCalibrationResults.lean",
    HUBBLE_CALIBRATION,
    HUBBLE_CALIBRATION + ".a_positive_recalibration_preserves_the_finite_fit_but_changes_its_coefficient", [
        {"id": "solar-correction", "title": "Corrected Velocity Is Not the Fit Residual",
         "question": "The solar-reflex contribution is subtracted from the observed velocity; the distance effect K*r is then subtracted to obtain the peculiar residual. Table 2's NGC 278 readout fixes the correction sign. Changing only the observed velocity changes the residual. Inspect the angular projection and all three velocity fields.",
         "inspect": [HUBBLE + ".SolarReflexReadout.atDirection", HUBBLE_RADIAL + ".corrected",
                     HUBBLE_RADIAL + ".peculiar", HUBBLE_RADIAL + ".EquationOfConditionAt"],
         "roots": [HUBBLE_RADIAL + ".the_fitted_residual_is_the_solar_corrected_peculiar_velocity",
                   HUBBLE + ".NebularRelationFramework.Countermodels.table_two_velocity_distance_uses_subtraction_of_the_solar_reflex",
                   NEBULAR_CONSUMER + ".shifting_only_observed_velocities_changes_the_actual_residual"]},
        {"id": "distance-scale", "title": "Identical Radial Predictions, Different Coefficient",
         "question": "Multiplying every distance by one positive scale and dividing K by that scale preserves the entire radial readout, including nonzero residuals and any fixed-weight loss. Rescaling distance alone does not. The shared library's nonvacuous comparison requires an actual object with positive original and rescaled distances.",
         "inspect": [HUBBLE_CALIBRATION + ".Data", HUBBLE_CALIBRATION + ".Data.rescaleDistance",
                     HUBBLE_CALIBRATION + ".Data.PhysicalFitOn", NEBULAR_DATA + ".NonvacuousScaleComparisonAt",
                     NEBULAR_CONSUMER + ".data", NEBULAR_CONSUMER + ".weight"],
         "roots": [NEBULAR_DATA + ".nonvacuous_scale_comparison_exhibits_an_actual_object",
                   NEBULAR_CONSUMER + ".the_library_preserves_the_loss_with_a_changed_coefficient",
                   NEBULAR_CONSUMER + ".scaling_only_distances_changes_the_actual_residual"]},
        {"id": "physical-domain", "title": "Algebraic Invariance Is Not a Physical Distance Scale",
         "question": "A negative scale preserves the product and residual identities but produces negative distances. Zero scale loses the identities as well as positivity. An empty sample cannot realize the nonvacuous comparison. None of these cases is repaired by merely naming the operation a calibration.",
         "inspect": [NEBULAR_DATA + ".PositiveFiniteDistances", NEBULAR_DATA + ".rescaleDistance"],
         "roots": [NEBULAR_CONSUMER + ".negative_scale_preserves_algebra_but_not_positive_distances",
                   NEBULAR_CONSUMER + ".zero_scale_loses_positive_distances_and_the_residual_identity",
                   NEBULAR_CONSUMER + ".an_empty_sample_cannot_supply_the_nonvacuous_comparison"]},
        {"id": "distance-anchor", "title": "An Anchor Can Fix a Scale or Only Bound It",
         "question": "An exact nonzero distance anchor fixes this common scale. If the allowed error is smaller than the anchor distance, it gives a positive scale floor and a finite coefficient-error bound with denominator distance minus error. At the boundary error equals distance, coefficients remain unbounded despite unchanged positive-distance radial fits. A smaller nonzero error can still admit two distinct coefficients.",
         "inspect": [HUBBLE_CALIBRATION + ".Data.rescaleDistance", NEBULAR_DATA + ".fixedWeightLoss"],
         "roots": [HUBBLE_CALIBRATION + ".an_exact_nonzero_distance_anchor_fixes_the_common_scale",
                   HUBBLE_CALIBRATION + ".a_subdistance_anchor_error_bounds_the_calibrated_coefficient",
                   NEBULAR_CONSUMER + ".an_unresolved_anchor_allows_unbounded_coefficients_with_the_same_loss",
                   NEBULAR_CONSUMER + ".a_small_anchor_error_admits_distinct_coefficients_with_the_same_loss"]},
        {"id": "joint-fit-geometry", "title": "Which Geometry Separates the Distance Coefficient?",
         "question": "The p. 170 equation fits K and the three solar-reflex components jointly. Opposite directions negate every solar projection, so the sum of two velocities minus their peculiar residuals determines K after division by the sum of distances. The coefficient remains identifiable when the solar solution changes, provided those two residuals are retained. A same-direction pair at distinct distances instead uses differences. Neither result determines every solar component, removes peculiar velocities, or requires an exact zero-residual fit. Inspect the angular equalities and nonzero distance denominator.",
         "inspect": [HUBBLE + ".SolarReflexReadout.atDirection", HUBBLE_CALIBRATION + ".Data.radialReadout", HUBBLE_RADIAL + ".peculiar"],
         "roots": [HUBBLE_CALIBRATION + ".an_antipodal_pair_identifies_the_coefficient_even_when_the_solar_solution_changes",
                   HUBBLE + ".SolarReflexReadout.antipodal_directions_have_opposite_solar_reflex",
                   HUBBLE_CALIBRATION + ".an_antipodal_pair_decodes_the_coefficient_after_its_residuals_are_removed",
                   HUBBLE_CALIBRATION + ".a_same_direction_pair_at_distinct_distances_decodes_the_coefficient"]},
        {"id": "joint-fit-information", "title": "Exact Distances Do Not Resolve Every Joint Fit",
         "question": "A nonempty positive-distance sample with distance proportional to one sky-direction cosine can exchange K against the corresponding solar component without changing any residual or fixed-weight loss. The explicit sample has distinct directions and distances: K changes from 500 to 600 while the distances and residuals 100 and 50 stay fixed. A separate opposite-direction sample tests nonzero residual uncertainty: velocity sums alone give 1750/3, whereas K is 500, and the error 250/3 saturates the derived residual budget. A second compatible solar/coefficient choice has K = 1750/3 and zero residuals, proving that the same observations and allowed error bounds do not identify one K. These are exact numerical controls of the stated equation, not measured probable errors or claims that the historical catalog was nonidentifiable.",
         "inspect": [HUBBLE_CALIBRATION + ".Countermodels.control", HUBBLE_CALIBRATION + ".Data.PhysicalFitOn", HUBBLE_CALIBRATION + ".Data.weightedResidualLoss"],
         "roots": [HUBBLE_CALIBRATION + ".Countermodels.distinct_directions_and_exact_distances_can_retain_a_joint_fit_ambiguity",
                   HUBBLE_CALIBRATION + ".an_exact_distance_scale_does_not_remove_a_joint_solar_coefficient_degeneracy",
                   HUBBLE_CALIBRATION + ".an_antipodal_pair_with_bounded_residuals_bounds_the_coefficient",
                   HUBBLE_CALIBRATION + ".Countermodels.nonzero_residuals_saturate_the_antipodal_coefficient_error_bound",
                   HUBBLE_CALIBRATION + ".Countermodels.bounded_antipodal_residuals_do_not_identify_an_exact_coefficient"]},
        {"id": "obtained-evidence-scope", "title": "Which Evidence Enters the Agreement Law?",
         "question": "Inspect all three independent relations: accessible, obtains, and supportsModel. Factoring shared support states accessibility and obtainment once. Its exact equivalence retains both earlier SupportsModel claims. The agreement-law equivalence also preserves the earlier meaning: only accessible obtained results constrain raw support. The full underdetermination statement requires distinct models and an actual shared supporting result; it is not an equality of predictions for every possible future experiment.",
         "inspect": [EVIDENCE_CORE + ".ModelEvidenceContext", EVIDENCE_CORE + ".ModelEvidenceContext.SharedSupportingEvidenceExistsAt",
                     EVIDENCE_CORE + ".ModelEvidenceContext.SupportAgreementLaw", EVIDENCE_CORE + ".ModelEvidenceContext.EmpiricallyUnderdetermined"],
         "roots": [EVIDENCE_CORE + ".shared_support_iff_two_obtained_supports",
                   EVIDENCE_CORE + ".support_agreement_iff_obtained_support_equivalence",
                   EVIDENCE_CORE + ".empirical_underdetermination_iff_explicit_obtained_support"]},
        {"id": "calibration-evidence", "title": "An Additional Record, Not Changed Models",
         "question": "Records carry numerical radial velocities or an absolute distance. Every positive scale supports the same observed radial records within tolerance three, because reciprocal rescaling preserves their residuals. Before the anchor is obtained, scales one and two are underdetermined by this evidence, despite a readable candidate anchor that would favor only the first. After obtaining distance one for object zero, the shared philosophy deduction excludes underdetermination of this pair. Inspect the unchanged raw support and access relations, numerical bounds and distinct coefficients seven and seven-halves. This is neither a statistical significance calculation nor a claim that two scales exhaust all alternatives.",
         "inspect": [CALIBRATION_EVIDENCE + ".Record", CALIBRATION_EVIDENCE + ".evidence", NEBULAR_CONSUMER + ".data",
                     NEBULAR_DATA + ".rescaleDistance", NEBULAR_DATA + ".residual"],
         "roots": [CALIBRATION_EVIDENCE + ".every_positive_scale_supports_the_observed_radial_records",
                   CALIBRATION_EVIDENCE + ".radial_records_underdetermine_the_two_positive_scales",
                   CALIBRATION_EVIDENCE + ".an_accessible_unobtained_anchor_is_not_discriminating_evidence",
                   CALIBRATION_EVIDENCE + ".the_obtained_distance_anchor_discriminates_the_same_models",
                   CALIBRATION_EVIDENCE + ".the_library_excludes_underdetermination_after_the_anchor_is_obtained",
                   CALIBRATION_EVIDENCE + ".changing_obtainment_preserves_support_and_access_relations"]},
        {"id": "paper-scope", "title": "The Full Paper Adapter and the Interpretation Boundary",
         "question": "The full adapter selects the paper's distances, sky directions, solar solution, and coefficient; all fields remain visible in this separate scope. The calibration identity does not determine a cosmology. The epistemic adapter preserves explicitly supplied possibility and non-establishment, without treating non-establishment as physical falsity or deriving either status from the radial fit.",
         "inspect": [HUBBLE + ".NebularRelationFramework.distanceCalibrationDataAt",
                     HUBBLE + ".NebularRelationFramework.RadialFitCalibrationDegeneracyAt",
                     HUBBLE + ".NebularRelationFramework.CosmologicalInterpretationScope"],
         "roots": [HUBBLE + ".NebularRelationFramework.positive_fitted_coefficient_retains_radial_fit_scale_degeneracy",
                   HUBBLE + ".NebularRelationFramework.de_sitter_scope_realizes_tentative_epistemic_status"]},
    ], (HUBBLE, EVIDENCE_CORE), definition_contract="tests/semantic_review/CheckHubbleCalibrationDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckHubbleCalibrationResults.lean",
                          "tests/semantic_review/CheckNebularCalibrationDefinitions.lean",
                          "tests/semantic_review/CheckHubbleJointInference.lean",
                          "tests/semantic_review/CheckEvidenceSupportDefinitions.lean",
                          "tests/semantic_review/CheckEvidenceSupportResults.lean",
                          "tests/semantic_review/CheckCalibrationEvidenceDefinitions.lean",
                          "tests/semantic_review/CheckCalibrationEvidenceResults.lean"),
    inspection_import=HUBBLE,
    display_open_namespaces=(NEBULAR_CONSUMER, CALIBRATION_EVIDENCE, EVIDENCE_CORE),
)

EQUIVALENCE = "PhysicsLogic.Paradigm.EquivalencePrinciples"
LOCAL_CONTEXT = EQUIVALENCE + ".LocalNongravitationalExperimentContext"
LOCAL_INVARIANCE = "PhysicsLogicConsumer.LocalInvariance"
LOCAL_INVARIANCE_PAGE = ReviewPage(
    "LocalInvarianceClauses.html", "Position and Laboratory Configuration",
    "Separate two invariance claims and inspect the actual comparison needed to join them.",
    "This is a diagnostic of the local nongravitational clauses, not a proof of EEP, a test of every Lorentz transformation, or a complete dynamical theory. Frame labels specify repeatable laboratory configurations using a selected comparison convention, not tangent frames canonically identified across spacetime. Readouts use a common local calibration. Neither matching nor calibration is derived by naming the data.",
    "PhysicsLogic / Local Experimental Invariance", "../papers/HughesRobinsonBeltranLopez1960.html",
    "Hughes-Robinson-Beltran-Lopez 1960, pp. 342-344, changes orientation relative to the galaxy and explicitly requires a suitable frequency reference; its finite upper bounds do not prove exact Lorentz invariance. Pound-Rebka 1960, pp. 337-341, compares radiation across a potential difference with thermal, calibration, and reversal qualifications, not identical local results in arbitrarily different frames. The scalar response and disconnected laboratory domains here are independent logical diagnostics, not either paper's measured data. They show independence of abstract clauses, not a counterexample to Schiff's conjecture under a specified dynamical theory.",
    LOCAL_INVARIANCE, "tests/consumer", "tests/semantic_review/CheckLocalInvarianceResults.lean",
    LOCAL_INVARIANCE, EQUIVALENCE + ".local_lorentz_and_position_invariance_transfer_between_available_frames", [
        {"id": "separate-variables", "title": "Hold Configuration Fixed or Hold Place Fixed",
         "question": "The position clause repeats one frame configuration at two places. The Lorentz clause compares two permitted configurations at one place. For the response 1 + a*f^2 + b*p, determine exactly which coefficient each clause forces to vanish; inspect both actual comparison scopes.",
         "inspect": [LOCAL_CONTEXT + ".LocalPositionInvariance", LOCAL_CONTEXT + ".LocalLorentzInvariance", LOCAL_INVARIANCE + ".response"],
         "roots": [LOCAL_INVARIANCE + ".lorentz_invariance_iff_no_orientation_sensitivity",
                   LOCAL_INVARIANCE + ".position_invariance_iff_no_position_sensitivity",
                   LOCAL_INVARIANCE + ".the_response_has_both_comparison_scopes",
                   LOCAL_INVARIANCE + ".both_nonvacuous_clauses_iff_both_sensitivities_vanish"]},
        {"id": "independent-clauses", "title": "Neither Clause Supplies the Other",
         "question": "Both diagnostics have available frames and locations. One retains a position-independent but orientation-dependent readout; the other does the reverse. The unequal values are 1 and 2, not labels assigned to an alleged violation.",
         "inspect": [LOCAL_INVARIANCE + ".response", LOCAL_CONTEXT + ".NonvacuousLocalPositionInvariance", LOCAL_CONTEXT + ".NonvacuousLocalLorentzInvariance"],
         "roots": [LOCAL_INVARIANCE + ".position_invariance_does_not_supply_lorentz_invariance",
                   LOCAL_INVARIANCE + ".lorentz_invariance_does_not_supply_position_invariance"]},
        {"id": "comparison-bridge", "title": "Two Invariances Still Need an Available Comparison",
         "question": "The main deduction first changes configuration at the source place, then moves that configuration. Find the bridgeFalling premise. A disconnected domain satisfies both nonvacuous clauses but has readouts 1 and 2 in incomparable laboratories. A second domain has a laboratory at every location but no configuration shared between distinct locations: the universal position law is vacuous and its nonvacuous version fails. Occupancy, a matched comparison, and global coverage are different.",
         "inspect": [LOCAL_INVARIANCE + ".disconnected", LOCAL_INVARIANCE + ".unmatched", LOCAL_CONTEXT + ".LocalPositionComparisonScope"],
         "roots": [LOCAL_INVARIANCE + ".the_library_transfers_the_calibrated_response",
                   LOCAL_INVARIANCE + ".disconnected_scopes_satisfy_both_nonvacuous_clauses",
                   LOCAL_INVARIANCE + ".scoped_invariances_do_not_compare_disconnected_laboratories",
                   LOCAL_INVARIANCE + ".occupied_locations_need_not_supply_a_matched_position_comparison"]},
    ], (EQUIVALENCE,), definition_contract="tests/semantic_review/CheckLocalInvarianceDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckLocalInvarianceConsumerDefinitions.lean",
                          "tests/semantic_review/CheckLocalInvarianceTransfer.lean"),
)

FREQUENCY_REFERENCE = "PhysicsLogicConsumer.FrequencyReference"
HUGHES = "PhysicsLogic.Papers.HughesRobinsonBeltranLopez1960"
HUGHES_FRAMEWORK = HUGHES + ".HughesFramework"
HUGHES_SPIN = HUGHES + ".RankTwoNuclearSpectrum"
FREQUENCY_REFERENCE_PAGE = ReviewPage(
    "FrequencyReferenceControl.html", "What a Frequency Ratio Can Establish",
    "Separate a null comparison, an independently known reference, and a finite physical bound.",
    "The ratio diagnostics normalize frequencies to their respective baselines, so the recorded comparison is f/r. Reference access means independently calibrated information, not the instrument's nominal label. The separate spin model uses energies divided by Planck's constant and a first-order diagonal rank-two response in the field-defined basis. It is not a complete nuclear Hamiltonian, a cesium calculation, or a conversion from line width to mass anisotropy. Its physical identification with the proton response remains an explicit premise; insensitivity is now a zero frequency response, not an arbitrary predicate.",
    "PhysicsLogic / Hughes 1960 Reference Controls", "../papers/HughesRobinsonBeltranLopez1960.html",
    "Original p. 343 requires a frequency standard without the selected anisotropy effect and uses the Atomichron with proton-resonance field stabilization in the nuclear experiment. The repaired nuclear setup now retains both reference controls without borrowing the atomic route. Common scaling and the exact product-term error bound below are our independent measurement diagnostics, not numerical claims made by the paper.",
    FREQUENCY_REFERENCE, "tests/consumer", "tests/semantic_review/CheckFrequencyReferenceResults.lean",
    FREQUENCY_REFERENCE, FREQUENCY_REFERENCE + ".finite_reference_control_bounds_every_compatible_frequency", [
        {"id": "common-variation", "title": "A Null Ratio Can Hide Arbitrarily Large Changes",
         "question": "Multiplying both positive frequencies by the same factor preserves their ratio. Does any exact ratio determine the tested frequency? Can even the null ratio 1 impose a finite upper bound without reference control? Inspect the actual positive configurations, not just a label for ambiguity.",
         "inspect": [FREQUENCY_REFERENCE + ".frequencyRecords"],
         "roots": [FREQUENCY_REFERENCE + ".a_common_scale_change_is_invisible_to_the_ratio",
                   FREQUENCY_REFERENCE + ".the_library_rejects_frequency_determination_from_a_ratio",
                   FREQUENCY_REFERENCE + ".an_exact_null_ratio_does_not_bound_the_signal"]},
        {"id": "reference-information", "title": "Exact Reference Access and Finite Allowances Differ",
         "question": "With independent reference information, multiplying the ratio by the reference recovers the frequency. With only allowances d and e, the bound is d + e + d*e. The nonzero cross term can be saturated. Neither case establishes that a real instrument has the assumed calibration.",
         "inspect": [FREQUENCY_REFERENCE + ".frequencyRecords", FREQUENCY_REFERENCE + ".boundedReferenceRecords"],
         "roots": [FREQUENCY_REFERENCE + ".the_library_recovers_frequency_with_independent_reference_access",
                   FREQUENCY_REFERENCE + ".finite_allowances_can_saturate_without_exact_stability"]},
        {"id": "source-reference-inputs", "title": "The Nuclear Route Needs Both Standards",
         "question": "Inspect the whole NuclearScanSetup and its framework fields. Both references must have zero frequency shift at every represented orientation, while magnetic stabilization is separate. The proton calculation supplies its zero response only through the explicit physical identification premise. Cesium's detailed physical realization remains open.",
         "inspect": [HUGHES_FRAMEWORK + ".NuclearScanSetup", HUGHES_FRAMEWORK + ".ReferenceInsensitiveAt"],
         "roots": [HUGHES_FRAMEWORK + ".nuclear_scan_requires_both_frequency_reference_controls"]},
        {"id": "spin-response", "title": "Spin Response Is Not Field Stabilization",
         "question": "Inspect E_m/h = w*m + q*(3*m^2 - j*(j+1)) and the adjacent signed gaps. For spin one-half the gap stays w; for spin three-halves the gaps are w-6q, w, w+6q. All three are positive exactly when 6*|q| < w. One fixed response q(c) = (3*c^2-1)/2 gives an unsplit spectrum at c = sqrt(1/3) but distinct gaps at c = 1, with admissible distinct cosines: this compares orientations within one model. Distinct calculated gaps do not guarantee resolved experimental peaks, and a common calculated gap is stronger than one observed unresolved line. These are not a nuclear mass-anisotropy calculation or the paper's galactic angles.",
         "inspect": [HUGHES_SPIN + ".levelEnergy", HUGHES_SPIN + ".adjacentFrequency",
                     HUGHES_FRAMEWORK + ".ReferenceInsensitiveAt"],
         "roots": [HUGHES_SPIN + ".spin_half_reference_gap_is_unchanged",
                   HUGHES_SPIN + ".spin_three_halves_has_three_explicit_gaps",
                   HUGHES_SPIN + ".all_three_gaps_are_positive_iff",
                   HUGHES_SPIN + ".a_single_gap_value_iff_zero_rank_two_response",
                   HUGHES_SPIN + ".nonzero_rank_two_response_separates_all_three_gaps",
                   HUGHES_SPIN + ".one_unsplit_configuration_does_not_supply_global_isotropy",
                   HUGHES_SPIN + ".rank_two_insensitivity_does_not_stabilize_the_larmor_frequency",
                   HUGHES_FRAMEWORK + ".rank_two_spin_half_response_supplies_proton_reference_control"]},
    ], (HUGHES,), definition_contract="tests/semantic_review/CheckFrequencyReferenceDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckHughesReferenceDefinitions.lean",
                          "tests/semantic_review/CheckHughesReferenceResults.lean",
                          "tests/semantic_review/CheckHughesSpinDefinitions.lean",
                          "tests/semantic_review/CheckHughesSpinResults.lean"),
    inspection_import=HUGHES,
)

WORK_TAIL = "PhysicsLogicConsumer.WorkSamplingTail"
JARZYNSKI = "PhysicsLogic.Papers.Jarzynski1997"
WORK_SAMPLING = JARZYNSKI + ".FiniteWorkSamplingPlan"
WORK_TAIL_PAGE = ReviewPage(
    "WorkSamplingTail.html", "Work Variance and Sampling Reliability",
    "An exact equilibrium identity and small work variance can coexist with a failing finite estimator.",
    "This independent two-state sudden quench uses beta = 1, with energies in k_B T units. The initial excited-state energy is log(999999); the protocol lowers it by 20. Every state retains positive canonical weight. The work variance is below 1/1000, yet for each independent sample count from 1 through 1000 the specified estimator fails with probability at least 999/1000. This is about the exponential-work estimator and the stated budget, not all estimators, impossibility at every finite count, or a contradiction of the source. No new production definitions are introduced.",
    "PhysicsLogic / Jarzynski 1997 Sampling", "../papers/Jarzynski1997.html",
    "The original author TeX, following the Gaussian cumulant discussion and in the numerical-simulation discussion, warns that rare low-work events can dominate the exponential average. It does not prove that small work variance suffices for affordable accuracy. The canonical quench below tests that tempting converse. The source interface separately retains independent repetitions, exponential rather than ordinary work moments, and the logarithmic conversion of a relative error bound. Human semantic review is pending.",
    WORK_TAIL, "tests/consumer", "tests/semantic_review/CheckWorkSamplingTailResults.lean",
    WORK_TAIL, WORK_TAIL + ".small_work_variance_and_the_exact_identity_do_not_supply_affordable_accuracy", [
        {"id": "canonical-quench", "title": "One Law, Two Different Moments",
         "question": "Read the initial and final energies and derive the work from their difference. The rare state's canonical probability is one millionth. Its work is -20, while the other state's work is zero. The small ordinary work variance and the exact exponential identity use this same law, not independently assigned averages.",
         "inspect": [WORK_TAIL + ".initial", WORK_TAIL + ".finalState", WORK_TAIL + ".work", WORK_TAIL + ".law", WORK_TAIL + ".referenceMean"],
         "roots": [WORK_TAIL + ".actual_canonical_probabilities",
                   WORK_TAIL + ".the_ordinary_work_variance_is_small",
                   WORK_TAIL + ".the_library_derives_the_exact_work_identity",
                   WORK_TAIL + ".a_millionth_of_the_initial_mass_supplies_more_than_half_the_exponential_mean"]},
        {"id": "finite-budget", "title": "The Missing Tail Is an Actual Event",
         "question": "The sampling law is the product of the canonical law, not an arbitrary confidence label. Missing the rare state has probability (999999/1000000)^n. For every 1 <= n <= 1000, that event has probability at least 999/1000 and returns free energy zero instead of a value below -log(2). Inspect both the relative exponential error and absolute free-energy error events.",
         "inspect": [WORK_TAIL + ".sampleLaw", WORK_TAIL + ".sampleMean", WORK_TAIL + ".sampleFreeEnergy", WORK_TAIL + ".failureEvent"],
         "roots": [WORK_TAIL + ".every_repetition_law_is_normalized",
                   WORK_TAIL + ".independent_repetition_computes_the_missed_event",
                   WORK_TAIL + ".missing_the_rare_state_misidentifies_free_energy"]},
        {"id": "source-sampling-scope", "title": "Consistency Is Not a Given Budget Guarantee",
         "question": "Inspect all fields of the paper-local sampling plan. The sufficient consistency theorem assumes a finite second moment of exp(-beta*W), not of W, and independent repetitions. Its first adequate count may exceed a given budget. The separate logarithmic error transfer needs a positive nonempty sample, an exact reference identity, and relative tolerance strictly between zero and one; it does not establish those inputs.",
         "inspect": [WORK_SAMPLING, WORK_SAMPLING + ".IndependentRepetitions", WORK_SAMPLING + ".ExponentialMeanConsistent"],
         "roots": [WORK_SAMPLING + ".relative_exponential_accuracy_controls_the_free_energy_error",
                   WORK_SAMPLING + ".finite_second_moment_and_independent_repetition_supply_consistency"]},
    ], (JARZYNSKI,), definition_contract="tests/semantic_review/CheckWorkSamplingTailDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckJarzynskiSamplingDefinitions.lean",
                          "tests/semantic_review/CheckJarzynskiSamplingResults.lean"),
    inspection_import=JARZYNSKI,
)

STATE_POSITIVITY = "PhysicsLogicConsumer.StatePositivity"
SHARP_MEASUREMENT = STATE_POSITIVITY + ".SharpMeasurement"
AVAILABILITY_CORE = "PhysicsLogic.Philosophy.Observability"
GROUND_SECTOR = "PhysicsLogic.Framework.QuantumGroundSector"
CORRELATION_FUNCTIONAL = GROUND_SECTOR + ".ProjectedCorrelationFunctional"
STATE_FRAMEWORK = "PhysicsLogic.Framework.SpectralGapClustering"
STATE_POSITIVITY_PAGE = ReviewPage(
    "StatePositivity.html", "Quantum State Positivity",
    "Positive probabilities and separately available measurements do not by themselves supply a joint experiment.",
    "The shared state predicate now requires each expectation of a* a to be real and nonnegative, as well as normalization at the identity. The independent algebra C x C supplies a normalized complex-linear counterexample to the old real-part-only predicate and an ordinary equal-mixture control. The repaired predicate gives real probabilities in [0,1] for every projection. Vector states, normalized finite ground averages, and nontrivial-filter weak limits retain full complex positivity. This predicate constrains the expectation, not the auxiliary ground term; it does not establish a ground-state realization, a spectral gap, or a signalling bound. A separate noncommutative qubit diagnostic uses the actual sharp Z and X yes-effects. Each effect and its complement is positive, but no four positive effects have both exact binary marginals. The shared availability sector is nonempty and all its members are available; this does not quantify over a common measurement. Availability here is ideal POVM admissibility, not laboratory implementation. Identical sharp measurements and an explicitly half-strength unsharp pair do admit joint effects. The obstruction neither forbids approximate joint measurement nor asserts a measurement-disturbance inequality.",
    "PhysicsLogic / Hastings-Koma 2006 States", "../papers/HastingsKoma2006.html",
    "Hastings-Koma's original author TeX, GSexpect and omega, defines finite ground-sector expectations by normalized traces or normalized vectors, then takes selected weak-star limits. Positivity of those constructions includes reality. Both finite diagnostics are independent, not examples attributed to that paper. Robertson's original 1929 paper, pp. 163-164, defines uncertainty through state-dependent root-mean-square deviations and bounds their product by a commutator expectation; the present exact-joint-POVM obstruction is not that variance statement or a claim about disturbance. The definitions and readable characterizations remain pending human semantic review.",
    STATE_POSITIVITY, "tests/consumer", "tests/semantic_review/CheckStatePositivityConsumerResults.lean",
    STATE_POSITIVITY, STATE_POSITIVITY + ".a_normalized_real_part_is_not_a_probability_state", [
        {"id": "false-state", "title": "The Old Predicate Admits a Complex Probability",
         "question": "Read both coefficients of the distorted functional: 1/2+i and 1/2-i. They sum to one. For every a* a the real part is nonnegative, yet the nontrivial projection (1,0) has expectation 1/2+i. No impossible premise or empty observable domain is involved.",
         "inspect": [STATE_POSITIVITY + ".Algebra", STATE_POSITIVITY + ".distorted", STATE_POSITIVITY + ".yes"],
         "roots": [STATE_POSITIVITY + ".the_distorted_functional_passes_the_old_definition",
                   STATE_POSITIVITY + ".yes_is_a_nontrivial_projection",
                   STATE_POSITIVITY + ".the_distorted_yes_probability_is_not_real",
                   STATE_POSITIVITY + ".the_repaired_definition_rejects_the_distorted_functional"]},
        {"id": "real-probabilities", "title": "A Real Interval, Not a Naming Convention",
         "question": "Inspect the full state predicate and its literal characterization, including the selected order on Complex. Positivity of p and 1-p gives a real probability between zero and one. The ordinary equal mixture satisfies the repaired predicate and the public projection theorem; neither ground-term field is used to assert physical ground-state content.",
         "inspect": [CORRELATION_FUNCTIONAL, CORRELATION_FUNCTIONAL + ".NormalizedPositiveAt", STATE_POSITIVITY + ".mixture"],
         "roots": [CORRELATION_FUNCTIONAL + ".normalized_positive_iff_real_nonnegative",
                   CORRELATION_FUNCTIONAL + ".projection_expectation_is_real_probability",
                   STATE_POSITIVITY + ".the_mixture_is_normalized_positive",
                   STATE_POSITIVITY + ".the_library_bounds_every_projection_probability"]},
        {"id": "source-constructions", "title": "Retain Reality Through States and Limits",
         "question": "The vector and normalized-trace constructions produce nonnegative complex values, not merely nonnegative real parts. In the weak-limit theorem inspect the actual filter, its NeBot instance, normalization, and positivity of every approximating functional. Convergence is an explicit input; this does not prove existence or uniqueness of a thermodynamic limit.",
         "inspect": [GROUND_SECTOR + ".vectorState", GROUND_SECTOR + ".normalizedGroundAverage", CORRELATION_FUNCTIONAL + ".WeakStarLimitAt"],
         "roots": [GROUND_SECTOR + ".vector_state_nonnegative",
                   GROUND_SECTOR + ".normalized_ground_average_nonnegative",
                   CORRELATION_FUNCTIONAL + ".weak_star_limit_preserves_normalized_positivity"]},
        {"id": "separate-not-joint", "title": "Two Available Sharp Measurements, No Exact Joint",
         "question": "Inspect the literal 2 by 2 complex matrices, positivity of each effect and its complement, and all four joint marginal equations. The selected sector contains both matrices. Nonemptiness and universal individual availability do not produce a common family of positive effects. Positivity and the sharp Z marginals force zero off-diagonal entries, contradicting the X marginal. Read the exact equivalence showing that the simplified shared availability definition retains its earlier inhabited-and-available meaning.",
         "inspect": [SHARP_MEASUREMENT + ".Effect", SHARP_MEASUREMENT + ".zYes", SHARP_MEASUREMENT + ".xYes",
                     SHARP_MEASUREMENT + ".BinaryMeasurementAt", SHARP_MEASUREMENT + ".JointMeasurementAt",
                     SHARP_MEASUREMENT + ".availability", AVAILABILITY_CORE + ".ObservableAvailabilityContext.NonvacuousAvailableSectorAt"],
         "roots": [AVAILABILITY_CORE + ".nonvacuous_availability_iff_inhabited_and_available",
                   SHARP_MEASUREMENT + ".both_effects_are_sharp",
                   SHARP_MEASUREMENT + ".both_measurements_are_individually_available",
                   SHARP_MEASUREMENT + ".individual_access_iff_two_positive_binary_measurements",
                   SHARP_MEASUREMENT + ".the_two_sharp_measurements_have_no_exact_joint",
                   SHARP_MEASUREMENT + ".individual_availability_does_not_supply_a_joint_measurement"]},
        {"id": "joint-controls", "title": "Exact Marginals Matter: Joint Controls",
         "question": "The obstruction is not a definition making every joint measurement impossible. Repeating Z admits a positive joint family. Replacing each sharp yes-effect P by P/2 + I/4 also admits explicit positive joint effects. These are different, unsharp marginals; no optimal noise threshold or laboratory realization is claimed.",
         "inspect": [SHARP_MEASUREMENT + ".JointMeasurementAt", SHARP_MEASUREMENT + ".zYes", SHARP_MEASUREMENT + ".xYes"],
         "roots": [SHARP_MEASUREMENT + ".repeating_one_sharp_measurement_admits_a_joint",
                   SHARP_MEASUREMENT + ".half_strength_unsharp_measurements_admit_a_joint"]},
    ], (STATE_FRAMEWORK, AVAILABILITY_CORE), definition_contract="tests/semantic_review/CheckStatePositivityConsumerDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckStatePositivityDefinitions.lean",
                          "tests/semantic_review/CheckStatePositivityResults.lean",
                          "tests/semantic_review/CheckAvailabilityDefinitions.lean",
                          "tests/semantic_review/CheckAvailabilityResults.lean",
                          "tests/semantic_review/CheckSharpMeasurementDefinitions.lean",
                          "tests/semantic_review/CheckSharpMeasurementResults.lean"),
    inspection_import=STATE_FRAMEWORK,
)

UNITARY_INFLUENCE = "PhysicsLogicConsumer.UnitaryInfluence"
QUANTUM_COMMUTATOR = "PhysicsLogic.Framework.QuantumCommutator"
COMMUTATOR_FRAMEWORK = "PhysicsLogic.Framework.FiniteVelocityCommutatorCone"
UNITARY_INFLUENCE_PAGE = ReviewPage(
    "UnitaryInfluence.html", "Local Operations and Measured Influence",
    "A small commutator controls a readout change; it does not make that change exactly zero.",
    "The operational comparison applies a unitary U to the initial vector, keeps the Hamiltonian and later observable fixed, and compares their actual expectations. A normalized vector supplies positivity and a contracting readout functional. An independent two-qubit model has H = |11><11|, initial state |0,+>, a first-site bit flip, and a second-site Y readout. Its expectation changes from zero to -sin(t). With unit separation and time in inverse interaction-energy units, every positive candidate velocity and tolerance admit a positive time before that candidate front arrives with a nonzero but smaller-than-tolerance readout change and commutator norm. These are vector-state expectations, not guaranteed individual outcomes or detectability at a fixed sample budget. This is not an infinite-lattice Lieb-Robinson theorem, a relativistic spacelike claim, or a protocol exploiting postselection.",
    "PhysicsLogic / Local Quantum Dynamics", "../papers/LiebRobinson1972.html",
    "Lieb-Robinson's original 1972 local-commutativity theorem and Nachtergaele-Sims v3, CAB through explicit_lr, bound operator commutators. Hastings-Koma Appendix A keeps finite-volume Heisenberg evolution and unitary norm invariance explicit. The unitary-preparation readout bound below is a checked operational consequence of that operator framework, not a quotation or a replacement for the papers' interaction estimates. The two-qubit diagnostic is independent. Human semantic review remains pending.",
    UNITARY_INFLUENCE, "tests/consumer", "tests/semantic_review/CheckUnitaryInfluenceResults.lean",
    UNITARY_INFLUENCE, UNITARY_INFLUENCE + ".small_bounds_do_not_supply_an_exact_propagation_front", [
        {"id": "operational-bound", "title": "From a Commutator to a Changed Expectation",
         "question": "Inspect the actual U* A(t) U - A(t) expression and the initial-vector update U psi. A generic bounded linear functional needs its contraction bound; a normalized vector supplies that bound by the Hilbert-space norm inequality. No assumption says that a positive numerical bound is zero.",
         "inspect": [QUANTUM_COMMUTATOR + ".commutator", QUANTUM_COMMUTATOR + ".commutatorNorm", GROUND_SECTOR + ".vectorState"],
         "roots": [QUANTUM_COMMUTATOR + ".unitary_readout_difference_norm",
                   QUANTUM_COMMUTATOR + ".commutator_bound_controls_unitary_readout",
                   GROUND_SECTOR + ".vector_state_after_unitary",
                   GROUND_SECTOR + ".normalized_vector_intervention_bound"]},
        {"id": "physical-preparation", "title": "One Preparation, Two Tensor Factors",
         "question": "Read the full matrices, vector amplitudes, and the map to Hilbert-space operators. The initial vector is normalized, the operation is unitary, and the readout is self-adjoint. The operation and readout act on different factors and commute at time zero. The displayed later evolution follows from the actual Hamiltonian exponential, not an assigned response curve.",
         "inspect": [UNITARY_INFLUENCE + ".hamiltonianMatrix", UNITARY_INFLUENCE + ".operationMatrix", UNITARY_INFLUENCE + ".readoutMatrix", UNITARY_INFLUENCE + ".inputVector", UNITARY_INFLUENCE + ".dynamics"],
         "roots": [UNITARY_INFLUENCE + ".the_initial_vector_is_normalized",
                   UNITARY_INFLUENCE + ".the_library_preserves_the_prepared_state",
                   UNITARY_INFLUENCE + ".the_readout_is_selfadjoint",
                   UNITARY_INFLUENCE + ".the_two_tensor_factors_commute",
                   UNITARY_INFLUENCE + ".the_library_excludes_an_immediate_change",
                   UNITARY_INFLUENCE + ".actual_evolution_is_diagonal_conjugation"]},
        {"id": "nonzero-tail", "title": "Arbitrarily Small Is Not Absent",
         "question": "The bit flip changes |0,+> to |1,+>; both experiments then use the same dynamics and Y readout. Continuity at the zero commutator gives an actual small-norm interval. The nonzero sine response supplies a time in that interval with velocity*time < 1. Inspect the order: for each tolerance and candidate velocity there exists a time, not one time for all tolerances.",
         "inspect": [UNITARY_INFLUENCE + ".before", UNITARY_INFLUENCE + ".after", UNITARY_INFLUENCE + ".unitaryMatrix"],
         "roots": [UNITARY_INFLUENCE + ".actual_before_and_after_expectations",
                   UNITARY_INFLUENCE + ".the_operation_flips_only_the_first_qubit",
                   UNITARY_INFLUENCE + ".the_commutator_norm_is_continuous"]},
    ], (STATE_FRAMEWORK,), definition_contract="tests/semantic_review/CheckUnitaryInfluenceDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckUnitaryReadoutDefinitions.lean",
                          "tests/semantic_review/CheckUnitaryReadoutResults.lean",
                          "tests/semantic_review/CheckUnitaryVectorReadoutResults.lean"),
    inspection_import=STATE_FRAMEWORK,
)

PLASMA_CONSUMER = "PhysicsLogicConsumer.PlasmaPhysics"
PHASE_RECOVERY = "PhysicsLogicConsumer.PhaseMixingRecovery"
KINETIC_FRAMEWORK = "PhysicsLogic.Framework.CollisionlessKineticPoisson"
KINETIC_MEANING = "PhysicsLogic.Framework.ElectrostaticKinetic"
LANDAU = "PhysicsLogic.Papers.LandauDamping1946"
LANDAU_PHASE = LANDAU + ".LateTime"
PHASE_RECOVERY_PAGE = ReviewPage(
    "PhaseMixingRecovery.html", "Phase Mixing and Recoverable Information",
    "A nearly homogeneous density can retain phases that a velocity reversal refocuses.",
    "The independent example has two equal dynamical populations of opposite charge, a positive Gaussian-modulated distribution, and zero electric potential. It solves the actual nonlinear collisionless kinetic equation and Poisson closure. Its number-density contrast decays uniformly in position, while each velocity-mode modulus persists. An ideal externally imposed reversal v -> -v leaves the instantaneous number density unchanged; subsequent forward streaming restores the initial modulation. For every positive tolerance there is a positive reversal time with smaller initial contrast but recovered contrast 1/2. The reversal is an external operation, not autonomous recurrence, a collision process, entropy production, or a nonlinear plasma-echo experiment. The example is not Landau's fixed-ion electric-field damping solution. His separate conditional source argument retains the contour asymptotics and a nonzero residue; a pole location alone does not supply persistent amplitude.",
    "PhysicsLogic / Landau 1946", "../papers/LandauDamping1946.html",
    "The original journal scan, pp. 25-29, was re-read. Equations (2)-(5) retain kinetic evolution and Poisson closure separately; p. 29 distinguishes the velocity-resolved phase exp(-iku t) from the collective potential. The neutral Gaussian solution and imposed velocity reversal are independent diagnostics, not calculations attributed to Landau. Spatial periods and the Gaussian velocity scale set the consumer's units. Human semantic review remains pending.",
    PLASMA_CONSUMER, "tests/consumer", "tests/semantic_review/CheckPhaseMixingResults.lean",
    PHASE_RECOVERY, PHASE_RECOVERY + ".arbitrarily_small_density_contrast_allows_later_exact_recovery", [
        {"id": "physical-populations", "title": "Kinetics and Poisson Closure Are Separate",
         "question": "Inspect both species, their masses and charges, the positive distribution, and the actual derivatives and velocity integrals. Equal dynamical populations cancel charge. Replacing the positive species by a fixed homogeneous ion background leaves the same free-streaming perturbation incompatible with the zero-potential Poisson equation.",
         "inspect": [PLASMA_CONSUMER + ".neutralPair", KINETIC_MEANING + ".FinitePlasma", KINETIC_MEANING + ".CollisionlessAt", PLASMA_CONSUMER + ".fixedIonProbe"],
         "roots": [PLASMA_CONSUMER + ".self_consistent_phase_mixing_is_not_microscopic_decay",
                   PLASMA_CONSUMER + ".fixed_ion_probe_fails_poisson"]},
        {"id": "actual-reversal", "title": "An Operation Followed by Forward Evolution",
         "question": "The new density is f(T, x-v*s, -v): velocity is reversed at the switch, then the same streaming law evolves forward for elapsed time s. The operation does not assert the desired recovery. The phase identity and the actual differential equations prove it, and the two-species Poisson closure remains satisfied.",
         "inspect": [PHASE_RECOVERY + ".afterVelocityReversal", PHASE_RECOVERY + ".reversedPair", KINETIC_MEANING + ".freeStreamingAmplitude"],
         "roots": [PHASE_RECOVERY + ".the_library_refocuses_the_velocity_mode",
                   PHASE_RECOVERY + ".the_operation_reverses_velocity_at_the_switch",
                   PHASE_RECOVERY + ".the_reversed_pair_is_a_self_consistent_collisionless_solution",
                   PHASE_RECOVERY + ".the_reversed_readout_is_the_actual_velocity_integral",
                   PHASE_RECOVERY + ".forward_evolution_recovers_the_complete_initial_density"]},
        {"id": "small-not-erased", "title": "Uniformly Small Contrast Is Not Erasure",
         "question": "The decaying quantity is a velocity integral, not each velocity component. The Gaussian bound is uniform in position. In the main statement the reversal time depends on the tolerance, and recovery occurs after that same positive elapsed time. No fixed recovery time is claimed for every tolerance.",
         "inspect": [PLASMA_CONSUMER + ".mode", PLASMA_CONSUMER + ".velocityProfile", PLASMA_CONSUMER + ".phaseSpaceDensity"],
         "roots": [PLASMA_CONSUMER + ".mode_velocity_integral",
                   PHASE_RECOVERY + ".number_density_contrast_has_a_uniform_gaussian_bound"]},
        {"id": "source-residue", "title": "The Original Argument Has Additional Inputs",
         "question": "Inspect the source model and both result hypotheses. Persistent velocity amplitude requires an asymptotic phase with a nonzero coefficient. A zero coefficient instead permits decay. The source result connects this coefficient to the actual marginal's uncancelled residue and separately consumes collective-field damping; the neutral diagnostic does not prove those contour estimates.",
         "inspect": [LANDAU_PHASE + ".AsymptoticPhase", LANDAU + ".PlasmaFramework.VelocityPoleAsymptoticsAt", LANDAU + ".PlasmaFramework.CollectiveFieldDistributionSeparation"],
         "roots": [LANDAU_PHASE + ".nonzero_asymptotic_coefficient_prevents_decay",
                   LANDAU_PHASE + ".zero_asymptotic_coefficient_gives_decay",
                   LANDAU + ".PlasmaFramework.collective_field_damping_coexists_with_undamped_velocity_distribution",
                   LANDAU + ".PlasmaFramework.velocity_pole_result_retains_actual_marginal_nondecay"]},
    ], (LANDAU,), definition_contract="tests/semantic_review/CheckPhaseMixingDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckKineticMeaningDefinitions.lean",
                          "tests/semantic_review/CheckStreamingReversalResults.lean",
                          "tests/semantic_review/CheckLandauPhaseDefinitions.lean",
                          "tests/semantic_review/CheckLandauPhaseResults.lean"),
    inspection_import=LANDAU,
)

LIGHT_CONE = "PhysicsLogicConsumer.LightConePropagation"
CAUSAL_LOCALITY = "PhysicsLogic.Paradigm.CausalLocality"
MINKOWSKI = "PhysicsLogic.Papers.Minkowski1908"
MINKOWSKI_CONE = MINKOWSKI + ".OriginalConeProperTimeReadout"
MINKOWSKI_COORDINATES = MINKOWSKI + ".CausalCoordinates"
LIGHT_CONE_PAGE = ReviewPage(
    "LightConePropagation.html", "Light Cones, Time Orientation, and Signals",
    "Geometry constrains a signal only when the physical signal relation obeys the cone.",
    "The independent 1+1 dimensional diagnostic uses coordinates (ct, x), in common length units. Future reach is |delta x| <= delta(ct), not merely a nonnegative squared interval. The library excludes spacelike signals under that explicit propagation bound. The paper route now requires a global chart with time and three Euclidean spatial coordinates, calibrated to its own first-frame coordinate values. Strict timelike interiors and null light-signal endpoints are distinct. Every selected direct-light signal has positive elapsed time and distance/time equal to the positive light speed. The selected boost readout separately requires an admissible subluminal boost of the same timelike event. These checks do not construct signalling devices, establish Bell factorization, or solve curved-spacetime global causality.",
    "PhysicsLogic / Minkowski 1908", "../papers/Minkowski1908.html",
    "The original German separate print, section I and section III, pp. 8-9, distinguishes the upper hyperboloid, strict timelike interiors, past and future null boundaries, and frame-dependent spacelike order. The paper's signal argument now uses an explicit coordinate interpretation for all worldpoint pairs in one selected inertial frame; signal availability implies null separation, not conversely. This is not a universal coordinate realization of every worldline, proper-time derivative, force law, or change of frame in the source model. Those remaining interpretations are separate obligations. Human semantic review remains pending.",
    LIGHT_CONE, "tests/consumer", "tests/semantic_review/CheckLightConeResults.lean",
    LIGHT_CONE, LIGHT_CONE + ".the_library_excludes_spacelike_signals_under_the_explicit_speed_bound", [
        {"id": "oriented-geometry", "title": "An Interval Does Not Choose a Time Direction",
         "question": "Inspect the actual quadratic form and boost. Nonnegative interval includes past-directed timelike separation; zero interval includes past-directed light rays. A time-reversing isometry preserves the interval. Future order requires the oriented branch, whereas a physical boost can reverse a spacelike event's time order.",
         "inspect": [LIGHT_CONE + ".interval", LIGHT_CONE + ".boost", LIGHT_CONE + ".light"],
         "roots": [LIGHT_CONE + ".future_cone_iff_time_orientation_and_interval",
                   LIGHT_CONE + ".a_nonnegative_interval_does_not_choose_the_future_cone",
                   LIGHT_CONE + ".a_null_interval_does_not_choose_the_light_signal_direction",
                   LIGHT_CONE + ".lorentz_boost_preserves_the_interval",
                   LIGHT_CONE + ".an_orthochronous_boost_preserves_future_order",
                   LIGHT_CONE + ".interval_preservation_alone_does_not_preserve_future_order",
                   LIGHT_CONE + ".a_physical_boost_reverses_spacelike_but_not_timelike_order"]},
        {"id": "physical-signals", "title": "A Signal Relation Needs Geometric Calibration",
         "question": "The light relation has actual distinct signal endpoints and an inhabited spacelike scope. Contrast this with the unrestricted-future relation: it satisfies the abstract propagation predicate at arbitrarily high speeds but violates metric causal exclusion. Renaming that relation does not turn it into a light cone.",
         "inspect": [LIGHT_CONE + ".cone", LIGHT_CONE + ".unrestrictedFuture", CAUSAL_LOCALITY + ".PropagationContext"],
         "roots": [LIGHT_CONE + ".the_light_cone_has_actual_signals_and_spacelike_pairs",
                   LIGHT_CONE + ".the_library_excludes_spacelike_light_signals",
                   LIGHT_CONE + ".relation_respecting_signals_can_have_no_finite_numerical_speed_bound",
                   LIGHT_CONE + ".the_unbounded_signal_relation_violates_metric_causal_exclusion"]},
        {"id": "same-boosted-event", "title": "Positive Time Labels Are Not a Lorentz Transformation",
         "question": "Inspect every readout field and all boost restrictions. The first timelike reading must match the selected separation, and the second must be its image under the same admissible boost used for the spacelike event. The original numerical witness satisfies the repaired contract; unrelated positive times and a superluminal parameter do not.",
         "inspect": [MINKOWSKI_CONE, MINKOWSKI_CONE + ".HasOriginalInvariantTimelikeAndReversedSpacelikeOrder"],
         "roots": [MINKOWSKI_CONE + ".original_cones_have_real_proper_time_orthogonal_acceleration_and_reversible_spacelike_order",
                   MINKOWSKI + ".Countermodels.positive_time_labels_do_not_identify_the_same_boosted_event",
                   MINKOWSKI + ".Countermodels.a_selected_spacelike_reversal_does_not_make_a_boost_admissible",
                   MINKOWSKI + ".SpacetimeContext.causal_setup_and_geometry_realize_nonvacuous_shared_signal_exclusion"]},
        {"id": "three-space-cones", "title": "Actual Three-Space Geometry and Null Propagation",
         "question": "Inspect the Euclidean three-space metric, positive light speed, and bijective chart. A timelike interior is not a null boundary. Causal reach is antisymmetric and the chart realizes actual spacelike pairs. Stationary causal signals are not direct vacuum light; a one-axis cone misses a transverse separation even though its own relational laws are nonvacuously satisfied.",
         "inspect": [MINKOWSKI_COORDINATES + ".Space", MINKOWSKI_COORDINATES + ".Calibrates",
                     MINKOWSKI_COORDINATES + ".FutureTimelike", MINKOWSKI_COORDINATES + ".FutureNull"],
         "roots": [MINKOWSKI_COORDINATES + "." + name for name in (
             "future_reach_iff_oriented_nonnegative_interval", "future_timelike_iff_oriented_positive_interval",
             "spacelike_iff_negative_interval", "future_null_iff_oriented_zero_interval",
             "calibrated_signals_cannot_cross_spacelike_separation",
             "every_calibrated_signal_has_positive_time_and_the_actual_light_speed",
             "calibrated_causal_reach_is_antisymmetric", "a_global_calibration_has_actual_spacelike_pairs",
             "ideal_geometry_has_nonvacuous_signal_exclusion", "calibrated_geometry_does_not_make_every_causal_pair_null",
             "strict_interiors_and_null_boundaries_are_jointly_realized",
             "Diagnostics.calibrated_light_geometry_does_not_supply_every_null_signal",
             "Diagnostics.causal_signal_exclusion_does_not_identify_vacuum_light",
             "Diagnostics.a_longitudinal_cone_misses_actual_transverse_separation")]},
        {"id": "source-coordinate-meaning", "title": "The Coordinates Must Describe the Source Events",
         "question": "The chart is linked to all four coordinate values in the selected first frame, not an unrelated numerical example. Inspect both newly distinct light endpoints and the unchanged timelike interior endpoints. The source geometry requires this interpretation; its signal theorem uses it. The chart is unique for these given coordinate values, not a preferred frame of nature.",
         "inspect": [MINKOWSKI + ".SpacetimeContext.SourceCoordinateCalibration",
                     MINKOWSKI + ".SpacetimeContext.HasCausalCoordinateRealization",
                     MINKOWSKI + ".SpacetimeContext.CausalGeometrySetup",
                     MINKOWSKI + ".SpacetimeContext.EstablishedCausalProperTimeGeometry"],
         "roots": [MINKOWSKI + ".SpacetimeContext." + name for name in (
             "source_coordinate_calibration_determines_the_same_first_frame_chart",
             "coordinate_realization_recovers_the_original_propagation_clauses",
             "the_source_setup_has_actual_timelike_null_and_spacelike_coordinates",
             "the_source_setup_requires_distinct_timelike_and_light_endpoints",
             "source_light_signals_have_the_actual_speed_in_the_unique_first_frame_chart")]},
    ], (MINKOWSKI,), definition_contract="tests/semantic_review/CheckLightConeDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckCausalLocalityDefinitions.lean",
                          "tests/semantic_review/CheckMinkowskiConeDefinitions.lean",
                          "tests/semantic_review/CheckMinkowskiConeResults.lean",
                          "tests/semantic_review/CheckMinkowskiCoordinateDefinitions.lean",
                          "tests/semantic_review/CheckMinkowskiCoordinateResults.lean",
                          "tests/semantic_review/CheckMinkowskiSourceCalibrationDefinitions.lean",
                          "tests/semantic_review/CheckMinkowskiSourceCalibrationResults.lean"),
    inspection_import=MINKOWSKI,
)

THERMAL_PROBE = "PhysicsLogicConsumer.ThermalProbeCompleteness"
THERMAL_FRAMEWORK = "PhysicsLogic.Framework.EquilibriumNoiseDissipation"
THERMAL_SPECTRUM = "PhysicsLogic.Framework.ThermalTransitionSpectrum"
DESCRIPTIVE_COMPLETENESS = "PhysicsLogic.Philosophy.DescriptiveCompleteness"
THERMAL_DESCRIPTION = THERMAL_PROBE + ".DescriptiveScope"
THERMAL_CROSS_PROBE = THERMAL_PROBE + ".CrossProbeScope"
THERMAL_PROBE_PAGE = ReviewPage(
    "ThermalProbeCompleteness.html", "Thermal Noise and Incomplete Probes",
    "Identical noise and response can conceal a non-Gibbs state of the same Hamiltonian.",
    "The independent four-level system has energies i log 2 and beta = hbar = 1. Two strictly positive diagonal states give identical records for one Hermitian transition probe, although the alternative is not Gibbs at any real inverse temperature. Even all three separately resolved probes miss a positive state's off-diagonal coherence: their autocorrelations and retarded commutator records match Gibbs for every time, but a cross correlation distinguishes the states and free evolution changes the coherent state. Commutation with this nondegenerate Hamiltonian removes every off-diagonal entry; normalization and all adjacent balances then determine the Gibbs density. A separate direct decoder uses calibrated noise at zero and response at pi/(2 log 2) for probes 0 and 2. These four entries determine exactly the diagonal without an assumed balance law; with commutation they identify the Gibbs matrix. Equal-time records alone fail even for stationary states. These are ideal exact records, not full quantum-state tomography, finite measured estimates, bath-induced equilibration, a continuum Fourier density, or Callen-Welton's force-noise and impedance calculation.",
    "PhysicsLogic / Callen-Welton 1951", "../papers/CallenWelton1951.html",
    "Original publisher PDF, p. 35 (2.8), pp. 36-37 (4.3)-(4.9): Boltzmann-weighted energy eigenstates are an input to the forward noise-response relation. The common transition matrix elements, sum-versus-difference, and equilibrium assumption were re-read from the original pages. The population and coherence converse tests are our diagnostics, not converses claimed by Callen and Welton. The displayed Q correlation uses the half-symmetrized convention; it is not the paper's full force-noise spectrum. Human semantic review remains pending.",
    THERMAL_PROBE, "tests/consumer", "tests/semantic_review/CheckThermalProbeResults.lean",
    THERMAL_PROBE, THERMAL_PROBE + ".the_library_excludes_thermal_certification_from_this_probe", [
        {"id": "actual-state", "title": "Actual States of One Hamiltonian",
         "question": "Inspect the four energies, both population vectors, complex density matrices, and the diagonal unitary propagator. Positivity, trace one, and stationarity are proved, not assumed by naming the records thermal. The probe is Hermitian and couples only one adjacent pair.",
         "inspect": [THERMAL_PROBE + ".Admissible", THERMAL_PROBE + ".density", THERMAL_PROBE + ".hamiltonian", THERMAL_PROBE + ".propagator", THERMAL_PROBE + ".probe"],
         "roots": [THERMAL_PROBE + ".the_two_populations_are_strictly_positive_and_normalized",
                   THERMAL_PROBE + ".admissible_populations_give_positive_unit_trace_states",
                   THERMAL_PROBE + ".every_diagonal_state_commutes_with_the_same_hamiltonian",
                   THERMAL_PROBE + ".every_diagonal_state_is_stationary",
                   THERMAL_PROBE + ".the_propagator_is_unitary",
                   THERMAL_PROBE + ".the_actual_matrix_evolution_is_the_public_energy_formula",
                   THERMAL_PROBE + ".each_probe_is_hermitian"]},
        {"id": "same-record", "title": "All Times Agree, but the States Differ",
         "question": "The matrix traces reduce to two spectral lines whose coefficients are the actual populations of the coupled levels. Both ordered traces agree for every time, hence the noise and response do too. The record-access theorem quantifies over every compatible admissible population, not just a chosen estimator. Equal upper-level populations and unequal lower-level populations rule out every Gibbs temperature for the alternative.",
         "inspect": [THERMAL_PROBE + ".ordered", THERMAL_PROBE + ".reverseOrdered", THERMAL_PROBE + ".noise", THERMAL_PROBE + ".response", THERMAL_PROBE + ".recordAccess"],
         "roots": [THERMAL_PROBE + ".the_full_ordered_correlation_is_the_two_line_sum",
                   THERMAL_PROBE + ".the_reverse_correlation_is_the_reversed_two_line_sum",
                   THERMAL_PROBE + ".the_same_probe_has_identical_noise_and_response",
                   THERMAL_PROBE + ".the_library_excludes_exact_state_recovery_from_this_probe",
                   THERMAL_PROBE + ".the_alternative_is_not_gibbs_at_any_temperature"]},
        {"id": "forward-not-converse", "title": "The Forward FDT Still Holds",
         "question": "The reference density is computed from exp(-beta E)/Z. The library derives its spectral detailed balance and fluctuation-dissipation relation; explicit matrix weights then transfer that relation to the alternative's selected probe. That transfer does not make the alternative a canonical ensemble. Inspect the ensemble and transition measures and the nonzero energy gap.",
         "inspect": [THERMAL_PROBE + ".ensemble", THERMAL_PROBE + ".thermalSlice", THERMAL_SPECTRUM + ".TransitionSlice.ThermalAt", THERMAL_PROBE + ".forwardLine", THERMAL_PROBE + ".backwardLine"],
         "roots": [THERMAL_PROBE + ".the_reference_population_is_the_actual_gibbs_density",
                   THERMAL_PROBE + ".the_library_normalizes_the_reference_law",
                   THERMAL_PROBE + ".the_reference_spectral_weights_are_the_same_matrix_transition",
                   THERMAL_PROBE + ".the_library_derives_reference_spectral_balance",
                   THERMAL_PROBE + ".the_library_derives_reference_fluctuation_dissipation",
                   THERMAL_PROBE + ".the_nonthermal_probe_obeys_the_same_spectral_fdt"]},
        {"id": "resolved-probes", "title": "Which Additional Information Suffices?",
         "question": "The next probe distinguishes the states even at zero time. For arbitrary diagonal populations, all three separately resolved adjacent balances and normalization imply the Gibbs vector. The conclusion is not inferred from an aggregated line at the common gap, a single probe, or a dynamical relaxation hypothesis.",
         "inspect": [THERMAL_PROBE + ".Balanced", THERMAL_PROBE + ".lower", THERMAL_PROBE + ".upper"],
         "roots": [THERMAL_PROBE + ".the_next_probe_distinguishes_the_actual_correlations",
                   THERMAL_PROBE + ".selected_transition_balance_does_not_establish_the_thermal_state",
                   THERMAL_PROBE + ".all_resolved_adjacent_balances_and_normalization_determine_gibbs"]},
        {"id": "hidden-coherence", "title": "All Autocorrelations Can Miss Coherence",
         "question": "The second access context allows every positive, unit-trace four-level matrix, not just diagonal populations. Its records include all three separately resolved probes. The coherent state's diagonal is exactly Gibbs, but its 0-2 entries are 1/30. Actual matrix traces show that each probe's autocorrelation sees only the two diagonal entries it couples. Positivity and trace one are checked independently of that agreement; the measurement theorem therefore excludes thermal certification even from all these records.",
         "inspect": [THERMAL_PROBE + ".coherent", THERMAL_PROBE + ".stateOrdered", THERMAL_PROBE + ".stateReverseOrdered", THERMAL_PROBE + ".fullProbeAccess"],
         "roots": [THERMAL_PROBE + ".the_library_excludes_thermal_certification_without_the_diagonal_restriction",
                   THERMAL_PROBE + ".every_state_has_the_same_two_line_diagonal_formula",
                   THERMAL_PROBE + ".the_coherent_state_has_the_same_energy_populations",
                   THERMAL_PROBE + ".the_coherent_state_is_positive_and_normalized",
                   THERMAL_PROBE + ".the_coherent_state_is_not_the_gibbs_matrix",
                   THERMAL_PROBE + ".all_resolved_autocorrelations_miss_the_coherence",
                   THERMAL_PROBE + ".all_resolved_noise_and_response_records_miss_the_coherence"]},
        {"id": "stationarity-and-cross-records", "title": "What Removes the Coherence Ambiguity?",
         "question": "One cross correlation distinguishes the coherent state from Gibbs. The state does not commute with H, and the actual unitary evolution changes it at the positive time pi/(2 log 2). Conversely, commutation with this fixed nondegenerate H eliminates every off-diagonal entry. A positive commuting state is fixed by free evolution; if its normalized populations obey all adjacent balances, it is the Gibbs matrix. This does not extend to a degenerate Hamiltonian or prove relaxation, and the one cross correlation is not a general tomography theorem.",
         "inspect": [THERMAL_PROBE + ".hamiltonian", THERMAL_PROBE + ".energy", THERMAL_PROBE + ".Balanced"],
         "roots": [THERMAL_PROBE + ".a_commuting_density_with_all_resolved_balances_is_gibbs",
                   THERMAL_PROBE + ".a_cross_correlation_detects_the_coherence",
                   THERMAL_PROBE + ".commuting_with_this_hamiltonian_eliminates_every_off_diagonal_entry",
                   THERMAL_PROBE + ".the_coherent_state_does_not_commute_with_the_hamiltonian",
                   THERMAL_PROBE + ".a_positive_commuting_state_is_its_real_diagonal",
                   THERMAL_PROBE + ".a_positive_commuting_state_is_fixed_by_free_evolution",
                   THERMAL_PROBE + ".the_coherent_state_changes_at_a_positive_time"]},
        {"id": "finite-record-decoding", "title": "What Do Four Calibrated Readings Determine?",
         "question": "For each unit-strength probe, N(0) is the sum of its two populations and R(pi/(2 log 2)) is twice upper minus lower. The explicit inverse therefore uses N/2 minus or plus R/4. Selecting probes 0 and 2 covers all four levels. Equality of those four exact record entries is equivalent to equality of the diagonal, as is equality of every recorded function. No balance, positivity, normalization, or commutation is needed for this matrix identity. By contrast, a positive stationary non-Gibbs state matches all three probes at zero time but differs at the positive response time. This is calibrated exact information, not four finite-sample measurements or tomography of coherence.",
         "inspect": [THERMAL_PROBE + ".fullProbeAccess", THERMAL_PROBE + ".probe", THERMAL_PROBE + ".lower", THERMAL_PROBE + ".upper"],
         "roots": [THERMAL_PROBE + ".two_disjoint_probes_at_two_times_determine_exactly_the_diagonal",
                   THERMAL_PROBE + ".the_selected_record_times_measure_population_sum_and_difference",
                   THERMAL_PROBE + ".each_population_pair_is_decoded_from_the_actual_records",
                   THERMAL_PROBE + ".complete_probe_records_agree_exactly_when_the_diagonals_agree",
                   THERMAL_PROBE + ".equal_time_records_do_not_determine_even_stationary_populations"]},
        {"id": "conditional-record-certification", "title": "From Records to a Conditional State Claim",
         "question": "The existing measurement layer certifies the diagonal on the entire nonempty set of positive unit-trace matrices compatible with a realized record. Its implication rule then certifies: if a compatible state commutes with this H, it is Gibbs. It does not certify that the state commutes. Separately, the four-entry theorem needs only commutation: exact calibrated Gibbs readings already fix normalization and positivity through equality to the reference matrix. Inspect this route beside the older balance-based route and the hidden-coherence counterexample; it adds no new physical definitions.",
         "inspect": [THERMAL_PROBE + ".fullProbeAccess", THERMAL_PROBE + ".hamiltonian", THERMAL_PROBE + ".density",
                     "PhysicsLogic.Philosophy.Measurement.RecordAccessContext.RecordConstrainsValueAt"],
         "roots": [THERMAL_PROBE + ".the_library_certifies_gibbs_conditionally_on_commutation",
                   THERMAL_PROBE + ".the_library_cannot_certify_commutation_from_gibbs_records",
                   THERMAL_PROBE + ".the_library_certifies_exactly_the_observed_energy_populations",
                   THERMAL_PROBE + ".commuting_states_with_the_same_diagonal_are_equal",
                   THERMAL_PROBE + ".a_commuting_state_is_gibbs_exactly_when_the_four_readings_match"]},
        {"id": "descriptive-scope", "title": "Complete for Which Physical Content?",
         "question": "The shared completeness context now has a literal interpretation: elements are selected density-matrix entries in this fixed energy basis, and a record represents an entry only when its nonempty set of compatible positive, unit-trace matrices agrees on that entry. Read the full equivalence, including admissibility of the reference matrix and the nonempty selection. All diagonal entries are recovered, whereas the same Gibbs record omits the 0-2 coherence. Completeness in the population scope is not completeness of the full state. An empty entry scope is neither substantively complete nor witnessed incomplete, even though this record has a physical realization. This is informational completeness of the chosen description, not an EPR reality criterion, an ontic completion of quantum mechanics, or a claim that a complex coherence is an individual measurement outcome. No converse completeness claim is attributed to Callen and Welton.",
         "inspect": [THERMAL_PROBE + ".entryDescription", DESCRIPTIVE_COMPLETENESS + ".CompletenessContext",
                     DESCRIPTIVE_COMPLETENESS + ".CompletenessContext.CompleteAt",
                     DESCRIPTIVE_COMPLETENESS + ".CompletenessContext.IncompleteAt"],
         "roots": [THERMAL_DESCRIPTION + ".completeness_iff_nonempty_entry_scope_and_recovery",
                   THERMAL_DESCRIPTION + ".all_energy_populations_are_descriptively_complete",
                   THERMAL_DESCRIPTION + ".the_same_record_is_complete_for_populations_but_omits_coherence",
                   THERMAL_DESCRIPTION + ".empty_entry_scope_is_neither_complete_nor_incomplete",
                   DESCRIPTIVE_COMPLETENESS + ".not_complete_iff_empty_or_omitted"]},
        {"id": "cross-record-scope", "title": "What Do All Cross-Correlations Recover?",
         "question": "The ordered records are Tr(rho Q_a Q_b(t)) for all nine ordered pairs of the same three adjacent probes, referenced to the preparation at zero. Their equality is equivalent to equality of exactly the same-parity matrix entries: the 0-2 and 1-3 blocks, including the populations. They retain strictly more information than the autocorrelations. Kubo 1957, original p. 578, equation (4.4) and the following paragraph distinguish operator correlations from sequential observed outcomes. These uncentered exact complex records are an independent diagnostic, not a stationary response formula, outcome probabilities, or a tomography theorem from that paper.",
         "inspect": [THERMAL_CROSS_PROBE + ".records", THERMAL_PROBE + ".probe", THERMAL_PROBE + ".evolved"],
         "roots": [THERMAL_CROSS_PROBE + ".complete_cross_records_agree_exactly_on_even_separation_entries",
                   THERMAL_CROSS_PROBE + ".cross_records_retain_more_information_than_all_autocorrelations"]},
        {"id": "conditional-coherent-recovery", "title": "Conditional Recovery Need Not Assume Stationarity",
         "question": "The measurement contract retains positivity, trace one, a realized record, and every compatible alternative. If both compared states have no cross-parity entries, the cross records determine their entire matrices. This restriction is weaker than diagonality or commutation with H: the original positive 0-2 coherent state is recovered within this family although its actual unitary evolution changes it. The records do not themselves certify the absence of cross-parity coherence, and no physical superselection rule is inferred.",
         "inspect": [THERMAL_CROSS_PROBE + ".access", THERMAL_PROBE + ".coherent",
                     "PhysicsLogic.Philosophy.Measurement.RecordAccessContext.RecordConstrainsValueAt"],
         "roots": [THERMAL_CROSS_PROBE + ".the_library_certifies_the_actual_even_separation_entries",
                   THERMAL_CROSS_PROBE + ".absence_of_cross_parity_coherence_makes_the_record_complete",
                   THERMAL_CROSS_PROBE + ".the_conditional_recovery_includes_an_actual_nonstationary_state"]},
        {"id": "cross-record-obstruction", "title": "All These Cross Records Still Miss a Physical Alternative",
         "question": "The new state adds 0-3 and 3-0 entries of 1/60 to the Gibbs diagonal. Positivity and trace one are proved. All cross records agree with Gibbs, and every adjacent probe has zero mean at every time, so subtracting those means does not resolve the ambiguity. A different Hermitian 0-3 probe has mean 1/30 instead of zero. The shared measurement theorem rejects every proposed exact state decoder from the original cross records. This is missing accessible information, not a claim that the coherence is physically meaningless.",
         "inspect": [THERMAL_CROSS_PROBE + ".hidden", THERMAL_CROSS_PROBE + ".outerProbe",
                     THERMAL_CROSS_PROBE + ".access", THERMAL_CROSS_PROBE + ".records"],
         "roots": [THERMAL_CROSS_PROBE + ".the_hidden_coherence_is_positive_and_normalized",
                   THERMAL_CROSS_PROBE + ".all_cross_records_still_miss_a_positive_nongibbs_coherence",
                   THERMAL_CROSS_PROBE + ".the_missing_coherence_has_an_independent_hermitian_readout",
                   THERMAL_CROSS_PROBE + ".the_library_rejects_full_state_recovery_from_all_cross_records"]},
    ], (THERMAL_FRAMEWORK, "PhysicsLogic.Philosophy.Measurement", DESCRIPTIVE_COMPLETENESS),
    definition_contract="tests/semantic_review/CheckThermalProbeDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckThermalCoherence.lean",
                          "tests/semantic_review/CheckThermalRecordInference.lean",
                          "tests/semantic_review/CheckDescriptiveCompletenessDefinitions.lean",
                          "tests/semantic_review/CheckDescriptiveCompletenessResults.lean",
                          "tests/semantic_review/CheckThermalDescriptionDefinitions.lean",
                          "tests/semantic_review/CheckThermalDescriptionResults.lean",
                          "tests/semantic_review/CheckThermalCrossProbeDefinitions.lean",
                          "tests/semantic_review/CheckThermalCrossProbeResults.lean"),
    inspection_import=THERMAL_FRAMEWORK,
)

THERMAL_CALIBRATION = THERMAL_PROBE + ".Calibration"
THERMAL_CALIBRATION_PAGE = ReviewPage(
    "ThermalProbeCalibration.html", "Thermal Inference and Relative Calibration",
    "Common gain uncertainty cancels; independent detector and drive uncertainty can conceal a different state.",
    "This four-level diagnostic retains the same nondegenerate Hamiltonian, positive normalized stationary states, and all three separately resolved adjacent probes. Detector A = g Q and drive B = h Q are actual Hermitian operators; the perturbation is +V(t) B. Noise scales as g squared and response as g h. When h = g is nonzero, three exact noise/response ratios plus normalization and commutation identify Gibbs at beta = 1 without knowing the absolute gains. With uncertain relative gains, an explicit different population and strictly positive couplings instead reproduce all Gibbs records for every time. Every channel has nonzero noise and response. These are exact coordinate correlations, not finite-sample inference, general tomography, or Callen-Welton's force-noise spectrum. The alternative is excluded at the declared temperature, not at every possible temperature.",
    "PhysicsLogic / Callen-Welton 1951", "../papers/CallenWelton1951.html",
    "Original publisher PDF, pp. 35-36: (2.1) specifies +VQ; (2.15) and (3.1)-(3.5) use the same Q matrix elements, with separate frequency factors for Q-dot. These equations were re-read in the original paper. The finite calibration and inverse-inference tests here are independent diagnostics, not a converse claimed by the authors or a realization of their dense-spectrum approximation. Human semantic review remains pending.",
    THERMAL_PROBE, "tests/consumer", "tests/semantic_review/CheckThermalCalibrationResults.lean",
    THERMAL_CALIBRATION, THERMAL_CALIBRATION + ".the_library_cannot_certify_gibbs_with_uncertain_relative_gains", [
        {"id": "operator-pairing", "title": "Which Operator Is Driven and Which Is Observed?",
         "question": "Inspect the three data fields and the actual traces. Both noise factors use the detector; the retarded commutator uses one detector and one drive. Check the +V B sign convention, the half-symmetrized noise and the negative-time exclusion. No output record is assigned by a thermal label.",
         "inspect": [THERMAL_CALIBRATION + ".Configuration", THERMAL_CALIBRATION + ".detector", THERMAL_CALIBRATION + ".drive", THERMAL_CALIBRATION + ".records"],
         "roots": [THERMAL_CALIBRATION + ".real_gains_preserve_hermitian_probes",
                   THERMAL_CALIBRATION + ".actual_trace_records_scale_quadratically_and_bilinearly",
                   THERMAL_CALIBRATION + ".the_two_readings_retain_the_relative_gain"]},
        {"id": "common-gain", "title": "Unknown Absolute Gain Does Not Destroy the Ratio",
         "question": "For every adjacent pair, response at pi/(2 log 2) equals minus two thirds of zero-time noise exactly when the upper population is half the lower, provided the same nonzero gain multiplies detector and drive. With normalization, positivity and commutation with this H, the three tests characterize the full Gibbs state. Those hypotheses are exposed together; the record does not establish them.",
         "inspect": [THERMAL_CALIBRATION + ".records", THERMAL_PROBE + ".hamiltonian", THERMAL_PROBE + ".ensemble"],
         "roots": [THERMAL_CALIBRATION + ".matched_nonzero_gain_cancels_exactly_in_the_balance_test",
                   THERMAL_CALIBRATION + ".normalized_commuting_states_are_identified_without_absolute_gain_calibration"]},
        {"id": "relative-gain", "title": "All Resolved Records Still Admit a Different State",
         "question": "Compare populations (8,4,2,1)/15 and (27,9,3,1)/40. The alternative detector gains have squares 8/9, 4/3 and 2; its drive gain is two thirds of its detector gain. Weighted population sums and differences agree, so both complete functions agree for every probe and time. Verify positive gains, state positivity, trace one, commutation and nonzero readings, not merely algebraic record agreement.",
         "inspect": [THERMAL_CALIBRATION + ".reference", THERMAL_CALIBRATION + ".differentPopulation", THERMAL_CALIBRATION + ".alternativeGain", THERMAL_CALIBRATION + ".miscalibrated", THERMAL_CALIBRATION + ".access"],
         "roots": [THERMAL_CALIBRATION + ".reference_and_alternative_are_stationary_positive_normalized_with_positive_gains",
                   THERMAL_CALIBRATION + ".all_time_records_depend_on_two_gain_weighted_population_combinations",
                   THERMAL_CALIBRATION + ".all_three_complete_records_agree_despite_relative_miscalibration",
                   THERMAL_CALIBRATION + ".every_reference_channel_has_nonzero_noise_and_response",
                   THERMAL_CALIBRATION + ".the_alternative_state_is_not_gibbs_at_the_declared_temperature"]},
        {"id": "measurement-inference", "title": "What the Library Can Refuse to Infer",
         "question": "The existing measurement layer quantifies over every admissible state-and-gain configuration compatible with the same complete record. The alternatives already commute with H; hidden coherence is not the issue here. Their different states rule out exact state recovery and certification of the beta = 1 Gibbs matrix. This is uncertainty about relative calibration, not a claim that common gain uncertainty prevents thermal inference.",
         "inspect": [THERMAL_CALIBRATION + ".access", "PhysicsLogic.Philosophy.Measurement.RecordAccessContext.RecordConstrainsValueAt"],
         "roots": [THERMAL_CALIBRATION + ".the_library_cannot_recover_the_state_with_uncertain_relative_gains"]},
    ], (THERMAL_FRAMEWORK, "PhysicsLogic.Philosophy.Measurement"),
    definition_contract="tests/semantic_review/CheckThermalCalibrationDefinitions.lean",
    inspection_import=THERMAL_FRAMEWORK,
)

LOCAL_RESPONSE = "PhysicsLogic.Framework.DeterministicLocalResponse"
LOCALITY_CONSUMER = "PhysicsLogicConsumer.BellLocality"
LOCALITY_AVERAGING = LOCALITY_CONSUMER + ".Averaging"
LOCALITY_SUPPORT_PAGE = ReviewPage(
    "LocalityAndAveraging.html", "Local Responses and Averaged No-Signalling",
    "Read deterministic locality as remote-setting independence, then distinguish it from an observed marginal law.",
    "The framework equivalences concern a specified deterministic response model at fixed hidden state, not a probability law after averaging. They expose literal equality of response values and require no new physical definitions. The finite diagnostic uses one common fair hidden bit for all settings. Both observed marginals are uniform despite a remote-setting-dependent response at each hidden value. Its complete joint law also has a distinct local realization. Thus the example does not violate a Bell inequality or exclude a local model of the observed statistics; it prevents inference of locality of a particular hidden-state realization from those statistics. Empty domains remain possible for the universal framework laws; this Boolean diagnostic has two settings, two positive-probability hidden values and two outcome channels.",
    "PhysicsLogic / Bell 1964 and CHSH 1969", "../papers/Bell1964.html",
    "Original sources visually re-read: Bell 1964, p. 196 (1)-(2), and CHSH 1969, p. 881, distinguish remote-setting independence of deterministic responses from the common normalized hidden-state distribution. CHSH explicitly states the distribution's setting independence. The Boolean realizations and equal-joint-law diagnostic are ours, not source models or a singlet reconstruction. These exact probability calculations do not constitute finite experimental estimates, a signalling protocol, or human semantic approval.",
    LOCALITY_CONSUMER, "tests/consumer", "tests/semantic_review/CheckLocalitySupportResults.lean",
    LOCALITY_AVERAGING, LOCALITY_AVERAGING + ".a_common_joint_law_does_not_identify_locality_of_the_response_model", [
        {"id": "fixed-hidden-state", "title": "The Locality Law Without Auxiliary Supports",
         "question": "For deterministic responses, each marginal support contains exactly one outcome. Read the no-signalling predicate as equality of left values when only the right setting changes, and conversely on the right. Some local response pair exists exactly when those equalities hold for every hidden value. The proof constructs it from equal-setting responses, without a chosen reference setting or an inhabited-domain assumption.",
         "inspect": [LOCAL_RESPONSE + ".BipartiteResponses", LOCAL_RESPONSE + ".LocalResponses", LOCAL_RESPONSE + ".Factorizes", LOCAL_RESPONSE + ".responsePossibility", "PhysicsLogic.Paradigm.Locality.BipartiteResponse.NoSignallingAt"],
         "roots": [LOCAL_RESPONSE + ".deterministic_support_no_signalling_iff_remote_setting_independence",
                   LOCAL_RESPONSE + ".admits_local_factorization_iff_remote_setting_independence",
                   LOCAL_RESPONSE + ".admits_local_factorization_iff_pointwise_no_signalling"]},
        {"id": "probability-pushforward", "title": "Average Actual Responses with One Law",
         "question": "The outcome distribution is the pushforward of the hidden-state PMF through the pair of deterministic responses, not an assigned table. Factorization gives each marginal as the corresponding local response pushforward. The Boolean example uses the same normalized fair coin at every setting, and its parity table is derived from that map.",
         "inspect": [LOCALITY_AVERAGING + ".outcomeLaw", LOCALITY_AVERAGING + ".fairCoin"],
         "roots": [LOCALITY_AVERAGING + ".factorized_responses_have_local_probability_marginals",
                   LOCALITY_AVERAGING + ".both_hidden_values_have_probability_one_half",
                   LOCALITY_AVERAGING + ".the_joint_probability_table_is_the_actual_pushforward"]},
        {"id": "averaged-versus-pointwise", "title": "Invariant Marginals, Changing Individual Responses",
         "question": "The left response is right-setting XOR hidden bit; the right response is the hidden bit. Changing the distant setting flips every left response, yet the fair hidden law leaves both observed marginals uniform. The joint correlations still change. This is equality of full marginal distributions, not just equal means, and it does not require the joint law to be independent of settings.",
         "inspect": [LOCALITY_AVERAGING + ".remotePermutation", LOCALITY_AVERAGING + ".outcomeLaw"],
         "roots": [LOCALITY_AVERAGING + ".every_hidden_state_violates_pointwise_no_signalling",
                   LOCALITY_AVERAGING + ".both_operational_marginals_are_the_same_fair_law",
                   LOCALITY_AVERAGING + ".the_joint_law_changes_even_though_both_marginals_do_not"]},
        {"id": "different-realizations", "title": "One Observed Law, Different Hidden Response Models",
         "question": "Compare the remote model with left = hidden and right = right-setting XOR hidden. The second is local; the first has no local factorization of its given functions. With the same fair hidden law they give equal joint distributions for every setting pair. Distinguish locality of the chosen realization from existence of some local realization of the statistics, and from ruling out every such realization by a Bell inequality.",
         "inspect": [LOCALITY_AVERAGING + ".remotePermutation", LOCALITY_AVERAGING + ".localRealization", LOCAL_RESPONSE + ".AdmitsLocalFactorization"],
         "roots": [LOCALITY_AVERAGING + ".the_remote_model_admits_no_local_response_factorization",
                   LOCALITY_AVERAGING + ".the_alternative_realization_is_local",
                   LOCALITY_AVERAGING + ".the_complete_joint_records_agree_for_the_two_realizations"]},
    ], (LOCAL_RESPONSE,),
    definition_contract="tests/semantic_review/CheckLocalitySupportDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckLocalitySupportFramework.lean",),
    inspection_import=LOCAL_RESPONSE,
)

NUCLEAR_AMPLITUDE_MODULE = "PhysicsLogic.Framework.LargeScatteringLengthResummation"
ELASTIC_AMPLITUDE = "PhysicsLogic.Framework.ElasticSWave"
KSW_SOURCE = "PhysicsLogic.Papers.KaplanSavageWise1998"
KSW_INSERTION = KSW_SOURCE + ".PionlessContactExpansionReadout"
NUCLEAR_CONSUMER = "PhysicsLogicConsumer.NuclearScattering"
NUCLEAR_TRUNCATION = NUCLEAR_CONSUMER + ".RangeTruncation"
NUCLEAR_READOUT = NUCLEAR_CONSUMER + ".ReadoutComparison"
NUCLEAR_STABILITY = NUCLEAR_CONSUMER + ".ReadoutStability"
KSW_COUNTING = KSW_SOURCE + ".ContactPowerCounting"
KSW_RUNNING = KSW_SOURCE + ".PionlessRGFlow"
KSW_MATCHING = KSW_SOURCE + ".ContactMatching"
KSW_CHAINS = KSW_SOURCE + ".ContactChains"
APPROXIMATION_CORE = "PhysicsLogic.Paradigm.ScaleAndRegime"
PREDICTION_CORE = "PhysicsLogic.Philosophy.Representation"
NUCLEAR_TRUNCATION_PAGE = ReviewPage(
    "NuclearExpansionControl.html", "Resummation, Unitarity and Expansion Error",
    "Why infinitely many leading bubbles, but only one derivative insertion at the first correction?",
    "The primary theorem exhibits one nonempty momentum window in which every comparable subtraction scale has a failed raw leading-loop expansion and a small dressed first correction. The same observable matching fixes running contacts and actual beta derivatives; no assigned contact orders are assumed. The statement retains unique numerical solutions of the local PDS equations, the two amplitudes, leading and linearized unitarity, the optical defect and every finite-loop error. The five-field running data are its only project-defined object. The physical identification of this scalar model and the PDS calculation remains external; the precision bound is not an EFT remainder estimate. Earlier complete contracts, finite-chain arguments and treatment interpretation remain supporting roots without losing outputs. The higher-term polynomial diagnostic is not a realization by a finite-range nuclear potential. Human semantic review is pending.",
    "Start here: KSW physics assessment and complete conditional specification", "../papers/KaplanSavageWise1998.html#physics-audit",
    "The original author TeX, labels 8, 9, 11 and 14, distinguishes the inverse-amplitude expansion, running contacts and the single dressed derivative insertion. Label 14 is printed equation (13), not equation (14). The natural-size premise concerns higher effective-range coefficients as well as the effective range. The finite-geometric error identity and sufficient window 1+rho<=sqrt(2) are our deductions from the source formulas, not numerical claims quoted from KSW. They do not require convergence of the raw bubble series. The remaining numerical bounds and large-quartic-coefficient diagnostic likewise are not source error bars or a convergence theorem for the complete EFT. For readout comparison, KSW label 8 relates the complex amplitude to k cot(delta), while Bethe 1949 p. 40 equation (17) gives 4 pi |f|^2 for one S-wave channel. This is not the spin-averaged neutron-proton total. Algebraic reversibility does not imply stable approximate inversion or identification of a nuclear potential.",
    NUCLEAR_CONSUMER, "tests/consumer", "tests/semantic_review/CheckNuclearTruncationResults.lean",
    NUCLEAR_TRUNCATION, KSW_RUNNING + ".observable_matching_realizes_a_controlled_resummation_window", [
        {"id": "matched-pionless-argument", "title": "Start Here: Matching, Running and Resummation at Comparable Scales",
         "question": "Start with K(q)=q cot(delta), alpha=1/a, k1=r0/2 and g0,g2=M(C0,C2)/(4 pi). The literal threshold limits for K and -1/(K+mu) calibrate the same running contacts at every nonpole mu; the source normalization and PDS identification remain physical obligations. Choose fixed c>=1, rho>0 and 0<epsilon<1 with rho^2+2c rho<=1. If |Lambda k1|<=B and |alpha|(B+1)<rho epsilon Lambda, the open interval |alpha|/rho<p<epsilon Lambda/(B+1) is nonempty. For every p in it and every p/c<=mu<=cp, the scale is nonpole and the local leading/one-insertion equations have one unique numerical solution. That same solution has f0=(-alpha-ip)^(-1), f1=-k1 p^2 f0^2, |f1|<=Bp/Lambda |f0|<epsilon |f0|, while every finite raw leading-loop error is R^(n+1)|f0|>=|f0|. Thus the two inequalities hold together, not in independently chosen regimes. Running, actual beta derivatives, leading unitarity, the linearized optical theorem and the exact quadratic defect remain explicit outputs. The literal controlled-window fixture tests finite a=-1000, nonzero r0 and all comparable scales in its entire open interval, not only the unitary-limit example. Its feasibility equivalence also checks when this sufficient interval is empty. The numerical solution is not a proof that a nuclear amplitude obeys the imported PDS equations. No assigned exponents, higher-contact control or physical remainder bound is inferred. The earlier complete value contract and finite-jet treatment exports retain their exact signatures and all outputs as supporting roots. This adds a connected regime deduction without new production physical definitions; it does not establish a reduction in independent semantic choices or human approval.",
         "inspect": [KSW_CHAINS + ".amplitude", KSW_INSERTION + ".EquationThirteenAt",
                     KSW_CHAINS + ".firstOrderCountingContext"],
         "roots": [KSW_RUNNING + ".observable_matching_controls_the_complete_first_order_argument",
                   KSW_CHAINS + ".observable_matching_separates_loop_and_derivative_expansions",
                   KSW_CHAINS + ".matching_derives_first_order_treatment_and_amplitudes",
                   KSW_CHAINS + ".first_order_counting_context_characterization",
                   KSW_CHAINS + ".first_order_treatment_contract_iff_numerical_suppression",
                   KSW_CHAINS + ".matching_and_local_equations_control_the_pionless_expansion",
                   KSW_CHAINS + ".chain_evaluation_iff_tree_and_pds_composition",
                   KSW_CHAINS + ".local_interaction_equations_iff_source_amplitudes",
                   KSW_CHAINS + ".local_equations_iff_quadratic_scattering_residual",
                   KSW_CHAINS + ".graded_scattering_equation_iff_first_two_terms",
                   KSW_CHAINS + ".graded_chain_is_actual_amplitude_monomial",
                   KSW_INSERTION + ".equation_thirteen_iff_local_interaction_equations",
                   KSW_INSERTION + ".equation_thirteen_iff_graded_scattering_equation",
                   KSW_INSERTION + ".equation_thirteen_iff_reduced_source_terms",
                   KSW_INSERTION + ".equation_thirteen_iff_first_order_scattering_equation",
                   KSW_SOURCE + ".SemanticContext.certified_mixed_expansion_retains_actual_terms_and_perturbative_unitarity",
                   KSW_SOURCE + ".SemanticContext.certified_routes_control_the_same_pionless_amplitudes",
                   KSW_CHAINS + ".normalized_chain_magnitude",
                   KSW_CHAINS + ".normalized_chain_magnitude_at_scale",
                   KSW_CHAINS + ".matching_bounds_every_retained_chain",
                   KSW_CHAINS + ".matching_bounds_leading_chains_on_both_sides",
                   KSW_CHAINS + ".every_finite_loop_cut_misses_a_leading_chain",
                   KSW_CHAINS + ".fixed_matching_window_controls_actual_chains",
                   KSW_CHAINS + ".comparable_matching_window_controls_actual_chains",
                   KSW_MATCHING + ".canonical_contact_coefficients_iff_values",
                   ELASTIC_AMPLITUDE + ".matched_contacts_recover_the_two_effective_range_terms",
                   ELASTIC_AMPLITUDE + ".matched_contacts_bound_the_relative_range_insertion",
                   KSW_RUNNING + ".observable_family_controls_running_and_resummed_terms",
                   KSW_RUNNING + ".running_values_control_resummed_terms",
                   KSW_RUNNING + ".matched_running_values_control_resummation_and_first_correction",
                   KSW_SOURCE + ".NuclearScatteringFramework.observable_matching_controls_the_first_two_pionless_amplitudes"]},
        {"id": "diagram-selection", "title": "Diagram Orders Supply the Paper's Bubble Requirement",
         "question": "Assigned coupling exponents -(n+1) and loop exponent +1 give total chain order sum(n)-1, unbounded leading loop count, and one dressed C2 insertion through the first correction. Natural counting instead bounds loops at each fixed order. For C0-only chains, unbounded loop count at order -1 is equivalent to contact order -1 and loop order +1. The paper's free bubbleChainRequired field has been removed: its replacement is that concrete diagram statement at the selected channel, subtraction scale and momentum. The source route now supplies the two integer orders and derives the shared requirement using this equivalence. This repairs the formerly arbitrary flag; it is not equivalence to its old unrestricted meaning. These ordinal assignments alone imply neither amplitude bounds nor numerical convergence. The quantitative primary argument above does not assume them, and its one-sided bounds permit vanishing derivative coefficients. Their physical interpretation and the larger paper record remain unreviewed.",
         "inspect": [KSW_COUNTING + ".momentumOrder"],
         "roots": [KSW_COUNTING + ".first_correction_sector_iff_minimal_contact_orders",
                   KSW_COUNTING + ".minimal_orders_select_leading_bubbles_and_one_derivative_insertion",
                   KSW_COUNTING + ".enhanced_counting_requires_all_leading_bubbles_and_only_one_first_correction",
                   KSW_COUNTING + ".leading_bubble_chain_order",
                   KSW_COUNTING + ".unbounded_leading_bubbles_iff_source_orders",
                   KSW_SOURCE + ".NuclearScatteringFramework.bubble_chain_required_iff_source_orders",
                   KSW_SOURCE + ".NuclearScatteringFramework.enhanced_scaling_selects_the_resummed_sector",
                   KSW_SOURCE + ".NuclearScatteringFramework.bubble_chain_realizes_shared_resummation_requirement",
                   KSW_COUNTING + ".enhanced_order_counts_derivatives_not_leading_bubbles",
                   KSW_COUNTING + ".natural_order_counts_both_derivatives_and_loops",
                   KSW_COUNTING + ".leading_order_iff_only_leading_contacts",
                   KSW_COUNTING + ".first_correction_iff_one_dressed_derivative_contact",
                   KSW_COUNTING + ".no_finite_loop_cutoff_is_complete_at_leading_order",
                   KSW_COUNTING + ".fixed_order_bounds_derivative_degree",
                   KSW_COUNTING + ".natural_counting_bounds_loop_count",
                   KSW_COUNTING + ".two_derivative_insertions_are_beyond_the_first_correction"]},
        {"id": "treatment-interpretation", "title": "From Diagram Counts to Mixed Treatments",
         "question": (
             "Scale comparison in the paper adapter now has a numerical meaning: one fixed c>=1, p>0 and p/c<=mu<=cp, equivalently 1/c<=mu/p<=c. The freely assignable comparison predicate has been removed. This excludes MS at positive momentum, but not the contact pole; it supplies no assigned contact orders. One factor must control every selected pair, not be chosen again at each momentum. The generic adapter fixture uses these same inequalities in the complete controlled-window theorem. This is an explicit finite-window interpretation of mu~p, not equivalence to the old arbitrary relation. "
             "An interaction's assigned grade is couplingOrder(n)+2n, not every grade of every chain containing it. The former membership interpretation gave C0 both grades -1 and 0 when it dressed C2; applying the shared strict-order soundness law then forced C0 to be suppressed relative to itself. The independent Lean diagnostic proves this conditional obstruction and constructs a corrected three-label model with all eight original treatment outputs, nonvacuous nominal-order soundness, irreflexive suppression, and no spurious grade-zero C0 contribution. This is a semantic correction, not an equivalence to the former predicate or a numerical suppression estimate. Contributions and retention remain scoped to q<=0. Retention uses actual chain membership; resummed means unbounded required occurrences, while perturbative means one insertion bound works for every retained chain. One C2 insertion still permits arbitrarily many C0 dressing loops. All derivative indices remain in the chains; folding excluded interface labels does not identify their numerical couplings. The earlier historical all-order interpretation's injectivity obstruction is retained separately. The loop and coupling exponents, their physical applicability, label identifications and the two-amplitude calculation remain explicit inputs. No convergence, physical remainder control or human approval is inferred."),
         "inspect": [KSW_COUNTING + ".InterpretsContactCountingAt",
                     KSW_SOURCE + ".NuclearScatteringFramework.scaleComparableToMomentum",
                     KSW_SOURCE + ".NuclearScatteringFramework.pionlessLeadingContactOrderAt",
                     KSW_SOURCE + ".NuclearScatteringFramework.loopHasOrderMomentum",
                     KSW_SOURCE + ".NuclearScatteringFramework.couplingScalingEstablished",
                     "PhysicsLogic.Paradigm.EffectiveTheory.PowerCountingContext", KSW_COUNTING + ".momentumOrder"],
         "roots": [KSW_COUNTING + ".diagram_interpretation_derives_mixed_treatments",
                   KSW_SOURCE + ".NuclearScatteringFramework.scale_comparison_iff_fixed_ratio_bounds",
                   KSW_SOURCE + ".NuclearScatteringFramework.scale_comparison_excludes_minimal_subtraction",
                   KSW_COUNTING + ".leading_contact_occurrences_unbounded_through_first_correction",
                   KSW_COUNTING + ".derivative_contact_occurrences_bounded_through_first_correction",
                   KSW_COUNTING + ".single_derivative_insertion_has_unbounded_loop_dressing"]},
        {"id": "effective-range-calibration", "title": "Does the Observable Actually Have These Coefficients?",
         "question": "The remainder is now computed as K(p)-[-1/a+(r0/2)p^2], removing one freely selected function. That identity alone does not identify a or r0. The finite-length chart excludes a=0; the inverse-length model separately admits the unitary limit. The matching input requires a realized positive-threshold momentum family and, for every tolerance, one positive radius controlling |(K+1/a)/p^2-r0/2| at every physical momentum within it. The order of these quantifiers matters. The exact uniform-remainder equivalence preserves any separately written residual that reconstructs K on this domain, without an off-domain equality claim. The former identity-only predicate and one chosen sampling curve were weaker; this is an explicit semantic correction, not an equivalence to them. The new condition supplies the actual coefficient limit and the sampled little-o residual used in the complete RG/amplitude argument. A nonzero quartic residual with finite negative a reaches the same running-coupling conclusion, even when the value at p=0 is unrelated. Wrong r0 and conflicting momentum labels are rejected. No analyticity, quartic bound, finite-momentum EFT error or human approval follows from this threshold condition. The full framework now has 74 stored fields; this count is not semantic independence.",
         "inspect": [KSW_SOURCE + ".NuclearScatteringFramework.effectiveRangeDataMatched",
                     KSW_SOURCE + ".NuclearScatteringFramework.effectiveRangeExpansionRemainderAt"],
         "roots": [KSW_SOURCE + ".NuclearScatteringFramework.effective_range_matching_iff_uniform_remainder",
                   KSW_SOURCE + ".NuclearScatteringFramework.effective_range_matching_identifies_observable_coefficients",
                   KSW_SOURCE + ".NuclearScatteringFramework.effective_range_matching_controls_sampled_remainder"]},
        {"id": "running-window", "title": "Where Do the First Two Coupling Orders Come From?",
         "question": "The source route now derives equation (11) from actual observable and contact coefficients. K(p)=-1/a+(r0/2)p^2+R(p), with R(p)/p^2 tending to zero along positive momenta. At each fixed non-pole mu, the same contact family G_mu has limits g0 and (G_mu-g0)/p^2 -> g1, with g0=M C0/(4 pi), g1=M C2/(4 pi), and (K+mu)G_mu=-1 eventually. The shared coefficient definition is reused, not copied. These inputs imply (1/a-mu)g0=1 and (1/a-mu)g1=(r0/2)g0, fixing both real coupling functions and hence their beta derivatives. The paper adapter retains a genuine momentum sampling domain and now uses G_mu(q)=-1/(K(q)+mu) explicitly. Under the separate effectiveRangeDataMatched premise, its former existential contact family is eliminated by a checked equivalence that transports both coefficient limits and the actual contact readout. Nonzero scattering length is supplied once by observable matching; its constant limit derives the nonzero denominator near threshold at each fixed nonpole scale. Neither is duplicated in the contact-only contract. The complete former canonical contract is recovered under that same premise. Without it, K=0 with declared a=1 passes the reduced contact contract using totalized division but fails observable matching and denominator exclusion at mu=0. This diagnostic makes the conditional boundary explicit. No common neighborhood, equality at zero or global momentum identity follows. This removes one redundant function choice, not a physical calibration premise. The actual RG and two-amplitude source deductions use the equivalence. Pionless coupling samples evaluate the real functions directly. They no longer share the pion-inclusive sampled field: the different beta laws rule out identifying whole flows even though matching at one scale is possible. The paper equation-(11) predicate combines the existing real-flow solution contract with finite nonzero a, without duplicate sampled equalities. The core stores inverse length alpha rather than a, so alpha=0 agrees with the unitary-limit case of the contact-chain argument. The adapter fixes alpha=1/a and preserves its original finite-a domain. At alpha=0, mu=0 is the excluded pole; the zero-scale boundary-data theorem requires alpha nonzero. One nonzero-range diagnostic realizes actual observable and contact families for every alpha. This repairs the former supplied-solution contract; it is not an equivalence to the old unconstrained-remainder input. The existence and physical interpretation of the coefficient families remain obligations. The three parallel abstract derivative, beta and running-solution fields and their three predicate wrappers have been removed. The original route now derives both actual beta equations and both real solution formulas, rather than requesting unrelated abstract-carrier equalities. No replacement definition was added. This is an API correction, not equivalence to the old unrestricted labels. Full-amplitude scale independence remains imported because threshold identities alone do not constrain arbitrary prediction momenta. Nonconstant C0 is derived; nonconstant C2 is equivalent to r0 being nonzero. The earlier removal of a required nonconstancy clause is not an equivalence to that old contract: zero-range cases must be admitted. The real-scale variation result does not imply variation on an arbitrary sampled Scale type. Arbitrary values at the excluded pole cannot witness running. The scale-window bounds require mu>0, rho<1 and |1/a|<=rho mu. Choosing mu=p follows coefficient extraction at fixed mu. Zero or negative r0 is allowed. The adapter's finite-a restriction, the core's excluded pole, higher coefficients, naturalness and omitted-term control remain distinct boundaries. No human approval is inferred.",
         "inspect": [KSW_RUNNING, KSW_RUNNING + ".PhysicalAt", KSW_RUNNING + ".NonpoleAt",
                     KSW_RUNNING + ".c0Solution", KSW_RUNNING + ".c2Solution", KSW_RUNNING + ".EquationElevenAt",
                     "PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients",
                     KSW_SOURCE + ".NuclearScatteringFramework.PionlessObservableMatchingAt"],
         "roots": [KSW_RUNNING + ".equation_eleven_classifies_nonconstant_couplings",
                   KSW_MATCHING + ".negligible_remainder_identifies_observable_coefficients",
                   KSW_MATCHING + ".observable_coefficients_determine_contact_matching",
                   KSW_RUNNING + ".observable_family_derives_equation_eleven",
                   KSW_SOURCE + ".NuclearScatteringFramework.observable_matching_derives_running_values",
                   KSW_RUNNING + ".scale_window_derives_first_two_contact_bounds",
                   KSW_RUNNING + ".scale_window_derives_leading_contact_bounds",
                   KSW_RUNNING + ".equation_eleven_derives_normalized_derivative_contact",
                   KSW_RUNNING + ".Countermodels.positive_comparable_scale_can_hit_the_contact_pole",
                   KSW_RUNNING + ".Countermodels.fixed_scattering_length_does_not_allow_the_window_at_all_momenta"]},
        {"id": "finite-contact-matching", "title": "What Supplies the Higher-Contact Bounds?",
         "question": "Use g_n=M C_(2n)/(4 pi), z=p^2, and k_1=r0/2. At fixed mu let G have coefficients g_n and let H=(1/a-mu)-z sum_(j>=0) k_(j+1) z^j. The primary theorem derives degrees zero and one from the actual positive-momentum observable/contact limits, and assumes coeff_n(G H)=coeff_n(1) only for 2<=n<=N. Thus N=1 requires no independent matching equation; N>1 still needs the higher jet. Lean proves the full finite-jet identity equivalent to (1/a-mu)g_0=1 and the finite recurrence (1/a-mu)g_(n+1)=sum_j k_(n+1-j)g_j, then actually uses that implication. The equivalence includes N=0, leaves k_0 and omitted tails unconstrained, and assumes no separate nonpole condition. A diagnostic product is 1-z^2: matching through z^1 holds, but exact all-orders equality fails. Formal series are coefficient bookkeeping, not evaluated functions. The first two coefficients are connected to actual K and contact functions; higher physical coefficient identifications still need validation. Lean checks the rescaling b_n=Lambda^n mu^(n+1)g_n and h_j=Lambda^(2j-1)k_j. In the stated window and with |h_j|<=B through N it derives |b_n|<=1/(1-rho)*(1+B/(1-rho))^n for n<=N. Naturalness is separate, the bound permits zero coefficients, and its constants need not be uniform as N increases. Neither convergence nor a physical remainder bound follows. Fixing g0,g1,k1 still allows arbitrarily large g2 without the next naturalness input. Two matching equalities have become consequences of the already exposed physical-family inputs, not new physical facts obtained from names. No production definition or theorem was added for this connection, and no human approval is recorded.",
         "inspect": [KSW_RUNNING + ".EquationElevenAt"],
         "roots": [KSW_MATCHING + ".finite_inverse_amplitude_jet_iff_matching",
                   KSW_MATCHING + ".a_fixed_matching_jet_controls_a_nonempty_scale_window",
                   KSW_MATCHING + ".finite_matching_jet_derives_enhanced_contact_bounds",
                   KSW_MATCHING + ".matching_rescales_to_dimensionless_recurrence",
                   KSW_MATCHING + ".finite_matching_jet_bounds_normalized_contacts",
                   KSW_MATCHING + ".first_two_matching_equations_iff_values",
                   KSW_RUNNING + ".equation_eleven_iff_first_two_matching_equations",
                   KSW_MATCHING + ".first_two_contacts_do_not_bound_the_next_contact"]},
        {"id": "pointwise-source-argument", "title": "Supporting Check: Amplitude Normalization",
         "question": "This supporting statement has five quantities: real mass M, real subtraction scale mu, real momentum magnitude p, complex contact value C, and complex amplitude A. Its five premises expose M>0, p>=0, Im C=0, the nonzero bubble denominator, and the exact iA formula imported from the source calculation. Its conclusion is the literal source-normalized |1+i p M A/(2 pi)|^2=1. The full source route now consumes the upstream bubble formula, imports K=ip+1/f for f=M A/(4 pi), and derives K=-1/g-mu for the same g=M C/(4 pi), away from zero contact. The exact equivalence retains the upstream formula supply; the new conditional contract alone is not equivalent to the old one. Rewriting the result using the exact derived remainder gives (1/a-mu-(r0/2)p^2-R(p))g=1. This remains pointwise: the unconstrained remainder does not determine a coefficient jet or RG solution. The existing seven-field value readout retains its global on-shell and formula assumptions. The paper adapter now constructs its formula readout from the existing mass, momentum and subtraction-scale selections, rather than choosing duplicate values and requiring equality. Three data families remain explicit: contact polynomial, evaluated loop and amplitude. Energy is now E=p^2/M, the total center-of-mass kinetic energy at leading nonrelativistic order, not one nucleon's energy. For nonzero M the old on-shell equation determines that entire family. With the three remaining data families fixed, exact record equality with an old readout is equivalent to matching M, p and mu and retaining the old on-shell condition. The two energy/contact interpretation obligations remain; this does not derive nonrelativistic applicability, identify the full relativistic energy, or preserve arbitrary off-shell records. Earlier, top-level constructor fields grew from 78 to 81 when one nested seven-field record was unpacked into four nonduplicated data families. Computing the ERE remainder reduced that count to 80; deriving the redundant energy family reduced it to 79; removing the four pion-inclusive beta representation fields subsequently left 75; deriving the omitted coefficient family now leaves 74; raw declaration or field counts are not independent semantic-choice counts. The PDS target is now the computed full-contact complex quotient, and the shared resummation model selects this same amplitude family, not a separate abstract value. The source iA formula derives the selected non-pole amplitude equality, so the bubble calculation and normalization no longer require it as an independently supplied output or guard. Pionless full-amplitude scale independence now concerns this actual family and remains imported; it is separate from the later pion-inclusive family. The duplicate abstract loop type, two values and arbitrary representation relation have been removed: pdsLoopIntegralObtained is the actual complex I_0=-(M/(4 pi))(mu+ip). The loop calculation supplies the all-power formula; its zero-power instance is derived rather than supplied independently. Faithful numerical readback of both sides under an injective encoding suffices for the checked equivalence to the old abstract equality; arbitrary markers do not guarantee it. Positivity and on-shell kinematics use the same selected mass and momentum. Nuclear applicability and the imported regularization calculation remain physical obligations. The independent consumer holds the amplitude fixed and changes only 2 pi to 4 pi in the S normalization: norm square changes from one to one half. This checks normalization and matching, not EFT applicability or omitted-term control. Human validation is pending.",
         "inspect": [KSW_SOURCE + ".PionlessPDSFormulaReadout",
                     KSW_SOURCE + ".PionlessPDSFormulaReadout.OnShellEnergyAt",
                     KSW_SOURCE + ".NuclearScatteringFramework.pionlessOnShellEnergyValueAt",
                     KSW_SOURCE + ".PionlessPDSFormulaReadout.EquationSixPDSAmplitudeAt",
                     KSW_SOURCE + ".PionlessPDSFormulaReadout.ElasticContactDomainAt",
                     KSW_SOURCE + ".PionlessPDSFormulaReadout.elasticSMatrixValueAt",
                     KSW_SOURCE + ".NuclearScatteringFramework.PionlessPDSFormulaReadoutRepresentsSelectedPhysicsAt",
                     KSW_SOURCE + ".NuclearScatteringFramework.pionlessPDSFormulaReadout",
                     KSW_SOURCE + ".NuclearScatteringFramework.pdsLoopIntegralObtained",
                     KSW_SOURCE + ".NuclearScatteringFramework.PDSLoopCalculation",
                     KSW_SOURCE + ".NuclearScatteringFramework.PionlessUnitarityCalculation"],
         "roots": [KSW_SOURCE + ".real_contact_bubble_formula_has_unitary_source_normalization",
                   KSW_SOURCE + ".PionlessPDSFormulaReadout.on_shell_energy_iff_nonrelativistic_dispersion",
                   KSW_SOURCE + ".NuclearScatteringFramework.generated_pds_readout_has_nonrelativistic_shell",
                   KSW_SOURCE + ".NuclearScatteringFramework.pds_readout_eq_generated_iff_kinematics_and_shell",
                   KSW_SOURCE + ".NuclearScatteringFramework.observable_normalization_and_upstream_formula_iff_contact_readout",
                   KSW_SOURCE + ".NuclearScatteringFramework.pionless_observable_matching_constrains_the_bubble_contact",
                   KSW_SOURCE + ".PionlessPDSFormulaReadout.equation_six_with_real_contact_proves_elastic_unitarity",
                   KSW_SOURCE + ".PionlessPDSFormulaReadout.Countermodels.real_contact_bubble_sum_realizes_source_unitarity",
                   KSW_SOURCE + ".PionlessPDSFormulaReadout.Countermodels.complex_contact_bubble_formula_does_not_supply_elastic_unitarity",
                   NUCLEAR_CONSUMER + ".the_bubble_amplitude_needs_the_source_s_matrix_normalization"]},
        {"id": "finite-chart-specification", "title": "Chosen Formula, Derived Unitarity",
         "question": "The finite real K=p cot(delta) chart now has only two clauses: p>0 and f=(K-ip)^(-1). Inspect the literal readback and the equivalence to the previous contract that also listed unitarity. Both norm-square unitarity of 1+2ipf and Im f=p|f|^2 are derived, not additional premises. The zero-contact amplitude is zero and satisfies both laws, but no finite real K represents it at positive p. The contact formula retains that transparent partial-wave value; no general potential, phase-angle uniqueness, or scattering experiment is specified by these algebraic contracts. Removing one redundant clause does not remove the need to review normalization, domain, real K, and the physical interpretation.",
         "inspect": [ELASTIC_AMPLITUDE + ".NonvacuousElasticSWaveAt", ELASTIC_AMPLITUDE + ".reducedAmplitude",
                     ELASTIC_AMPLITUDE + ".sMatrix", ELASTIC_AMPLITUDE + ".contactAmplitude"],
         "roots": [ELASTIC_AMPLITUDE + ".nonvacuous_elastic_s_wave_iff_explicit_amplitude",
                   ELASTIC_AMPLITUDE + ".nonvacuous_elastic_s_wave_iff_amplitude_and_unitarity",
                   ELASTIC_AMPLITUDE + ".nonvacuous_elastic_s_wave_has_unitarity_and_optical_theorem",
                   NUCLEAR_CONSUMER + ".the_real_phase_formula_supplies_both_unitarity_readouts",
                   NUCLEAR_CONSUMER + ".zero_contact_is_unitary_but_outside_the_finite_inverse_range_chart"]},
        {"id": "source-insertion", "title": "What the Source Actually Resums",
         "question": "Read all seven source fields and the M/(4 pi) normalization. EquationThirteenAt now delegates both reduced amplitudes to the shared contact formulas. The exact iff readback recovers the original dimensionful equations, with the same M>0, p>=0 and nonzero denominator. It removes two separately maintained formula bodies, not the physical choices in their signs, normalization and domains. Positive mass is essential to invert normalization; zero momentum and zero leading contact remain admitted away from a pole. The source formulas are imported calculations, not evaluation of an infinite series in Lean. The derivative contact occurs once between two leading bubble sums. Leading unitarity and the insertion's linearized optical theorem do not imply exact unitarity of their sum. Human semantic review remains pending.",
         "inspect": [KSW_INSERTION, KSW_INSERTION + ".EquationThirteenAt", ELASTIC_AMPLITUDE + ".LinearizedOpticalTheoremAt", ELASTIC_AMPLITUDE + ".ElasticUnitaryAt"],
         "roots": [KSW_INSERTION + ".equation_thirteen_iff_source_terms",
                   KSW_INSERTION + ".equation_thirteen_has_actual_reduced_amplitudes",
                   KSW_INSERTION + ".equation_thirteen_realizes_perturbative_elastic_unitarity",
                   KSW_INSERTION + ".equation_thirteen_truncation_has_quadratic_optical_defect",
                   ELASTIC_AMPLITUDE + ".elastic_unitarity_iff_optical_theorem"]},
        {"id": "running-and-unitarity", "title": "Scale Independence and Exact Unitarity Are Different Tests",
         "question": "The selected running contacts preserve the leading and single-insertion amplitudes. A concrete nonzero correction satisfies first-order unitarity but leaves the sum nonunitary at quadratic order. Summing the two-contact expression instead restores exact unitarity at each scale but changes the answer with the subtraction scale. This is not the source's prescribed truncation or a justified higher-order completion.",
         "inspect": [NUCLEAR_CONSUMER + ".LowEnergyData", NUCLEAR_CONSUMER + ".LowEnergyData.runningContact", NUCLEAR_CONSUMER + ".LowEnergyData.derivativeInsertion", NUCLEAR_CONSUMER + ".LowEnergyData.resummedDerivativeContact", NUCLEAR_CONSUMER + ".nuclearData"],
         "roots": [NUCLEAR_CONSUMER + ".LowEnergyData.running_contacts_preserve_the_two_amplitude_terms",
                   NUCLEAR_CONSUMER + ".nuclear_truncation_is_orderwise_not_exactly_unitary",
                   NUCLEAR_CONSUMER + ".exactly_unitary_two_contact_resummations_need_not_be_scale_independent"]},
        {"id": "relative-error", "title": "A Quantitative Bound for the Selected Range Insertion",
         "question": "For a real inverse-amplitude function and positive momentum, the imaginary denominator gives norm f at most 1/p. Consequently a real shift v has insertion bound |v|/p and quadratic remainder bound (|v|/p)^2, both relative to the leading norm. The explicit reference-range inequalities bound |r|p/2 by 1/32. No upper bound on unknown shape parameters follows from these inequalities.",
         "inspect": [ELASTIC_AMPLITUDE + ".denominator", ELASTIC_AMPLITUDE + ".reducedAmplitude", ELASTIC_AMPLITUDE + ".inverseRangeCorrection", NUCLEAR_CONSUMER + ".LowEnergyData.LowEnergyHierarchyAt", NUCLEAR_CONSUMER + ".LowEnergyData.AdmissibleScaleAt"],
         "roots": [ELASTIC_AMPLITUDE + ".positive_momentum_bounds_reduced_amplitude",
                   ELASTIC_AMPLITUDE + ".real_inverse_range_insertion_has_relative_bound",
                   ELASTIC_AMPLITUDE + ".real_inverse_range_shift_has_relative_quadratic_error",
                   NUCLEAR_TRUNCATION + ".the_declared_hierarchy_bounds_the_relative_insertion",
                   NUCLEAR_TRUNCATION + ".the_single_insertion_has_a_small_relative_norm",
                   NUCLEAR_TRUNCATION + ".resumming_only_the_range_term_has_a_quadratic_relative_error"]},
        {"id": "physical-remainder", "title": "The Missing Higher-Coefficient Premise",
         "question": "Control of the unknown full physical amplitude needs an additional bound on the phase function's omitted terms, converted to amplitude error with its momentum denominator; the primary first-insertion conclusion does not claim this bound. The shared coefficient predicate now requires only the quadratic limit. The constant limit is derived, with exact equivalence preserving both former limits. No continuity or value at zero, analyticity, naturalness or higher-term bound is added. Inspect the assigned polynomial: it shares the low-energy coefficients and is elastic-unitary at all positive momenta, yet its amplitude differs from the truncation by more than 1/2 at the selected momentum. Its large quartic coefficient lies outside a natural higher-coefficient assumption. The reference length alone is not such an assumption.",
         "inspect": [NUCLEAR_CONSUMER + ".nuclearData", "PhysicsLogic.Framework.EffectiveRangeExpansion.NonvacuousEffectiveRangeExpansionAt",
                     "PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients"],
         "roots": [NUCLEAR_TRUNCATION + ".a_physical_phase_remainder_needs_its_own_error_budget",
                   NUCLEAR_TRUNCATION + ".two_low_energy_coefficients_and_unitarity_do_not_bound_the_omitted_terms",
                   "PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients.constant_limit",
                   "PhysicsLogic.Framework.EffectiveRangeExpansion.first_two_coefficients_iff_explicit_limits"]},
        {"id": "value-readout", "title": "When Agreement Survives a Change of Readout",
         "question": "Every actual value map preserves exact empirical agreement and its common-prediction witness. Reflecting agreement needs more: the readout must separate values predicted by the two descriptions on the selected available sector. The criterion is sufficient, not necessary for an already agreeing pair. It does not require global injectivity on unpredicted values. The complex elastic amplitude retains the real inverse-amplitude function k cot(delta); this algebraic statement is separate from a momentum-dependent error estimate or physical applicability at a pole.",
         "inspect": [PREDICTION_CORE + ".PredictionContext", PREDICTION_CORE + ".PredictionContext.EmpiricallyEquivalent",
                     PREDICTION_CORE + ".PredictionContext.mapValues", ELASTIC_AMPLITUDE + ".phaseApproximationContext",
                     ELASTIC_AMPLITUDE + ".amplitudeApproximationContext"],
         "roots": [PREDICTION_CORE + ".empirical_equivalence_is_preserved_by_value_readout",
                   PREDICTION_CORE + ".empirical_equivalence_iff_readout_equivalence_of_separating_predictions",
                   NUCLEAR_READOUT + ".complex_amplitude_equivalence_preserves_the_effective_range_function"]},
        {"id": "cross-section-ambiguity", "title": "What the Cross Section Does Not Determine",
         "question": "The two constant inverse-amplitude functions +1 and -1 give the same single-channel cross section throughout the positive-momentum sector. Both obey elastic unitarity, but their complex amplitudes disagree. A separately supplied nonnegative branch makes cross-section comparison reflective on that branch; neither unitarity nor the measured intensity supplies the branch. These are unitary on-shell diagnostics, not realizations by finite-range potentials or fits to nuclear data.",
         "inspect": [PREDICTION_CORE + ".PredictionContext.SamePredictionsAt",
                     PREDICTION_CORE + ".PredictionContext.CommonPredictionSectorAt",
                     ELASTIC_AMPLITUDE + ".reducedAmplitude", ELASTIC_AMPLITUDE + ".NonvacuousElasticSWaveAt"],
         "roots": [NUCLEAR_READOUT + ".a_nonnegative_branch_makes_cross_section_agreement_reflective",
                   NUCLEAR_READOUT + ".elastic_cross_section_equivalence_does_not_determine_complex_amplitudes"]},
        {"id": "nonempty-readouts", "title": "Having a Prediction Is Not Physical Validity",
         "question": "Target activity is the same shared existence condition used for predictions: one observable belongs to both the selected sector and the available band and has a predicted value. A total readout preserves and reflects that existence, even if it merges values. The phase, complex-amplitude and cross-section relations therefore have exactly the same active momentum sectors. No injectivity or approximation-stability premise is needed. Conversely, a singleton zero-momentum band has predictions under Lean's totalized formulas while violating the separately declared positive-momentum validity condition. This is a diagnostic of the formal domain boundary, not a physical zero-momentum scattering result.",
         "inspect": [PREDICTION_CORE + ".PredictionContext.ActivePredictionSectorAt",
                     PREDICTION_CORE + ".PredictionContext.mapValues",
                     APPROXIMATION_CORE + ".ApproximationContext.ActiveTargetSectorAt",
                     ELASTIC_AMPLITUDE + ".phaseApproximationContext"],
         "roots": [PREDICTION_CORE + ".active_prediction_sector_iff_value_readout",
                   NUCLEAR_READOUT + ".all_three_readouts_have_the_same_active_momentum_sector",
                   NUCLEAR_READOUT + ".active_totalized_readouts_do_not_establish_physical_validity"]},
        {"id": "approximation-meaning", "title": "What Controlled Approximation Quantifies Over",
         "question": "The generic contract needs both descriptions to be valid, one actual selected target prediction, and an approximate match for every target value on the selected available sector. In a multivalued model that is directed coverage, not closeness of every pair. For the deterministic scattering functions, the exact readbacks reduce this to positive momenta throughout the band, a nonempty selected intersection, and a uniform error bound. Neither a nonempty band nor a nonempty sector separately guarantees an active intersection. The absolute phase error for the constant function K(p)=shift against K(p)=0 is exactly |shift|.",
         "inspect": [APPROXIMATION_CORE + ".ApproximationContext", APPROXIMATION_CORE + ".ValidityContext",
                     APPROXIMATION_CORE + ".ApproximationContext.ControlledApproximation",
                     PREDICTION_CORE + ".PredictionContext.Approximates",
                     ELASTIC_AMPLITUDE + ".phaseApproximationContext", ELASTIC_AMPLITUDE + ".amplitudeApproximationContext"],
         "roots": [APPROXIMATION_CORE + ".controlled_approximation_iff_explicit_prediction_matches",
                   ELASTIC_AMPLITUDE + ".controlled_phase_approximation_iff_nonempty_sector_and_uniform_error",
                   ELASTIC_AMPLITUDE + ".controlled_amplitude_approximation_iff_nonempty_sector_and_uniform_error",
                   NUCLEAR_STABILITY + ".a_constant_inverse_amplitude_shift_has_exact_uniform_phase_error"]},
        {"id": "readout-convergence", "title": "Uniform Phase Convergence Is Not Uniform Amplitude Convergence",
         "question": "The constant analytic family K(p)=shift tends uniformly to K(p)=0 on 0<p<=1 as the positive shift tends to zero. Each member is elastic-unitary. At the moving momentum p=shift the imaginary amplitude difference is 1/(2 shift), so no member with shift<=1 has a uniform amplitude error at most 1/4 on this band. Nevertheless every fixed positive momentum has amplitude convergence, and any fixed band floor<=p<=1 with floor>0 has uniform amplitude convergence. Read the cutoff quantifiers: it may depend on the floor or fixed momentum, not on each momentum after a uniform cutoff is chosen. The shift changes the inverse scattering length across models, not the subtraction scale of one system. These are reduced, fixed-unit on-shell diagnostics, not finite-range potential realizations, historical nuclear fits, or regulator-removal claims.",
         "inspect": [ELASTIC_AMPLITUDE + ".reducedAmplitude", ELASTIC_AMPLITUDE + ".NonvacuousElasticSWaveAt",
                     APPROXIMATION_CORE + ".ApproximationContext.mapValues"],
         "roots": [NUCLEAR_STABILITY + ".inverse_amplitude_functions_converge_uniformly_on_the_positive_band",
                   NUCLEAR_STABILITY + ".the_moving_momentum_exposes_the_amplitude_error",
                   NUCLEAR_STABILITY + ".uniform_phase_control_and_unitarity_do_not_give_uniform_amplitude_control",
                   NUCLEAR_STABILITY + ".a_positive_momentum_floor_restores_uniform_amplitude_convergence",
                   NUCLEAR_STABILITY + ".every_fixed_positive_momentum_has_amplitude_convergence"]},
        {"id": "conditioned-inverse-readout", "title": "What Makes Inverse Reconstruction Stable?",
         "question": "KSW's label 8 gives the exact inverse K=p cot(delta)=ip+1/f in reduced units. Its error formula divides amplitude distance by the product of both amplitude magnitudes. A uniform positive floor on the actual predicted amplitudes therefore bounds the phase error; the floor is required only on the selected available sector. On the fixed band 1<=p<=2, bounding both real phase functions by one gives amplitude norms at least 1/3 and recovery error at most nine times the amplitude error. These are conditional error bounds derived here, not empirical error bars from the source or recovery of a unique phase angle or potential.",
         "inspect": [ELASTIC_AMPLITUDE + ".reducedAmplitude", ELASTIC_AMPLITUDE + ".amplitudeApproximationContext",
                     ELASTIC_AMPLITUDE + ".phaseApproximationContext"],
         "roots": [ELASTIC_AMPLITUDE + ".amplitude_distance_recovers_phase_distance",
                   ELASTIC_AMPLITUDE + ".controlled_amplitude_error_bounds_phase_error",
                   ELASTIC_AMPLITUDE + ".controlled_amplitude_approximation_recovers_the_phase",
                   NUCLEAR_STABILITY + ".bounded_phase_values_on_a_fixed_band_allow_stable_inverse_recovery"]},
        {"id": "small-amplitude-inverse-obstruction", "title": "A Momentum Floor Does Not Control the Inverse Error",
         "question": "At the same fixed positive-momentum band 1<=p<=2, the constant functions K=L and K=2L have exactly unitary amplitudes whose distance is at most 1/(2L). For every positive tolerance, some L>=1 gives controlled amplitude agreement but not phase agreement within 1/2. The functions vary the inverse scattering length across models and leave the large-scattering-length regime; they do not vary a regulator of one system. These on-shell diagnostics are not nuclear fits or finite-range potential realizations. The failure is small amplitude magnitude, not a threshold or zero-momentum artifact.",
         "inspect": [ELASTIC_AMPLITUDE + ".NonvacuousElasticSWaveAt", ELASTIC_AMPLITUDE + ".reducedAmplitude"],
         "roots": [NUCLEAR_STABILITY + ".large_phase_values_have_small_amplitude_separation",
                   NUCLEAR_STABILITY + ".exact_unitarity_and_a_positive_momentum_floor_do_not_control_inverse_recovery"]},
    ], (KSW_SOURCE + ".Fidelity", "PhysicsLogic.Framework.EffectiveRangeBoundStateExtraction"),
    definition_contract="tests/semantic_review/CheckNuclearTruncationDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckNuclearAmplitudeDefinitions.lean",
                          "tests/semantic_review/CheckKSWCanonicalFirstOrder.lean",
                          "tests/semantic_review/CheckKSWCompleteFirstOrder.lean",
                          "tests/semantic_review/CheckKSWComparableScales.lean",
                          "tests/semantic_review/CheckKSWUnitaryFirstOrder.lean",
                          "tests/semantic_review/CheckNuclearSourceExpansionDefinitions.lean",
                          "tests/semantic_review/CheckNuclearAmplitudeBounds.lean",
                          "tests/semantic_review/CheckNuclearSourceExpansionResults.lean",
                          "tests/semantic_review/CheckKSWSourceFirstOrderResults.lean",
                          "tests/semantic_review/CheckPredictiveReadoutDefinitions.lean",
                          "tests/semantic_review/CheckPredictiveReadoutResults.lean",
                          "tests/semantic_review/CheckScatteringReadouts.lean",
                          "tests/semantic_review/CheckControlledApproximationDefinitions.lean",
                          "tests/semantic_review/CheckControlledApproximationReadback.lean",
                          "tests/semantic_review/CheckEffectiveRangeContractDefinitions.lean",
                          "tests/semantic_review/CheckEffectiveRangeContractResults.lean",
                          "tests/semantic_review/CheckScatteringApproximationReadbacks.lean",
                          "tests/semantic_review/CheckScatteringReadoutConvergence.lean",
                          "tests/semantic_review/CheckScatteringInverseBounds.lean",
                          "tests/semantic_review/CheckScatteringInverseRecovery.lean",
                          "tests/semantic_review/CheckElasticSpecificationReduction.lean",
                          "tests/semantic_review/CheckElasticSpecificationBoundary.lean",
                          "tests/semantic_review/CheckKSWPointwiseUnitarity.lean",
                          "tests/semantic_review/CheckKSWObservableMatchingDefinitions.lean",
                          "tests/semantic_review/CheckKSWCoupledKinematics.lean",
                          "tests/semantic_review/CheckKSWObservableMatchingResults.lean",
                          "tests/semantic_review/CheckKSWObservableCoefficients.lean",
                          "tests/semantic_review/CheckKSWObservableRGDefinitions.lean",
                          "tests/semantic_review/CheckKSWObservableRGResults.lean",
                          "tests/semantic_review/CheckKSWEffectiveRangeMatching.lean",
                          "tests/semantic_review/CheckKSWScaleCancellationDefinitions.lean",
                          "tests/semantic_review/CheckKSWScaleCancellationResults.lean",
                          "tests/semantic_review/CheckKSWMSScopeDefinitions.lean",
                          "tests/semantic_review/CheckKSWMSScopeResults.lean",
                          "tests/semantic_review/CheckKSWNormalizationBoundary.lean",
                          "tests/semantic_review/CheckKSWContactCountingDefinitions.lean",
                          "tests/semantic_review/CheckKSWContactCountingResults.lean",
                          "tests/semantic_review/CheckKSWRunningWindowDefinitions.lean",
                          "tests/semantic_review/CheckKSWRunningWindowResults.lean",
                          "tests/semantic_review/CheckKSWContactInterpretationDefinitions.lean",
                          "tests/semantic_review/CheckKSWContactInterpretationResults.lean",
                          "tests/semantic_review/CheckKSWContactMatchingResults.lean",
                          "tests/semantic_review/CheckKSWContactChainDefinitions.lean",
                          "tests/semantic_review/CheckKSWContactChainResults.lean",
                          "tests/semantic_review/CheckKSWBubbleRequirementDefinitions.lean",
                          "tests/semantic_review/CheckKSWBubbleRequirementResults.lean",
                          "tests/semantic_review/CheckKSWMatchedAmplitudeResults.lean"),
    inspection_import=KSW_SOURCE + ".Fidelity",
    display_open_namespaces=(ELASTIC_AMPLITUDE, APPROXIMATION_CORE, KSW_CHAINS),
)

SPATIAL_CONSUMER = "PhysicsLogicConsumer.CondensedMatter.SpatialScreening"
GAUGE_VALUES = SPATIAL_CONSUMER + ".GaugeValues"
GAUGE_CORE = "PhysicsLogic.Philosophy.SymmetryAndGauge"
SPATIAL_CURRENT = "PhysicsLogic.Framework.SpatialCurrentResponse"
TRANSVERSE_RESPONSE = "PhysicsLogic.Framework.TransverseMeissnerScreening"
GAUGE_CURRENT_PAGE = ReviewPage(
    "GaugeIndependentCurrent.html", "Gauge Independence Is Not State Identification",
    "Inspect when a current is independent of the vector potential and whether it identifies the magnetic field.",
    "This is one static complex Fourier mode at the fixed nonzero wavevector (1,1,0), with B=i q cross A and J=K A. The represented physical object is this magnetic amplitude, not a whole electromagnetic state, material, vacuum or measurement record. Only transverse magnetic amplitudes have representatives. The two anisotropic response tensors and probes are synthetic choices. Gauge independence does not by itself establish the Ward identity, a microscopic response calculation, stability, bulk field exclusion or empirical adequacy. No boundary-value problem, negative-wavevector reality condition, dynamical electric field or zero-wavevector limit is encoded here. Human semantic review remains pending.",
    "PhysicsLogic / Nambu 1960", "../papers/Nambu1960.html",
    "Original p. 657, equations (5.1)-(5.4), keeps spatial q finite and distinguishes tensor current response from its vanishing on longitudinal vector potentials. Page 658 retains regularization qualifications and nonzero transverse vertex corrections. The magnetic-representative classification and response-inversion examples below are independent finite-dimensional diagnostics of those distinctions, not formulas or material predictions attributed to Nambu.",
    SPATIAL_CONSUMER, "tests/consumer", "tests/semantic_review/CheckSpatialGaugeResults.lean",
    GAUGE_VALUES, GAUGE_VALUES + ".every_transverse_field_has_one_attained_current", [
        {"id": "representative-orbits", "title": "The Field, Not the Potential, Labels the Representation",
         "question": "At q=(1,1,0), compute the curl amplitude including the Fourier factor i. Does equality of that field hold exactly when the potentials differ by a complex multiple of q? Inspect both directions and the resulting physical-state interpretation and orbit-completeness laws.",
         "inspect": [GAUGE_VALUES + ".magneticAmplitude", GAUGE_VALUES + ".representation", SPATIAL_CONSUMER + ".direction"],
         "roots": [SPATIAL_CONSUMER + ".direction_is_nonzero",
                   GAUGE_VALUES + ".magnetic_amplitude_is_gauge_invariant",
                   GAUGE_VALUES + ".equal_magnetic_fields_iff_gauge_related",
                   GAUGE_VALUES + ".gauge_orbits_preserve_and_exhaust_the_selected_field_representations"]},
        {"id": "attained-current", "title": "Representative Independence Requires an Actual Representative",
         "question": "The Ward contraction makes the current gauge invariant. With the proved orbit classification, this gives one attained current shared by all representatives of a transverse field. A nonzero longitudinal magnetic amplitude has no representative in this mode model, so empty agreement must not count as a physical current value. The word physical here denotes representative independence, not experimental validation.",
         "inspect": [SPATIAL_CURRENT + ".WardContractionAt", GAUGE_CORE + ".RepresentationContext.ValueIsPhysicalAt"],
         "roots": [GAUGE_CORE + ".physical_value_at_iff_one_attained_value",
                   GAUGE_VALUES + ".represented_fields_are_exactly_transverse",
                   GAUGE_VALUES + ".ward_response_is_an_invariant_quantity",
                   GAUGE_VALUES + ".physical_current_value_iff_the_field_is_transverse",
                   GAUGE_VALUES + ".a_longitudinal_field_has_no_representative_or_physical_current"]},
        {"id": "forward-versus-inverse", "title": "One Well-Defined Current Need Not Identify the Field",
         "question": "One nonzero Ward-compatible tensor is blind to the first transverse polarization but responds to the other. The first probe and zero potential therefore produce the same current despite distinct magnetic amplitudes. The original tensor, with two nonzero transverse eigenvalues, supplies the positive control: its full current distinguishes exactly the magnetic amplitudes, not their gauge-dependent potential representatives.",
         "inspect": [GAUGE_VALUES + ".partialKernel", SPATIAL_CONSUMER + ".kernel",
                     SPATIAL_CONSUMER + ".probe", SPATIAL_CONSUMER + ".otherProbe"],
         "roots": [GAUGE_VALUES + ".partial_kernel_retains_the_ward_identity",
                   GAUGE_VALUES + ".a_gauge_independent_nonzero_response_need_not_distinguish_magnetic_fields",
                   GAUGE_VALUES + ".the_full_response_distinguishes_exactly_the_magnetic_fields",
                   SPATIAL_CONSUMER + ".transverse_currents_are_computed"]},
    ], (TRANSVERSE_RESPONSE, GAUGE_CORE),
    definition_contract="tests/semantic_review/CheckSpatialGaugeDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckGaugeValueDefinitions.lean",
                          "tests/semantic_review/CheckGaugeValueResults.lean"),
    display_open_namespaces=(SPATIAL_CURRENT, GAUGE_CORE),
)

COVARIANCE = "PhysicsLogic.Philosophy.Covariance"
SPACETIME_REDESCRIPTION = LIGHT_CONE + ".Redescription"
SPACETIME_REDESCRIPTION_PAGE = ReviewPage(
    "SpacetimeRedescription.html", "The Same Interval Is Not the Same Event",
    "A fixed Lorentz boost tests law covariance separately from physical interpretation.",
    "Events are reference-chart (ct,x) pairs in common length units. Two inertial charts share an origin; true selects the chart with beta=3/5 and gamma=5/4, false the reference chart. The inverse boost decodes each description into that reference chart. The comparison uses the identical numerical boost either with the chart changed or with the chart fixed. It preserves every selected squared-interval constraint, not a full dynamical theory. The actual timelike example is (1,0) mapped to (5/4,-3/4), both in the future cone. Reference coordinates fix the interpretation; they are not a preferred frame of nature. This does not establish empirical event identification, general covariance, curved-spacetime gauge equivalence, or a full theory of observers. Human semantic review remains pending.",
    "PhysicsLogic / Minkowski 1908", "../papers/Minkowski1908.html",
    "Original German separate print, section I, printed pp. 1-3: worldpoints, coordinate changes, and the upper hyperboloid c^2 t^2-x^2-y^2-z^2=1. Page 3 was visually checked. The active-versus-passive comparison here is an independent diagnostic, not a theorem or numerical example attributed to Minkowski. It reuses the consumer's explicit boost and interval rather than importing paper countermodels.",
    LIGHT_CONE, "tests/consumer", "tests/semantic_review/CheckSpacetimeRedescriptionResults.lean",
    SPACETIME_REDESCRIPTION, SPACETIME_REDESCRIPTION + ".the_interpretation_bridge_requires_changing_the_chart", [
        {"id": "chart-interpretation", "title": "What Does Each Coordinate Pair Represent?",
         "question": "Inspect the two chart maps and their inverse. The representation relation identifies an event through these actual maps, not through equal intervals. The shared readback requires a total, single-valued interpretation explicitly; the concrete inverse calculation establishes it here.",
         "inspect": [SPACETIME_REDESCRIPTION + ".Description", SPACETIME_REDESCRIPTION + ".coordinates",
                     SPACETIME_REDESCRIPTION + ".decodedEvent", SPACETIME_REDESCRIPTION + ".eventInterpretation"],
         "roots": [COVARIANCE + ".same_physical_situation_iff_equal_decoded_situations"] +
                  [SPACETIME_REDESCRIPTION + "." + name for name in (
                      "decoded_coordinates", "coordinates_decoded_event", "represents_iff_decoded_event",
                      "same_event_iff_equal_decoded_coordinates")]},
        {"id": "covariance-without-identity", "title": "The Constraint Survives While the Event Moves",
         "question": "The same admissible comparison underlies both the law and interpretation contexts. There are actual comparisons, not an empty covariance scope. Keeping the chart fixed moves the timelike event although its interval and future orientation are retained. Nonvacuous law covariance alone only guarantees a comparison, not a solution; this example separately supplies actual solutions at squared interval one.",
         "inspect": [SPACETIME_REDESCRIPTION + ".comparison", SPACETIME_REDESCRIPTION + ".intervalCovariance",
                     COVARIANCE + ".LawCovarianceContext.NonvacuousLawCovariant", LIGHT_CONE + ".boost"],
         "roots": [LIGHT_CONE + ".lorentz_boost_preserves_the_interval",
                   SPACETIME_REDESCRIPTION + ".the_fixed_boost_is_nonvacuously_covariant_in_either_chart",
                   SPACETIME_REDESCRIPTION + ".an_active_boost_preserves_the_future_interval_but_moves_the_event"]},
        {"id": "passive-identity", "title": "Different Coordinates Can Describe the Same Event",
         "question": "Changing the chart along with the coordinates decodes back to the original event. The positive example has unequal numerical coordinates and one common represented event. Compare its coordinate pair directly with the active example: it is the chart interpretation, not the interval calculation, that changes the answer.",
         "inspect": [COVARIANCE + ".PhysicalRedescriptionContext.SamePhysicalSituation",
                     COVARIANCE + ".PhysicalRedescriptionContext.InterpretationBridge"],
         "roots": [SPACETIME_REDESCRIPTION + ".changing_the_chart_preserves_the_represented_event",
                   SPACETIME_REDESCRIPTION + ".a_passive_boost_describes_the_same_event_with_different_coordinates"]},
    ], (COVARIANCE, CAUSAL_LOCALITY),
    definition_contract="tests/semantic_review/CheckSpacetimeRedescriptionDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckCovarianceDefinitions.lean",
                          "tests/semantic_review/CheckCovarianceResults.lean"),
    display_open_namespaces=(LIGHT_CONE, COVARIANCE),
)

REALIZATION = "PhysicsLogic.Paradigm.ReductionAndEmergence"
REDUCTION_POSITIONS = "PhysicsLogic.Paradigm.ReductionAndOntologyPositions"
REALIZER_PREDICTION = STATMECH_MODULE + ".RealizerPrediction"
STATE_SUFFICIENCY = STATMECH_MODULE + ".StateSufficiencyReuse"
INITIAL_ENSEMBLE = STATMECH_MODULE + ".InitialEnsembleReuse"
STATE_PREDICTION = "PhysicsLogic.Framework.InitialEnsemblePrediction"
SELECTED_AUTONOMY_PAGE = ReviewPage(
    "SelectedBehaviorAutonomy.html", "One Robust Prediction Is Not Closed Evolution",
    "Inspect the selected-behavior quantifier in reduction and emergence against actual oscillator dynamics.",
    "The dimensionless unit-frequency oscillator rotates (q,p); a third full-state coordinate is unchanged and is not retained. The two-component observation is linked to the actual three-coordinate propagator. A behavior is a time and a future value, not a named atom. Macro exhibition means that this time/value pair is possible from one compatible initial state; robust realization requires the same future value from every compatible initial state. AutonomousEmergenceAt concerns this selected behavior. It does not quantify over every future behavior or assert Markov prediction. The positive comparison retains (q,p), with exact closed prediction despite the unrecoverable third coordinate. Position alone has robust predictions exactly when sin(t)=0, but even an arbitrary nonmeasurable function of its present value cannot predict its quarter-period value. These exact diagnostics supply no heat bath, damping approximation, universal emergence criterion, or human semantic approval.",
    "PhysicsLogic / Mori 1965", "../papers/Mori1965.html",
    "Mori's original pp. 423-427 distinguish the exact reduced equation, past dependence, and contributions from omitted degrees of freedom; p. 425 was visually checked. Zwanzig 1973, pp. 215-216, separately states an exact generalized equation and an approximately Markovian example. The oscillator and the half-period/quarter-period comparison are independent diagnostics, not calculations or claims attributed to either paper. The selected-behavior readback clarifies the existing contract without changing its meaning. Human review remains pending.",
    STATMECH_MODULE, "tests/consumer", "tests/semantic_review/CheckRealizerPredictionResults.lean",
    REALIZER_PREDICTION, REALIZER_PREDICTION + ".selected_behavior_autonomy_does_not_supply_effective_state_closure", [
        {"id": "actual-evolution", "title": "Retain Two Coordinates of One Actual Evolution",
         "question": "Inspect the full propagator, the observed pair, and the scalar position. The third coordinate is preserved but omitted. The two-component evolution composes in time; no independent future observation is assigned by a label.",
         "inspect": [INITIAL_ENSEMBLE + ".propagator", STATE_SUFFICIENCY + ".update",
                     STATE_SUFFICIENCY + ".retainedState", STATE_SUFFICIENCY + ".position"],
         "roots": [REALIZER_PREDICTION + ".the_retained_pair_is_the_actual_full_propagator_readout",
                   STATE_SUFFICIENCY + ".the_selected_rotation_composes_without_the_hidden_coordinate"]},
        {"id": "selected-realizers", "title": "Every Realizer, but Only the Selected Behavior",
         "question": "Inspect all three realization fields and the meaning of the actual time/value behavior. Two distinct realizing microstates already supply nonemptiness. The readback keeps macro exhibition and support by every realizer; neither a single favorable microstate nor a different future for each realizer is enough.",
         "inspect": [REALIZATION + ".RealizationContext", REDUCTION_POSITIONS + ".AutonomousEmergenceAt",
                     REALIZER_PREDICTION + ".predictionRealization"],
         "roots": [REDUCTION_POSITIONS + ".autonomous_emergence_iff_distinct_realizers_and_supported_behavior",
                   REALIZER_PREDICTION + ".every_retained_pair_has_distinct_full_realizers",
                   REALIZER_PREDICTION + ".the_actual_projected_prediction_has_a_derivation_bridge",
                   REALIZER_PREDICTION + ".selected_robust_prediction_iff_every_compatible_initial_state_agrees"]},
        {"id": "closed-pair", "title": "Closed Prediction Does Not Require Full Microstate Recovery",
         "question": "The pair's robust future value is exactly its computed rotation. Derivational reduction and robust multiple realization coexist, while the unobserved third initial coordinate cannot be uniquely recovered. Inspect the separate technical closure contract, with one measurable update for all compatible initial states at each ordered pair of observation times.",
         "inspect": [REDUCTION_POSITIONS + ".DerivationalReductionAt", REALIZATION + ".RealizationContext.UniqueMicroRecovery",
                     STATE_PREDICTION + ".MeasurableStateClosureOn"],
         "roots": [REALIZER_PREDICTION + ".the_pair_prediction_is_exactly_the_computed_rotation",
                   REALIZER_PREDICTION + ".a_closed_pair_description_does_not_uniquely_recover_the_full_initial_state",
                   REALIZER_PREDICTION + ".the_pair_prediction_is_both_derivationally_reduced_and_robust",
                   STATE_SUFFICIENCY + ".the_retained_subsystem_has_exact_measurable_prediction_closure"]},
        {"id": "time-scope", "title": "Half-Period Agreement Does Not Supply Quarter-Period Prediction",
         "question": "At half a period, q(t)=-q(0) for every hidden momentum. At a quarter period, q(t)=p(0), which is not fixed by the present position. Inspect the exact sin(t)=0 criterion and the incompatible full initial states. A correct selected prediction must not be generalized to closure at every future time.",
         "inspect": [STATE_SUFFICIENCY + ".position", REALIZER_PREDICTION + ".predictionRealization"],
         "roots": [REALIZER_PREDICTION + ".a_robust_scalar_prediction_requires_the_missing_momentum_coefficient_to_vanish",
                   REALIZER_PREDICTION + ".one_robust_half_period_prediction_does_not_supply_closed_position_evolution"]},
    ], TYPICALITY_PAGE.build_modules,
    definition_contract="tests/semantic_review/CheckRealizerPredictionDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckRealizationDefinitions.lean",
                          "tests/semantic_review/CheckRealizationResults.lean",
                          "tests/semantic_review/CheckStateClosureDefinitions.lean"),
    display_open_namespaces=(STATE_SUFFICIENCY, REALIZATION, REDUCTION_POSITIONS, STATE_PREDICTION),
)

SAMPLING_FRAMEWORK = "PhysicsLogic.Framework.EquilibriumSampling"
FINITE_KERNEL = "PhysicsLogic.Framework.FiniteTransitionKernel"
PERIODIC_SAMPLING = "PhysicsLogicConsumer.PeriodicSampling"
SAMPLING_UNIFORM = PERIODIC_SAMPLING + ".UniformControl"
PERIODIC_SAMPLING_PAGE = ReviewPage(
    "PeriodicSampling.html", "Balance Is Not Relaxation",
    "One explicit two-state sampler separates a stationary law, a prepared distribution, and an empirical average.",
    "Two equal-energy states have canonical weights 1/2 at beta=1. At each update the state switches with probability p and stays with probability 1-p; stochasticity holds exactly for 0 <= p <= 1. Prepared laws start at either definite state. For p=1 every trajectory alternates, every state is reachable, and detailed balance holds, but the prepared law stays distance 1/2 from equilibrium in one state probability. The empirical mean of the signed observation nevertheless converges, with error at most 1/N for each nonempty sample. For 0 < p < 1 the prepared law and signed ensemble mean converge; p=3/4 supplies an alternating, decaying mode. Steps are algorithmic updates, not physical time. Reachability permits zero steps to the initial state. The empty sample is totalized by Lean but is not used as an empirical estimate. This is an independent finite diagnostic, not either original spatial or gauge algorithm. Human semantic review remains pending.",
    "PhysicsLogic / Metropolis 1953", "../papers/Metropolis1953.html",
    "Metropolis et al., original Los Alamos report pp. 6-8, especially p. 8: canonical approach, connectivity, counting rejected moves in averages, and the unestablished approach rate. Original report p. 8 was visually checked. Creutz 1980 section II and the finite-run comparisons concern a different full-group heat-bath update. The period-two counterexample and explicit error bound are not attributed to either paper; they test which abstract assumptions suffice. The original proposal rules may provide additional structure absent from this diagnostic.",
    PERIODIC_SAMPLING, "tests/consumer", "tests/semantic_review/CheckPeriodicSamplingResults.lean",
    PERIODIC_SAMPLING, PERIODIC_SAMPLING + ".balance_and_reachability_do_not_supply_distribution_convergence", [
        {"id": "stationary-law", "title": "What Is Preserved by Detailed Balance?",
         "question": "Inspect the actual transition matrix, canonical weights, nonnegative normalized probabilities, and the stationarity equation. A positive weighted transition follows from stochastic normalization; it does not assert relaxation from another preparation.",
         "inspect": [PERIODIC_SAMPLING + ".update", PERIODIC_SAMPLING + ".target",
                     FINITE_KERNEL + ".StochasticAt", FINITE_KERNEL + ".DetailedBalanceAt",
                     FINITE_KERNEL + ".NonvacuousFiniteStationaryUpdateAt"],
         "roots": [FINITE_KERNEL + ".nonvacuous_stationary_update_iff_stochastic_normalized_stationary"] +
                  [PERIODIC_SAMPLING + "." + name for name in (
                      "the_target_is_the_equal_energy_canonical_distribution",
                      "stochasticity_has_exactly_the_probability_interval",
                      "actual_balance_and_stationarity_hold_throughout_the_probability_interval",
                      "every_prepared_iterate_is_a_probability_distribution")]},
        {"id": "periodic-law", "title": "Reachable and Balanced, Yet Never Close to Equilibrium",
         "question": "The signed observation is an actual eigenmode with eigenvalue 1-2p. At p=1 it alternates without decaying. The exact iterate and the deterministic trajectory agree, while the probability of true stays distance 1/2 from its canonical value for every step and either initial state.",
         "inspect": [PERIODIC_SAMPLING + ".prepared", PERIODIC_SAMPLING + ".trajectory",
                     FINITE_KERNEL + ".evolveSteps", FINITE_KERNEL + ".conditionalMean"],
         "roots": [PERIODIC_SAMPLING + "." + name for name in (
             "the_signed_observation_is_the_actual_update_mode",
             "every_finite_preparation_has_its_actual_state_weights", "a_positive_switch_can_reach_every_state",
             "the_alternating_trajectory_is_the_actual_prepared_law",
             "the_prepared_distribution_stays_a_fixed_distance_from_equilibrium")]},
        {"id": "sample-average", "title": "An Empirical Average Can Still Converge",
         "question": "The sum runs over actual trajectory observations at steps 0 through N-1. Cancellation bounds its absolute value by one, hence the mean error by 1/N for N>0. The tolerance theorem supplies one positive cutoff for both initial states and every later count. This is not a general Monte Carlo error estimate or a claim that a finite burn-in makes a law exactly canonical.",
         "inspect": [PERIODIC_SAMPLING + ".sampleMean", PERIODIC_SAMPLING + ".signal",
                     FINITE_KERNEL + ".observableMean"],
         "roots": [PERIODIC_SAMPLING + "." + name for name in (
             "the_signed_trajectory_has_the_exact_alternating_value", "the_actual_empirical_sum_has_a_uniform_bound",
             "every_nonempty_sample_has_the_actual_inverse_count_error",
             "all_alternating_sample_averages_converge_despite_failed_distribution_convergence")]},
        {"id": "restored-relaxation", "title": "The Modulus, Not the Sign, Must Contract",
         "question": "Strictly positive switching and holding give |1-2p|<1. The shared theorem requires an actually calculated eigenmode and modulus below one, not a nonnegative eigenvalue. At p=3/4 the eigenvalue is -1/2: oscillations decay and the prepared law approaches the canonical law. Endpoints p=0 and p=1 are deliberately excluded.",
         "inspect": [FINITE_KERNEL + ".conditionalMean", PERIODIC_SAMPLING + ".update"],
         "roots": [FINITE_KERNEL + ".an_absolutely_contracting_mode_has_zero_asymptotic_mean",
                   PERIODIC_SAMPLING + ".positive_switching_and_holding_restore_relaxation",
                   PERIODIC_SAMPLING + ".a_negative_relaxation_mode_still_converges"]},
        {"id": "probability-error", "title": "What Is the Controlled Error?",
         "question": "The description is a law on the actual two states; valid descriptions have nonnegative weights summing to one. Each observable selects one state probability, with absolute error. The shared controlled-approximation contract reduces exactly to normalization of both laws and a bound for both state readouts. The actual prepared error is |1-2p|^N/2. This is not a trajectory-estimator variance or a confidence interval.",
         "inspect": [SAMPLING_UNIFORM + ".lawComparison", FINITE_KERNEL + ".NormalizedWeightsAt"],
         "roots": [SAMPLING_UNIFORM + ".law_comparison_iff_normalized_statewise_error",
                   SAMPLING_UNIFORM + ".the_actual_statewise_error_is_the_mode_modulus"]},
        {"id": "uniform-band", "title": "One Cutoff for a Declared Parameter Band",
         "question": "For a fixed positive gap eta <= 1/2 and eta <= p <= 1-eta, the error is at most (1-2eta)^N/2. A single cutoff depends on eta and the tolerance, but works for every update probability in this band, both initial states, both state readouts, and every later step. Every fixed 0<p<1 belongs to such a band. The algebraic error bound alone does not assert that an arbitrary real p defines valid probabilities; the physical cutoff theorem retains the positive-gap conditions.",
         "inspect": [SAMPLING_UNIFORM + ".lawComparison", PERIODIC_SAMPLING + ".update"],
         "roots": [SAMPLING_UNIFORM + "." + name for name in (
             "a_gap_from_both_endpoints_bounds_every_prepared_error",
             "a_fixed_positive_gap_gives_one_uniform_relaxation_cutoff",
             "the_library_certifies_eventual_control_on_every_gapped_band",
             "each_positive_update_eventually_has_controlled_equilibrium_error")]},
        {"id": "nonuniform-burn-in", "title": "Every Update Converges, Yet No Common Burn-In Works",
         "question": "For any proposed count N, the actual update p=1/[8(N+1)] still has state-probability error at least 3/8 at step N. Each selected p is fixed throughout that run, not varied from step to step. The reflected update 1-p has the same obstruction near the periodic endpoint. Both remain strictly between zero and one, hence converge individually. The local parameter formulas are exposed in the Lean statements. Thus no single burn-in gives error at most 1/4 uniformly over all positive switching and holding probabilities. This illustrates the source's missing rate guarantee, not a computed rate for its spatial algorithm.",
         "inspect": [SAMPLING_UNIFORM + ".lawComparison", PERIODIC_SAMPLING + ".prepared"],
         "roots": [SAMPLING_UNIFORM + "." + name for name in (
             "a_positive_slow_update_has_large_error_at_any_proposed_count",
             "a_near_periodic_update_also_has_large_error_at_any_proposed_count",
             "pointwise_control_does_not_give_a_parameter_independent_burn_in")]},
    ], (SAMPLING_FRAMEWORK, "PhysicsLogic.Framework.CanonicalGibbsNormalization"),
    definition_contract="tests/semantic_review/CheckPeriodicSamplingDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckFiniteSamplingDefinitions.lean",
                          "tests/semantic_review/CheckFiniteSamplingResults.lean",
                          "tests/semantic_review/CheckControlledApproximationDefinitions.lean",
                          "tests/semantic_review/CheckControlledApproximationReadback.lean",
                          "tests/semantic_review/CheckSamplingUniformDefinitions.lean",
                          "tests/semantic_review/CheckSamplingUniformResults.lean"),
    display_open_namespaces=(FINITE_KERNEL, "Filter", SAMPLING_UNIFORM),
)

REJECTED_MOVES = "PhysicsLogicConsumer.RejectedMoves"
REJECTED_MOVES_PAGE = ReviewPage(
    "RejectedMoves.html", "Deleting Rejections Changes the Sample",
    "Convergence does not repair bias caused by keeping only accepted events.",
    "The independent two-state energy model has E(false)=0, E(true)=log 2 and beta=1. Fresh symmetric proposals switch with probability q; Metropolis acceptance is min(1,exp(E(before)-E(after))). Rejection repeats the old configuration, while an accepted self-proposal is a distinct event that also leaves it unchanged. Physical results retain 0<q<=1. The conditional accepted-event kernel comes from summing the actual masses for zero, one, or more preceding rejections. Its invariant law is proportional to canonical weight times acceptance rate, not to the canonical weight alone. At q=1/2 both chains converge from the specified definite preparation, but the high-energy limits are 1/3 and 2/5. Inverse acceptance-rate weighting restores the stationary canonical law. This is not the original rigid-disk simulation, a process in physical time, a jump chain that records only configuration changes, or a finite-sample accuracy guarantee. Human semantic review remains pending.",
    "PhysicsLogic / Metropolis 1953", "../papers/Metropolis1953.html",
    "Original Los Alamos report, printed pp. 6-8, especially the p. 8 explanation that deleting forbidden attempts changes relative populations. The original p. 8 was read and visually inspected. The finite energy levels, proposal parameter, geometric waiting calculation, two convergent kernels, and reweighting identity are independent diagnostics, not numerical results or further theorems attributed to the authors. Reweighting is proved for a stationary event law, not for the random error of a finite-run estimator.",
    REJECTED_MOVES, "tests/consumer", "tests/semantic_review/CheckRejectedMovesResults.lean",
    REJECTED_MOVES, REJECTED_MOVES + ".deleting_rejections_changes_the_limit_even_when_both_chains_converge", [
        {"id": "canonical-proposal", "title": "The Actual Energy, Proposal, and Acceptance Rule",
         "question": "Inspect the energy difference inside the exponential and the symmetric proposal, including its self-proposals. The computed canonical weights are 2/3 and 1/3. Acceptance rates are state dependent: 1-q/2 in the lower-energy state and one in the higher-energy state.",
         "inspect": [REJECTED_MOVES + "." + name for name in ("energy", "target", "proposal", "acceptance", "acceptanceRate")],
         "roots": [REJECTED_MOVES + "." + name for name in (
             "the_actual_boltzmann_acceptance_values", "the_target_is_the_computed_canonical_distribution",
             "the_symmetric_proposal_and_actual_acceptance_rates")]},
        {"id": "repeat-the-old-state", "title": "A Rejection and an Accepted Self-Proposal Are Different Events",
         "question": "The full transition adds all rejected mass to the old configuration. At q=1/2, staying in the low-energy state has probability 3/4 per attempt, but accepted self-proposals contribute only 1/2. The accepted-only chain still has self-transitions: it must not be confused with a chain that discards every unchanged configuration.",
         "inspect": [REJECTED_MOVES + ".acceptedMass", REJECTED_MOVES + ".attempts", REJECTED_MOVES + ".retained"],
         "roots": [REJECTED_MOVES + "." + name for name in (
             "the_attempt_kernel_retains_rejected_mass", "actual_attempts_preserve_the_canonical_law",
             "accepted_self_proposals_are_not_rejected_moves")]},
        {"id": "first-accepted-event", "title": "Derive the Conditional Transition by Waiting Through Rejections",
         "question": "Fresh independent attempts give a factor (1-acceptanceRate)^k for k preceding rejections at the unchanged old state. The finite sum includes k=0 through N-1. Its nonnegative mass over destinations, plus the probability of still waiting, is exactly one. Positive acceptance rate makes the first-accepted transition converge to the row-normalized accepted mass.",
         "inspect": [REJECTED_MOVES + ".firstAcceptedBy", REJECTED_MOVES + ".acceptanceRate", REJECTED_MOVES + ".retained"],
         "roots": [REJECTED_MOVES + "." + name for name in (
             "every_physical_proposal_has_positive_acceptance_rate",
             "first_acceptance_and_survival_have_total_probability_one",
             "waiting_through_rejections_gives_the_retained_transition")]},
        {"id": "event-selected-law", "title": "Which Distribution Do Accepted Events Select?",
         "question": "Starting from the canonical ensemble, sum actual incoming accepted masses and condition on acceptance. The conditioning theorem retains a strictly positive event probability. The resulting state law is proportional to canonical weight times the state's acceptance rate. The displayed rational weight identities are algebraic; the neighboring theorem supplies normalization and detailed balance on the physical domain. The accepted-event law differs from the law for the original attempt clock.",
         "inspect": [REJECTED_MOVES + ".retainedLaw", REJECTED_MOVES + ".acceptedMass"],
         "roots": [REJECTED_MOVES + "." + name for name in (
             "retained_events_have_the_acceptance_weighted_canonical_law", "the_retained_law_has_computed_state_weights",
             "the_retained_chain_is_stochastic_and_balanced")]},
        {"id": "convergent-but-biased", "title": "Both Chains Converge, but the Limits Differ",
         "question": "For every physical q>0 the retained law overrepresents the high-energy state by q/[3(3-q)]. At q=1/2 the full chain and accepted-only chain are computed refreshes with factors 3/4 and 5/6. The shared convergence theorem yields different limits, 1/3 and 2/5, from the same initial state. This is selection bias, not nonconvergence.",
         "inspect": [REJECTED_MOVES + ".prepared", REJECTED_MOVES + ".target", REJECTED_MOVES + ".retainedLaw",
                     FINITE_KERNEL + ".refresh"],
         "roots": [REJECTED_MOVES + ".deleting_rejections_biases_the_high_energy_population",
                   REJECTED_MOVES + ".both_concrete_chains_are_computed_refreshes"]},
        {"id": "stationary-correction", "title": "What Does Inverse-Rate Weighting Restore?",
         "question": "Divide each stationary accepted-event weight by its acceptance rate and renormalize. This recovers the canonical state law for the stated positive-proposal domain. It does not claim that a random finite ratio estimator is unbiased or has a certified error bar.",
         "inspect": [REJECTED_MOVES + ".reweightedLaw", REJECTED_MOVES + ".acceptanceRate"],
         "roots": [REJECTED_MOVES + ".inverse_acceptance_weighting_recovers_the_stationary_canonical_law"]},
    ], PERIODIC_SAMPLING_PAGE.build_modules,
    definition_contract="tests/semantic_review/CheckRejectedMovesDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckFiniteSamplingDefinitions.lean",),
    display_open_namespaces=(FINITE_KERNEL, "Filter"),
)

SCF_MODULE = "PhysicsLogic.Papers.KohnSham1965"
SCF_ENERGY = SCF_MODULE + ".Countermodels.OrbitalDiagnostics"
SCF_ENERGY_PAGE = ReviewPage(
    "SelfConsistentEnergy.html", "Self-Consistency and Energy Accounting",
    "An unchanged energy is not a self-consistent density: inspect the exact residual in a finite Hartree model.",
    "These are two-site, one-particle Hartree diagnostics with a fixed positive-definite interaction, not a continuum Coulomb solution, a general exchange-correlation error bound, or a failed algorithm attributed to Kohn-Sham. The stationary-state and iteration examples are independent finite tests of distinct logical steps.",
    "PhysicsLogic / Kohn-Sham 1965", "../papers/KohnSham1965.html",
    "Source motivation: Kohn-Sham 1965, A1133-A1134, equations (2.1), (2.4)-(2.10), especially the self-consistency paragraph before (2.10). The original PDF page A1134 was inspected directly. The paper's equations use one self-consistent density in the Hamiltonian, occupied orbitals and double-counting terms. The algebraic defect theorem permits arbitrary real input profiles; positive normalized trial profiles make the physical diagnostic explicit. Positive definiteness and the coefficient five belong to this selected matrix, not to arbitrary XC functionals. No finite-tolerance accuracy or convergence guarantee is attributed to the original paper. Human semantic review remains pending.",
    SCF_MODULE, ".", "tests/semantic_review/CheckSCFEnergyResults.lean",
    SCF_ENERGY, SCF_ENERGY + ".zero_energy_changes_do_not_certify_self_consistency",
    [
        {"id": "stationarity", "title": "Stationary Does Not Mean Minimal",
         "question": "The excited site state is normalized and its actual Rayleigh quotient has zero directional derivative in every direction, yet a normalized state has lower energy. Which definition asks for a derivative, and which compares all candidates?",
         "inspect": [SCF_ENERGY + ".RayleighStationaryAt", SCF_ENERGY + ".MinimizesAt", SCF_ENERGY + ".exactHamiltonian"],
         "roots": [SCF_ENERGY + ".a_stationary_normalized_state_need_not_minimize_the_energy"]},
        {"id": "actual-model", "title": "The Density Really Builds the Hamiltonian",
         "question": "Inspect the half-weighted Hartree energy, its actual directional derivative, Hermitian frozen Hamiltonian and positive unit-number trial densities. These are computed from a specified interaction matrix, not arbitrary flags for physical admissibility.",
         "inspect": [SCF_ENERGY + ".interaction", SCF_ENERGY + ".hartreeEnergy", SCF_ENERGY + ".hartreeHamiltonian", SCF_ENERGY + ".density"],
         "roots": [SCF_ENERGY + ".the_finite_hartree_potential_is_the_actual_energy_derivative",
                   SCF_ENERGY + ".the_hartree_hamiltonian_is_hermitian", SCF_ENERGY + ".the_trial_charge_profiles_are_computed"]},
        {"id": "ground-updates", "title": "Each Update Can Be Correct While the Iteration Fails",
         "question": "The two unequal trial densities alternate under actual frozen-Hamiltonian ground-state updates. A balanced self-consistent state exists and minimizes the total energy. Neither fact establishes convergence to that state; the primary statement retains the nonzero density jump and energy error despite zero successive energy differences.",
         "inspect": [SCF_ENERGY + ".SelfConsistentAt", SCF_ENERGY + ".iteration", SCF_ENERGY + ".totalEnergy"],
         "roots": [SCF_ENERGY + ".each_update_really_selects_a_ground_state",
                   SCF_ENERGY + ".the_balanced_fixed_point_minimizes_the_actual_total_energy"]},
        {"id": "input-output-defect", "title": "Which Density Enters the Energy Subtraction?",
         "question": "For a normalized eigenvector of the Hamiltonian frozen at the input charge, the output total energy minus eigenvalue-minus-input-Hartree-energy equals the Hartree quadratic form of output minus input density. Its positive definiteness makes the subtraction exact precisely when the densities agree in this model. A concrete update gives -1/20 from the premature subtraction, versus actual energy 63/20.",
         "inspect": [SCF_ENERGY + ".EigenvectorAt", SCF_ENERGY + ".hartreeEnergy", SCF_ENERGY + ".totalEnergy"],
         "roots": [SCF_ENERGY + ".the_hartree_quadratic_form_separates_number_and_imbalance",
                   SCF_ENERGY + ".a_frozen_density_eigenpair_has_an_exact_total_energy_defect",
                   SCF_ENERGY + ".the_hartree_energy_correction_is_exact_iff_the_input_density_is_reproduced",
                   SCF_ENERGY + ".the_nonselfconsistent_eigenvalue_cannot_be_used_in_the_total_energy_formula"]},
        {"id": "residual-control", "title": "A Density Residual Supplies an Actual Error Bound",
         "question": "With both input and output particle numbers fixed at one, the defect is exactly five times the squared site-zero density residual. A bound on that residual supplies a nonnegative energy-defect bound. This concerns energy accounting at one eigenpair, not distance from the ground state or convergence of an algorithm.",
         "inspect": [SCF_ENERGY + ".NormalizedAt", SCF_ENERGY + ".density", SCF_ENERGY + ".hartreeHamiltonian"],
         "roots": [SCF_ENERGY + ".fixed_number_energy_defect_is_five_times_the_site_density_residual_squared",
                   SCF_ENERGY + ".a_density_residual_bound_controls_the_total_energy_defect"]},
        {"id": "self-consistent-control", "title": "At the Fixed Point the Correct Subtraction Works",
         "question": "The balanced self-consistent state has eigenvalue 7/2 and total energy 7/4. The Hartree subtraction restores the actual energy; self-consistency does not justify identifying the eigenvalue itself with total energy.",
         "inspect": [SCF_ENERGY + ".equalPhase", SCF_ENERGY + ".SelfConsistentAt", SCF_ENERGY + ".hartreeEnergy"],
         "roots": [SCF_ENERGY + ".the_selfconsistent_total_energy_removes_the_actual_hartree_double_count"]},
    ], (SCF_MODULE,), definition_contract="tests/semantic_review/CheckSCFEnergyDefinitions.lean",
)

CHEMICAL_FORCE = ONSAGER + ".ChemicalTriangleFormulaReadout"
CHEMICAL_CONTROLS = ONSAGER + ".ReciprocalRelationsFramework.Countermodels"
CHEMICAL_FORCE_PAGE = ReviewPage(
    "ConstrainedChemicalForces.html", "Conserved Amount and Chemical Forces",
    "Three chemical forms, two independent variations: inspect what the free-energy derivative actually determines.",
    "This is the ideal-solution chemical analogy in Onsager Part I, not a general reaction-network or transport theorem. The fixed-amount variation is a derivative along a conserved direction. The selected logarithmic forces fix a representative; the constrained derivative alone determines only differences. Equation (3.9) is an actual first-order expansion at the reference state. Equation (3.10) uses its linearized forces and a stationary reference to reproduce mass-action rates, not an exact nonlinear kinetic claim about substituting logarithmic forces.",
    "PhysicsLogic / Onsager 1931", "../papers/Onsager1931.html",
    "Original Part I, pp. 410-413, equations (3.2)-(3.5), (3.7)-(3.10), and footnote 9. These four original PDF pages were inspected directly. The total amount is fixed both between the reference and selected state and during variation. Differentiating the logarithmic free energy without that restriction produces an additional RT times the total-amount variation. Rate subscripts are destination-first. The arbitrary approximation-comparison field has been removed: the derivative at the reference state gives first-order content, not by itself a supplied numerical tolerance. The separate factor-two error estimate follows from the ideal logarithm on |displacement/reference| <= 1/2; it is not an error bar stated by Onsager or a kinetic-rate error bound. The absolute-smallness counterexample tests this scalar force formula as the reference amount varies, not a full reaction history. The positive nearby-state kinetic family has a detailed-balanced reference; it is a diagnostic, not a reconstructed experiment. Error estimates and microscopic reversibility remain separate physics commitments. Human semantic review remains pending.",
    ONSAGER, ".", "tests/semantic_review/CheckChemicalForceResults.lean",
    CHEMICAL_FORCE, CHEMICAL_FORCE + ".source_chemical_variation_is_the_actual_constrained_derivative",
    [
        {"id": "actual-energy", "title": "The Function Being Differentiated",
         "question": "The value formula now evaluates the actual three-amount logarithmic free-energy function. Its unrestricted derivative has a plus-one term for each amount. Inspect the positive-domain conditions and the reference amounts in each logarithm.",
         "inspect": [CHEMICAL_FORCE + ".idealFreeEnergyAt", CHEMICAL_FORCE + ".EquationThreeSevenAt", CHEMICAL_FORCE + ".FormulaDomainAt"],
         "roots": [CHEMICAL_FORCE + ".actual_free_energy_derivative_includes_the_number_change"]},
        {"id": "number", "title": "What the Conservation Restriction Does",
         "question": "Equation (3.8) retains equality of selected and reference total amounts. Hence the displacements sum to zero. For a direction with zero total variation, and only then in the positive-temperature model, the common RT contribution disappears from the derivative.",
         "inspect": [CHEMICAL_FORCE + ".EquationThreeEightAt"],
         "roots": [CHEMICAL_FORCE + ".equation_three_eight_retains_the_conserved_displacement",
                   CHEMICAL_FORCE + ".fixed_number_variations_remove_the_common_chemical_potential",
                   CHEMICAL_FORCE + ".the_logarithmic_derivative_formula_is_exact_iff_total_variation_vanishes"]},
        {"id": "force-reference", "title": "Only Force Differences Are Determined",
         "question": "Two force triples agree on every conserved variation exactly when they differ by one common shift. Such a shift preserves the variation contract, but need not preserve the explicitly selected logarithmic-force convention. No new freedom in the underlying chemical dynamics is asserted.",
         "inspect": [CHEMICAL_FORCE + ".EquationThreeEightAt", CHEMICAL_FORCE + ".EquationThreeNineAt"],
         "roots": [CHEMICAL_FORCE + ".forces_agree_on_conserved_variations_iff_they_differ_by_a_common_shift",
                   CHEMICAL_FORCE + ".a_common_force_shift_preserves_equation_three_eight",
                   CHEMICAL_CONTROLS + ".constrained_variations_do_not_select_the_absolute_logarithmic_forces"]},
        {"id": "positive-control", "title": "A Realized Source Contract and a Forbidden Direction",
         "question": "All amounts, reference amounts, rates, temperature and gas constant are positive in the reference example. Its fixed-number variation vanishes. Adding amount to one species has actual derivative one, not zero, so the conservation premise cannot be erased.",
         "inspect": [CHEMICAL_CONTROLS + ".equilibriumChemicalTriangleFormula", CHEMICAL_CONTROLS + ".wrongChemicalTriangleFormula"],
         "roots": [CHEMICAL_CONTROLS + ".the_positive_chemical_reference_realizes_the_constrained_source_formulas",
                   CHEMICAL_CONTROLS + ".changing_total_amount_is_not_the_fixed_number_variation"]},
        {"id": "source-scope", "title": "What the Source Package Still Assumes",
         "question": "The complete source package retains exact logarithmic forces, their derivative at the reference state, reference stationarity and the linearized rate law. The three rates conserve amount. Positive rates alone do not supply these formulas, and neither the derivative calculation nor the common-shift result establishes microscopic reversibility.",
         "inspect": [CHEMICAL_FORCE + ".SourceFormulaAt", CHEMICAL_FORCE + ".EquationThreeTenAt", CHEMICAL_CONTROLS + ".PositiveChemicalRateLaw"],
         "roots": [CHEMICAL_FORCE + ".source_formula_retains_equations_three_seven_through_three_ten",
                   CHEMICAL_FORCE + ".equation_three_ten_conserves_total_displacement_rate",
                   CHEMICAL_CONTROLS + ".a_named_chemical_rate_law_does_not_supply_equations_three_seven_through_three_ten"]},
        {"id": "first-order", "title": "An Actual First-Order Expansion",
         "question": "Differentiate the logarithmic force at reference plus parameter times displacement, at parameter zero. Its derivative is the printed linearized force. Under the positive-domain conditions these derivative clauses follow from the function itself; the remaining (3.9) commitment is the calibration of the stored exact forces. No finite tolerance is asserted.",
         "inspect": [CHEMICAL_FORCE + ".logarithmicForceAt", CHEMICAL_FORCE + ".linearizedForceAt", CHEMICAL_FORCE + ".EquationThreeNineAt"],
         "roots": [CHEMICAL_FORCE + ".the_logarithmic_force_has_the_printed_first_order_expansion",
                   CHEMICAL_FORCE + ".equation_three_nine_is_the_calibrated_logarithmic_force"]},
        {"id": "mass-action", "title": "Which Forces Reproduce the Rates?",
         "question": "The coefficient map applied to the linearized forces equals mass-action kinetics on the displacements. Reference stationarity then makes these the actual selected-amount rates. Inspect both maps and the stationary-reference premise; using the exact logarithmic forces is a different substitution.",
         "inspect": [CHEMICAL_FORCE + ".forceLawRatesAt", CHEMICAL_FORCE + ".massActionRatesAt", CHEMICAL_FORCE + ".EquationThreeTenAt"],
         "roots": [CHEMICAL_FORCE + ".linearized_forces_reproduce_the_mass_action_displacement_rates",
                   CHEMICAL_FORCE + ".source_formulas_use_the_actual_mass_action_rates"]},
        {"id": "nearby-family", "title": "A Positive Family with a Balanced Reference",
         "question": "Reference amounts are (1,2,1), selected amounts (1+s,2-s,1), and RT is one. For -1<s<2 all amounts and six rates are positive and the complete source contract holds. The reference satisfies all three detailed-balance equalities. Actual selected rates are (-4s,4s,0), derived through the source-to-kinetics theorem.",
         "inspect": [CHEMICAL_CONTROLS + ".displacedChemicalTriangleFormula", CHEMICAL_FORCE + ".massActionRatesAt"],
         "roots": [CHEMICAL_CONTROLS + ".the_displaced_family_has_positive_source_data",
                   CHEMICAL_CONTROLS + ".the_displaced_family_keeps_a_detailed_balanced_reference",
                   CHEMICAL_CONTROLS + ".the_source_rate_law_reproduces_the_actual_displaced_kinetics"]},
        {"id": "finite-error", "title": "First-Order Agreement Is Not Exact Agreement",
         "question": "Substituting the exact forces into the same coefficient map gives third rate log((1+s)((2-s)/2)^2), strictly negative for 0<s<2, although the actual third rate is zero. At s=0 the value and derivative both vanish. For every positive displacement tolerance there is a smaller positive state displacement with this mismatch. That rejects exactness, not the first-order approximation, and gives no universal finite-error coefficient.",
         "inspect": [CHEMICAL_CONTROLS + ".displacedChemicalTriangleFormula", CHEMICAL_FORCE + ".forceLawRatesAt"],
         "roots": [CHEMICAL_CONTROLS + ".substituting_exact_forces_leaves_a_computed_rate_residual",
                   CHEMICAL_CONTROLS + ".the_exact_force_substitution_error_is_strict_at_positive_displacement",
                   CHEMICAL_CONTROLS + ".the_exact_force_substitution_still_agrees_to_first_order",
                   CHEMICAL_CONTROLS + ".arbitrarily_small_displacements_do_not_make_the_linearized_substitution_exact"]},
        {"id": "relative-force-control", "title": "The Small Parameter Is a Ratio",
         "question": "For positive RT and reference amount n, write t=x/n. On |t|<=1/2 the exact-minus-linearized scalar force is bounded by 2 RT t^2, equivalently 2|t| times the magnitude of the linearized force. For every positive tolerance, the explicit positive cutoff min(1/2,tolerance/2) works for every positive reference n, retains n+x>0, and bounds the error relative to the linearized force. This is a consequence of the existing ideal logarithm, not a source-supplied error estimate for reaction rates.",
         "inspect": [CHEMICAL_FORCE + ".logarithmicForceAt", CHEMICAL_FORCE + ".linearizedForceAt"],
         "roots": [CHEMICAL_FORCE + ".the_logarithmic_force_error_is_quadratic_in_relative_displacement",
                   CHEMICAL_FORCE + ".relative_displacement_controls_relative_force_error",
                   CHEMICAL_FORCE + ".a_relative_displacement_cutoff_gives_a_uniform_force_error_tolerance"]},
        {"id": "absolute-displacement", "title": "Small Compared with What?",
         "question": "For every positive absolute cutoff, choose both reference and displacement equal to half that cutoff. Both amounts remain positive and the displacement is below the cutoff, but x/n=1. At RT=1 the scalar-force error is the same positive number 1-log(2). This family varies the reference together with the displacement. It does not contradict first-order expansion about a fixed reference, and it shows why absolute smallness cannot replace the relative-smallness condition before (3.9). No new physical definitions are needed.",
         "inspect": [CHEMICAL_CONTROLS + ".equilibriumChemicalTriangleFormula", CHEMICAL_FORCE + ".logarithmicForceAt", CHEMICAL_FORCE + ".linearizedForceAt"],
         "roots": [CHEMICAL_CONTROLS + ".absolute_displacement_does_not_control_the_force_error_uniformly"]},
    ], (ONSAGER,), definition_contract="tests/semantic_review/CheckChemicalForceDefinitions.lean",
)

PION_JET = KSW_SOURCE + ".PionAmplitudeJet"
PION_JET_CALCULUS = KSW_SOURCE + ".PionAmplitudeJetCalculus"
PION_COEFFICIENT_DATA = KSW_SOURCE + ".PionCoefficientData"
PION_COUNTERTERM_PAGE = ReviewPage(
    "PionCounterterm.html", "Counterterm Running and Fixed-Mass Ambiguity",
    "One retained singlet amplitude, with and without the same mass insertion.",
    "The primary argument has an observable conclusion: with graph V the retained scattering readout is scale independent; without it the leading S-matrix stays constant but the first phase increment varies. Its nine-field data contain M,gA,f,m, scale and momentum maps, a selected momentum family and the two coefficient pairs. One calibration fixes four contact values at one reference scale and retains positivity, pole exclusion, nonzero interactions and all four readout equations. The sampled scales need not be open or connected: distinct physical scale values are the necessary and sufficient test. The original open-connected contract remains available, with an exact equivalence preserving its full former body and its source adapters. Nine fields do not count independent assumptions or human approval; the larger adapter and other source outputs remain unreviewed.",
    "KSW printed equation (15), beta equations (17)-(18), and phase expansion (20)", "../papers/KaplanSavageWise1998.html#graded-pion-calculation",
    "Original arXiv v2: printed equation (15), author-TeX label 17, the following mass-counterterm paragraph and footnote 3 on p. 6, and beta equations (17)-(18) and phase expansion (20) on p. 7. Printed equation (21) gives fitted couplings, not the phase expansion. Common soft scaling is (mu,p,m)->Q(mu,p,m), C0=c/Q+s, C2=r/Q^2, D2=d/Q^2. The first coefficient includes the s correction to the leading resummed amplitude. The primary result is our checked deduction from those formulas. Physical identification of the projected graphs, the chiral mass operator, and truncation validity remain external. The printed II/III formulas require p>0; the canonical IV/V domain separately permits regular p=0. No all-order invariance, nuclear fit, global phase branch, or scheme-independent D2 value is claimed.",
    KSW_SOURCE + ".PionCoefficientArgument", ".", "tests/semantic_review/CheckKSWCoefficientArgumentResults.lean",
    PION_COEFFICIENT_DATA, PION_COEFFICIENT_DATA + ".calibrated_scattering_readout_requires_mass_insertion", [
        {"id": "calibrated-sampling", "title": "Which Scale Assumptions Are Actually Needed?",
         "question": "Inspect CalibratedAt and both hypotheses of the primary theorem. It retains the single reference choice, four common contact values, positive physical domain, excluded running-contact pole, nonzero gA and c, and every with/without readout equation. Direct algebra proves the retained coefficients constant at every positive regular scale. Omitting graph V changes the first coefficient by the source logarithmic prefactor times log(mu/reference); equality at two sampled scales is equivalent to equality of their physical scale values. Thus a calibrated counterterm test needs exactly two distinct scale values, not an open connected sampled image. The same interacting model on Bool at scales 1 and 2 realizes the full counterterm conclusion while the old connected-domain contract is false. Two labels both mapped to scale 1 cannot detect scale dependence. The old CalculationAt is exactly calibration plus its original topology clauses; the whole original existential body and source adapters are preserved. This does not reconstruct a common calibration from separate differential solutions on disconnected components, cross a contact pole, drop graph identification, or prove EFT error control. No human approval or whole-library independence count is inferred.",
         "inspect": [PION_COEFFICIENT_DATA + ".CalibratedAt", PION_COEFFICIENT_DATA + ".CalculationAt",
                     PION_COEFFICIENT_DATA + ".ReadoutAt", PION_JET + ".fromReferenceValues"],
         "roots": [PION_COEFFICIENT_DATA + ".calibrated_counterterm_iff_separated_scales",
                   PION_COEFFICIENT_DATA + ".calculation_at_iff_reference_domain",
                   PION_COEFFICIENT_DATA + ".calculation_has_separated_scales",
                   PION_COEFFICIENT_DATA + ".calculation_requires_mass_insertion",
                   PION_JET + ".reference_coefficients_agree_at_any_regular_scale",
                   PION_JET + ".reference_omission_has_logarithmic_scale_difference",
                   PION_JET + ".reference_omission_agrees_iff_scales_agree"]},
        {"id": "complete-coefficient-interface", "title": "The Readout Argument Has an Exact Data Footprint",
         "question": "Inspect all nine fields, the four coefficient equations, the full pointwise contract and the shared-family contract. The pairs are exactly (A_{-1}, A_0); the paper constructs them from its original coefficient data. Exact bridge theorems preserve both full contracts, including singlet identity, and the counterterm endpoint. Equality of the projected data preserves all three singlet propositions even if the rest of the adapter changes. A checked record update changes arbitrary coefficients above n=1 without changing any of those contracts. The production counterterm and nonzero-insertion proofs use this smaller argument. An interacting positive-scale model realizes the family on 0<p<=1 and permits arbitrary higher extensions, including a coefficient varying with scale. No all-order invariance follows. This does not remove the whole adapter's fields, validate other source-route outputs, or establish a minimal independent semantic basis. Physical graph identification, the coefficient interpretation, momentum selection and truncation validity remain external; no human review is recorded.",
         "inspect": [PION_COEFFICIENT_DATA, PION_COEFFICIENT_DATA + ".ReadoutAt",
                     PION_COEFFICIENT_DATA + ".CalculationAt", PION_COEFFICIENT_DATA + ".CalculationFamily",
                     PION_COEFFICIENT_DATA + ".RequiresMassInsertionAt",
                     KSW_SOURCE + ".NuclearScatteringFramework.pionCoefficientData"],
         "roots": [PION_COEFFICIENT_DATA + ".calculation_exposes_a_nonzero_insertion",
                   PION_COEFFICIENT_DATA + ".family_specializes_at_momentum",
                   KSW_SOURCE + ".NuclearScatteringFramework.pion_coefficient_argument_iff_selected_data",
                   KSW_SOURCE + ".NuclearScatteringFramework.singlet_coefficient_argument_preserved_by_same_data"]},
        {"id": "scattering-readout", "title": "What Changes in the Scattering Readout?",
         "question": "The canonical readout of (A_{-1}, A_0) is (S0, delta1), with S0=1+i*M*p*A_{-1}/(2*pi) and delta1=M*p*A_0/(4*pi*S0). The former phase formula is its second component, with its exact body preserved. Nonzero M,p and S0 make this readout injective, giving an exact characterization of the coefficient counterterm requirement. The actual calculation derives unit modulus of both leading S-matrices and reality of both phase increments, so their denominators are not additional premises. With graph V, the readout is scale independent; without it, the leading S-matrix is still constant but delta1 varies. The interacting reference-value model realizes this complete result. Algebraic controls at zero M, zero p and S0=0 show why the inverse-readout restrictions cannot simply be omitted; they do not evaluate the printed pion graphs at threshold. This uses no separately chosen phase data, global log branch, fit or full-EFT remainder estimate. Graph identification and human semantic validation remain external.",
         "inspect": [PION_JET + ".retainedScatteringReadout", PION_JET + ".firstPhaseIncrement"],
         "roots": [PION_COEFFICIENT_DATA + ".counterterm_requirement_iff_scattering_readout",
                   PION_COEFFICIENT_DATA + ".calculation_requires_mass_insertion_in_scattering_readout",
                   PION_JET + ".retained_scattering_readout_eq_iff",
                   PION_JET + ".retained_scattering_readout_has_unitary_leading_value",
                   PION_JET_CALCULUS + ".leading_s_matrix_is_conjugate_ratio"]},
        {"id": "graded-meaning", "title": "What Is a Retained Coefficient?",
         "question": "Inspect all four coupling grades and all five graph formulas, including the first correction to C0. The exact soft-scaling and beta-grade identities link the algebraic normal form to the same canonical source formulas. They do not identify c with the full nominal C0 or assert that higher grades vanish. At positive momentum, reality derives the denominator exclusion. The exact domain equivalence retains every previous restriction without asking for this one separately. The IV/V threshold domain keeps its explicit pole exclusion; this is not removal of an independent physical assumption.",
         "inspect": [PION_JET, PION_JET + ".firstCoefficient", PION_JET + ".RunsAt", PION_JET + ".AdmissibleOn"],
         "roots": [PION_JET + ".retained_rg_cancellation_requires_the_mass_insertion",
                   PION_JET + ".admissible_on_iff_regular_domain",
                   PION_JET + ".first_coefficient_eq_normal_form",
                   PION_JET_CALCULUS + ".source_soft_flow_realizes_the_bookkeeping_amplitude",
                   PION_JET_CALCULUS + ".canonical_source_betas_have_the_declared_grades",
                   PION_JET_CALCULUS + ".source_first_coefficient_is_the_bookkeeping_derivative"]},
        {"id": "nonzero-realization", "title": "The Assumptions Have an Interacting Realization",
         "question": "For M=4 pi, gA=f=1, c=-1/mu, s=-1/2, r=0 and d=log(mu)/(2 mu^2), every positive scale is admissible at m,p>0. The same model has scale-independent retained predictions with D2 and different predictions without it. This unitary-limit model is not a nuclear fit and does not satisfy the distinct full nominal C0 equation.",
         "inspect": [PION_JET + ".Diagnostics.unitaryJet", PION_JET + ".withoutMassInsertion"],
         "roots": [PION_JET + ".Diagnostics.unitary_jet_runs",
                   PION_JET + ".Diagnostics.unitary_jet_is_admissible",
                   PION_JET + ".Diagnostics.the_actual_model_needs_the_mass_insertion"]},
        {"id": "one-nucleon-mass", "title": "One Mass Across the Paper Readouts",
         "question": "The nominal flow now takes M from the existing framework and stores only gA, f and its three contact functions. The former six-component flow datum is gone. Whole-flow equality characterizes exactly the calibrated old data, including every function value, and the complete former mass-and-coupling representation contract is recovered. That earlier consolidation grew the top-level adapter from 75 to 79 fields while one duplicated scalar disappears. This is not an independent-assumption reduction. Tests reject a mismatched mass and check the common M in nominal running, the pionless formula readout and the fitted graded jet. Their contact functions are not identified. Coupling readback, physical interpretation and human review remain external; the whole adapter remains inspectable.",
         "inspect": [KSW_SOURCE + ".NuclearScatteringFramework.pionInclusiveRetainedFlow",
                     KSW_SOURCE + ".NuclearScatteringFramework.PionInclusiveRetainedFlowRepresentsAt"],
         "roots": [KSW_SOURCE + ".NuclearScatteringFramework.pion_flow_eq_iff_calibrated_data",
                   KSW_SOURCE + ".NuclearScatteringFramework.pion_flow_representation_iff_with_mass_calibration"]},
        {"id": "shared-graded-constants", "title": "The Graded Calculation Shares Its Physical Constants",
         "question": "The calculation and fitted jets use the framework's existing M,gA,f. The general jet constructor preserves the entire calibrated model when all four functions are supplied; fitted jets still use it. The reference-scale construction below instead selects four values and reconstructs functions only on the physical domain. The complete former existential-jet coefficient contract is recovered, including the open connected actual scale image, running, interacting witness and all four readouts. The earlier constant consolidation removed three duplicate choices and their equality premises, not three independent physical assumptions. The adapter still has 78 fields and its physical identification remains unreviewed.",
         "inspect": [KSW_SOURCE + ".NuclearScatteringFramework.pionCoefficientJet",
                     KSW_SOURCE + ".NuclearScatteringFramework.PionSubleadingCoefficientCalculationAt",
                     KSW_SOURCE + ".NuclearScatteringFramework.singletFitJet"],
         "roots": [KSW_SOURCE + ".NuclearScatteringFramework.pion_coefficient_jet_eq_iff_calibrated_data",
                   KSW_SOURCE + ".NuclearScatteringFramework.pion_coefficient_calculation_iff_calibrated_jet"]},
        {"id": "reference-scale-data", "title": "Four Values Determine the Running on the Whole Domain",
         "question": "The actual coefficient contract now selects four real values at an interacting reference scale, not four functions plus supplied RG equations. With a=M/(4*pi), h=gA^2/f^2 and z=1-a*cRef*(mu-reference), the constructor gives c=cRef/z, s=(sRef+h/2)/z^2-h/2, r=rRef/z^2 and d=(dRef+a^2*h*cRef^2*log(mu/reference)/2)/z^2. The log uses a ratio of scales. Lean proves both directions with the graded equations on the open connected physical domain and preserves the full old coefficient contract. The contact pole is excluded on the actual scale image; positivity alone does not exclude it. An interacting control changes negative-scale data without changing positive-scale running, so no whole-function equality outside the domain is claimed. This is a finite-data presentation of the retained grades, not four independent assumptions removed or a new four-parameter nuclear fit. The larger adapter and physical interpretation remain unreviewed.",
         "inspect": [PION_JET + ".fromReferenceValues",
                     KSW_SOURCE + ".NuclearScatteringFramework.PionSubleadingCoefficientCalculationAt"],
         "roots": [PION_JET + "." + name for name in (
             "reference_values_are_recovered", "reference_values_satisfy_the_graded_running",
             "reference_contact_controls_the_whole_domain", "graded_running_is_determined_by_one_scale",
             "graded_running_iff_reference_reconstruction", "retained_predictions_eq_of_contact_values")]},
        {"id": "shared-momentum-family", "title": "One EFT, Not a New Fit at Each Momentum",
         "question": "The actual source route now chooses its four reference values and reference scale before quantifying over the declared pion-scale momenta. The shared readout predicate contains all four with/without coefficient equations. Lean proves equivalence with a single calibrated running jet on a nonempty momentum family, and derives the previous pointwise contract for each member. This is a semantic strengthening, not equivalence to independent momentumwise choices. Two interacting positive-scale models with reference contacts -1 and -1/2 give valid leading amplitudes at p=1 and p=2, but no one real contact can reproduce both at the same reference scale: each leading amplitude identifies its contact. The source's scale-only couplings and one set of fitted values motivate this quantifier order. The momentum-family selector, graph identification and truncation validity remain external. No universal high-momentum EFT validity or human approval follows. No stored fields are added; the 78-field adapter remains visible and unreviewed.",
         "inspect": [KSW_SOURCE + ".NuclearScatteringFramework.PionCoefficientReadoutAt",
                     KSW_SOURCE + ".NuclearScatteringFramework.PionSubleadingCoefficientFamily",
                     KSW_SOURCE + ".NuclearScatteringFramework.ExplicitPionSubleadingCalculation"],
         "roots": [KSW_SOURCE + ".NuclearScatteringFramework.pion_coefficient_family_specializes_at_momentum",
                   KSW_SOURCE + ".NuclearScatteringFramework.pion_coefficient_family_iff_common_calibrated_jet",
                   PION_JET + ".leading_coefficient_eq_iff_contact_eq",
                   PION_JET + ".Diagnostics.separate_momentum_models_need_not_share_a_leading_contact"]},
        {"id": "coefficient-completeness", "title": "Radiation Absence and Completeness Have Coefficient Meanings",
         "question": "Radiation absence means that its coefficients at indices 0 and 1 vanish at every represented subtraction scale; higher radiation coefficients may be nonzero. Completeness means equality of the full and with-D2 coefficients at those same two indices throughout the scale family. The source-route scale argument is retained for compatibility, not a restriction to one point. The omitted coefficients are full minus retained, so their low-order vanishing follows from completeness instead of being supplied twice. The legacy cancellation contract is recovered only after its former completeness flag is identified with this meaning. This is a repair of arbitrary verdicts, not an unconditional equivalence to them. Two Prop-valued fields are replaced by one complex radiation-coefficient family, leaving 78 stored fields, not 78 independent assumptions. The diagnostic allows a nonzero higher-order residual and radiation contribution, rejects a retained-order mismatch, and shows that agreement at the named scale is insufficient. Graph identification, the coefficient map, the radiation calculation, physical truncation validity and full-amplitude invariance remain external. No full-amplitude vanishing, convergence, numerical accuracy or human approval follows.",
         "inspect": [KSW_SOURCE + ".NuclearScatteringFramework.radiationPionsAbsentAtSubleadingOrder",
                     KSW_SOURCE + ".NuclearScatteringFramework.subleadingAmplitudeComplete",
                     KSW_SOURCE + ".NuclearScatteringFramework.ScaleCancellationCalculation"],
         "roots": [KSW_SOURCE + ".NuclearScatteringFramework.radiation_absence_iff_zero_leading_and_first_coefficients",
                   KSW_SOURCE + ".NuclearScatteringFramework.subleading_complete_iff_omitted_coefficients_vanish",
                   KSW_SOURCE + ".NuclearScatteringFramework.scale_cancellation_iff_identified_legacy_contract"]},
        {"id": "explicit-log", "title": "An Explicit Log Is Not a Total Graph Derivative",
         "question": "The nominal graph readout is still identified with printed equation (15), author-TeX label 17, on its finite massive domain. The corrected logarithmic claim asks for a nonzero prefactor P at an admissible represented scale, equivalent there to nonzero gA and C0. Lean derives the nonzero response P/mu of P*log(mu) with P held fixed. This is not the derivative of the whole running graph. The former two-scale variation witness is no longer an input to this claim; an exact equivalence recovers the old contract only when that extra witness is restored. The result fixture has a one-point sample with nonzero P but no sampled graph variation. It tests this nominal subcontract, not the open-domain graded route or constancy of the real graph on an interval. No new physical record or predicate is introduced. Physical graph identification and human review remain pending.",
         "inspect": [KSW_SOURCE + ".PionInclusiveRGFlow.pionLogPrefactor",
                     KSW_SOURCE + ".NuclearScatteringFramework.logarithmicScaleDependenceAtSubleadingOrder"],
         "roots": [KSW_SOURCE + ".PionInclusiveRGFlow.pion_log_prefactor_nonzero_iff",
                   KSW_SOURCE + ".PionInclusiveRGFlow.explicit_pion_log_response_at_fixed_dressing",
                   KSW_SOURCE + ".NuclearScatteringFramework.explicit_pion_log_has_a_nonzero_fixed_dressing_response",
                   KSW_SOURCE + ".NuclearScatteringFramework.former_pion_log_contract_iff_explicit_log_and_graph_variation"]},
        {"id": "observable-and-mass", "title": "An Observable Check and the Fixed-Mass Ambiguity",
         "question": "The local first phase increment has zero imaginary part without taking its real-part projection. A compensating s->s-shift*m0^2, d->d+shift changes the first amplitude coefficient by -shift*(m^2-m0^2)/D^2. Setting shift=-d hides the mass insertion at m=m0, but s+d*m0^2 then runs with the extra mass source m0^2*B/mu. This is not the operation of dropping graph V with all other data fixed. One shared mass-independent contact shift a+b*p^2 cannot cancel the actual logarithmic coefficient at two distinct positive masses when gA and c are nonzero. The dressing, momentum and scale are fixed in that comparison; it does not exclude arbitrary scheme changes or prove the chiral identification. Other retained parameters and the finite PDS convention are fixed. No global principal-log phase branch is differentiated. The following fit exercise supplies the separate numerical readback and derived non-identifiability argument.",
         "inspect": [PION_JET + ".firstPhaseIncrement"],
         "roots": [PION_JET + ".first_phase_increment_is_real",
                   PION_JET + ".mass_reparametrization_changes_the_prediction_by_the_mass_difference",
                   PION_JET + ".absorbing_the_mass_insertion_preserves_the_fixed_mass_prediction",
                   PION_JET + ".absorbed_contact_running_contains_the_mass_source",
                   PION_JET + ".mass_independent_contacts_do_not_cancel_the_pion_log_at_two_masses",
                   PION_JET_CALCULUS + ".a_second_mass_distinguishes_the_reparametrized_predictions"]},
        {"id": "fit-identifiability", "title": "The Fit Qualification Is Derived from Predictions",
         "question": "The fitted jet now takes M,gA,f from the existing framework and stores only its four real-scale contact functions. Whole-model equality characterizes exactly which calibrated old jets are preserved, including every function value; the complete former readback is recovered and the three constant equalities follow by construction. The top-level count rises from 72 to 75 while three duplicated constants disappear, not three independent physical assumptions. At fixed c,r,M,gA,f and p>0, equality of the complete first coefficient is equivalent to equality of s+d*m^2. Readback calibrates reported C0=c+s, C2=r and D2=d at one scale and identifies both retained coefficients on every represented positive momentum. Distinct numerical pairs with the same curve are derived, not supplied as a verdict. Fit/real-scale indexing is unchanged; constant replacements compare local parameters, not RG trajectories. Empirical fit quality, omitted-term control and the physical meaning of the shared constants remain obligations. The complete adapter and its unreviewed dependencies remain visible.",
         "inspect": [KSW_SOURCE + ".NuclearScatteringFramework.singletFitJet",
                     PION_JET + ".withSubleadingContacts",
                     KSW_SOURCE + ".NuclearScatteringFramework.SingletFitCoefficientReadbackAt",
                     KSW_SOURCE + ".NuclearScatteringFramework.individualFitValuesNotSeparatelyMeaningfulThrough"],
         "roots": [KSW_SOURCE + ".NuclearScatteringFramework.singlet_fit_jet_eq_iff_calibrated_data",
                   PION_JET + ".subleading_contact_prediction_eq_iff_combination_eq",
                   KSW_SOURCE + ".NuclearScatteringFramework.singlet_fit_readback_derives_the_contact_combination",
                   KSW_SOURCE + ".NuclearScatteringFramework.c0_d2_combination_interpretation_is_derived",
                   KSW_SOURCE + ".NuclearScatteringFramework.singlet_fit_retains_c0_d2_combination_scope"]},
        {"id": "actual-fit-control", "title": "The Fidelity Example Uses the Same Amplitude",
         "question": "The obsolete five-scalar record and its three predicates have been removed, along with its selected data definition. With M=4 pi, gA=f=1, m=mu=1, c=-1 and r=0, compare (s,d)=(-1/2,1) and (-3/2,2). Their actual leading and first coefficients agree at every positive momentum, but their reported (C0,D2) pairs are (-3/2,1) and (-5/2,2). Both models have positive M,f and nonzero axial coupling. The first reported contacts are nonzero. The exact result and fidelity-matrix contracts test this amplitude statement; controls reject the same curve without the compensating s shift or at m=2. These constant replacements are local parameter comparisons, not RG trajectories or a nuclear fit. Five declarations and five record fields were removed; this is not an independent-assumption count or equivalence of arbitrary scalar records to physical models.",
         "inspect": [PION_JET + ".Diagnostics.unitaryJet", PION_JET + ".withSubleadingContacts"],
         "roots": [KSW_SOURCE + ".NuclearScatteringFramework.Countermodels.reported_c0_and_d2_values_with_combination_only_amplitude_do_not_supply_separate_meaning"]},
        {"id": "paper-adapter", "title": "The Actual Paper Route Uses This Calculation",
         "question": "The coefficient interpretation identifies both with/without readouts with this same jet at indices 0 and 1. It fixes the singlet channel and physical constants. The domain is now the actual image of the scale map, not a separately chosen set with two coverage clauses. Its openness and connectedness remain explicit. An exact equivalence recovers the complete former contract, including the interacting witness and all four readouts. The finite-image rejection in the result contract exposes a continuum RG argument, not a claim that finite samples cannot disagree. The source theorem uses the image directly and derives the counterterm conclusion; it does not take both scale-invariance verdicts as premises. This removes a redundant set choice, not an independent physical assumption. This root exposes the full larger adapter, including its unrelated unreviewed fields.",
         "inspect": [KSW_SOURCE + ".NuclearScatteringFramework.PionSubleadingCoefficientCalculationAt"],
         "roots": [KSW_SOURCE + ".NuclearScatteringFramework.pion_coefficient_calculation_iff_explicit_scale_coverage",
                   KSW_SOURCE + ".NuclearScatteringFramework.pion_coefficient_calculation_requires_the_mass_counterterm",
                   KSW_SOURCE + ".NuclearScatteringFramework.explicit_pions_complete_subleading_order_only_with_d2_counterterm"]},
        {"id": "retained-insertion", "title": "An Actual Retained Contribution, Not a Suppression Flag",
         "question": "The broader route no longer imports a separate negated suppression relation. The coefficient/RG calculation derives a nonzero first retained coefficient difference between keeping and omitting graph V at some represented scale. The two order-label assignments remain inputs. The tested counting claim would permit omission through the first correction at every represented scale with the other data fixed; that claim is refuted. This repairs arbitrary old suppression flags, not an equivalence to them. The existing interacting jet has D2=0 and equal with/without coefficients at mu=1, yet a nonzero difference elsewhere, as the result fixture checks. No uniform numerical lower bound, statement about all Weinberg schemes, or prohibition on compensating fixed-mass reparametrization follows.",
         "inspect": [KSW_SOURCE + ".NuclearScatteringFramework.quarkMassCountertermNotSubdominantToOnePionExchange",
                     KSW_SOURCE + ".NuclearScatteringFramework.weinbergPowerCountingConsistent",
                     KSW_SOURCE + ".NuclearScatteringFramework.ExplicitPionSubleadingCalculation"],
         "roots": [KSW_SOURCE + ".NuclearScatteringFramework.pion_coefficient_calculation_exposes_a_nonzero_mass_insertion",
                   KSW_SOURCE + ".NuclearScatteringFramework.weinberg_counting_fails_for_declared_resummed_system"]},
        {"id": "relative-to-leading", "title": "A Necessary Term Can Still Be Subleading",
         "question": "The former five-field residual/order record, two predicates and selected data definition have been removed. The fidelity witness uses the same interacting jet: both retained coefficients are scale independent with graph V and the first is scale dependent without it. At m=p=1, mu=2 both L, the leading coefficient, and V, the with-minus-without first coefficient, are nonzero. The norm of V/(L/Q) tends to zero as Q approaches zero from above. Removing the relative Q factor instead leaves a nonzero constant, as the result fixture checks. This compares a Q^0 insertion with the Q^-1 leading contact amplitude, not with Q^0 pion exchange. No new physical record or predicate is introduced; four declarations and five stored fields are removed, not four independent assumptions. This is a reconstructed-grade limit, not full-EFT chiral-limit validity, an empirical fit or a remainder estimate.",
         "inspect": [PION_JET + ".Diagnostics.unitaryJet", PION_JET + ".firstCoefficient",
                     PION_JET + ".leadingCoefficient", PION_JET + ".withoutMassInsertion"],
         "roots": [KSW_SOURCE + ".NuclearScatteringFramework.Countermodels.scale_independence_requirement_alone_does_not_fix_relative_power_counting"]},
    ], (KSW_SOURCE + ".Coverage",),
    definition_contract="tests/semantic_review/CheckKSWPionJetDefinitions.lean",
    additional_contracts=("tests/semantic_review/CheckKSWPionJetBridge.lean",
                          "tests/semantic_review/CheckKSWCoefficientArgumentDefinitions.lean",
                          "tests/semantic_review/CheckKSWPionJetResults.lean",
                          "tests/semantic_review/CheckKSWGradedJetData.lean",
                          "tests/semantic_review/CheckKSWGradedJetDataResults.lean",
                          "tests/semantic_review/CheckKSWReferenceFlowDefinitions.lean",
                          "tests/semantic_review/CheckKSWReferenceFlowResults.lean",
                          "tests/semantic_review/CheckKSWPionFamilyDefinitions.lean",
                          "tests/semantic_review/CheckKSWPionFamilyResults.lean",
                          "tests/semantic_review/CheckKSWScaleCancellationDefinitions.lean",
                          "tests/semantic_review/CheckKSWScaleCancellationResults.lean",
                          "tests/semantic_review/CheckKSWEffectiveRangeMatching.lean",
                          "tests/semantic_review/CheckKSWPionFlowData.lean",
                          "tests/semantic_review/CheckKSWPionFlowDataResults.lean",
                          "tests/semantic_review/CheckKSWPionDiagramBridge.lean",
                          "tests/semantic_review/CheckKSWExplicitLogResults.lean",
                          "tests/semantic_review/CheckKSWPionJetSourceResults.lean",
                          "tests/semantic_review/CheckKSWPionCountingDefinitions.lean",
                          "tests/semantic_review/CheckKSWRelativeOrderResults.lean",
                          "tests/semantic_review/CheckKSWRelativeOrderFidelity.lean",
                          "tests/semantic_review/CheckKSWFitDefinitions.lean",
                          "tests/semantic_review/CheckKSWFitResults.lean",
                          "tests/semantic_review/CheckKSWFitFidelity.lean"),
    inspection_import=KSW_SOURCE + ".Coverage",
)

PAGES = (GUTH_PAGE, FORECAST_PAGE, DENSITY_PAGE, RESIDUAL_PAGE, HK_QUOTIENT_PAGE, HK_COMPARISON_PAGE,
         BELL_PROBABILITY_PAGE, ORDERED_LIMIT_PAGE, MEASUREMENT_RECORD_PAGE, REPRESENTATION_PAGE,
         TYPICALITY_PAGE, DGZ_TIME_PAGE, WITTEN_SPECTRAL_PAGE, BETHE_RANGE_PAGE, OBSERVER_PAGE,
         COSMIC_INFERENCE_PAGE, IMPERMEABLE_LAYER_PAGE, ONSAGER_VARIATION_PAGE, COARSE_REVIEW_PAGE,
         HUBBLE_CALIBRATION_PAGE, LOCAL_INVARIANCE_PAGE, FREQUENCY_REFERENCE_PAGE, WORK_TAIL_PAGE,
         STATE_POSITIVITY_PAGE, UNITARY_INFLUENCE_PAGE, PHASE_RECOVERY_PAGE, LIGHT_CONE_PAGE,
         THERMAL_PROBE_PAGE, THERMAL_CALIBRATION_PAGE, LOCALITY_SUPPORT_PAGE, NUCLEAR_TRUNCATION_PAGE,
         DENSITY_GAUGE_PAGE, BOHM_OBSERVABLE_PAGE, GAUGE_CURRENT_PAGE, SPACETIME_REDESCRIPTION_PAGE,
         SELECTED_AUTONOMY_PAGE, PERIODIC_SAMPLING_PAGE, REJECTED_MOVES_PAGE, SCF_ENERGY_PAGE, CHEMICAL_FORCE_PAGE,
         PION_COUNTERTERM_PAGE)


def load_json(source: str) -> object:
    def object_pairs(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"Duplicate JSON key: {key}")
            result[key] = value
        return result
    return json.loads(source, object_pairs_hook=object_pairs)


def digest(value: object) -> str:
    return hashlib.sha256(json.dumps(value, sort_keys=True, ensure_ascii=True,
                                    separators=(",", ":")).encode()).hexdigest()


def unique_objects(items: list[dict], label: str) -> dict[str, dict]:
    result = {}
    for item in items:
        name = item["name"]
        if not isinstance(name, str) or not name or name in result:
            raise ValueError(f"Invalid or duplicate {label}: {name!r}")
        result[name] = item
    return result


def reachable(report: dict, start: str, *, proofs: bool = False) -> tuple[set[str], set[str]]:
    nodes = unique_objects(report["nodes"], "declaration")
    boundaries = unique_objects(report["externalNodes"], "external boundary")
    internal, external, pending = set(), set(), [start]
    while pending:
        name = pending.pop()
        if name in internal or name in external:
            continue
        if name in boundaries:
            external.add(name)
        elif name in nodes:
            internal.add(name)
            pending.extend(nodes[name]["dependencies"])
            if proofs:
                pending.extend(nodes[name]["proofReferences"])
        else:
            raise ValueError(f"Unresolved graph dependency: {name}")
    return internal, external


def meaning_groups(report: dict, start: str) -> list[dict]:
    """Dependency-first strongly connected groups, without a recursion-depth limit."""
    local, _ = reachable(report, start)
    nodes = unique_objects(report["nodes"], "declaration")
    edges = {name: sorted(set(nodes[name]["dependencies"]) & local) for name in sorted(local)}
    reverse = {name: [] for name in edges}
    for name, dependencies in edges.items():
        for dependency in dependencies:
            reverse[dependency].append(name)
    seen, finished = set(), []
    for name in edges:
        if name in seen:
            continue
        seen.add(name)
        stack = [(name, iter(edges[name]))]
        while stack:
            current, dependencies = stack[-1]
            dependency = next(dependencies, None)
            if dependency is None:
                finished.append(current)
                stack.pop()
            elif dependency not in seen:
                seen.add(dependency)
                stack.append((dependency, iter(edges[dependency])))
    seen, groups = set(), []
    for name in reversed(finished):
        if name in seen:
            continue
        members, pending = [], [name]
        seen.add(name)
        while pending:
            current = pending.pop()
            members.append(current)
            for dependency in reverse[current]:
                if dependency not in seen:
                    seen.add(dependency)
                    pending.append(dependency)
        groups.append({"declarations": sorted(members),
                       "recursive": len(members) > 1 or name in edges[name]})
    return list(reversed(groups))


def validate_structure_context(node: dict, declarations: dict) -> None:
    context = node.get("structureContext")
    if not node["isStructure"]:
        if "structureContext" in node or any("context" in field for field in node["fields"]):
            raise ValueError(f"Constructor context attached to a nonstructure: {node['name']}")
        return
    if not isinstance(context, dict) or not isinstance(context.get("parameters"), list):
        raise ValueError(f"Missing constructor context: {node['name']}")
    constructor = declarations.get(context.get("constructor"))
    if (constructor is None or constructor["kind"] != "constructor"
            or constructor["name"] not in node["dependencies"] or "dependencies" not in constructor):
        raise ValueError(f"Invalid contextual constructor: {node['name']}")
    parameters = context["parameters"]
    binders = parameters + [field.get("context") for field in node["fields"]]
    telescope = constructor.get("constructorTelescope")
    if (constructor.get("constructorInductive") != node["name"]
            or type(constructor.get("constructorParameters")) is not int
            or constructor["constructorParameters"] != len(parameters)
            or type(constructor.get("constructorFields")) is not int
            or constructor["constructorFields"] != len(node["fields"])
            or not isinstance(telescope, dict) or binders != telescope.get("binders")
            or context.get("result") != telescope.get("conclusion")
            or context.get("explicitResult") != telescope.get("explicitConclusion")
            or context.get("resultReferences") != telescope.get("conclusionReferences")):
        raise ValueError(f"Field context differs from its constructor telescope: {node['name']}")
    references = []
    for position, binder in enumerate(binders):
        if (not isinstance(binder, dict) or not isinstance(binder.get("name"), str) or not binder["name"]
                or binder.get("binding") not in {"explicit", "implicit", "strictImplicit", "instance"}
                or type(binder.get("hypothesis")) is not bool
                or any(not isinstance(binder.get(key), str) or not binder[key] for key in ("type", "explicitType"))):
            raise ValueError(f"Invalid contextual binder: {node['name']}")
        if position >= len(parameters) and binder["binding"] != node["fields"][position - len(parameters)]["binding"]:
            raise ValueError(f"Contextual field binding mismatch: {node['name']}")
        references.append(binder.get("references"))
    if any(not isinstance(context.get(key), str) or not context[key] for key in ("result", "explicitResult")):
        raise ValueError(f"Missing contextual constructor result: {node['name']}")
    references.append(context.get("resultReferences"))
    used = set()
    for position, part in enumerate(references):
        if not isinstance(part, dict) or set(part) != {"declarations", "binders"}:
            raise ValueError(f"Missing constructor-part references: {node['name']}")
        names, indices = part["declarations"], part["binders"]
        if (not isinstance(names, list) or any(not isinstance(name, str) for name in names)
                or names != sorted(set(names)) or set(names) - set(constructor["dependencies"])):
            raise ValueError(f"Invalid constructor-part declarations: {node['name']}")
        if (not isinstance(indices, list)
                or any(type(index) is not int or not 0 <= index < position for index in indices)
                or indices != sorted(set(indices))):
            raise ValueError(f"Invalid constructor-part binder references: {node['name']}")
        used.update(names)
    if used != set(constructor["dependencies"]):
        raise ValueError(f"Incomplete constructor-part declarations: {node['name']}")


def validate_local_statement_context(node: dict) -> None:
    if not node["proofValued"]:
        if "localStatementContext" in node:
            raise ValueError(f"Local statement context attached to nonproof: {node['name']}")
        return
    if "localStatementContext" not in node:
        raise ValueError(f"Missing local statement context: {node['name']}")
    context = node["localStatementContext"]
    if context is None:
        return
    if (not isinstance(context, dict) or set(context) != {
            "entries", "reconstructionChecked", "conclusion", "explicitConclusion", "conclusionReferences"}
            or context["reconstructionChecked"] is not True
            or not isinstance(context["entries"], list)
            or any(not isinstance(context[key], str) or not context[key]
                   for key in ("conclusion", "explicitConclusion"))):
        raise ValueError(f"Invalid local statement reconstruction: {node['name']}")
    used, prefix, has_definition = set(), [], False
    parts = []
    for position, entry in enumerate(context["entries"]):
        if (not isinstance(entry, dict) or type(entry.get("defined")) is not bool
                or type(entry.get("propositionValued")) is not bool
                or entry.get("binding") not in {"explicit", "implicit", "strictImplicit", "instance"}
                or any(not isinstance(entry.get(key), str) or not entry[key]
                       for key in ("name", "type", "explicitType"))):
            raise ValueError(f"Invalid local statement entry: {node['name']}")
        parts.append((position, entry.get("references")))
        if entry["defined"]:
            has_definition = True
            if (entry["binding"] != "explicit" or
                    any(not isinstance(entry.get(key), str) or not entry[key]
                        for key in ("value", "explicitValue"))):
                raise ValueError(f"Missing assigned local value: {node['name']}")
            parts.append((position, entry.get("valueReferences")))
        else:
            if any(key in entry for key in ("value", "explicitValue", "valueReferences")):
                raise ValueError(f"Parameter has an assigned value: {node['name']}")
            if not has_definition:
                prefix.append({key: entry[key] for key in ("binding", "references")}
                              | {"hypothesis": entry["propositionValued"]})
    # Later shadowing can rename earlier displayed variables, but not their positions or roles.
    outer = [{key: binder[key] for key in ("binding", "hypothesis", "references")}
             for binder in node["statement"]["binders"]]
    if not has_definition or prefix != outer:
        raise ValueError(f"Local context changed the outer parameter prefix: {node['name']}")
    parts.append((len(context["entries"]), context["conclusionReferences"]))
    for position, references in parts:
        if not isinstance(references, dict) or set(references) != {"declarations", "binders"}:
            raise ValueError(f"Missing local statement references: {node['name']}")
        names, indices = references["declarations"], references["binders"]
        if (not isinstance(names, list) or any(not isinstance(name, str) for name in names)
                or names != sorted(set(names)) or set(names) - set(node["dependencies"])):
            raise ValueError(f"Invalid local statement declarations: {node['name']}")
        if (not isinstance(indices, list) or any(type(index) is not int or not 0 <= index < position for index in indices)
                or indices != sorted(set(indices))):
            raise ValueError(f"Invalid local statement scope: {node['name']}")
        used.update(names)
    if used != set(node["dependencies"]):
        raise ValueError(f"Incomplete local statement references: {node['name']}")


def validate_applied_predicates(node: dict, nodes: dict) -> None:
    if not node["proofValued"]:
        if "appliedPredicates" in node:
            raise ValueError(f"Applied predicates attached to nonproof: {node['name']}")
        return
    context = node.get("localStatementContext") or node["statement"]
    local = bool(node.get("localStatementContext"))
    binders = context["entries" if local else "binders"]
    expansions = node.get("appliedPredicates")
    if (not isinstance(expansions, dict) or set(expansions) != {"scope", "entries"}
            or expansions["scope"] != ("local" if local else "statement")
            or not isinstance(expansions["entries"], list)):
        raise ValueError(f"Invalid applied-predicate scope: {node['name']}")
    previous = -1
    for entry in expansions["entries"]:
        if (not isinstance(entry, dict) or set(entry) != {
                "part", "definition", "expression", "explicitExpression", "references", "kernelChecked"}
                or entry["kernelChecked"] is not True
                or any(not isinstance(entry[key], str) or not entry[key]
                       for key in ("part", "definition", "expression", "explicitExpression"))):
            raise ValueError(f"Invalid applied-predicate expansion: {node['name']}")
        part = entry["part"]
        position = len(binders) if part == "conclusion" else next(
            (i for i in range(len(binders)) if part == str(i)), -1)
        if not previous < position <= len(binders):
            raise ValueError(f"Invalid applied-predicate order: {node['name']}")
        previous = position
        if position < len(binders) and not binders[position]["propositionValued" if local else "hypothesis"]:
            raise ValueError(f"Applied predicate attached to nonproposition: {node['name']}")
        original = context["conclusionReferences"] if part == "conclusion" else binders[position]["references"]
        definition = nodes.get(entry["definition"])
        if (definition is None or definition["kind"] != "definition" or definition["proofValued"]
                or entry["definition"] not in original["declarations"]):
            raise ValueError(f"Applied predicate is not a referenced project definition: {node['name']}")
        references = entry["references"]
        if not isinstance(references, dict) or set(references) != {"declarations", "binders"}:
            raise ValueError(f"Missing applied-predicate references: {node['name']}")
        names, indices = references["declarations"], references["binders"]
        if (not isinstance(names, list) or any(not isinstance(name, str) for name in names)
                or names != sorted(set(names))
                or set(names) - (set(definition["dependencies"]) | set(original["declarations"]))):
            raise ValueError(f"Invalid one-step predicate dependencies: {node['name']}")
        if (not isinstance(indices, list)
                or any(type(index) is not int or not 0 <= index < position for index in indices)
                or indices != sorted(set(indices))):
            raise ValueError(f"Invalid applied-predicate binder scope: {node['name']}")


def validate_report(report: dict) -> None:
    if report["schemaVersion"] != 7 or report["humanSemanticApproval"] is not False:
        raise ValueError("Unexpected extraction schema or purported human approval")
    if report["externalDefinitionsExpanded"] is not False:
        raise ValueError("External expansion scope changed")
    if "interpretationContext" in report:
        context = report["interpretationContext"]
        if (not isinstance(context, dict)
                or set(context) != {*INTERPRETATION_FIELDS, "source_file", "exercises"}
                or any(not isinstance(context[field], str) or not context[field].strip()
                       for field in (*INTERPRETATION_FIELDS, "source_file"))
                or context["exercises"] != report.get("reviewExercises")):
            raise ValueError("Invalid or inconsistent review interpretation context")
        source = Path(context["source_file"])
        if source.is_absolute() or ".." in source.parts or source.parts[:2] != ("docs", "papers"):
            raise ValueError("Review interpretation source is not a local paper edition")
    opened = report.get("displayOpenNamespaces", [])
    if (not isinstance(opened, list) or any(not isinstance(name, str) or not name for name in opened)
            or len(opened) != len(set(opened))):
        raise ValueError("Invalid display open namespaces")
    nodes = unique_objects(report["nodes"], "declaration")
    external = unique_objects(report["externalNodes"], "external boundary")
    if nodes.keys() & external.keys():
        raise ValueError("A declaration cannot be both expanded and external")
    declarations = {**external, **nodes}
    for node in nodes.values():
        for key in ("dependencies", "proofReferences"):
            names = node[key]
            if not isinstance(names, list) or len(names) != len(set(names)):
                raise ValueError(f"Invalid {key}: {node['name']}")
            if set(names) - nodes.keys() - external.keys():
                raise ValueError(f"Unresolved {key}: {node['name']}")
        fields = unique_objects(node["fields"], "structure field")
        parents = node.get("parents")
        if not isinstance(parents, list):
            raise ValueError(f"Missing structure-parent inventory: {node['name']}")
        if not node["isStructure"] and (fields or parents):
            raise ValueError(f"Structure layout attached to a nonstructure: {node['name']}")
        validate_structure_context(node, declarations)
        for position, field in enumerate(node["fields"]):
            if field["name"] not in node["dependencies"]:
                raise ValueError(f"Structure field omitted from meaning: {field['name']}")
            if type(field.get("position")) is not int or field["position"] != position:
                raise ValueError(f"Invalid structure-field position: {field['name']}")
            if field.get("binding") not in {"explicit", "implicit", "strictImplicit", "instance"}:
                raise ValueError(f"Invalid structure-field binding: {field['name']}")
            if "subobject" not in field or (field["subobject"] is not None and field["subobject"] not in declarations):
                raise ValueError(f"Unresolved structure subobject: {field['name']}")
            projection = declarations[field["name"]]
            if any(field.get(key) != projection[key] for key in ("type", "explicitType")):
                raise ValueError(f"Structure-field type differs from its projection: {field['name']}")
        projections = set()
        for position, parent in enumerate(parents):
            if (type(parent.get("position")) is not int or parent["position"] != position
                    or type(parent.get("embedded")) is not bool):
                raise ValueError(f"Invalid structure-parent position or kind: {node['name']}")
            if any(parent.get(key) not in node["dependencies"] for key in ("structure", "projection")):
                raise ValueError(f"Parent or its projection omitted from meaning: {node['name']}")
            name = parent["projection"]
            if name in projections:
                raise ValueError(f"Duplicate parent projection: {name}")
            projections.add(name)
            if any(parent.get(key) != declarations[name][key] for key in ("type", "explicitType")):
                raise ValueError(f"Parent type differs from its projection: {name}")
            embedded = fields.get(name)
            if parent["embedded"]:
                if embedded is None or embedded["subobject"] != parent["structure"]:
                    raise ValueError(f"Embedded parent differs from its field: {name}")
            elif embedded is not None:
                raise ValueError(f"Reconstructed parent incorrectly marked as a stored field: {name}")
        for field in fields.values():
            if field["subobject"] is not None and field["name"] not in projections:
                raise ValueError(f"Subobject has no parent entry: {field['name']}")
        if node["proofValued"] and ("body" in node or "statement" not in node):
            raise ValueError(f"Proof body or missing statement: {node['name']}")
        validate_local_statement_context(node)
        validate_applied_predicates(node, nodes)
        if node["proofValued"]:
            statement = node["statement"]
            parts = [binder.get("references") for binder in statement["binders"]]
            parts.append(statement.get("conclusionReferences"))
            part_declarations = set()
            for index, references in enumerate(parts):
                if not isinstance(references, dict) or set(references) != {"declarations", "binders"}:
                    raise ValueError(f"Missing statement-part references: {node['name']}")
                names, positions = references["declarations"], references["binders"]
                if (not isinstance(names, list) or any(not isinstance(name, str) for name in names)
                        or names != sorted(set(names)) or set(names) - set(node["dependencies"])):
                    raise ValueError(f"Invalid statement-part declarations: {node['name']}")
                if (not isinstance(positions, list)
                        or any(type(position) is not int or not 0 <= position < index for position in positions)
                        or positions != sorted(set(positions))):
                    raise ValueError(f"Invalid statement-part binder references: {node['name']}")
                part_declarations.update(names)
            if part_declarations != set(node["dependencies"]):
                raise ValueError(f"Incomplete statement-part declarations: {node['name']}")
    if not report["roots"]:
        raise ValueError("No selected argument")
    roots = [item["root"] for item in report["roots"]]
    if len(roots) != len(set(roots)):
        raise ValueError("Duplicate selected argument")
    for root in report["roots"]:
        if root["root"] not in nodes:
            raise ValueError("Selected argument is not expanded")
        if set(root["axioms"]) - ALLOWED_AXIOMS:
            raise ValueError(f"Nonfoundational axiom in {root['root']}")
        for proofs, local_key, external_key in (
            (False, "declarations", "externalBoundaries"),
            (True, "proofDeclarations", "proofExternalBoundaries"),
        ):
            local, boundary = reachable(report, root["root"], proofs=proofs)
            if sorted(local) != root[local_key] or sorted(boundary) != root[external_key]:
                raise ValueError(f"Incomplete declared closure: {root['root']}")
        if "sourceSnapshot" in report and "meaningGroups" not in root:
            raise ValueError(f"Missing complete specification groups: {root['root']}")
        if "meaningGroups" in root and root["meaningGroups"] != meaning_groups(report, root["root"]):
            raise ValueError(f"Incomplete or misordered meaning groups: {root['root']}")
    if "reviewExercises" in report:
        covered, identifiers = [], set()
        for exercise in report["reviewExercises"]:
            if not exercise["id"] or exercise["id"] in identifiers:
                raise ValueError("Duplicate or missing review exercise identifier")
            identifiers.add(exercise["id"])
            if not exercise["roots"] or not exercise["inspect"]:
                raise ValueError("Review exercise lacks statements or definitions")
            for name in exercise["inspect"]:
                if name not in nodes:
                    raise ValueError(f"Review exercise definition is not expanded: {name}")
            for name in exercise["roots"]:
                if name not in roots or not nodes[name]["proofValued"]:
                    raise ValueError("Review exercise result is not a checked selected statement")
                covered.append(name)
        if len(covered) != len(set(covered)) or set(roots) != {report["primaryRoot"], *covered}:
            raise ValueError("Review exercises do not partition the diagnostic roots")
        if report["primaryRoot"] in covered:
            raise ValueError("The physical argument cannot be relabeled as a diagnostic")


def source_snapshot(root: Path) -> dict[str, str]:
    files = [root / "PhysicsLogic.lean", *sorted((root / "PhysicsLogic").rglob("*.lean"))]
    files += [root / name for name in (
        "lean-toolchain", "lake-manifest.json", "lakefile.toml",
        "scripts/InspectMeaning.lean", "scripts/build_semantic_graph.py",
        "docs/review/semantic-graph.css", "docs/review/semantic-graph.js", "docs/review/semantic-comparison.js",
        "docs/review/semantic-notebook.js",
        "docs/review/semantic-reviews.json",
    )]
    for page in PAGES:
        files.append(root / interpretation_context(page)["source_file"])
        files.extend((root / page.directory / (page.module.replace(".", "/") + ".lean"),
                      root / page.contract))
        if page.definition_contract is not None:
            files.append(root / page.definition_contract)
        files.extend(root / name for name in page.additional_contracts)
    return {path.relative_to(root).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in files}


def review_fingerprint(report: dict, name: str, sources: dict[str, str]) -> str:
    local, external = reachable(report, name)
    nodes = {node["name"]: node for node in report["nodes"]}
    boundaries = {node["name"]: node for node in report["externalNodes"]}
    meanings = [{key: value for key, value in nodes[item].items()
                 if key not in {"proofReferences", "sourceLine", "review"}}
                for item in sorted(local)]
    module_sources = report.get("moduleSources", {})
    paths = {module_sources.get(nodes[item]["module"], nodes[item]["module"].replace(".", "/") + ".lean")
             for item in local}
    paths.update(("lean-toolchain", "lake-manifest.json", "lakefile.toml"))
    context = report.get("interpretationContext")
    if context is not None:
        paths.add(context["source_file"])
    missing = paths - sources.keys()
    if missing:
        raise ValueError(f"Missing review input sources: {sorted(missing)}")
    return digest({
        "scope": REVIEW_SCOPE, "declaration": name, "meaning": meanings,
        "externalBoundaries": [boundaries[item] for item in sorted(external)],
        "interpretationContext": context,
        "sources": {path: sources[path] for path in sorted(paths)},
    })


def review_status(name: str, fingerprint: str, ledger: dict) -> dict:
    if ledger.get("schemaVersion") != 1 or not isinstance(ledger.get("records"), list):
        raise ValueError("Invalid semantic-review ledger")
    seen, relevant = set(), []
    for record in ledger["records"]:
        for key in ("declaration", "fingerprint", "reviewer", "reviewedAt", "evidence"):
            if not isinstance(record.get(key), str) or not record[key].strip():
                raise ValueError(f"Missing human review field: {key}")
        if record.get("scope") != REVIEW_SCOPE:
            raise ValueError("Unrecognized human review scope")
        if len(record["fingerprint"]) != 64 or any(
                char not in "0123456789abcdef" for char in record["fingerprint"]):
            raise ValueError("Invalid human review fingerprint")
        identifier = (record["declaration"], record["fingerprint"])
        if identifier in seen:
            raise ValueError("Duplicate human review")
        seen.add(identifier)
        if record["declaration"] == name:
            relevant.append(record)
    matching = next((record for record in relevant if record["fingerprint"] == fingerprint), None)
    return {
        "status": "reviewed" if matching else ("stale" if relevant else "pending"),
        "fingerprint": fingerprint, "scope": REVIEW_SCOPE, "record": matching,
    }


def prepare_report(report: dict, sources: dict[str, str], ledger: dict) -> dict:
    validate_report(report)
    for root in report["roots"]:
        root["meaningGroups"] = meaning_groups(report, root["root"])
    for node in report["nodes"]:
        node["review"] = review_status(node["name"], review_fingerprint(report, node["name"], sources), ledger)
    report["sourceSnapshot"] = digest(sources)
    report["sourceFiles"] = sources
    report["reviewCaveat"] = (
        "Review covers the displayed project specification with the listed external boundaries, "
        "and the versioned page interpretation, source explanation, exercises and linked paper edition. "
        "It does not certify empirical truth, all meanings of a concept, unexpanded external definitions, "
        "or the original reference artifacts, which have separate source-verification checks. "
        "Source-module, linked-edition and interpretation changes conservatively invalidate reviews, "
        "including proof-only source edits."
    )
    return report


def render(report: dict, page: ReviewPage = GUTH_PAGE, *, asset_prefix: str = "") -> str:
    context = report.get("interpretationContext")
    if context is not None and context != interpretation_context(page):
        raise ValueError("Rendered interpretation differs from its versioned review context")
    if context is None and any(node.get("review", {}).get("status") == "reviewed" for node in report["nodes"]):
        raise ValueError("Cannot render human approval without a versioned interpretation context")
    root = report["roots"][0]
    node = next(item for item in report["nodes"] if item["name"] == root["root"])
    payload = json.dumps(report, sort_keys=True, ensure_ascii=True, separators=(",", ":"))
    payload = payload.replace("<", "\\u003c").replace(">", "\\u003e").replace("&", "\\u0026")
    navigation = " | ".join('<a href="' + escape(item.filename, quote=True) + '">' +
                            escape(item.title) + '</a>' for item in PAGES)
    definition_link = (
        '<p><a href="../../' + escape(page.definition_contract, quote=True) +
        '">Definition-only Lean contracts</a>: checked characterizations of the selected physical model, '
        'not human approval.</p>' if page.definition_contract is not None else ""
    )
    return """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>""" + escape(page.title) + """ | PhysicsLogic Semantic Review</title>
""" + '<link rel="stylesheet" href="' + escape(asset_prefix + "semantic-graph.css", quote=True) + '">\n' + \
        '<script src="' + escape(asset_prefix + "semantic-comparison.js", quote=True) + '" defer></script>\n' + \
        '<script src="' + escape(asset_prefix + "semantic-notebook.js", quote=True) + '" defer></script>\n' + \
        '<script src="' + escape(asset_prefix + "semantic-graph.js", quote=True) + '" defer></script>' + """
</head>
<body>
<header>
""" + '<a href="' + escape(page.source_link, quote=True) + '">' + escape(page.source_label) + """</a>
<h1>""" + escape(page.title) + """</h1>
<p class="subtitle">""" + escape(page.subtitle) + """</p>
<p class="notice">Human semantic review is pending unless a matching, explicitly recorded review is shown.
Read the physics scope and limitations before interpreting this argument.</p>
<details id="review-scope"><summary>Physics scope and limitations</summary>
<p class="notice">""" + escape(page.scope) + """</p></details>
<details id="review-navigation"><summary>Other review pages (""" + str(len(PAGES)) + """)</summary>
<nav aria-label="Review arguments">""" + navigation + """</nav></details>
</header>
<main>
<details id="exercises"><summary>""" + str(len(page.exercises)) + """ semantic-review exercises</summary>
<p>Inspect the formal alternatives, then reveal their checked distinctions. These are deliberately
constructed diagnostics of this model, not additional claims attributed to the original authors or human review approvals.</p>
<div id="exercise-list"></div></details>
<div class="controls">
<label>Selected argument <select id="root-picker"></select></label>
<button id="home" type="button">Return to conclusion</button>
<button id="back" type="button" disabled>Back</button>
<label><input id="explicit" type="checkbox"> Explicit Lean arguments</label>
</div>
<div class="tabs" role="group" aria-label="Graph view">
<button id="meaning-view" type="button" aria-pressed="true">Meaning dependencies</button>
<button id="inference-view" type="button" aria-pressed="false">Inference and proof references</button>
<button id="specification-view" type="button" aria-pressed="false">Complete project specification</button>
</div>
<p id="graph-explanation"></p>
<p id="scope" aria-live="polite"></p>
<p id="argument-kind" class="notice" hidden></p>
<section id="detail" aria-live="polite">
<h2>Exact root statement</h2><pre>""" + escape(node["type"]) + """</pre>
</section>
<details id="argument-comparison"><summary>Compare two argument scopes</summary>
<p>Compare the current selected statement with another statement in this extraction.
The lists partition their complete meaning dependencies, keeping external types separate
from expanded project declarations. Proof-only references are not included.</p>
<p>Shared declarations are not automatically reviewed, and may be instantiated differently
in the two arguments. A difference set is not a set of independent assumptions, a proof
of equivalence or implication, or a claim that only those definitions need checking.
Both complete specifications remain available; this comparison changes no review record.</p>
<label for="argument-comparison-target">Compared statement</label>
<select id="argument-comparison-target"><option value="">No comparison</option></select>
<p id="argument-comparison-status" role="status">No comparison argument selected.</p>
<div id="argument-comparison-results"></div></details>
<details id="comparison-panel"><summary>Compare an earlier extraction</summary>
<p>Compare the selected statement's complete displayed meaning closure with an earlier JSON export.
This is a textual specification comparison, not a proof of equivalence, a fresh Lean compilation,
or evidence that either interpretation is correct. Earlier review approvals are never imported.
Readable forms are separated only when their explicit counterparts and all other extracted
specification data agree. This classification neither authenticates an imported file nor
waives source-change warnings or semantic reinspection.
Files are read locally in this page, not uploaded.</p>
<div class="controls">
<button id="export-extraction" type="button">Export current extraction</button>
<label>Earlier extraction <input id="baseline-file" type="file" accept=".json,application/json"></label>
<button id="clear-comparison" type="button" disabled>Clear comparison</button>
</div>
<p id="comparison-status" role="status">No earlier extraction selected.</p>
<div id="comparison-results"></div></details>
<details id="inspection-panel"><summary>Inspection notebook (not approval)</summary>
<p>Record what you inspected, a question, or a suspected mismatch. Notes are attached to
exact displayed versions, not certified interpretations. Matching fingerprints only locate
an entry; they do not authenticate its author, establish correctness, or approve any
dependency. Older entries remain visible and are never silently promoted to a new version.
Use a new entry for a follow-up. Nothing here changes the repository's human-review ledger.</p>
<p id="notebook-storage"></p>
<form id="note-form">
<p>Note for <code id="note-declaration" class="full-name"></code></p>
<p id="note-scope" class="muted"></p>
<label for="note-kind">Entry kind</label>
<select id="note-kind"><option value="observation">Inspection note</option>
<option value="question">Open question</option><option value="concern">Suspected mismatch</option></select>
<label for="note-text">What did you inspect, and what remains uncertain?</label>
<textarea id="note-text" rows="4" maxlength="8000" required></textarea>
<p class="muted">Unsubmitted text stays in this tab when navigating declarations, but is not saved across reloads.</p>
<button type="submit">Add notebook entry</button></form>
<div class="controls notebook-transfer">
<button id="export-notebook" type="button" disabled>Export notebook</button>
<label>Merge notebook <input id="notebook-file" type="file" accept=".json,application/json"></label>
</div>
<p class="muted">Files are read locally, not uploaded. Import merges entries without overwriting;
conflicting IDs are rejected. This notebook is separate from the extraction comparison above.</p>
<p id="notebook-message" role="status"></p>
<p id="notebook-count"></p><div id="notebook-entries"></div></details>
<section id="diagram" aria-label="Interactive dependency graph"></section>
<section id="specification" aria-label="Complete project specification" hidden></section>
<details id="inventory"><summary>All declarations in the selected argument</summary>
<label>Find a declaration <input id="search" type="search" autocomplete="off"></label>
<p id="inventory-count"></p><div id="inventory-list"></div></details>
<details><summary>What this view does and does not establish</summary>
<p>Nodes and references are extracted from the elaborated Lean environment. Meaning edges include
types, data and predicate bodies, constructors, recursor rules, every structure field in
elaborated position order, and all direct parent structures and projections. Reconstructed
parents in diamond inheritance are not treated as additional stored fields.
Proof-reference edges are syntactic implementation dependencies, not a claim of minimal premises
or a transcription of the paper's historical reasoning. Hypotheses are shown jointly with all
parameters, not as independently sufficient inputs.</p>
<p>Large explicit expressions may use local <code>let sharedTerm := ...</code>
bindings for repeated subterms. Every binding value remains displayed, including
selected instances and proof arguments. Expanding these bindings must recover
the original elaborated expression exactly, and the kernel checks the shared
expression. This changes printing, not the dependency inventory or the physics.</p>
<p>External mathematical declarations are visible boundaries; their bodies are not expanded.
The selected root's complete axiom list is checked against Lean's three permitted foundational
axioms. This export is not a substitute for the full repository verification suite or a clean,
independently checked build.</p>
<p>Human review records are scoped and versioned. The page interpretation, source explanation,
exercises and linked paper edition are included in the review version. Changes to these or to
owning source modules conservatively mark affected reviews stale, even for proof-only edits.
Original reference artifacts have separate source-verification checks. No review is inferred from a successful
proof, a graph edge, an AI summary, or a review of a different declaration.</p>
</details>
</main>
<footer><p>Snapshot <code>""" + report["sourceSnapshot"] + """</code></p>
<p>""" + escape(page.source_note) + """
The exact Lean content is authoritative; display labels are only navigation aids.</p>
""" + definition_link + """</footer>
<script type="application/json" id="graph-data">""" + payload + """</script>
</body></html>
"""


def checked_lean_output(command: list[str], *, environment: dict | None = None) -> str:
    result = subprocess.run(command, cwd=ROOT, env=environment, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    if result.returncode:
        raise ValueError("Lean review extraction or contract check failed:\n" + result.stdout)
    return result.stdout


def extract_page(page: ReviewPage) -> dict:
    subprocess.run(["lake", "build", *page.build_modules], cwd=ROOT, check=True, stdout=sys.stderr)
    directory = ROOT / page.directory
    relative_module = Path(page.module.replace(".", "/") + ".lean")
    roots = [page.primary, *(name for exercise in page.exercises for name in exercise["roots"])]
    # Test-module artifacts never enter the production package or source tree.
    with tempfile.TemporaryDirectory(prefix="physicslogic-review-") as temporary:
        output = (Path(temporary) / relative_module).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        checked_lean_output([
            "lake", "env", "lean", "--root=" + str(directory), "-o",
            str(output), str(directory / relative_module),
        ])
        environment = {**os.environ, "LEAN_PATH": temporary + os.pathsep + os.environ.get("LEAN_PATH", "")}
        checked_lean_output(["lake", "env", "lean", str(ROOT / page.contract)],
                            environment=environment)
        if page.definition_contract is not None:
            checked_lean_output(["lake", "env", "lean", str(ROOT / page.definition_contract)],
                                environment=environment)
        for contract in page.additional_contracts:
            checked_lean_output(["lake", "env", "lean", str(ROOT / contract)], environment=environment)
        report = load_json(checked_lean_output([
            "lake", "env", "lean", "--run", "scripts/InspectMeaning.lean",
            "--display-namespace", page.display_namespace,
            *(argument for name in page.display_open_namespaces for argument in ("--open-namespace", name)),
            *(["--also-import", page.inspection_import] if page.inspection_import else []),
            page.module, *roots,
        ], environment=environment))
    report["primaryRoot"] = page.primary
    report["reviewExercises"] = page.exercises
    report["interpretationContext"] = interpretation_context(page)
    report["moduleSources"] = {page.module: (Path(page.directory) / relative_module).as_posix()}
    return report


def extract_pilot() -> dict:
    return extract_page(GUTH_PAGE)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Reject stale or missing generated review pages")
    args = parser.parse_args()
    before = source_snapshot(ROOT)
    ledger = load_json((VIEW / "semantic-reviews.json").read_text())
    reports = [(page, prepare_report(extract_page(page), before, ledger)) for page in PAGES]
    after = source_snapshot(ROOT)
    if before != after:
        raise ValueError("Graph inputs changed during extraction; rerun on a stable source tree")
    for page, report in reports:
        content = render(report, page)
        output = VIEW / page.filename
        if args.check:
            if not output.is_file() or output.read_text() != content:
                raise ValueError(f"Semantic graph {page.filename} is stale; run python3 -B scripts/build_semantic_graph.py")
            print(f"{page.filename} matches the freshly elaborated argument and its review inputs.")
        else:
            output.write_text(content)
            root = report["roots"][0]
            print(f"Wrote {output}: {len(root['declarations'])} project meaning declarations; "
                  f"{len(root['proofDeclarations'])} including proof implementation; "
                  f"{len(root['externalBoundaries'])} meaning boundaries. Human review remains explicit.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
