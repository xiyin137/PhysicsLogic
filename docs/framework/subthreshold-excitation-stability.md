# Subthreshold Excitation Stability

`PhysicsLogic/Framework/SubthresholdExcitationStability.lean` is earned
independently by Landau 1941 and Bogoliubov 1947.

## Shared Route

For one selected system and regime, the route requires:

1. a valid physical description, an elementary-excitation spectrum, and
   explicit paper-local excitation content tied to that spectrum;
2. coverage of the selected nonzero-momentum excitations;
3. positive excitation energies;
4. a paper-local calculation of a positive lower bound on the selected
   content's excitation energy per momentum;
5. selected relative motion below that threshold;
6. a paper-local moving-frame calculation yielding positive excitation
   energy and forbidding the selected energy-lowering creation process;
7. a paper-local calculation removing the selected excitation-mediated
   momentum-transfer and dissipation channel;
8. a separate interpretation as stationary frictionless relative motion.

The established result is output-led. It retains exact selected semantics and
the direct model-native result, not the implication-valued threshold,
moving-frame, dissipation, or interpretation contracts. The complete route is
reconstructed from those direct outputs. Its grounded form transfers every
retained claim to both a selected theory and represented physical world.

The framework now also imports
`Paradigm/ExplanationModes.lean`. A typed
`SubthresholdExcitationConstraint` records the selected description, system,
excitation content, spectrum, relative velocity, and threshold, while
`StationaryFrictionlessMotionPhenomenon` records the scoped phenomenon. The
constraint is satisfied only by the selected model with the complete
`SubthresholdExcitationRouteApplicableAt`: spectrum setup, threshold
calculation, subthreshold motion, moving-frame calculation, selected-channel
dissipation calculation, and the separate frictionless-motion
interpretation. The applicable route therefore realizes
`DirectStructuralFrictionlessMotionExplanationAt` by a satisfied
necessitating constraint.

This is structural, not mechanistic, explanatory semantics. It says that the
declared energy and channel constraints necessitate the selected phenomenon
through the explicit physical interpretation. It does not identify a
microscopic production mechanism beyond what the two paper-local routes
state.

## Source-Sensitive Derivation Boundary

The neutral route deliberately forgets how its selected spectrum and
threshold were obtained. A separate proof-free
`SubthresholdExcitationDerivationConstraint` pairs the ordinary excitation
constraint with a typed paper-local derivation and a proposition-valued
`derivationObtains` relation. The relation is not a stored proof and does not
replace any spectrum, threshold, moving-frame, dissipation, or interpretation
contract.

`toSourceSensitiveStructuralExplanationContext` requires both the complete
ordinary route and independent realization of the selected derivation.
`source_derivation_and_applicable_route_realize_source_structural_frictionless_motion_explanation`
therefore establishes
`DirectSourceStructuralFrictionlessMotionExplanationAt` directly from those
two premises. Its accessor theorem recovers the paper-local derivation
relation from any such explanation. The checked theorem
`source_structural_frictionless_motion_explanation_entails_ordinary_explanation`
forgets only that provenance, retaining the same complete subthreshold route
and selected-channel frictionless-motion phenomenon as an ordinary structural
explanation.

The distinction is substantive. A finite countermodel retains the complete
route, `EstablishedSubthresholdExcitationStabilityAt`, and
`DirectStructuralFrictionlessMotionExplanationAt`, but makes the selected
source relation false. It consequently has no source-sensitive explanation.
The shared endpoint and ordinary explanation cannot reconstruct whether the
Landau or Bogoliubov derivation obtained.

The model-native `NonvacuousSubthresholdExcitationStabilityAt` proposition
now states the realized selected-channel result directly: actual spectrum
setup, positive energy-per-momentum threshold, selected motion below that
threshold, positive moving-frame excitation energy, forbidden selected
creation, absent selected momentum transfer and dissipation, and the scoped
frictionless interpretation. It removes the exact context-equality
certificate, but it does not add the stronger universal-dissipation claim.

The proof-free shared model retains seven selected indices: description,
system, excitation content, spectrum, relative velocity, threshold, and
regime. It also retains all fifteen relation families used by the route.
The paper-local context owns those seven selections and exposes one
`selectedModel`; exact selected semantics is equality to that model and is the
first premise of applicability.
The established result combines that certificate with the direct result and
realizes all fifteen shared claims.

## Grounding Boundary

Theory/model/world grounding is independent of technical route completion,
but it is not setup-free. It requires exact
`SelectedSubthresholdExcitationSemanticsAt`, an inhabited
`SelectedSubthresholdSetupAt` containing the realized elementary spectrum and
actual selected relative motion below the selected threshold, explicit
paper-local theory use and world representation, and conditional transfers
from each model claim to the corresponding theory and physical claim. It does
not consume the positive threshold calculation, moving-frame calculation,
dissipation calculation, frictionless interpretation, route applicability,
established stability, or the direct nonvacuous result.

A checked countermodel grounds an exactly selected model with a realized
spectrum and selected subthreshold motion while the threshold and every later
stability output are false. Thus setup-bounded grounding does not manufacture
the excitation-stability route. A separate false-setup countermodel makes all
implication-valued calculation contracts vacuously true while both direct and
established endpoints remain false. The final grounded result is formed only
by joining grounding to a separately established technical result.

## Independent Realizations

Landau maps the route to the absolute-zero specialization of his
phonon-roton spectrum, retains both actual branch dispersion equations and
the selected phonon-roton pair as data, and derives the thresholds for those
wall-created excitations. The quadratic roton formula proves the global
`sqrt(2 Delta / mu)` lower bound and attains it at
`p = mu sqrt(2 Delta / mu)`; the phonon formula supplies `c`, and positivity
of their selected minimum follows rather than entering as a wall-calculation
assumption. His adapter builds
the named model from the Landau context's owned selections, proves exact
semantic retention, and maps `SelectedPhononRotonSubthresholdSetup` to the
shared inhabited setup. The source-anchored
`subthreshold_flow_exhibits_nonvacuous_shared_excitation_stability` theorem
projects the completed p. 357 wall channel to the direct result, and
`subthreshold_flow_realizes_structural_frictionless_motion_explanation`
projects that same scoped route to structural-explanation semantics.
`landau_source_inputs_make_shared_subthreshold_route_applicable` starts
earlier: it executes the quantum-liquid setup, non-derived
potential-vortex ordering, spectrum calculation, and absolute-zero wall-flow
calculation to construct the shared route. The ordinary
`landau_source_inputs_realize_structural_frictionless_motion_explanation`
and the stronger
`phonon_roton_wall_threshold_realizes_source_structural_frictionless_motion_explanation`
both consume that checked route; the stronger theorem also proves
`landauSubthresholdExcitationDerivationObtains` for the typed
`phenomenologicalSpectrumAndWallExcitationThreshold` derivation and applies
the source-sensitive framework theorem. None accepts
`EstablishedSubthresholdFlow` or a shared established/nonvacuous endpoint.
The completed-flow and ordinary source adapters remain compatibility paths.

Bogoliubov maps it to collective quasiparticles in a weakly interacting Bose
gas, retains the quasiparticle gas tied to the calculated spectrum, and uses
the positive minimum of `E(p)/|p|` derived from equilibrium occupation
positivity in relative condensate-quasiparticle-gas motion. His adapter
independently constructs and certifies its paper-context model before using
the shared route. Its `SelectedQuasiparticleSubthresholdSetup` retains the
calculated collective spectrum and actual subthreshold condensate-gas motion
without importing later stability outputs. The source-anchored
`frictionless_motion_exhibits_nonvacuous_shared_excitation_stability` theorem
projects the pp. 28-29 route to the direct result, while
`frictionless_motion_realizes_structural_frictionless_motion_explanation`
projects the same weak-excitation route to structural-explanation semantics.
`bogoliubov_source_inputs_make_shared_subthreshold_route_applicable` executes
the microscopic setup, interaction-stability calculation,
linearization, canonical diagonalization, spectral asymptotics, equilibrium
threshold, and selected relative-motion calculation in source order to
construct the shared route. The ordinary
`bogoliubov_source_inputs_realize_structural_frictionless_motion_explanation`
and the stronger
`weak_gas_diagonalization_realizes_source_structural_frictionless_motion_explanation`
both consume that checked route; the stronger theorem proves
`bogoliubovSubthresholdExcitationDerivationObtains` for the typed
`microscopicWeakGasDiagonalizationAndEquilibriumThreshold` derivation and
applies the source-sensitive framework theorem. Neither accepts
`EstablishedFrictionlessMotion` or a shared established/nonvacuous endpoint.
The sibling
molecular-distribution route and all later extension routes are absent, while
the terminal motion and ordinary source adapters remain available for
compatibility.
Its grounding theorem uses
the exact-model certificate, direct setup, and explicit semantic bridges
without consuming the threshold or stability route.

The paper-local countermodels retain the physics behind these stage
boundaries. Landau's finite witnesses keep a nonzero potential-vortex gap
with an independent ordering residual, additive phonon and roton heat
capacities with a failed rotating-statistics residual, a valid two-branch
dispersion with a nonzero hydrodynamic momentum residual, subthreshold wall
stability with a separate vortex loss, a valid phonon branch but incorrect
roton dispersion, a valid quadratic roton evaluated away from the minimizing
momentum, and a positive selected critical speed with an incorrect roton
threshold. Bogoliubov's witnesses retain weak-gas and condensate
domains, interaction/linearization/diagonalization/asymptotic residuals,
positive quasiparticle energy with nonconserved number, a nonzero-momentum
kinetic and positive-radicand spectrum whose square-root energy is wrong,
occupation and molecular-count data, finite depletion, selected and other
dissipation channels, and the distinct pair-scattering, binary-collision,
hard-core, and semi-phenomenological real-liquid residuals. These are
value-level non-implications, not proposition-valued assumption wrappers or
enum truth tables.

## Extraction Boundary

The component does not define superfluidity universally. It contains no
phonon, roton, condensate, Bose gas, capillary, quasiparticle distribution,
order parameter, vortex, nucleation process, critical phenomenon, or
hydrodynamic equation.

Its conclusion is restricted to the selected elementary-excitation-mediated
channel represented by each paper. It does not establish the absence of all
dissipation mechanisms or a universal experimentally attainable critical
velocity.

The context retains an `allDissipationMechanismsAbsentAt` predicate so the
stronger claim can be stated and denied. It is deliberately absent from the
selected model because neither paper's shared route establishes or consumes
it.

## Logical Cautions

- Naming a positive excitation spectrum does not calculate a positive
  energy-per-momentum threshold.
- Changing the selected excitation content can change whether the route is
  established; the content field is not metadata.
- A positive threshold does not select motion below it.
- Stability against the selected excitation channel does not exclude every
  dissipative process.
- Completing the spectral, threshold, moving-frame, and selected-dissipation
  calculations without the physical frictionless-motion interpretation does
  not structurally explain frictionless motion; a checked countermodel makes
  every preceding calculation true and the interpretation false.
- Completing the route, established endpoint, and ordinary explanation does
  not determine which paper-local derivation obtained; source provenance is
  an independent proposition checked by a separate countermodel.
- A complete technical route does not supply theory/model/world grounding.
- Theory/model/world grounding does not supply the technical route.
- Vacuous implication contracts without an inhabited setup do not establish
  either the direct or selected output-led result.
- Theory and world declarations do not reconstruct an omitted technical
  calculation.
- Mutation countermodels show that changing any of the seven selected indices
  or fifteen retained relation families fails the original context's exact
  selected semantics.
- A positive finite model now realizes the direct nonvacuous result, and
  changing any of the seven indices or fifteen route relations separately
  destroys that direct proposition.
