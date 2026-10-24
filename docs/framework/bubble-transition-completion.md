# Bubble-Transition Completion

## Reuse Basis

`PhysicsLogic.Framework.BubbleTransitionCompletion` is the narrow common
inference independently realized by Guth 1981 and Albrecht-Steinhardt 1982.
Both papers select a bubble-mediated first-order transition, require expansion
sufficient for the intended cosmological role, calculate that expansion
outpaces bubble formation and growth while connected completion fails, and
apply a separate bridge to an incomplete-transition side effect.

The papers do not share the calculation establishing that route. Guth uses a
presumed subcritical regime, an imported percolation result, finite clusters,
and a wall-collision assessment. Albrecht and Steinhardt use their standard
bubble-failure calculation. These remain paper-local theorem hypotheses.

## Proof-Free Model

`BubbleTransitionCalculationModel` retains six physical indices:

- selected model;
- initial condition;
- expansion or nucleation regime;
- selected phase;
- selected mechanism;
- incomplete-transition consequence.

It also retains exactly the five proposition-valued relation families used by
the shared route:

- incomplete-transition side effect;
- bubble-mediated first-order transition;
- sufficient accelerated expansion;
- expansion outpacing bubble formation and growth;
- connected bubble completion.

The context owns all six indices. Its `selectedCalculation` is constructed at
the selected initial condition, regime, and phase, and
`SelectedBubbleTransitionDataAt` is full equality with that unique model. A
candidate calculation therefore cannot choose its own indices. The model
contains no proof that any retained relation holds.

## Technical Route

`BubbleExpansionSetupAt` requires the selected first-order transition and
sufficient accelerated expansion. `BubbleCompetitionCalculationAt` is an
explicit implication-valued paper-local calculation producing expansion
dominance and failed connected completion. `IncompleteTransitionBridgeAt` is
a separate implication from those outputs to the selected side effect.

`SelectedBubbleTransitionSetupAt` combines exact selected-model semantics with
an inhabited bubble/expansion setup. `BubbleCompletionRouteApplicableAt`
retains that boundary and both paper-local contracts.
`EstablishedBubbleCompletionObstructionAt` is output-led: it retains exact
selection, setup, expansion dominance, failed connected completion, and the
interpreted side effect, but not either implication-valued contract. Checked
theorems reconstruct both contracts and the complete route from those direct
facts. The exhaustive realization theorem consequently derives all nine
shared claims without an additional selection certificate.
`NonvacuousBubbleCompletionObstructionAt` is the direct model-native
endpoint after those implication-valued obligations have been consumed. It
retains the actual bubble/expansion setup, expansion dominance, failed
connected completion, and the selected incomplete-transition side effect on
one model, but neither contract.

## Structural Explanation

The shared route now has ordinary and source-sensitive structural
explanations. `BubbleCompletionRouteConstraint` is proof-free and retains the
selected model, initial condition, regime, phase, mechanism, and consequence.
`IncompleteBubbleTransitionPhenomenon` retains the same situated physical
indices without storing setup, competition, completion, or side-effect
proofs. A candidate satisfies the ordinary constraint only when it is the
exact selected calculation and `BubbleCompletionRouteApplicableAt` holds.
The explained phenomenon obtains only from the direct expansion-dominance,
failed-completion, and side-effect outputs.

`applicable_route_realizes_structural_bubble_completion_obstruction_explanation`
therefore consumes the raw complete route rather than an established wrapper.
Its consequence theorem recovers
`NonvacuousBubbleCompletionObstructionAt`, so an implication-valued
calculation cannot masquerade as a structural explanation when its setup is
absent.

`BubbleCompletionDerivationConstraint` adds a typed paper-local derivation
and proposition-valued realization relation. Guth's source retains the
first-order/tunneling setup, slow-nucleation regime assessment, imported
percolation calculation, finite-cluster thermalization calculation, and
graceful-exit interpretation. Albrecht-Steinhardt's source retains its
first-order setup, sufficient expansion, expansion dominance, and
old-inflation failure calculation. The source-sensitive theorem requires both
that source relation and the raw shared route; forgetting provenance entails
the ordinary explanation, while the converse is refuted by a finite
countermodel.

## Source-Sensitive Patch Composition

`InflationaryPatchBubbleObstructionHandoff` compares an actually expanded
inflationary patch with an actual incomplete first-order transition. Its
selected model and initial condition must agree; its mechanism relation
requires either literal identity or literal inequality, and an independently
realized paper-local comparison is still mandatory.

`SourceSensitiveInflationaryPatchBubbleHandoffAt` additionally retains exact
selection of both child contexts, the source-sensitive patch explanation, the
source-sensitive bubble-obstruction explanation, and a third realized typed
derivation for their physical comparison.
`SourceSensitiveInflationaryPatchBubbleObstructionAt` keeps the ordinary
nonvacuous composition together with that stronger handoff. Independent
projection theorems expose each derivation, and forgetting provenance
recovers the ordinary composed endpoint.

Guth uses a same-mechanism token retaining local-patch expansion, the
inflationary solution rule, slow nucleation, subcritical percolation,
finite-cluster thermalization, and graceful-exit assessment.
Albrecht-Steinhardt use a distinct replacement token retaining unequal
fluctuation-expansion and standard-bubble mechanisms, old-inflation failure,
the expanded fluctuation region, and both target-interpretation bridges.

An inhabited finite countermodel realizes the full ordinary composition and
both source-sensitive child explanations while falsifying only the
patch-to-bubble handoff derivation. Thus neither the two actual physical
outputs nor their independently sourced explanations manufacture provenance
for their comparison.

## Semantic Grounding

The calculation, containing cosmological theory, and represented physical
cosmology are distinct Lean objects. `theory_model_inputs_establish_grounding`
uses only:

- exact selected-model retention and the inhabited bubble/expansion setup;
- a paper-local theory-use relation;
- a paper-local world-representation relation;
- conditional transfer of each shared claim.

It does not assume either technical calculation, expansion dominance, failed
completion, or the side-effect conclusion. Grounding therefore cannot be
manufactured from output claims when the selected physical setup is absent,
but it can hold when that setup is present and the technical route fails. The
final grounded result combines this setup-bound certificate with the
separately established technical route.

Guth instantiates a context for each selected initial condition, nucleation
regime, and phase. Albrecht-Steinhardt instantiates one for each initial
condition with the paper's selected bubble-nucleation rate and broken phase.
Its lifted expansion, competition, and completion relations explicitly reject
other rate or phase indices. The later steepest-descent breakdown temperature
belongs to the distinct fluctuation-region replacement route and is not used
as the old-inflation competition regime.
Each adapter obtains the context's named exact model and proves a setup-only
adapter. Guth's includes first-order tunneling and sufficient false-vacuum
expansion; Albrecht-Steinhardt's includes the standard first-order phase and
cosmologically sufficient expansion. Those adapters establish grounding
before any percolation, coalescence-failure, or side-effect output is used.
Each paper then completes its distinct route, realizes ordinary and
source-sensitive structural explanations directly from its raw inputs,
projects the direct nonvacuous endpoint, and transfers all nine claims.

## Countermodels

The checked countermodels separate:

- bubble mediation from sufficient expansion;
- sufficient expansion from the competition calculation;
- expansion dominance from failed connected completion;
- failed completion from identification of the competition;
- failed completion from the side-effect bridge;
- a side-effect assertion from reconstruction of the bubble route;
- vacuously true implication-valued obligations from a valid setup;
- vacuously true implication-valued obligations from the direct model-native
  obstruction;
- a completed ordinary bubble explanation from a source-sensitive
  explanation when the selected source derivation relation is false;
- ordinary patch/bubble composition and both source-sensitive child
  explanations from the independently required source-sensitive handoff;
- technical completion from theory/model/world grounding;
- setup-bound grounding from technical route applicability;
- direct obstruction outputs without selected physical setup from grounding;
- declared theory/world conclusions from reconstruction of the route.

The paper-local cosmology witnesses are also value-bearing.
Albrecht-Steinhardt retain achieved and required expansion orders together with
converted and total volume, while Guth retains expansion, percolation,
converted-volume, bubble-size, and collision distinctions. Thus sufficient
expansion with incomplete conversion is a physical countermodel, not a
`Unit` truth table.

The finite audit interpretation now realizes the complete direct
`NonvacuousBubbleCompletionObstructionAt` proposition. One admissible
selected mechanism drives a bubble-mediated first-order transition in a
sufficient-expansion regime; expansion outpaces bubble formation and growth,
connected completion fails, and the selected incomplete-transition side
effect occurs. A separate selected
unacceptability judgment then yields the scoped viability failure through the
generic explanation theorem.

Direct activity theorems show that changing any one of the six selected
objects or any one of the five retained relation families falsifies the
direct nonvacuous endpoint itself. The older route-fact audit and the
independent exact-record mutation audit remain separate checks.

This witness follows the logical roles on Guth preprint pp. 20-22 and
Albrecht-Steinhardt journal p. 1221. Its finite carrier and unacceptability
judgment are audit data, not additional claims attributed to either paper.

## Governed Original-Source Values

Separate source-valued framework propositions now retain the actual competing
mechanisms while leaving the reusable bubble-obstruction interface neutral.
Guth's witness has `H = 1`, `Gamma/H^4 = 1/100`, and an independently
supplied critical ratio `1/10`. A new-phase volume fraction `9/10` does not
form a connected cluster; one large wall collision is insufficient when three
are required. Rapid nucleation can restore percolation while sacrificing the
required inflation. The proposed later sharp nucleation remains a possibility,
not a demonstrated graceful-exit mechanism.

Albrecht-Steinhardt's witness retains the source's radiatively induced
logarithmic finite-temperature potential, including the thermal integral,
with selected value `-19 + 16 log 4`. False-vacuum density `3/(8 pi)` obeys
the distinct Friedmann relation `H^2 = 8 pi rho/(3 M_P^2) = 1`. The standard
bubble failure is an explicitly counterfactual comparison on this model; its
actual replacement uses a near-flat homogeneous thermal-fluctuation region,
three independent fluctuation paths, and `3H phidot + V' = 0`. Neither a
complete primordial perturbation spectrum nor an exact unique cosmological
potential is attributed to the original argument.

## Exclusions

The component does not define scalar fields, effective potentials, tunneling
rates, percolation thresholds, bubble-size distributions, wall
thermalization, entropy production, rare-bubble observers, graceful exit, or
global model viability.
