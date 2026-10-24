# Exact Regulated Scale Flow

`PhysicsLogic/Framework/ExactRegulatedScaleFlow.lean` captures the narrow
two-stage route independently realized by Wegner-Houghton 1973 and Wetterich
1993.

## Reuse boundary

The papers share only this logic:

1. a selected scale-dependent description and regulator family, evaluated at
   an actual selected scale, satisfy a paper-local setup;
2. a paper-local calculation establishes an exact full-flow equation for that
   family;
3. a selected sector satisfies a separate projection setup;
4. a paper-local projection calculation establishes an exact projected
   equation in that sector.

Wegner-Houghton's sharp-shell cumulant calculation and Wetterich's modified
Legendre-transform calculation are not identified. Fixed points, endpoint
interpolation, derivative or epsilon expansions, large-component limits,
finite-step integration, and approximation control do not enter the common
inference. Separate source-valued audit readouts retain the physical formulas,
conditions, and limitations of each paper without promoting them to shared
conclusions.

Wegner-Houghton's readout retains the selected sharp shell, separate
closed-loop and open-line cumulants, and momentum, volume, field, and measure
rescalings. Its `n = 1`, `epsilon = 1/10`, `d = 39/10` branch independently
checks the printed truncated values `v4 = 1/180`, `v2 = 59/60`,
`eta = 1/5400`, and `y1 = 59/30`. Large-`n` closure is a separate branch, and
finite-step recursion remains prospective rather than established.

Wetterich's readout retains `dk/dt = k`, the quadratic regulator,
`Gamma_k = Gamma_tilde_k - Delta S`, and the full inverse in
`partial_t Gamma_k = (1/2) Tr[(Gamma_k^(2) + R_k)^(-1) partial_t R_k]`.
Infrared and ultraviolet endpoints have separate conditions, with a
finite-cutoff ultraviolet identification only approximate. Exact projection
keeps two Goldstone modes and one radial mode with unequal denominators;
dropping kinetic terms gives a different truncation with no claimed error
bound. Independent shape-indexed controls retain the original zero-momentum
noncommutation and infrared failure for `beta > 1`, the ultraviolet failure
for `beta < 1`, and the commuting limits of the preferred masslike example
`beta = 1, a = 1/2`. They also retain nonunique regulator choice and the
unproved equivalence with the constrained average action. The selected
`beta = 1` shape is never assigned the distinct `beta > 1` failure.

The second-stage paper adapters consume the established shared full-flow
certificate and the shared projection setup. Wegner-Houghton replays only the
paper-local partition-function-invariance and RG-generator outputs omitted by
the neutral shared result; Wetterich recovers the paper-local derivative-
expansion setup from the shared projection setup. Neither adapter may ignore
those shared parent inputs and rederive its projection from cached local
endpoints.

## RG composition boundary

The framework now composes its established full-flow output with
`Paradigm/RenormalizationGroup.ScaleFlowIntegrationContext`, but only through
an explicit paper-local bridge from the technical exact-equation relation to
`ExactInfinitesimalGeneratorAt`. Calling an equation "exact" or a "flow" does
not by itself assign renormalization-group meaning.

Wegner-Houghton and Wetterich independently realize this composition. The
former supplies the sharp-shell elimination and rescaling interpretation,
while the latter supplies the effective-average-action interpretation. The
generic theorem concludes only an exact infinitesimal generator. It contains
no endpoint conditions, initial data, existence result, or integration
bridge, and therefore cannot conclude `IntegratedScaleFlowAt`.

This distinction follows the sources. Wegner-Houghton describe finite-step
recursion as prospective, so their adapter stops at the generator. Wetterich
obtains an integrated ultraviolet-to-infrared result elsewhere, from separate
paper-local endpoint, initial-value, and complete-solution hypotheses.

The adjacent paper-local countermodels preserve these distinctions at the
value level. Wegner-Houghton's formula witnesses retain the differentiable
Hamiltonian and sharp-shell analytic domain before falsifying equation (2.20),
and retain the positive-`epsilon` domain plus three correct perturbative
coefficients before falsifying the independent quartic coefficient. Its route
witnesses separate generator equality, fixed-point stationarity, the full
four-coefficient epsilon package, large-`n` closure residuals, finite-step
integration data, and indexed critical-system representation. Wetterich's
formula witness retains logarithmic scale, differentiability, represented
regulator derivative, defined inverse, and finite trace before falsifying the
trace-flow equality. Its route witnesses keep endpoint/initial-value data,
interpolation, useful zero-anomalous-dimension truncation, prediction-level
error control, and scalar-system representation independent. The adjacent
source-valued controls preserve these distinctions without promoting them
into the shared endpoint or composition theorem.

## Direct endpoint

`NonvacuousExactProjectedScaleFlowAt` is the direct stopping point. It
requires the scale-dependent setup, exact full-flow equation, projection
setup, and exact projected equation to hold together at one model. The
implication-valued `ExactFlowCalculation` and
`ExactProjectionCalculationAt` contracts therefore cannot establish this
endpoint when either setup is absent.

The established full-flow result is output-led: exact selected semantics,
realized setup, and the exact full equation. The established projected result
is exact selected semantics plus the direct endpoint. Neither stores either
implication-valued calculation contract. Checked eliminators reconstruct both
calculation contracts and the complete two-stage route from the retained
outputs, and both paper adapters expose named direct-endpoint theorems for
their selected models.

## Structural explanation and provenance

The explanation layer preserves the same two-stage boundary.
`ExactRegulatedFlowConstraint` and `ExactRegulatedFlowPhenomenon` retain only
the description family, regulator family, selected scale, and full equation.
Their ordinary structural explanation is satisfied only by the exact selected
model and `ExactFlowRouteApplicableAt`, and it entails the direct
`NonvacuousExactRegulatedScaleFlowAt` output. It does not smuggle the selected
sector or projected equation into the first-stage phenomenon.

`ExactProjectedScaleFlowConstraint` and
`ExactProjectedScaleFlowPhenomenon` retain all six selected indices. Their
ordinary structural explanation requires the complete two-stage
`ExactProjectionRouteApplicableAt` route and entails
`NonvacuousExactProjectedScaleFlowAt`. Thus neither implication-valued
calculation can explain an equation when its corresponding setup is absent.

Each stage also has a typed derivation constraint and source-sensitive
structural explanation. Wegner-Houghton's full-flow token retains the
infinitesimal sharp-shell setup and shell calculation; its projected token
additionally retains the invariant `n`-vector setup and projection
calculation. Wetterich's full-flow token retains the regulated functional
setup and modified-Legendre exact-flow calculation; its projected token
additionally retains the derivative-expansion setup and potential projection
calculation. Source-sensitive explanations require those raw source
relations and raw shared routes, not established wrappers or ordinary
explanations. Forgetting provenance entails the ordinary explanation, while
finite false-source countermodels refute the converse independently for the
full and projected stages.

## Exact model and separation

`ExactRegulatedScaleFlowModel` is proof-free. It retains six selected indices:
description family, regulator family, actual scale, full equation, selected
sector, and projected equation. It also retains four proposition-valued
relation families: scale-dependent setup, exact full equation, projection
setup, and exact projected equation. Every relation is evaluated at the same
selected scale. Each paper binds those fields to paper-local objects,
constructs the context-owned `selectedModel`, and proves exact semantic
retention before either route is applicable.

The 14-case `ExactRegulatedScaleFlowClaim` family exposes selected semantics,
the selected realized setup, both calculation stages, both routes and exact
equations, both direct endpoints, and the established projected flow.

Grounding remains independent of the technical outputs. It consumes exact
selected semantics, the realized scale-dependent setup, paper-local theory
use, world representation, and claim-by-claim transfer. It cannot consume the
exact full equation, either calculation contract, projection setup, either
route, established projection, or direct endpoint. A grounding projection
recovers the selected setup explicitly.

Countermodels separate a vacuous full-flow calculation from direct flow,
separate a vacuous projection calculation from direct projection, separate an
established full flow from projection setup, and separate technical completion
from grounding in both directions. A further model realizes the complete
technical exact full-and-projected flow while an independent RG context
classifies no equation as an infinitesimal generator; technical output cannot
manufacture its physical interpretation. A finite Bool model shows that a
selected realized setup can ground while the exact full-flow output remains
false. Two further countermodels retain completed ordinary full-flow and
projected-flow explanations while assigning False to the selected source
derivation relation, so common outputs cannot manufacture source provenance.
A ten-component direct audit shows that changing any of the six
selected indices, including the actual scale, or any of the four relation
families destroys the direct endpoint.
