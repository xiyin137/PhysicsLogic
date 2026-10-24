# Random Displacement Diffusion

`PhysicsLogic/Framework/RandomDisplacementDiffusion.lean` is independently
realized by Einstein 1905, Smoluchowski 1906, and
Linde-Linde-Mezhlumian 1993.

The optional `StochasticDisplacement` refinement now supplies actual
probability laws and vector-valued displacement observables. An `Observation`
at one time is distinct from a `Process` with a joint increment law. Raw
mean-square displacement and RMS are computed integrals, while the mean
vector and central second moment separately describe statistical dispersion.
The positive-raw-moment contract does not assert positive central variance.

Under actual normalization and square integrability, the shared API derives
the double cross-moment sum and its successor recurrence. Centered,
pairwise-independent steps have zero off-diagonal cross moments; equal step
moments then give linear mean-square growth. None of these results identifies
a displacement law with a diffusion equation or supplies ontic randomness.

Einstein's certified Gaussian route identifies the printed frequency with a
normalized Gaussian measure, derives its integrated second moment and RMS,
and binds the paper's scalar readouts and particle density to that law.
Smoluchowski's certified route constructs an infinite product of uniform
azimuth choices and actual fixed-angle three-dimensional rotations. Fixed
length, fixed deflection, and square integrability are checked. The original
equation-(5) angular integration remains an explicit mathematical input;
the finite-path recurrence and equations-(6)-(8) mean square are derived,
not supplied as an endpoint. The n collisions join n+1 segments.

At fixed `q = cos(epsilon)` in `[0,1)`, the ratio of the finite path factor to
`2*n/(1-q)` tends to `(1+q)/2`, not one. Increasing the collision count does
not remove the separate small-deflection correction. The exact cosine loss
is also not identified with the quadratic loss in equations (13)-(15).
An actual first-segment observation has positive raw displacement but zero
central variance. Independent collision azimuths do not erase raw cross
moments. These statements do not mistake raw cross moments for covariance
of the fixed-initial-direction ensemble.

The independent `tests/consumer/PhysicsLogicConsumer/BrownianMotion.lean`
client imports no paper modules. Equal individual Gaussian step laws and
equal first observations coexist with distinct two-step mean squares, 2 and
4, for independent and repeated steps. It tests actual public-API reuse,
not the detailed collision geometry or a continuous Brownian process.

The shared setup requires a valid stochastic description, controlled coarse
steps, controlled directional bias, and controlled inter-step dependence.
One explicit calculation establishes linear mean-square growth and
root-time rms spreading; a separate calculation establishes diffusive
transport. Their order is deliberately not fixed.

The framework now exposes a route-bounded structural explanation in addition
to its output-led established endpoint. The proof-free
`ControlledRandomDisplacementConstraint` and
`DiffusiveSpreadingPhenomenon` retain exactly the selected description,
system, step model, time, and regime, but are distinct types. The constraint
is satisfied only by the complete controlled-step route; applying the spread
and transport calculations then necessitates linear mean-square growth,
root-time rms spreading, and diffusive transport. The direct theorem consumes
`RandomDisplacementDiffusionRouteApplicableAt`, not the established or
nonvacuous endpoint.

The stronger source-sensitive projection retains the same common constraint,
phenomenon, and complete route while adding a typed paper-local derivation and
an independent proposition that it obtains. Einstein realizes
`symmetricTransitionExpansionAndPointSourceSolution`; Smoluchowski realizes
`persistentCollisionFlightAndGasKineticDiffusionAnalogy`; and
Linde-Linde-Mezhlumian realize
`randomPhaseHubbleStepsAndLangevinFokkerPlanck`. Each adapter constructs this
explanation from its raw source inputs and applicable route, without consuming
the established endpoint or ordinary structural explanation. The generic
accessor recovers the derivation relation, and the conservative refinement
forgets only that provenance while retaining the ordinary controlled-step
explanation. A checked model
has the complete common route, endpoint, and ordinary explanation while its
source-derivation relation is false, so none of those common facts recovers
derivational provenance.

Two finite countermodels delimit that explanation. All three terminal outputs
can hold while directional-bias control fails; the phenomenon then obtains,
but neither the route nor its structural explanation does. Linear mean-square
and root-time rms spreading can also hold while diffusive transport fails;
then even the complete selected phenomenon is absent. Thus output occurrence
does not reconstruct a controlled random-displacement explanation, and spread
alone is not diffusion.

`EstablishedRandomDisplacementDiffusionAt` is output-led: it is exact selected
semantics conjoined with `NonvacuousRandomDisplacementDiffusionAt`. It retains
all four inhabited setup relations and all three direct outputs, but stores no
implication-valued calculation and no paper-local route order. Named theorems
reconstruct the complete setup and both calculations from those terminal
facts when a downstream composition needs the route interface.

The proof-free model retains the selected description, system, step model,
time, and regime together with the exact validity, step-control,
directional-bias, inter-step-dependence, spread, and transport predicates.
The context owns those five physical selections and exposes one
`selectedModel`. Each adapter proves a checked selected-data certificate for
that model, so neither a candidate's indices nor paper-local quantities hidden
inside the predicates can silently select different semantics.

Each paper exposes a named grounded theorem transferring all four
`RandomDisplacementClaim` cases, including the selected-data claim, to its
selected theory and represented world: molecular-kinetic Brownian motion,
kinetic-collision Brownian motion, and semiclassical stochastic inflation,
respectively.

Theory/model and model/world grounding require the exact inhabited
`RandomDisplacementSetupAt`, rather than exact record selection alone. They do
not require either spread calculation, the transport calculation, route
applicability, or the established endpoint. Countermodels show both sides of
this boundary: a selected but invalid setup cannot be grounded even when all
external claims are declared true, while a valid pre-output setup can be
grounded although both calculations and the complete diffusion route fail.

Gaussianity, collision laws, diffusion coefficients, drag relations,
physical-volume branching, and numerical factors remain paper-local.
The shared explanation also asserts no objective chance, ontic randomness,
stationarity, measure weighting, or common microscopic mechanism.
Countermodels prevent bias control, spread, diffusion, regime transfer, or
physical grounding from being inferred from one another without the declared
bridges. They also prevent exact selection without physical setup from being
treated as a model of the selected theory or world. A separate sensitivity
theorem proves that changing any retained
physical index, validity relation, control relation, spread relation, or
transport relation fails the original context's exact model semantics.

When composed with `ThermalDragBrownianTransport`, the stochastic context is
the exact context owned by the parent rather than a merely isomorphic
replacement. Its source-sensitive explanation remains separately recoverable
from the thermal-drag source and the third paper-local joining derivation.
The composed handoff keeps the stochastic regime in the variance/root-time
relations and the independently selected hydrodynamic regime in the thermal,
drag, coefficient, and spreading relations. A finite inhabited countermodel
retains both completed child sources and distinct regimes while denying the
joining source.

The Brownian paper-local countermodels are now value-level. Einstein retains a
positive step duration and coefficient, normalized and zero-first-moment step
data, the next-density convolution, and the second-moment coefficient while
falsifying the local diffusion PDE; his independent-step witness has fully
factorized two-step probabilities but unequal positive/negative weights. A
positive square-root spread separately fails the PDE, and positive Gaussian
outcome weights on one outcome do not create branching. Einstein's actual
Gaussian values also prove two-time root scaling: quadrupling a positive
observation duration doubles the rms displacement. A positive ballistic
readout can agree with the diffusion variance at one selected time while
failing that later-time prediction, so single-time agreement is not evidence
for the scaling law. Smoluchowski retains
equal collision-direction probabilities but a finite unequal collision
count, and separately retains a square-root spread while falsifying the local
diffusion bridge. His persistent-flight branch keeps the exact nonzero
cosine loss distinct from the bounded quadratic small-angle approximation;
Lean derives their strict inequality and a positive physical angle realizes
the distinction. His selected exact and quadratic collision-loss predictions
also directly instantiate the foundational
`ScaleAndRegime.ControlledApproximation` proposition at the actual source
tolerance, while zero-tolerance exact agreement is disproved. No enum label
or `Unit` truth table replaces these distinctions.
