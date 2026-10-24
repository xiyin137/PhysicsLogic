# Coarse-Grained Scaling

`PhysicsLogic/Framework/CoarseGrainedScaling.lean` is earned independently by
Kadanoff 1966 and Forster-Nelson-Stephen 1977. The first uses real-space cells
near an Ising critical point; the second uses momentum-shell elimination in a
randomly stirred fluid. Their common logic is narrower than either paper's
renormalization-group analysis.

## Actual Statistical Laws

`StatisticalCoarseGraining.Data` stores a microscopic measure and a measurable
projection's raw function. Its retained law is computed by `Measure.map`.
Normalization and measurability are explicit theorem inputs, not stored
proofs or unconstrained prediction flags. The shared
`NonvacuousRetainedPredictionAt` contract includes a genuine normalized
observable law and its equality to the pulled-back microscopic observable
law. This excludes a zero measure, not a zero observable mean.

The public API derives integrable expectation matching, composition of two
eliminations, and preservation under invertible coordinate reexpression with
the observable composed with the inverse. It separately defines exact
closure as existence of a model in a specified family whose entire law is
the computed marginal. Matching retained observations does not supply that
existential model or a reconstruction of discarded observables.

Kadanoff's client uses actual configurations of two-valued cell spins and
their pair product. It does not identify this product with microscopic spin
correlations or derive the nearest-neighbor ansatz. The FNS client restricts
dimension-general regulated Fourier fields to `0 < |k| < Lambda exp(-ell)`.
Its source field space retains transversality, Fourier reality, and an
ultraviolet cutoff. It derives the retained pair law and, with integrability,
its mean. The actual fluid solution law, distribution-valued Fourier
interpretation, effective dynamics, and control of generated couplings are
not consequences of projection.

The independent consumer `tests/consumer/PhysicsLogicConsumer/CoarseGraining.lean`
constructs five Ising spins at `beta = 1`, with energy
`E(s,sigma) = -(log(2)/2) s sum_i sigma_i`. Eliminating the central spin gives
weights `17/4`, `5/2`, and `2` at outer magnetization magnitudes `4`, `2`, and
`0`, with partition `81/2`. The retained pair and four-spin means are `1/9`
and `1/81`. The four-spin Walsh coefficient of the effective energy is
`log(625/544)/8 > 0`. Every energy with arbitrary constant, fields, and
pair couplings has zero such coefficient, so no pairwise Gibbs law equals
the exact marginal, including after an arbitrary energy-origin shift.
This is an independent finite boundary test, not Kadanoff's critical Ising
system or an FNS fluid and not a counterexample to controlled truncation.

## Controlled Scaling Route

The proof-free model retains six selected data components: microscopic,
reduced, and rescaled descriptions; scale; regime; and observable sector. The
context owns the four independent inputs: microscopic description, scale,
regime, and sector. Its maps derive the reduced and effective descriptions,
and `selectedModel` fixes the resulting complete model. It also retains ten
map and relation families: coarse graining, description
rescaling, observable rescaling, value rescaling, microscopic prediction,
effective prediction, regime selection, sector membership, coarse-graining
control, and rescaling control. A context-derived constructor and exact model
equality certificate prevent an adapter from silently changing any of these
semantics.

The technical route first requires exact equality to those context-owned
inputs, a controlled elimination/rescaling step, an inhabited selected sector,
and a paper-local calculation bridge. The bridge identifies transformed
effective predictions with microscopic predictions only in the declared
sector. The direct `NonvacuousControlledSectorScalingAt` proposition drops
exact equality while retaining the stored two-step transformation, both
controls, an inhabited observable sector, and its prediction-scaling law. The
output-led established result is exact selected semantics together with this
direct proposition. Named theorems reconstruct the complete implication-shaped
route from that direct result.

The explanation layer keeps that output distinct from its source. A
proof-free ordinary `CoarseGrainedScalingConstraint` stores the exact
selected model but no derivation or matching result. The complete controlled
route realizes `DirectStructuralSelectedSectorScaleMatchingExplanationAt`.
A source-sensitive `CoarseGrainedScalingSourceConstraint` wraps that
ordinary constraint with one typed paper-local derivation and the
proposition-valued relation saying when it obtains. Route plus realized source
derivation realizes
`DirectSourceStructuralSelectedSectorScaleMatchingExplanationAt`; the
source explanation exposes its derivation and entails the ordinary one, not
conversely. `SelectedSectorScaleMatchingPhenomenon` stores only the selected
model. Neither explanation theorem consumes
`EstablishedSectorScalingAt` or
`NonvacuousControlledSectorScalingAt`.

Kadanoff's raw construction and calculation realize ordinary explanation; his
typed source derivation requires the established cell-variable construction and
the free-energy/correlation transformation calculation, reconstructs the route,
and realizes source-sensitive explanation. Forster-Nelson-Stephen's raw
infrared setup and momentum-shell calculation likewise realize ordinary
explanation; their distinct typed derivation reconstructs the route and
realizes source-sensitive explanation. The shared result therefore identifies
a logical form without identifying a real-space cell construction with a
momentum-shell calculation.

Grounding consumes the selected controlled setup before any scaling output:
the exact model certificate, stored transformation equalities, regime and
control predicates, and an inhabited sector. It additionally requires
paper-local theory use, world representation, and conditional claim transfer,
but no scaling bridge, sector-prediction calculation, applicable route, or
established result. Kadanoff maps these inputs to the critical cell construction
and selected critical Ising system. Forster-Nelson-Stephen map them to dynamic
RG and the selected randomly stirred fluid. FNS constructs a distinct
context-owned selected model for each fluid model, preventing a route for one
forcing model from being reused for another. Separate theorems combine each
grounding certificate with its completed technical calculation.

Countermodels distinguish matching predictions from controlled
transformations, controlled transformations from a scaling calculation,
selected-sector scaling from total scaling, and one scale from another. They
also show that selected controlled setup can be grounded while the scaling
output is false, whereas prediction matching without the controlled setup
cannot ground the selected model. A sixteen-component mutation audit checks all
six selected data components and all ten retained maps and relations by
directly rejecting exact semantics for every mutation. A stronger typed audit
uses a positive controlled-scaling model and proves that every one of those
sixteen mutations destroys `NonvacuousControlledSectorScalingAt` itself. A
control-free model can keep the implication-valued scaling bridge true while
failing the direct endpoint.

An additional converse countermodel retains the complete established scaling
output, the reconstructed applicable route, and the ordinary structural
explanation while interpreting the independent source-derivation relation as
false. No source-sensitive explanation then exists. Thus neither a matching
output nor a replayable generic route manufactures paper provenance.

The neutral shared route does not require cell magnetization, momentum
shells, stochastic forces, recursion equations, fixed points, critical
exponents, Ward identities, or universality classes. Separate governed
source-valued readouts preserve the original paper-specific values without
widening that contract. In particular, Kadanoff's reduced temperature, weak
external field, cell site count, cell-spin sum, effective magnetic field,
nearest-neighbor effective Ising description, free-energy decomposition, and
long-distance correlation replacement are established before his adapter
enters this shared route. The generic bridge does not manufacture equations
(4)-(11) from a bare two-valued cell label.

Kadanoff's correlation window now separately bounds original and transformed
parameters, cell-to-coherence and cell-to-separation ratios, and the inverse
cell scale. The selected correlation reexpression uses actual cell equations
and explicit coordinate agreement. The printed field power (30) is retained
outside the derived exponent route and is tested against a separately
supplied length-covariance premise. This source-local correction does not
extend the shared API to arbitrary cross-regime error transport.

Kadanoff's fourteen paper-local countermodels now retain the source-shaped numeric
distinctions. A positive-site-count binary cell spin coexists with a wrong
effective field and nonzero free-energy/correlation residuals; a separate
binary-spin witness falsifies the equation-(4) spin sum. Distinct pointwise
observable normalization factors `2` and `3` do not supply one fixed factor,
while a genuine fixed factor of `2` does not turn proportionality into
literal equality; both boundaries preserve the printed proportionality signs
in equations (22)-(23). Positive dimension
and correlation-length exponents retain both equation-(14) relations while
falsifying the tentative equation-(15) equality. The logarithmic witness
evaluates equation (12b) at the positive reduced temperature `exp(1)`, so its
logarithm is nonzero, while the amplitudes in equation (21) disagree. The
correlation witness retains positive correlation length and equation (32)
while falsifying equation (25a). Finally the one-sided compensation witness
keeps the positive cell scale, positive exponent, explicit
`log(L^(1/nu))` term, and equation-(20) free-energy balance while the
above/below amplitudes differ. Three additional function-valued diagnostics
distinguish an original critical field from its transformed admissibility,
the printed field power from covariance, and covariance from the printed
power. Their comparison windows are inhabited; they are not constructed
microscopic Ising measures.

FNS's equation-(3.9) countermodel likewise retains a positive shell
parameter and an inhabited bounded small-wave-number/small-frequency domain.
It keeps the bare and running couplings distinct and makes the selected
velocity component disagree under the two prescribed rescalings. Thus a
nonempty infrared-domain predicate cannot stand in for the printed
homogeneity formula. Neither client uses a constant proposition, an enum
truth table, or an assumed countermodel conclusion for these distinctions.

This contract is not a generic quotient of a microscopic transition relation.
It says nothing by itself about whether deterministic microdynamics induces
branching or stochastic macrodynamics. The unused prototype that made that
existential lift has been archived separately; reintroducing such a contract
requires independent paper pressure on the choice of macro-map and induced
transition semantics.

## Source-Valued Static and Dynamic Scaling Audit

Kadanoff's source witness keeps the strict hierarchy
`a < L < xi`, with `a = 1`, `L = 4`, `xi = 32`, and sixteen sites in a
two-dimensional cell. It retains the two-valued cell spin, the cell spin sum
and effective magnetic field, the `L^(-d)` free-energy volume factor,
nearest-neighbor closure, long-distance correlation rescaling, and the
conditional exponent identity `d nu = gamma + 2 beta`. Its logarithmic
branch requires separate regular-term cancellation; the tentative
above/below amplitude equality and exact microscopic decimation remain
unestablished.

The Forster-Nelson-Stephen witness explicitly retains
`P_ij(k) = delta_ij - k_i k_j/k^2` and `k . v = 0`, Gaussian white forcing,
thermal `D(k) proportional k^2` versus constant forcing at `k = 0`, and
their distinct critical dimensions two and four. Its shell satisfies
`Lambda/b < k_shell < Lambda`, with retained infrared modes below
`Lambda/b` and frequency rescaling by `b^z`. Galilean invariance keeps the
advective vertex fixed while viscosity changes. The relation
`D_0 = nu k_B T/rho` additionally requires thermal equilibrium and is not
valid solely because a fluid is randomly stirred. The one-dimensional
incompressible limit is not the separate Burgers model, and infrared dynamic
RG does not solve fully developed ultraviolet turbulence.

## Observable Reexpression and Composition

`ObservableScaleTransport.Data` retains a query domain, its actual argument
map, and a scalar prefactor. Its `NonvacuousExactAgreementAt` contract contains
an admissible query and the value equality at every query in that domain.
`Data.followedBy` uses the intersection of the first domain with the preimage
of the second, composes the actual maps in their physical order, and
multiplies the prefactors. Two separately inhabited domains do not imply an
inhabited composite.

Kadanoff's adapter keeps the scaled temperature, field, distance, and
correlation weight. FNS's adapter keeps distinct wave and frequency maps and
requires the next bare coupling to equal the previous running coupling.
Both identify the intermediate correlation family explicitly. The residual
contract is numerical, not a declaration that omitted physical terms have
been estimated: supplied budgets compose as `e1 + |a1| e2`.

Independent source-only consumers exercise the same public API. A Gaussian
spectrum with noise 3 and viscosity 2 has actual successive wave factors 3
and time factors 9. Its calibration errors `1/20` and `1/40` yield the
original-readout budget `11/40`; the unamplified sum `3/40` fails.
A normalized zero-field Ising transition kernel has parameter `q` and
correlation `q^n`, derived from the finite transition products. Two
decimations produce `q^4` on separations divisible by four. Ferro- and
antiferromagnetic weights can have equal decimated laws but different
nearest-neighbor correlations. This is not a finite-temperature critical
Ising realization and does not establish arbitrary RG model closure.

## Running Response and Decay Control

The FNS client now derives its zero-frequency transport comparison from a
one-loop viscosity ansatz with the actual running coupling. The shared API
still makes no causal reconstruction or interacting-fluid existence claim.
A second independent spectral test uses constant susceptibility 3 and
successive viscosities 4, 2, and 2/3, with wave/time factors (2,2) and (3,3).
The public composition theorem gives `216 = 2 * 3 * 36` at the selected
queries. Replacing the updated intermediate viscosity by the original one
instead gives the wrong final readout.

Kadanoff's optional exponential-length refinement remains paper-local.
Absolute residual control is not enough to preserve the exponent. A
multiplicative correction with `log|e(r)|/r -> 0` does preserve it; a
two-sided bound away from zero or a relative connected-tail error below one
is sufficient, and algebraic prefactors are allowed. Relative control of
the raw, plateau-bearing correlation is explicitly insufficient. This does
not turn the framework's supplied absolute budgets into decay-rate control.
