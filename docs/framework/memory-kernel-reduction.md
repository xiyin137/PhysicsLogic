# Exact Memory-Kernel Reduction

## Independent Need

Mori 1965 and Zwanzig 1973 independently use the same narrow inference:

1. select variables inside a larger exact dynamics;
2. calculate an exact reduced equation containing a history kernel and a
   residual force;
3. show that the kernel represents the influence of omitted degrees of freedom;
4. calculate a residual-force correlation and relate it to that kernel;
5. require time-scale separation and localized memory before replacing the
   exact equation by a local damping approximation.

Mori obtains this route by orthogonal projection in a dynamical-variable
Hilbert space. Zwanzig explicitly eliminates a specially coupled harmonic bath.
The shared construction slot retains Mori's actual selected projection and
Zwanzig's actual selected shifted quadratic coupling. It does not identify
their mathematical types or replace them with a route-mode label. The exact
reduction calculation, exact scope, and local qualification are all indexed by
that selected construction.

The two papers also retain different reasons for trusting their local limits.
Mori keeps the ordinary-force secular cancellation tail separate from the
orthogonal-force damping kernel, and uses the selected complement propagator
to avoid the ambiguous intermediate-time plateau prescription. That
paper-local comparison and the short-memory localization are sibling uses of
the exact force-memory result; neither is a premise for the other. Zwanzig keeps
the particle-plus-oscillator Hamiltonian, Debye frequency spectrum,
sum-to-integral replacement, equal scaled couplings, and sinc-to-delta step
paper-local. None of these mechanisms is promoted into this shared component.

The full Zwanzig audit also keeps equations (1)-(19) paper-local before the
shared adapter is entered. Generalized antisymmetric system and bath
structures, conservation of the decomposed total energy, the symmetric
nonsingular quadratic form, arbitrary shift function, solved bath trajectory,
integration by parts, and conditional canonical bath moments are distinct
stages. Thirteen calculation or interpretation contracts are supplied
independently. The Debye continuum produces the sinc kernel and removes long
recurrences in one controlled route; slow momentum is an additional premise
in a later route before delta localization. These details validate the shared
exact/local boundary without becoming generic memory-kernel fields.

Zwanzig's paper boundary is output-led. Its thirteen calculation and
interpretation contracts remain independent theorem premises, but none of the
nine established-stage families stores one. The established-output adapter
receives the exact equation, memory interpretation, initial-data-force
condition, noise-memory relation, localized kernel, local equation, and
approximation qualification directly. Independently, the source adapter
applies the exact-elimination calculation to the solved-bath setup and applies
the canonical bath and noise calculations to the conditional-canonical setup.
It then constructs the shared exact route before any completed canonical-noise
or shared exact-reduction result is assumed. A staged false-setup countermodel
makes every calculation from generalized dynamics through exact bath
elimination vacuously true while refuting the direct established result.

Mori's paper boundary is output-led as well. Its implication-valued
projection, force-correlation, localization, response, and transport
calculations remain explicit theorem premises, but none of the fifteen
established-result families stores those contracts. The established-output
adapter receives the certified exact equation, force-memory relation,
localized kernel, local equation, and qualification directly. A separate
source adapter applies the projection-geometry, orthogonal-dynamics,
exact-equation, and force-correlation calculations in source order and
constructs the shared exact route without a completed force-correlation or
shared endpoint premise. A paper-local false-setup countermodel
keeps every stage of the projection calculation vacuously true while failing
the direct reduction.

## Semantic Boundary

`PhysicsLogic/Framework/MemoryKernelReduction.lean` retains eleven selected
indices and fifteen proposition-valued relation families. Exact model equality
is required before route applicability. Theory/world grounding additionally
requires the selected exact-reduction setup and the local-regime validity and
time-scale-separation premises, but no reduction, correlation, localization,
or equation output.

The component contains no universal projector algebra, Liouville operator,
Hamiltonian, canonical distribution, oscillator spectrum, transport
coefficient, or theorem that every reduced dynamics is Markovian. Its concrete
finite covariance controls are described separately below.

## Actual Ensemble Laws

`InitialMoments` requires an actual normalized measure, square-integrable
coordinates, zero means, and the stated coordinate covariances. No Gaussian
or independence premise is hidden in it. The shared linear residual model
defines the force process and every finite joint law by one pushforward:

```text
F(t,z) = R U(t) z
Law(F(t_1),...,F(t_n)) = (z |-> (R U(t_i) z)_i)_* mu.
```

All observation times use the same initial sample. Marginalization and time
relabeling preserve that construction; a Dirac initial law gives a Dirac
joint law. The matrix formula is proved to be the actual force covariance
and, for centered sampling, the actual second-moment integral.

`StationaryReadoutCovariance` concerns the observed force, not every ambient
coordinate. Gaussian initial sampling plus this condition gives stationary
finite-dimensional laws. `NonvacuousEnsembleResidual` instead needs no
Gaussian assumption: it retains normalization, square integrability,
zero force means, stationary actual covariance, and positive actual variance
in at least one force channel. A fixed initial state cannot satisfy it.

Mori and Zwanzig return this component result from explicit oscillator
ensembles. Mori's dual complementary propagator need not preserve the full
ambient covariance. Zwanzig's shifted bath preparation is a probability
law at a fixed system state, not fresh independent sampling at each time.
Its general canonical Gaussian integration remains a named mathematical
input; the normalized product-Gaussian fixtures have their moments proved.

A four-point oscillator phase law has identity covariance but is neither
Gaussian nor coordinate-independent. For Mori it retains force orthogonality
and nonzero residual variance while changing the force law. For Zwanzig it
retains stationary two-point data but loses a force atom after an eighth
period, so the joint laws are not stationary. This is a noncanonical
counterexample to inference from moments alone, not a counterexample to the
canonical Gaussian theorem.

The independent consumer uses three Gaussian coordinates of variance two
and two mixed force outputs with covariance `[[10,-4],[-4,4]]`.
It checks actual integrals, joint-law consistency, repeated observations,
and fixed-state collapse using only public APIs. None of these results
proves Markovianity, a white-noise limit, or a global trajectory approximation.

## Actual Conditional Prediction

This component is now defined in `StochasticStatePrediction.lean`; the memory
module imports it and preserves the `InitialEnsemblePrediction` namespace.
The composition theorem derives nonvacuous force prediction from an actual
nonzero ensemble and exact measurable force-state closure. Mori and Zwanzig
use that theorem with their own prepared residual models. See
`docs/framework/stochastic-state-prediction.md` for conditional kernels and
the separate cosmological and coarse-graining clients.

`InitialEnsemblePrediction.MarkovOn` is a property of an observed process,
its actual initial probability law, and a nonempty ordered observation domain.
For every current and future time in that domain and every integrable
measurable real query, it requires:

```text
H_t = sigma(X_s : s in D, s <= t), C_t = sigma(X_t)
E_mu[g(X_u) | H_t] = E_mu[g(X_u) | C_t] almost surely, t <= u.
```

This is not a test of one first moment. Measurable observations and a
normalized measure ensure that the conditional expectations have their
actual probabilistic meaning. `NonvacuousMarkovOn` additionally requires
an observed square-integrable query with strictly positive actual variance.

`MeasurableStateClosureOn` instead supplies a measurable deterministic update
from every current state to each later selected state, pointwise in the
initial sample. It implies Markov prediction. Recovering the entire initial
sample is sufficient for closure but is not necessary; hidden coordinates
may be irrelevant to the retained future. A pointwise same-current/different-
future pair refutes closure, not by itself a probabilistic Markov property.

The negative probabilistic theorem uses a future query known from the actual
observed past, independent of the entire present state, and with positive
actual variance. A Markov assumption would make that query almost surely
constant, contradicting its variance. This is stronger evidence than a
named memory term or an isolated covariance value.

Mori's unit oscillator has Markov phase-space evolution, but position alone
fails: `q(0)=q0`, `q(pi/2)=p0`, and `q(pi)=-q0` under the actual independent
unit Gaussian preparation. Its local kinematics `q'=p` do not close the
position state. Its complementary force `F(t)=p0` is nevertheless Markov
while the position memory kernel remains constant. Original pp. 437-438,
equation (5.1), concern a scale-qualified collective composition law and
most-probable-path interpretation, not an unconditional probabilistic theorem.

Zwanzig's full unit-bath force `F(t)=-U(t)d` recovers `d=-U(-t)F(t)` and is
Markov. The scalar readout is not: it successively observes `-d0`, `-d1`,
and `d0`. Full force is Markov despite dependent recurrent samples.
These statements concern the actual force observations; they do not prove
universal non-Markov behavior of a reduced particle or justify a white-noise
limit. The original continuum and slow-system premises remain separate.

The independent consumer rotates two of three Gaussian coordinates of
variance two. Retained phase-space prediction is closed while the third
coordinate cannot be reconstructed; the scalar projection is not Markov.
Separately, `X0=0`, `X1=z0`, `X2=z0+z1` on the three-time domain `{0,1,2}`
is Markov but not deterministically closed. Its final innovation has actual
law `N(0,2)`, is independent of `X1`, and has variance two. This is a finite
random-walk test, not a construction of continuous Brownian motion.

## Finite-History Localization

`CausalMemoryLocalization` adds a numerical component independently used by
both sources. A kernel maps history space to force space; these spaces need
not coincide. With a supplied comparison carrier:

```text
M(t) = integral_0^t K(s) h(t-s) ds
C(t) = integral_0^t K(s) U(s) ds
M(t)-Gamma h(t)
  = integral_0^t K(s)[h(t-s)-U(s)h(t)] ds + (C(t)-Gamma)h(t).
```

Actual finite-interval integrability, a carrier-adjusted history budget, and
a finite-coefficient budget give a residual bound. Positive time and a local
signal above that bound imply nonzero memory and a nonzero local readout.
This is `NonvacuousLocalizationAt`, not a global trajectory-error claim.
Future-only history changes leave the memory unchanged; at the initial time
the finite-history term vanishes.

For an actual primitive `P'=K`, `P(0)=0`, and differentiable lag profile:

```text
integral_0^t K(s)g(s) ds - Gamma g(0)
  = (P(t)-Gamma)g(t) - integral_0^t (P(s)-Gamma)g'(s) ds.
```

Separate endpoint and integrated primitive-error bounds, plus a bound on
`g'`, imply `endpointError * ||g(t)|| + rate * integratedError`.
This preserves oscillatory cancellation without half-line absolute
integrability. Ordinary finite-cutoff and positive-regulator Abel convergence
are distinct predicates.

Mori supplies `U=exp(-i Omega s)` and retains the order `K U`.
Its scalar lag profile is `U(-s)A(t-s)`; the endpoint norm is the initial
state norm, and the profile rate is not the raw oscillation frequency.
A constant kernel with unit rotation has Abel coefficient `-i` but returns
to zero at every full-period cutoff, refuting automatic cutoff convergence.

Zwanzig supplies `d(t)=Da(X(t))X'(t)` and the current observation map
`A(X(t))W(X(t))`. The past gradient stays at `X(t-s)`, with `W=Da^T`.
Differentiability of both coupling and history is required along the whole
selected history. The chain rule then proves that the drive is an actual
derivative, not the derivative operator's default value outside its domain.
Both paper equation contracts also retain existence of the finite memory
integral explicitly.
The discrete-to-Debye and Debye-to-local residuals are computed separately
before their budgets are added. The printed cutoff normalization and a
supplied Dirichlet sine-integral limit remain explicit. No noise law, global
trajectory comparison, or physical accuracy budget is manufactured.

The independent statistical-mechanics consumer uses
`K(s)=100 exp(-100s)+cos(100s)`, `h(t)=1+t`, and `Gamma=1`.
At `t=1`, the actual error is below `1/25` against local signal `2`.
A rectangular row kernel also annihilates a nonzero vector, and actual
noncommuting matrices reject reversal of order. No paper modules or
production countermodel witnesses are imported.

## Finite Covariance

`FiniteResidualCovariance.LinearResidualModel` adds the concrete operation
shared by the two sources: propagate initial covariance through a linear
force readout. For a readout `R`, propagator `U`, and initial covariance `C`,
the two-time covariance is `(R U(t)) C (R U(s))^T`. Positive semidefiniteness
of `C` gives nonnegative equal-time force variance. A stated stationary
propagation identity gives the lag-only covariance. The nonvacuity contract
requires positive dimensions, physical initial covariance, stationarity, and
an actual strictly positive variance.

Mori's independent finite real-sector client constructs the Gram matrix,
its inverse, the orthogonal projector, complementary generator, and vertical
force. A unit oscillator satisfies the exact causal memory equation, while
its complementary-force correlation is constant and its ordinary-force
correlation is a cosine. The exact route therefore does not establish decay
or permit substituting full evolution for complementary evolution.

Zwanzig's client uses the actual matrices `K`, `B`, and `U`, the force
readout `-K`, and initial covariance `kT K^{-1}`. Equation (18) and the
propagator composition law yield equation (17) by the shared covariance
calculation. A positive oscillator bath realizes the contract; an invertible
negative-energy bath still solves its linear dynamics but cannot have the
purported canonical covariance. A finite bath also retains nonzero covariance
at a nonzero recurrence time.

These finite operations do not construct a canonical probability measure,
prove an infinite-dimensional Liouville theorem, or justify a Markov limit.
The source-specific projection, Gaussian-law hypothesis, discrete spectrum,
continuum approximation, and delta-kernel substitution remain paper-local.

## Checked Inference

The exact direct result retains setup, reduction, exact equation, memory
interpretation, residual-force condition, force correlation, and noise-memory
relation. A separate local direct result retains local-regime validity,
time-scale separation, localization, local equation, and qualification. The
combined result conjoins those outputs without identifying the papers'
physical variables, omitted sectors, or derivations.

`NonvacuousExactMemoryKernelReductionAt` and
`NonvacuousLocalMemoryApproximationAt` are model-native. Their conjunction,
`NonvacuousMemoryKernelReductionAt`, cannot be satisfied merely because the
calculation contracts are implications with false antecedents. The three
`Established...At` stages are output-led definitions, and checked converse
theorems reconstruct the exact and local audit routes from those direct
results. Both Mori and Zwanzig still exhibit the direct exact and combined
results from source-specific established outputs, but they now also realize
exact derivational reduction directly from source setups and calculations
before those endpoints are packaged.

The exact result also has a typed projection into
`Paradigm/ReductionAndEmergence.lean`. `ExactMemoryMicrodescription` retains
the system, environment, selected construction, full dynamics, and exact
regime. `ExactMemoryMacrodescription` retains the system, selected variables,
exact equation, and regime. `ExactMemoryReducedBehavior` retains the memory
kernel and residual force. A direct derivational-reduction result requires an
actual selected realization, actual support from the performed elimination
and memory/force relations, and actual exhibition by the exact reduced
equation, in addition to the universal bridge.

`applicable_exact_route_realizes_exact_memory_derivational_reduction`
performs that construction directly from an applicable exact route. Mori's
source route supplies projection setup, three sequential projection
calculations, force-correlation validity, and the correlation calculation.
Zwanzig's source route supplies a solved-bath exact-elimination setup and
calculation followed by conditional-canonical and noise calculations. Policy
forbids these source routes from consuming completed force-correlation,
canonical-noise, nonvacuous, or shared established endpoints.

The stronger
`source_derivation_and_applicable_exact_route_realize_source_exact_memory_derivational_reduction`
uses the same raw route but also requires the selected paper-local derivation
token and its proposition-valued realization relation. Its source constraint,
microdescription, macrodescription, and retained behavior must all be the
selected ones. Mori instantiates that constraint with orthogonal projection,
complement propagation, the exact equation, and the orthogonal-force
correlation. Zwanzig instantiates it with shifted-quadratic bath elimination
and conditional-canonical noise. The exact equation is an observable
consequence of either source-sensitive reduction, but equality of that
equation is not equality of derivational provenance. Each source reduction
also exposes its derivation relation and conservatively entails the ordinary
exact-memory reduction after forgetting only that provenance.

The exact route now also enters `Paradigm/ExplanationModes` through
`ExactMemoryKernelConstraint`, `ExactMemoryKernelSourceConstraint`, and
`ExactMemoryKernelPhenomenon`. The ordinary constraint retains the selected
system, environment, construction, variables, full dynamics, equation,
kernel, force, and exact regime, but no proof or physical output. The source
constraint conservatively adds a typed paper-local derivation and its
proposition-valued realization relation. The phenomenon retains the same
physical indices; it obtains only when the reduction, exact equation,
eliminated-sector memory interpretation, residual-force condition, force
correlation, and noise-memory relation all obtain.

`applicable_exact_route_realizes_structural_memory_kernel_explanation`
constructs the ordinary structural explanation directly from the complete
exact route. It does not name Mori or Zwanzig and does not package a terminal
reduction bundle.

`source_derivation_and_applicable_exact_route_realize_structural_memory_kernel_explanation`
runs the exact reduction and correlation calculations directly. Mori
instantiates it with the orthogonal-projection route on original pp. 428-431;
Zwanzig instantiates it with shifted-quadratic bath elimination and conditional
canonical noise on original pp. 216-218. Neither source theorem consumes a
completed paper-local or shared endpoint. The source-sensitive explanation
does not include Mori's short-memory localization or Zwanzig's Debye and
Markov limits.

The accessor
`source_structural_memory_kernel_explanation_exposes_derivation` recovers the
paper-local relation from a source-sensitive explanation. The checked theorem
`source_structural_memory_kernel_explanation_entails_ordinary_explanation`
forgets only that provenance, retaining the same ordinary exact-memory
constraint, complete exact route, and history-dependent phenomenon.

This projection stops at exact derivational reduction. It does not use the
local equation or short-memory premises and does not establish multiple
realization, robust emergence, autonomous macrobehavior, or unique recovery
of the omitted degrees of freedom. Mori and Zwanzig independently realize the
same logical contract through different paper-local constructions.

Theory/model/world grounding is independent of technical outputs and routes,
but is bounded by the selected setup. One checked grounded model satisfies the
exact and local premises while every reduction output is false; it therefore
supplies neither a route nor the direct memory-kernel result. A separate
false-setup model makes all three implication-valued calculations vacuously
true while still failing the direct result. The early exact-route boundaries
are now model-native too: one finite model keeps the complete selected
exact-reduction setup while deleting only the performed reduction calculation,
and another keeps that setup, the exact-reduction calculation, and the exact
equation while deleting only force correlation and the noise-memory relation.
They respectively refute the exact calculation or correlation stage, the
complete exact route, and the established exact result. The local boundary is
also model-native: a finite model retains the completed exact reduction and
its noise-memory relation but sets time-scale separation false, so it has
neither a local-approximation setup, a local route, nor the combined
memory-kernel result. The finite
sensitivity model realizes the direct result and shows that changing any of
the eleven selected indices or fifteen relation families destroys it. A separate
construction countermodel holds all other data fixed and shows that replacing
the selected construction invalidates exact-route applicability, exact scope,
and local-approximation qualification.

The paper-local boundary witnesses are also source-shaped. Zwanzig retains
mode count, quadratic curvature/anharmonicity, canonical covariance versus
Debye normalization/cutoff, bath-memory versus system-motion scale, exact
memory versus local damping weights, and the full antisymmetry/energy/linear
bath/trajectory/elimination residual chain. Mori retains scalar-product and
projection/complement residuals, all four components of the exact equation,
ordinary versus projected secular tails, an inhabited conserved slow mode,
ordered versus finite-wave-vector response, fluctuation/regression/low-
frequency requirements, collision-invariant overlaps, and typicality counts.
The finite typicality predicate checks an almost-all threshold while allowing
a small exceptional set; it does not silently strengthen Mori's proposal to
an all-states statement.
Their calculation contracts may be vacuous only because these explicit
physical setups or results fail. None of this paper-local mechanism is
silently promoted into the shared exact-memory API.

Two additional countermodels protect the derivational reading itself. An
exact setup without a performed elimination realizes the selected micro/macro
pair but supplies no supported reduced behavior. A performed reduction with
memory and residual-force support but no exact reduced equation supplies no
macro exhibition. Neither case realizes direct derivational reduction.

A further converse model retains the established exact output bundle,
reconstructs the complete exact route, realizes the ordinary structural
explanation, ordinary derivational reduction, and full selected phenomenon,
and makes the paper-local derivation relation false. It therefore has neither
a source-sensitive derivational reduction nor a source-sensitive structural
explanation: endpoint agreement cannot reconstruct source provenance.
