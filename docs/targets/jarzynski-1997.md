# Jarzynski 1997

## Primary Source

- C. Jarzynski, *A Nonequilibrium Equality for Free Energy Differences*,
  arXiv:cond-mat/9610209v1, submitted October 30, 1996; Physical Review
  Letters 78 (1997), 2690-2693.
- `references/paradigm/statistical-mechanics/jarzynski-1997/` contains the
  original v1 PDF, compressed submission, extracted author TeX, provenance,
  and checksums.

The formalization follows the original author submission, not a later review
or modern fluctuation-theorem reformulation.

## Target

Parse the paper's complete logical structure:

1. define a finite classical switching experiment, trajectory work, endpoint
   free-energy difference, and exponential work ensemble average, retaining
   equation (3) as a selected value-level bounded-time integral with positive
   switching duration, constant rate, `lambda(t) = t/t_s` on
   `0 <= t <= t_s`, the represented
   trajectory, and the Hamiltonian parameter derivative evaluated along it;
2. represent the isolated Hamiltonian derivation through canonical initial
   preparation, strictly positive endpoint partition functions `Z_0,Z_1`,
   the positive canonical-density equation and its derived unit phase-space
   normalization, the selected initial point on the unique deterministic
   trajectory through each final phase point, work-energy equality and
   Liouville transport along that same final-to-initial correspondence, the
   equation-(6) phase integral, the checked pointwise Boltzmann cancellation,
   explicit integral properties, and the positive endpoint ratio `Z_1/Z_0`;
3. repeat the checked cancellation and integration route on the combined
   system-reservoir phase space using the total Hamiltonian `G`, full
   positive and normalized canonical densities, the full-space
   final-to-initial trajectory correspondence, strictly positive partition
   functions `Y_0,Y_1`, and the positive full endpoint ratio `Y_1/Y_0`;
4. derive path and switching-rate independence directly from the exact
   `Y_1/Y_0` identity after deriving invariance of that ratio from the
   initial and final Boltzmann-integral definitions at fixed full endpoint
   Hamiltonians `G_0,G_1`;
5. compare every finite-time protocol with a quasistatic reference having the
   same system configurations and full system-reservoir endpoint Hamiltonians,
   first derive the comparison exponential average from constant slow work
   and thermodynamic integration, and only then transfer that equality through
   the endpoint-invariant `Y_1/Y_0` ratio to obtain the central law;
6. preserve the paper's later direct weak-coupling reduction from `Y_1/Y_0`
   to `Z_1/Z_0` as a separate route;
7. recover thermodynamic integration in the quasistatic limit;
8. recover free-energy perturbation in the sudden limit while retaining the
   moving-hard-wall exception;
9. derive the mean-work inequality by exponential convexity and the
   explicit identification of mean work with the trajectory-work ensemble
   average, then derive the nonnegativity of dissipated work;
10. retain the Gaussian cumulant truncation as a conditional route;
11. represent the Nosé-Hoover and Metropolis calculations separately;
12. distinguish exact ensemble validity from reliable finite-sample
    estimation when rare low-work trajectories dominate.

The isolated route also retains both printed forms of the central identity:
equation (2a)'s exponential equality and equation (2b)'s logarithmic
free-energy extraction. The latter is derived only after positive inverse
temperature is recovered from the source map.

## Logical Cautions

- The equality is an ensemble identity. It does not assert
  `W >= Delta F` for every trajectory.
- Jensen's inequality applies to the ensemble average of the trajectory-work
  random variable. A separately stored number called `meanWork` cannot be
  used in equation (1) until it is explicitly identified with that average.
- The shared physical setup requires an actual normalized realization measure
  and an integrable exponential work weight. The ordinary work observable
  must additionally be integrable for the real-valued mean-work consequence.
  These moment conditions are explicit mathematical qualifications, not
  consequences of the label "finite classical system."
- Canonical preparation is required before each realization.
- A source-shaped formula `f = Z_0^-1 exp(-beta H_0)` is not yet a
  probability density in Lean: totalized inverse makes it formally true with
  `Z_0 = 0` and `f = 0`. Strict partition positivity and the defining
  Boltzmann integral must remain explicit, and unit normalization follows
  by applying congruence and scaling of the actual measure integral.
- Both endpoint partition functions must be strictly positive. A formal
  ratio equality alone permits a zero initial or final partition and a zero
  exponential work average; the source's `Z_1/Z_0` and `Y_1/Y_0` are
  positive physical canonical ratios instead.
- A named work observable does not supply equation (3): the selected duration,
  constant rate, parameter path, trajectory, Hamiltonian derivative, and
  bounded integral must all be represented at the same protocol.
- Equation (2b) is equivalent to equation (2a) only under the retained
  positive inverse-temperature condition; a zero inverse-temperature symbol
  cannot be divided through.
- Liouville conservation is along the deterministic trajectory from the
  selected initial phase point to the final phase point; it is not density
  equality at one unchanged coordinate.
- Equal system configurations `A,B` do not by themselves fix `G_0,G_1`.
  Path/rate comparison therefore also requires the same reservoir and
  interaction content at the full Hamiltonian endpoints.
- A reservoir large enough for canonical system sampling and sufficiently
  weak system-reservoir coupling are separate physical-reservoir premises;
  neither belongs to the isolated Hamiltonian calculation, and weak coupling
  alone does not supply the large-reservoir scope. Reservoir size alone also
  does not force the system marginal to have the required canonical form.
- Nosé-Hoover validity uses the extended canonical initial density and the
  density and accumulated-work equations. The paper says neither weak
  coupling nor chaotic evolution is needed for this identity.
- The sudden reduction `W = H1 - H0` excludes moving perfectly hard walls,
  although the finite-time central equality remains valid there.
- The Gaussian work distribution is conditional.
- Exact infinite-ensemble convergence does not imply practical finite-sample
  reliability.

## Lean Semantics

`PhysicsLogic/Papers/Jarzynski1997.lean` defines paper-local switching data,
the exact central equality and calculation interfaces. Its
`TrajectoryWorkFormulaReadout` makes equation (3) a proposition over the
protocol-indexed selected switching duration, inverse duration, parameter path, trajectory,
Hamiltonian derivative, actual integrable bounded time integral, and realization-indexed work
value. `SelectedTrajectoryWorkFormulaAt` ties that protocol-indexed readout back to the same
protocol and work map used by the framework; the former opaque
work-definition field is now this formula. A checked theorem recovers
`lambda(0)=0` and `lambda(t_s)=1` from the source's finite switching
interval, and a finite countermodel keeps a named
work label while falsifying the printed integral.
The isolated route
contains numerical Hamiltonian, density, partition-function, and phase-space
integral data. The canonical source atom requires a strictly positive `Z_0`,
identifies it with the initial Boltzmann phase integral, and gives the
pointwise canonical-density equation. Lean proves both strict pointwise
positivity and unit normalization of the initial density from that atom and
the derived integral-congruence and scalar-linearity laws. The
final Boltzmann-integral and endpoint-ratio atoms likewise require positive
`Z_1`, so the derived `Z_1/Z_0` and equation-(8) exponential average are
strictly positive. It selects, for every final phase point, the initial point on
its unique deterministic trajectory; Liouville transport and the work-energy
equation must use that same correspondence. Lean derives the pointwise cancellation
`f_t exp(-beta W) = Z_0^-1 exp(-beta H_1)` from the canonical-density,
Liouville-transport, and work-energy equations, then composes derived
integral congruence and scaling with endpoint-normalization hypotheses to obtain
`Z_1 / Z_0`. A separate exact full-reservoir route repeats this selected
final-to-initial trajectory structure with the combined Hamiltonian `G`,
proves the full-space pointwise
cancellation, derives `Y_1 / Y_0`, and establishes its endpoint invariance.
Its canonical-density and endpoint-integral atoms require strictly positive
`Y_0,Y_1`. The checked full-space theorem derives unit normalization of the
combined initial probability density, and the ratio theorem makes both
`Y_1/Y_0` and the equation-(9) exponential work average strictly positive
before any quasistatic free-energy comparison.
The weak-reservoir central-law route consumes that certified exact output
instead of owning it, while explicitly retaining both the large-reservoir
canonical-sampling premise and the weak-coupling premise. Lean then derives path/rate independence from a separate
checked endpoint-partition calculation. Initial and final Boltzmann integrals
identify `Y_0` and `Y_1`; an explicit cross-protocol integral-congruence
obligation identifies those integrals for equal complete endpoint
Hamiltonians `G_0,G_1`; Lean then proves equality of the full partition
ratios. Thus endpoint invariance is derived rather than supplied as a
conclusion-shaped premise, and equality of the system configurations alone
remains insufficient. Lean packages the source-ordered intermediate
`HasQuasistaticComparisonEquality`: for every weak-reservoir protocol there
is a quasistatic reference that also remains in the weak-reservoir regime,
has the same complete endpoint setup, and whose
exponential work average is already
`exp (-beta * FreeEnergyDifference protocol)`.
`quasistatic_references_yield_comparison_equality` derives that proposition
from constant slow work, averaging of constants, and thermodynamic
integration. Only afterward does
`full_partition_ratio_and_quasistatic_comparison_yield_jarzynski_law`
transport the comparison equality through endpoint invariance of `Y_1/Y_0`.
The source map guards against the reverse dependency in which a comparison
equality is obtained by specializing the already-established central law.
The paper's later direct weak-coupling reduction from `Y_1 / Y_0` to
`Z_1 / Z_0` depends only on the exact full-reservoir route, not on
quasistatic transfer. The file
also checks equations (2a) and (2b) separately: positive `beta` and the
exponential identity yield the logarithmic free-energy extraction before the
isolated source route closes. It also checks equations (4) and (5), the mean-work bound, nonnegative
dissipation, and the conditional fluctuation-dissipation relation. For the
last result, the imported Gaussian cumulant calculation yields only an
exponential-work-average formula. Lean combines that output with the
certified Jarzynski equality to identify `Delta F` and derive equation (12);
the calculation cannot supply the physical free-energy identification by
itself.

The work ensemble is now a `ClassicalWorkEnsemble`, and `ensembleAverage` is
its actual measure-theoretic integral. `NormalizedExponentialWorkEnsembleAt`
retains probability normalization and the exponential moment;
`MeanWorkDefinition` separately requires integrability of ordinary work.
`normalized_work_ensemble_derives_exponential_jensen` proves the source's
Jensen input from those domains. The coverage layer derives preservation of
constants from normalization and pointwise congruence from the actual integral.
An inhabited mass-two ensemble satisfies the scalar identity, finite-mean
definition, and numerical bound while failing the normalized physical setup.
The shared nonvacuous result also excludes every empty realization space.

The Jensen proposition is now written directly with
`ensembleAverage protocol (work protocol)`. The checked equation-(1) theorem
also requires `MeanWorkDefinition`, which rewrites the paper's `meanWork`
field to that ensemble quantity before the shared convexity adapter is used.
A countermodel satisfies both the exponential identity and Jensen's bound for
the actual ensemble average while assigning an unrelated negative mean-work
label; the desired mean-work inequality then fails.

Proof-free scalar canonical readouts independently realize zero-partition
formal densities, formally correct partition integrals with zero partitions,
positive partitions with unnormalized density integrals, and zero-denominator
or zero-numerator formal partition ratios. The positive physical readout
separately realizes positive partition, positive density, a correct Boltzmann
integral, and unit normalization. These inhabited boundaries distinguish a
source-shaped equation from the source's physical probability domain without
claiming to construct a measure-theoretic integral.

The checked adapter to the shared nonequilibrium-work paradigm is consumed by
the mean-work theorem and now contains only the exact identity and average
bound. The pathwise work bound, finite-sampling obstruction, and weak-coupling
scope stay paper-local rather than becoming unused shared fields. Concrete
countermodels separate ensemble equality from
pathwise reversible work and show that canonical density plus Liouville
transport does not imply the pointwise cancellation without work-energy
balance. A further real-valued counterexample shows that a valid Gaussian
cumulant output need not identify free energy without Jarzynski's equality.
Another countermodel shows that equality with a protocol-indexed full
partition ratio alone does not imply path/rate independence without endpoint
invariance. A separate real-valued countermodel gives two protocols with
identical system configurations but different full initial and final
Hamiltonian values and different full partition ratios, proving that the
stronger full-endpoint premise is substantive.
An additional finite countermodel makes equation (9) true protocol by
protocol while the weak-reservoir free-energy law fails, so the exact
full-ratio route cannot silently supply the quasistatic or direct
weak-coupling bridge. A stronger endpoint-invariant countermodel keeps both
equation (9) and equality of the full ratio across protocols while the
free-energy law still fails, so endpoint invariance cannot replace the
quasistatic comparison equality. A separate scope countermodel keeps weak
interaction from supplying the large-reservoir canonical-sampling premise.

The remaining trajectory and physical-reservoir countermodels use proof-free
value readouts rather than enum-to-Prop truth tables. The phase-space readout
contains selected initial and final phase points, the forward Hamiltonian
flow, a proposed inverse selection, and independently specified initial and
final densities. Constant equal endpoint densities can coexist with an
incorrect inverse phase-point selection. The reservoir readout separately
contains positive thermal scale, interaction energy, actual and required
reservoir degree counts, and the system's canonical-marginal residual.
An interaction much smaller than the thermal scale can coexist with an
undersized, noncanonical reservoir; even a reservoir meeting the selected
size threshold need not have zero canonical-marginal residual.

The same granular Hamiltonian inputs now realize ordinary and source-sensitive
structural explanations of the selected mean-work bound. The ordinary adapter
calls the raw shared `MeanWorkBoundRouteApplicableAt` route and reaches the
direct nonvacuous identity-and-bound phenomenon without consuming an
established shared result or a derivational-reduction wrapper. The
source-sensitive adapter first reconstructs that raw route from
`JarzynskiHamiltonianAverageWorkDerivationObtains`, whose token retains the
canonical density, Liouville transport, work-energy balance, phase-space
integration, endpoint partition ratio, mean definition, and Jensen chain.
The common phenomenon is therefore shared with Crooks while Jarzynski's
Hamiltonian provenance remains formally visible.

`SourceMap.lean` records ten routes. `Coverage.lean` interprets every atom
and proves `RouteSemanticallyCertified` for every route. At that boundary,
equation, transport, and deferred-calculation contracts that are supplied by
the paper are premise-free source hypotheses; later results reconstruct their
conclusions from checked `ClaimsHold` premise maps. Dependent routes accept
certified predecessor bundles but do not unpack route certificates outside
their declared steps. The isolated route has its own positive-`beta` source
atom for equation (2b); dependent reservoir routes recover positivity or
nonvanishing of `beta` from the explicit weak-reservoir conditions, while sudden-limit average congruence
and the practical large-fluctuation regime are now source-map atoms rather
than hidden Lean parameters. A raw-input theorem constructs all ten routes
in dependency order.

## Non-Goals

- constructing Hamiltonian statistical mechanics or a heat reservoir;
- proving general Hamiltonian ODE existence or deducing Liouville volume preservation
  from a Hamiltonian vector field;
- developing measure-theoretic probability;
- proving the cumulant expansion;
- proving Nosé-Hoover or Metropolis dynamics;
- importing later Crooks relations into the 1997 argument.

Each omitted derivation has an exact proposition and appears as an explicit
theorem hypothesis where used.

## Acceptance

- The original PDF and author TeX are archived and source-audited.
- Every substantive route terminates in a checked theorem.
- Source contracts remain premise-free, while result steps list and consume
  their exact semantic inputs.
- Temperature facts used in the quasistatic, sudden, and ensemble routes are
  extracted from the encoded weak-reservoir conditions rather than passed as
  hidden theorem parameters.
- Sudden-limit ensemble-average congruence and practical large-fluctuation
  scope are explicit paper-local atoms.
- The exhaustive coverage theorem constructs all route certificates from raw
  paper hypotheses rather than assuming completed certificates.
- The isolated route proves the pointwise density-work cancellation and does
  not import equations (6)-(8) as one bundled calculation result.
- The isolated and full-space canonical atoms retain strictly positive
  `Z_0,Z_1,Y_0,Y_1`; Lean proves positive pointwise densities, unit density
  normalization, positive endpoint ratios, and positive exponential work
  averages using the exact source-specific Boltzmann-integral premises and
  derived congruence/scalar-linearity of actual measure integrals.
- Proof-free inhabited countermodels show that totalized inverse and division
  allow source-shaped density and ratio formulas at zero partition, and that
  positive partition plus a pointwise canonical formula does not itself
  establish unit normalization.
- Equation (3) is an exact selected formula, not a named setup predicate:
  it retains positive `t_s`, `dot lambda = t_s^-1`,
  `lambda(t)=t/t_s` on `0 <= t <= t_s`, the represented trajectory, the Hamiltonian derivative,
  and the `0`-to-`t_s` integral at the same work observable.
- The isolated route exports both equation (2a) and the checked positive-beta
  equation-(2b) logarithmic form; a dedicated source-map step consumes the
  certified exponential equality and inverse-temperature premise.
- A finite countermodel keeps a named work-definition label and positive
  switching duration while falsifying equation (3).
- That witness retains the stated constant switching rate and parameter
  convention: a nonzero work value disagrees with a zero
  Hamiltonian-derivative integral. The named work predicate is the
  proposition-valued positive-duration domain, not a truth-value label.
- The isolated and full-space cancellations evaluate initial densities and
  initial Hamiltonians at the selected initial points corresponding to final
  phase points; endpoint density equality alone cannot supply that
  trajectory back-map.
- The physical-reservoir route repeats that derivation in the combined phase
  space and does not import equation (9) as one bundled calculation result.
- Path/rate independence precedes the central law and depends on endpoint
  invariance of `Y_1/Y_0` under fixed `G_0,G_1`, not merely fixed `A,B` and
  not on two already-established Jarzynski equalities.
- The exact `Y_1/Y_0` and endpoint-invariance calculation is its own
  certified route. The weak-reservoir central law consumes it together with
  the separately derived quasistatic comparison equality, while direct
  weak-coupling reduction depends only on the exact route.
- Full-partition-ratio endpoint invariance is derived from explicit `Y_0` and
  `Y_1` Boltzmann-integral equations, cross-protocol endpoint-integral
  congruence, and the ratio definition; it is not an imported final result.
- Quasistatic transfer and direct weak-coupling partition reduction are
  distinct certified routes to the central law.
- The quasistatic comparison equality is derived from quasistatic references,
  pointwise work constancy, and averaging rules before the central law; it is
  not a post-law specialization of a selected comparison protocol.
- Finite-time Liouville realization, endpoint
  Boltzmann-integral, and cross-protocol endpoint-integral obligations remain
  explicit in the Hamiltonian routes. Work-energy balance is derived from
  a represented actual Hamiltonian history in the new finite-dimensional
  constructor; other entry points retain it as an explicit input. Equation (6), integral congruence, and
  scalar-linearity are derived from actual measure transport in the new
  direct API and isolated source-route constructor.
- Large-reservoir canonical sampling, weak coupling, canonical preparation,
  classical scope, and hard-wall scope remain visible.
- Equilibrium limits, ensemble consequences, thermostat extensions, and
  practical limitations are separate routes.
- The mean-work inequality consumes the checked nonequilibrium-work adapter;
  the paper's isolated Hamiltonian route realizes
  `Framework.NonequilibriumWorkIdentity`, independently of Crooks 1999. The
  shared theorem genuinely depends on the definition of mean work as the work
  ensemble average and retains the convexity bridge separately from the exact
  identity calculation.
- The adapter constructs a named proof-free model retaining the selected
  protocol, inverse temperature, work and averaging assignments,
  free-energy-difference and mean-work assignments, and all five setup
  predicates. The context owns that protocol, so replacing it produces a model
  that fails exact semantics. A checked retention theorem is consumed by both
  shared route applicability and theory/model/world grounding.
- The established shared result is constructed directly as exact selected
  semantics plus `NonvacuousNonequilibriumWorkIdentityAndBoundAt`, where the setup, exact
  identity, mean-work definition, and bound hold together at one process.
  It stores neither the Hamiltonian identity calculation nor Jensen bridge;
  checked theorems recover those contracts from the direct outputs.
  A false-setup countermodel keeps implication-valued calculation contracts
  true without exhibiting that proposition or satisfying grounding. A finite witness realizes it, and
  direct mutation theorems make every retained data component and setup
  relation destroy the direct complete route itself.
- The grounded work-identity adapter transfers every retained shared identity,
  exact-model, setup, mean-work-definition, convexity, and average-work-bound
  claim to the selected theory and represented switching process. Grounding
  consumes positive temperature, the finite admissible canonical setup,
  equilibrium reference free energies, and work definition, but no calculated
  identity or bound.
- The granular Hamiltonian identity route, mean-work definition, and Jensen
  calculation directly realize
  `DirectAverageWorkDerivationalReductionAt`. The typed source is the selected
  nonequilibrium ensemble-work description; the distinct target is the
  selected average-work description. The theorem consumes no established
  shared-result wrapper and asserts neither entropy increase nor a pathwise
  work bound.
- The same raw Hamiltonian inputs directly realize
  `DirectStructuralNonequilibriumWorkExplanationAt`, and the typed
  Hamiltonian derivation token directly realizes the stronger
  `DirectSourceStructuralNonequilibriumWorkExplanationAt`. Neither adapter
  consumes an established endpoint or an ordinary derivational reduction, and
  the source-sensitive theorem retains Jarzynski's canonical
  Hamiltonian/Liouville/partition-ratio/Jensen order.
- The Gaussian fluctuation-dissipation relation consumes the certified
  Jarzynski equality rather than importing the final free-energy formula as a
  calculation result. Its mean and variance labels are identified with the
  actual normalized work-law moments, not just named numerical fields.
- Every claim and step has a primary-source anchor and semantic realization.
- All active policy, build, formal-logic, and axiom audits pass.

## Finite-Sampling Scope

The original author TeX pp. 7 and 9 distinguishes exact ensemble validity,
rare-event difficulty, and convergence as the number of simulations grows.
`FiniteWorkSamplingPlan` now contains actual repeated-trial measures, a
maximum affordable count, relative tolerance, and failure allowance. Its
estimator is the finite mean of `exp(-beta W)` followed by `-log/beta`.
Reliability bounds the probability of the actual relative-error event.
The old unqualified finite-sampling flag and obstruction theorem are retired.

The practical assessment excludes reliable counts only within the specified
budget. It does not need the exact Jarzynski identity. Large variance and
rare low-work dominance are distinct actual-moment and restricted-integral
conditions; their implication remains an author-qualified input. Under IID
repetition, missed-tail probabilities provide calculated failure lower bounds.

An independent tenth route uses the Metropolis equality and an explicit
convergence calculation. A verified sufficient realization assumes a finite
second moment of exponential work, derives its inverse-count sample-mean
variance and Chebyshev bound, then transfers convergence through the
logarithm. Finite work variance alone is not that moment condition. Neither
IID nor this sufficient second-moment condition is asserted as an author's
necessary condition for convergence.

Selected relative exponential accuracy gives the logarithmic interval
`DeltaF-log(1+epsilon)/beta <= Fhat <= DeltaF-log(1-epsilon)/beta`.
The shared `ProbabilityRoles` bridge uses an actual selected accurate sample;
statistical confidence does not certify every positive-probability sample.

Eight new fidelity boundaries use constructed canonical two-state quenches.
The rare state has probability `1/100` and work `-100` at `beta=1`, with actual
mean work `-1` and variance `99`. Budget `10`, tolerance `1/2`, and failure
allowance `1/100` are insufficient, while reliable larger counts and
convergence are proved. One rare draw among 100 gives the exact estimator
without making that experiment reliable. Correlated repeated draws preserve
canonical marginals but prevent convergence. Raising the rare energy instead
retains variance `99` but excludes the claimed low tail. An empty count is
not an experiment. These diagnostics are not attributed to the original paper.

The independent three-state consumer computes different canonical weights,
one-trial failure probability `1/5`, and a five-trial exact readout. Its public
canonical and selected-typicality deductions import no paper or production
diagnostic model. The generic sampling prototype remains paper-local pending
an independently justified second source client.

## Actual Finite Discrete Protocols

The original author TeX, lines 552-562, describes the discrete Metropolis
extension and a work sum over controlled Hamiltonian changes. A finite
specialization now constructs canonical probabilities, stochastic
trajectory probabilities, accumulated work and heat, endpoint free energies,
and actual expectations from one protocol. Gibbs-preserving steps derive
the exponential identity and the mean-work bound for any finite length.
An explicit representation of these quantities in `SwitchingFramework`
supplies the source's `MetropolisCalculation` input.

This is a sufficient finite realization, not a claim that every
Gibbs-preserving kernel is Metropolis dynamics. The continuous Hamiltonian,
full-reservoir, weak-coupling, and Nose-Hoover branches keep their distinct
explicit inputs. New inhabited fidelity controls preserve the work
identity without final equilibration and distinguish controlled work from
heat-inclusive internal-energy change.

## Actual Continuous Phase Transport

The original author TeX, lines 105-348, supplies the isolated argument around
equations (6)-(8) and its full-system-and-reservoir extension in equation (9).
`LiouvilleTransport.lean` represents a phase-volume measure, a measurable
invertible evolution, and an initial density. The initial law is the actual
density-weighted measure; the final law is its actual pushforward. A density
domain retains measurability, nonnegativity, integrability, and unit integral.
Probability normalization follows without assuming Liouville preservation.
Preservation of the phase-volume measure is a separate proposition, needed
to express the transported density as `f0(evolution.symm z)`.

`SwitchingFramework` now stores actual phase measures and measurable
equivalences rather than arbitrary integral operators. Its isolated and full
Liouville propositions tie the selected ensemble to the respective pushforward
and tie the selected back-map to the actual inverse. Both phase integrals are
Mathlib measure integrals. The direct isolated API and source-route constructor
derive equation (6), congruence, and scaling before the existing cancellation
and partition calculation. The full API derives the exact `Y1/Y0` on its own
combined phase space; this does not assert reduced-system volume preservation
or eliminate the later weak-coupling and large-reservoir premises.

An independent continuous client uses Lebesgue phase volume on `(q,p)`,
`H(q,p)=(q^2+p^2)/2`, the normalized canonical density
`exp(-H)/(2*pi)`, and the actual free-flight shear `(q,p) -> (q+p,p)`.
Lean checks its derivative and volume preservation, defines endpoint work
using the same inverse trajectory, and derives the actual exponential-work
average `1` and its integrability through the public transport API. Work
takes both signs, and the final density is demonstrably not canonical for
the endpoint Hamiltonian. This tests the finite-time transport mechanism;
it does not construct a complete time-dependent switching protocol satisfying
equation (3). The separate general direct-API test retains that distinction.

A constructed two-point weighted-volume diagnostic proves that an invertible
map can preserve probability normalization without preserving phase volume.
Actual pushforward and incorrectly unmodified density give different
observable averages (`2/3` and `1/3`). These examples are validation models,
not examples attributed to Jarzynski. The helper remains paper-local until
an independent second primary paper demonstrates the same reuse need.

## Actual Hamiltonian History and Work

`HamiltonianWork.lean` reconstructs the source's connection between equation
(3) and isolated work equal to energy change. A finite-dimensional phase
point contains positions and momenta. The Hamiltonian and its control,
position, and momentum gradients are linked by an actual `HasFDerivAt`
proposition. `HamiltonEquationsAt` requires an actual trajectory derivative
with velocity `(dH/dp,-dH/dq)`. The canonical differential evaluated on this
velocity cancels the internal position-momentum terms, leaving only external
control power. The constant-rate clock is the same `t/duration` used by the
work definition.

`RealizesSwitching` requires positive duration, the same inverse evolution
point at the initial time, the selected final point at the final time,
Hamilton equations throughout the interval, and integrable power. The work
is an actual interval integral. The fundamental theorem of calculus then
derives `W=H1(z)-H0(evolution.symm z)`, rather than receiving this equality
as a conclusion-shaped input. The general equation-(3) readout likewise no
longer stores an arbitrary time-integral operator and now explicitly requires
integrability, so a totalized nonintegrable integral cannot stand in for work.

`RepresentsHamiltonianHistory` calibrates the paper's readout, work, endpoint
Hamiltonians, and inverse trajectory to these same data. The new direct
identity API and isolated source-route constructor derive equation (3) and
work-energy balance from the represented history before using the previously
checked Liouville transport and partition argument. General trajectory
existence, uniqueness, and phase-volume preservation are still separate obligations.
The full-reservoir constructor below now derives total work from system control.

The independent constructed oscillator is a complete finite-time switching
experiment: `H_lambda=(1+lambda)*(q^2+p^2)/2`, `duration=4*pi/3`, and rotation
angle `t+t^2/(2*duration)`. Lean verifies the actual Hamiltonian differential,
Hamilton equations, finite work integral, and a nontrivial intermediate point.
The chosen final time completes one orbit, so the endpoint phase map is the
identity even though the Hamiltonian changes. Gaussian initial preparation
is the canonical law of `H0`. The actual partition integrals are `Z0=2*pi`
and `Z1=pi`, and the history API gives the nonconstant work `W=(q^2+p^2)/2`.
The public measure-transport API derives the finite exponential-work average
`1/2`, equivalent to free-energy change `log 2` at unit inverse temperature.

The actual final probability measure is not the final canonical measure:
the observable `exp(-W)` has averages `1/2` and `2/3`, respectively. This is a
measure-level distinction, not merely disagreement of chosen density values
at one point. The phase-coordinate equivalence and actual history endpoints
are checked explicitly. These are constructed validation data, not a
historical example attributed to Jarzynski.

A separate linear-Hamiltonian diagnostic has actual Hamiltonian gradients,
positive switching time, matching endpoints, finite work, and correct
endpoint energy balance, but its frozen trajectory violates Hamilton's
equations. It does not claim a canonical preparation. The fidelity matrix
therefore rejects the inference from correct endpoint work to correct
dynamics. Independent clients cannot use this production diagnostic in their
proofs. The work helper remains paper-local pending independent source reuse.

## Controlled Work with a Reservoir

The original author TeX, lines 275-327, specifies
`G_lambda(z,z') = H_lambda(z) + H_bath(z') + H_int(z,z')` before equation (9).
`SystemReservoirWork.lean` represents an invertible state factorization,
system energy with a control argument, and bath and interaction energies
without that argument. `DescribesHamiltonian` equates this sum to the actual
full Hamiltonian for every control value and phase point. An arbitrary state
factorization is not claimed to be a canonical coordinate transformation.

From the full Hamiltonian differential, Lean derives the actual system
control derivative: bath and interaction energies are constant with respect
to control at a fixed phase point. Along the same physical trajectory the
system power therefore equals full control power. Its integrability and
actual time integral follow, giving `W = Delta G` and the exact accounting
`W = Delta H_system + Delta H_bath + Delta H_int`. No term is omitted and no
strong-coupling remainder is assigned a convention-independent heat label.

The previously opaque embedding and total-work predicates are now definitions
of these actual energy formulas, including endpoint calibration.
`RepresentsCoupledHamiltonianHistory` ties the paper's work readout to the
system control derivative, not an unrelated total-energy label. The direct
API derives equation (3), the full work-energy equation, and `Y1/Y0` using
actual Liouville transport. The source-route constructor also derives those
work and averaging inputs. Canonical preparation, Liouville preservation,
partition evaluations, and cross-protocol endpoint comparison retain their
explicit scope. Neither large reservoir nor weak coupling is used in this
exact full-space step; the later reduced-system arguments still require them.

An independent finite coupled-oscillator client uses normal coordinates with
`G_lambda = lambda + (q0^2+q1^2+p0^2+p1^2)/2` and a quarter-period trajectory.
Its physical subsystem coordinates are `(qs,ps)=(q0,p0+p1)` and
`(qb,pb)=(q1-q0,p1)`. Lean verifies the inverse, canonical pairing, full
Hamiltonian derivatives, actual Hamilton equations, and finite switching
history. The decomposition has `H_system=lambda+qs^2+ps^2/2`,
`H_bath=qb^2/2+pb^2`, and genuine interaction `qs*qb-ps*pb`.
One trajectory has work `1`, system energy change `2`, bath change `1`,
and interaction change `-2`. The public API both derives the balance and
rejects identifying work with the reduced energy change. Omitting the
interaction also gives the wrong balance. This client now also constructs
the actual full canonical ensemble, as described below. Its general record
adapter still exposes its input contract; the concrete composed experiment
does not assume canonical normalization, volume preservation, or partition
values. It does not claim a thermodynamic large-bath realization.

A separate linear diagnostic retains actual full-Hamiltonian derivatives
and initial-energy matching while rejecting the full control-family
decomposition; its system and full control derivatives are `0` and `1`.
It carries no canonical preparation claim. This supplies the 36th inhabited
fidelity boundary. Both examples are constructed tests, not historical
examples attributed to the paper. All machinery remains paper-local.

## Full Canonical Ensemble and Reduced State

The coupled-oscillator client uses the product Lebesgue measure of two normal
modes and an explicit coordinate equivalence to the same four-dimensional
Hamiltonian phase space. Both the forward and inverse quarter-turn maps
intertwine with the actual Hamiltonian history. Swapping position and
momentum and reversing one sign proves mode-volume preservation; its product
proves the full Liouville property. This is not inferred from probability
normalization or from a dynamics label.

At unit inverse temperature the initial full density is
`exp(-G0)/(2*pi)^2`. Actual Gaussian integrals give `Y0=(2*pi)^2` and
`Y1=exp(-1)*(2*pi)^2`. Measurability, nonnegativity, integrability, and unit
integral establish the initial probability law; the actual pushforward gives
the final law. The public work-energy and Liouville APIs derive pointwise
density-work cancellation and the actual finite expectation
`E[exp(-W)] = exp(-1) = Y1/Y0` without a supplied work-average equation.

The subsystem's initial law is the actual pushforward under the previously
checked physical subsystem projection, not an assigned density. A separate
normalized reference uses the bare system Hamiltonian, with partition
`sqrt(pi)*sqrt(2*pi)`. The bounded positive observable `exp(-qs^2/2)`
distinguishes these probability measures: the square of its average is `1/2`
for the actual reduced state and `2/3` for the bare canonical reference.
Thus full canonical preparation does not by itself supply the bare-system
canonical sampling used in the paper's reduced equilibrium argument.

This example has a control-dependent additive energy offset and
control-independent oscillator forces. Its full and bare partition ratios
both equal `exp(-1)`, despite the unequal reduced and bare canonical laws.
Lean checks that coincidence too: a scalar ratio identity is not a proof of
the reduced sampling assumption. This is a finite interacting validation
example, not a derivation of a weak-coupling approximation, reservoir-size
limit, or a theorem that the full and system ratios must differ at finite
coupling. No new historical claim or source route is introduced.
