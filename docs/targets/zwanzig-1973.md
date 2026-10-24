# Zwanzig 1973

## Primary Source

- Robert Zwanzig, *Nonlinear Generalized Langevin Equations*, Journal of
  Statistical Physics **9** (1973), 215-220,
  DOI `10.1007/BF01008729`.
- `references/paradigm/statistical-mechanics/zwanzig-1973/` contains the
  original scan and layout-preserving OCR used for the complete audit.
- PDF SHA-256:
  `8ec180512ab14a8ae51fa1f17af36753b472768f39a94f657597206d18b88d75`.

## State-Sufficiency Refinement

`StateSufficiency` tests the force observations defined by original
equations (14)-(18), p. 218, independently of the continuum and slow-system
approximations on pp. 219-220. For the unit bath, the full vector
`F(t)=-U(t)d` recovers the same initial displacement and has nonvacuous
Markov predictions under the actual normalized Gaussian law.

The first scalar channel is not Markov: at times `0`, `pi/2`, and `pi`
it gives `-d0`, `-d1`, and `d0`. The past knows a future query of variance
one that is independent of the current scalar state. Another boundary
retains full-force Markov prediction while rejecting independent samples
at times `0` and `2*pi`. Thus neither stationary Gaussian noise nor the
word Markov implies independent resampling.

These are full-force versus scalar-readout statements, not a universal
non-Markov theorem about the reduced particle `(Q,P)` process. The source's
local-limit qualifications and any stochastic limit remain separate.

## Conditional Ensemble Refinement

Original p. 218, equations (14)-(18), anchor `CanonicalEnsemble`.
The initial system state is a Dirac marginal at `X0`; the bath is sampled
with center `a(X0)`. The actual law of `Y0-a(X0)` is the specified centered
law, and every force time uses that same displacement:
`F(t)=-K U(t)[Y0-a(X0)]`. Matching preparation and centering preserves all
finite joint force laws. This is an explicitly prepared conditional law,
not conditioning an arbitrary prior on a possibly null event.

The quadratic energy, negative Boltzmann exponent, partition integral, and
normalized density are actual definitions. A positive finite partition
gives normalization. `CanonicalGaussianIntegralCalculation` names the
remaining Gaussian integral and its exact moments as a mathematical input.
Together with positive temperature/stiffness and the source propagation
identities, it yields Gaussian force laws, actual zero means, the
two-time moment `kT L(t-s)`, stationarity, and nonzero force variance.

The unit oscillator Gaussian fixture proves its actual moments directly.
Its scalar forces at a quarter period are independent, but those at a
half period are not. This is not a conditional Markov-property theorem.
A displaced preparation gives mean zero only after the correct shift;
erasing it gives mean `-2` in the explicit control.

A noncanonical four-phase fixture retains the canonical-form two-point
relation but has a force atom of mass `1/2` initially and no such atom after
an eighth period. Covariance stationarity alone therefore does not give
stationary joint laws. Three new fidelity boundaries retain these
independence, centering, and higher-statistics distinctions.

## Nonlinear Memory Refinement

Original pp. 217-220, equations (19), (22)-(23), and (26)-(30), anchor
`NonlinearMemory` and `DebyeMemory`. The coupled drive applies the actual
Frechet derivative of the shift to the actual past velocity. Current and
past gradients are separate; the matrix product keeps the source order.
Both the coupling and trajectory are differentiable throughout the selected
history, and the force-memory integral must exist. A checked chain rule
identifies the computed drive with the actual coupling derivative. These
domain conditions prevent totalized derivatives or integrals from silently
standing in for missing mathematics.
Squared-coupling controls show why constant velocity does not freeze this
history and why nonzero bath memory need not give nonzero system force.

The printed sinc kernel has its actual finite primitive. The Dirichlet
sine-integral limit is a named mathematical premise; no half-line absolute
integral is assumed. A supplied primitive-error budget and actual momentum
derivative bound control localization. A separate residual measures
replacement of the discrete bath by the continuum. The final theorem adds
both budgets while retaining exact coordinate kinematics.

The local signal must exceed the total error before nonzero original
discrete-bath memory is inferred. No trajectory comparison, automatic
numerical estimate, or canonical white-noise law follows. Constant velocity
and nonzero local friction still have a finite-history initial residual.

## Source Inventory

The complete six-page paper contains nine physically distinct stages before
its final synthesis:

1. split system and bath state variables, decompose the total energy, and
   select generalized equations with antisymmetric system and bath matrices;
2. derive conservation of the total energy and record ordinary Hamiltonian
   dynamics as an embedded special case of the generalized notation;
3. choose an arbitrary nonlinear system energy and a shifted quadratic bath
   with symmetric nonsingular quadratic form and arbitrary shift function;
4. treat the system history as given, solve the linear bath equation, and
   integrate the solution by parts;
5. rewrite the system equation, substitute the bath trajectory, and obtain an
   exact history equation whose residual force depends on initial bath data,
   with equation (19) retained as a componentwise derivative, causal
   A-W-L-W-transpose memory integral, and A-W-F noise action;
6. hold the initial system state fixed, select a conditional canonical bath
   law, calculate its moments, and derive Gaussian zero-mean noise with
   covariance fixed by the friction kernel, with equation (17) retained as a
   value-level kT-times-kernel covariance formula;
7. specialize to a particle in a potential with coordinate-momentum variables,
   unit-mass oscillators, coordinate-linear coupling, an exact non-Markovian
   particle equation, a discrete kernel, and the specialized thermal relation;
8. replace a many-oscillator bath by a continuous Debye frequency law, impose
   equal `N^(-1/2)`-scaled couplings, calculate the sinc kernel, and retain the
   loss of very-long-time Poincare recurrences as an approximation effect;
9. only after assuming slow system momentum, replace the sinc kernel by a
   delta kernel and derive the approximately Markovian nonlinear equation.

The final paragraph separately records the exact/approximate boundary, the
contrast with Mori's linearized near-equilibrium construction, and the
quartic-potential example deferred to earlier work.

## Lean Architecture

The source map contains seven routes, 36 proposition-bearing source claims,
and 36 sourced steps:

1. `harmonicBathElimination` contains the generalized-dynamics, conservation,
   shifted-bath, trajectory, and exact-substitution stages;
2. `canonicalNoiseRelation` adds conditional canonical statistics;
3. `particleHamiltonianExample` specializes the exact result;
4. `continuumBathApproximation` performs the Debye continuum and sinc-kernel
   calculation while retaining recurrence-removal scope;
5. `markovApproximation` adds slow motion and delta localization;
6. `scopeQualification` preserves all exact, approximate, comparative, and
   deferred claims;
7. `completeAssessment` assembles the complete qualified result.

Thirteen implication-valued calculation or interpretation contracts are
introduced as independent hypotheses. None is derived merely from the setup
to which it will later be applied. Dependent routes recover predecessor
outputs from their declared checked premise maps rather than mining route
certificates or accepting duplicated paper-local results as fresh assumptions.
Staged results consume the actual prior output: for example, the final
continuum result uses the already calculated sinc-kernel result, and the
canonical-noise result uses the already calculated bath statistics. The nine
established-stage propositions retain only their selected setups and direct
physical outputs; none stores a calculation or assessment contract as
reusable proof payload.
The shared memory-kernel adapter likewise consumes the certified equation,
kernel, force, correlation, localization, and qualification outputs directly.
It exposes separate model-native exact and local results and reconstructs the
implication-valued audit routes from those outputs.
The exact boundary now also carries a nonempty finite system/bath component
readout. Equation (19) uses an actual derivative and causal interval integral,
with differentiability and interval-integrability hypotheses explicit; equation
(17) uses the selected conditional canonical distribution, positive thermal
scales, a positive bath quadratic form, zero mean, and componentwise covariance.
Equations (6), (14), (16), and (18) retain the actual propagator generator,
shifted initial force, inverse-matrix covariance, and matrix identity behind
that result. Equations (22)-(24) retain the particle derivatives, arbitrary
potential, causal memory integral, finite cosine sum, and noise covariance.
The continuum and Markov outputs separately retain equations (25)-(30),
including the continuum integral, its finite value at zero, the two-sided
delta action, and a distinct local trajectory.
The half-weight at the causal endpoint is a separately named symmetric
prescription, not a universal theorem about every delta distribution at a
boundary. It recovers the coefficient in equation (30) from equation (29).

## Printed Convention

The original page 220 prints a cutoff-squared denominator in equations
(25), (28), and (29). `DebyeSpectrum.printedDensity`, `printedKernel`, and
`printedFriction` preserve those formulas. Lean proves that the printed
density has band integral equal to the cutoff, rather than one for a general
cutoff. `normalizedDensity` separately records the cutoff-cubed convention
whose band integral is one. The continuum integral is checked using the
printed convention; the formalization does not silently change the paper or
assert that its frequency law is normalized.

## Logical Cautions

- Conservation of the generalized total energy does not establish exact bath
  elimination or canonical noise.
- Arbitrary system nonlinearity does not remove the specially harmonic,
  shifted-quadratic bath requirement.
- Symmetry and nonsingularity of the quadratic matrix suffice for the
  algebraic route, but do not imply positive energy or a normalizable
  conditional canonical Gaussian. Positivity enters with the statistical law.
- The initial conditional canonical distribution and the later Debye
  frequency distribution have different physical arguments and roles.
- The exact particle equation is non-Markovian.
- Naming an exact equation and a force-kernel relation is not enough: the
  established exact and canonical-noise results retain equations (19) and
  (17) as value-level propositions.
- A continuum bath and sinc kernel do not establish a local equation without
  the slow-system premise.
- Removing very-long-time recurrences is an effect of the continuum
  approximation, not an exact finite-bath theorem.
- The local equation retains nonlinear force but remains approximate.
- Zwanzig's comparison with Mori does not identify their projection and bath
  constructions.

## Shared Framework Boundary

Mori 1965 and Zwanzig 1973 continue to justify only the narrow
`Framework/MemoryKernelReduction.lean` component:

- selected variables in exact larger dynamics;
- an exact reduced equation with memory and residual force;
- an explicit force-correlation relation;
- a separately qualified local-memory approximation.
- finite linear propagation of residual-force covariance.

Zwanzig's generalized structure matrices, shifted quadratic bath, solved bath
trajectory, conditional canonical law, Debye spectrum, oscillator couplings,
sinc kernel, recurrence statement, and comparison with Mori remain
paper-local. `FiniteQuadraticBath` independently consumes the shared covariance
operation: the same `K`, propagator, and initial covariance derive the
noise-memory relation. This is not a construction of a Gaussian probability
measure or a proof of the continuum/Markov approximation.

The exact elimination also realizes `Paradigm/ReductionAndEmergence` as a
direct derivational reduction. The system-plus-bath dynamics and selected
shifted quadratic coupling form the microdescription; the selected system
variables and exact generalized Langevin equation form the macrodescription;
the memory kernel and initial-data force form the retained behavior. The
continuum and Markov approximations play no role in this theorem, which makes
no autonomy, multiple-realization, or emergence claim.

The raw elimination and conditional-noise inputs additionally realize a
source-sensitive derivational reduction carrying Zwanzig's typed shifted-
quadratic-bath provenance. The theorem executes that exact route directly and
does not consume the ordinary derivational reduction, the structural
explanation, or a completed canonical-noise/shared endpoint. A common exact
equation with Mori therefore does not identify their derivations.

Shared grounding consumes only the selected exact-elimination setup, the
Markov-approximation setup carrying local validity and time-scale separation,
and the theory/world interpretation bridges. The exact equation, canonical
noise relation, localization, and local equation remain technical outputs and
cannot enter grounding.

## Countermodels

Fourteen inhabited fidelity boundaries preserve the paper's distinctions.
The added controls separate constant velocity from frozen nonlinear coupling,
nonzero bath memory from nonzero system force, and nonzero local friction
from exact initial-time locality. The earlier boundaries remain:

- arbitrary system nonlinearity does not eliminate a generic nonlinear bath;
- canonical initial-data and Debye frequency distributions are not
  interchangeable;
- a continuum kernel does not license Markov localization without slow
  motion;
- exact memory and local Markov equations remain distinct;
- a false generalized-dynamics setup makes every calculation through exact
  bath elimination vacuously true while establishing none of its outputs;
- an implication-valued calculation may hold vacuously without its setup;
- energy conservation does not supply canonical Gaussian noise.
- an actual finite oscillator bath has nonzero covariance at a nonzero lag;
- an invertible negative-energy bath solves its linear dynamics but its
  proposed thermal covariance has negative variance;
- the printed Debye law need not be a normalized frequency law.

The finite witnesses retain bath mode count, quadratic curvature and
anharmonic residual; initial covariance versus frequency normalization and
cutoff; bath-memory versus system-motion scales; exact memory versus local
damping weights; system/bath antisymmetry, energy drift, embedding, linearity,
trajectory, elimination, and initial-force residuals; and covariance/Gaussian
noise residuals. Local bath/trajectory/elimination setups remain inhabited
while all five calculations are vacuous and every direct stage fails.

## Acceptance

- Every original equation block `(1)`-`(30)` has proposition-valued semantic
  placement.
- All 36 source claims have Lean semantics.
- All seven routes are semantically certified and exhaustively covered.
- The exact predecessor graph, transitive closure, and terminal outputs are
  checked.
- All 13 calculation or interpretation contracts are independently supplied.
- Every dependent setup and result step reconstructs its semantic claim only
  from the atoms in its declared premise list.
- Exhaustive coverage is built from raw local setups and calculation
  contracts by `all_routes_are_semantically_realizable`; the old exhaustive
  name is only an alias.
- All nine established stages and all shared adapters retain direct outputs
  rather than implication-valued calculation contracts.
- The exact-elimination result retains equation (19) before canonical noise is
  added, and the completed canonical-noise result retains equations (17) and
  (19) together.
- Certified-route accessors recover the matrix covariance construction and
  the separate finite-spectrum, continuum, and local-dynamics formulas.
- The positive oscillator and negative-energy bath are actual matrix models,
  and the continuum integral and printed normalization mismatch are checked.
- Continuum and Markov approximations are distinct checked routes.
- The shared exact and combined memory-kernel results are direct and
  nonvacuous; grounding is setup-bounded and output-free.
- Source-sensitive derivational reduction preserves Zwanzig's bath-elimination
  route independently of the common exact endpoint and structural explanation.
- Every countermodel retains value-level physical data; no truth-value or label-only
  bath/distribution/equation table remains.
- Source, policy, build, formal-logic, and axiom audits pass.
