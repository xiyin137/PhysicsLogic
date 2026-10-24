# Landau 1946 Formalization Target

## Primary Source

L. Landau, *On the Vibrations of the Electronic Plasma*, *Journal of
Physics (USSR)* **10** (1946), no. 1, 25-34. The paper was received on
June 2, 1945; the English text in the original journal issue was translated
by E. Lifshitz.

The ten-page original article scan is archived as:

`references/paradigm/plasma-physics/landau-1946/landau-1946-original.pdf`.

No author TeX exists. `SOURCE.md` records the university-hosted copy and its
SHA-256 checksum. Source anchors use the original journal pagination.

## Required Formal Content

`PhysicsLogic/Papers/LandauDamping1946.lean` must distinguish and connect:

1. the stationary-ion, collisionless, small-perturbation setup and the
   coupled linearized kinetic and Poisson equations, with actual Cartesian
   velocity functions, a normalized three-dimensional Maxwellian, signed
   electron charge, fixed equilibrium-charge compensation, and the
   mathematical derivative and charge integral in equations (4)-(5);
2. spatial Fourier-mode separation and the selection of one wave vector;
3. Landau's objections to the normal-mode treatment: the divergent velocity
   integral, unjustified principal-value prescription, nonunique frequency
   for fixed wave vector, and failure to encode arbitrary initial data;
4. the initial-value problem for an arbitrary prescribed perturbation and
   equations (6)-(10) as a value-level one-sided transform, inverse contour
   integral, transformed distribution, three-dimensional potential fraction,
   and longitudinal velocity reduction;
5. retarded initial-data response: the initial datum occurs at the selected
   initial time, the electric-field response occurs at the selected later
   time, and the represented solution kernel has no future-supported source;
6. nonvacuous selected-mode evolution: the same initial distribution,
   equilibrium derivative, constants, and coordinates determine the actual
   transformed functions on a common zero-free positive inverse contour.
   Their inverse limits and the explicit initial endpoint determine the
   velocity distribution, and Poisson closure fixes the nonzero-wave
   potential and electric field. An admissible readout supplies existence;
   uniqueness is derived, not supplied as independent global determinism;
7. an actual entire extension of the transverse-integrated initial datum,
   followed by the separately supplied velocity-contour deformation and
   inverse-transform contour displacement;
8. dominance of the nearest pole, location of the relevant poles in the left
   half-plane, the explicit contour estimate with `gamma = -Re(p_*)`, and
   derived limits of the actual potential and electric-field gradient;
9. the long-wavelength calculation, including Maxwellian-calibrated scales,
   the source's `ka << 1` qualification, and its estimated frequency and
   exponentially small decrement as actual functions of real wave number.
   Suppression as `k -> 0+` yields small relative damping; the converse is
   not asserted. The `ka < 1` branch selector is not an accuracy bound.
   Landau imports the detailed frequency calculation from Vlasov rather
   than repeating it;
10. the separate short-wavelength asymptotics, with an actual auxiliary
    function obeying equation (19), a separately selected principal phase,
    and derived equation-(20) frequency and decrement. Their growth, scaled
    limits, and relative hierarchy are actual `k -> infinity` statements;
    frequency is below decrement eventually, not at every `ka > 1`;
11. the initial-regularity qualification: singularities of the initial datum
    may dominate the late-time field, and a continuous piecewise-linear datum
    with discontinuous derivative can give a qualitatively false undamped
    field;
12. the independent late-time behavior of the velocity-resolved distribution,
    using the actual transverse marginal on p. 29, its half-line Laplace
    integral, the quotient denominator `p + iku`, its locally analytic numerator,
    nonzero residue, and a remainder tending to zero; nondecay follows from
    these data, while oscillation additionally requires `ku != 0`;
13. the longitudinal half-space penetration problem with an ideal reflecting
    wall, monochromatic external field, and dielectric boundary condition at
    infinity: equation (24) `epsilon = 1 - omega_0^2 / omega^2`, equation
    (25) `E(infinity) = E_0 / epsilon`, a nonzero exact wall field, and
    equation (26) `f(u, 0) = f(-u, 0)`;
14. the positive-imaginary-frequency limiting prescription selecting a finite
    solution and fixing the resonant velocity contour, with equation (35)'s
    odd field correction away from its discontinuous wall, equation (37)'s
    complex Fourier integral, equation (39)'s below-pole bypass for `k > 0`
    and above-pole bypass for `k < 0`, and equation (41)
    `K_0 = 1 - epsilon`;
15. the Fourier solution and far-distance asymptotics, including the
    equation-(44) `x^(2/3)` prefactor, stretched-exponential spatial
    attenuation, and complex periodic factor;
16. the separate near-resonance branches: monotone exponential approach for
    equation (45)'s small negative dielectric value below the plasma
    frequency, and equation (46)'s damped spatial oscillation for small
    positive dielectric value above the plasma frequency, with its actual
    `3 / (2 a) * sqrt(pi / (2 epsilon)) * exp(-3 / (2 epsilon))`
    spatial damping decrement; the approximate profiles give zero at the
    wall and must not be confused with the exact nonzero wall boundary;
17. Landau's statement that the general penetration profile requires
    numerical evaluation, kept separate from the asymptotic results actually
    calculated in the paper.

## Logical Routes

The source map and coverage module must realize ten routes:

1. collisionless setup and normal-mode insufficiency;
2. arbitrary-initial-data one-sided Laplace solution, retarded initial-data
   response, and nonvacuous determinism;
3. analytic continuation and inverse-contour deformation;
4. collective-field damping;
5. qualified long-wavelength damping with imported frequency input;
6. separate ordered short-wavelength asymptotics;
7. two adjacent but logically independent late-time analyses: the
   initial-regularity qualification of collective-field damping, and the
   moving-pole explanation of undamped velocity-resolved motion;
8. causal half-space boundary solution;
9. far-distance and near-resonance penetration behavior, retaining the
   deferred general numerical evaluation;
10. a complete scoped assessment.

Every result step must recover predecessor results from its checked
`ClaimsHold` map. Route certificates establish predecessor availability only;
no route may accept a predecessor result again as an independent theorem
parameter or mine a certificate for an atom witness.

## Shared-Layer Decision

The paper directly exercises `Paradigm/Dynamics.lean` and
`Paradigm/ResponseCausality.lean`:

- the prescribed initial perturbation and its defined charge-density moment
  compute the selected initial Fourier-mode state;
- an actual admissible transformed readout supplies a continuation with a
  defined evolved charge-density moment;
- the same input data determine the transformed potential and distribution
  on the zero-free inverse contour, and uniqueness of the common inverse
  limit determines the positive-time state;
- the separate initial datum supplies the zero-time endpoint, so the
  resulting selected evolution is nonvacuously unique without an independent
  global-determinism assumption;
- the transform starts at the prescribed initial moment and reconstructs the
  later field, supplying a witnessed past-supported initial-data response.

Landau is the third independent client of the neutral response-causality
paradigm after Nakano 1956 and Kubo 1957, and the first from plasma physics.
It deliberately does not enter `Framework/LinearResponseTransport`: the
stimulus here is prescribed initial data, not an externally driven
near-equilibrium force, and Landau derives neither an equilibrium correlation
kernel nor a transport coefficient.

Together with the independent BGK 1957 source, Landau also realizes
`Framework/CollisionlessKineticPoisson.lean`. The shared framework retains
only a selected plasma, primary and background distributions, electrostatic
potential, compatible equation/background branches, collisionless kinetic
equation, Poisson closure, and their independent self-consistency bridge.
Landau selects an evolved electron perturbation, equilibrium electron
reference, fixed neutralizing ions, and the linear Fourier initial-value
branch. Its independent source derivation additionally retains the original
one-sided formulas (6)-(10).

The contour prescription, damping asymptotics, regularity sensitivity,
dielectric branches, and penetration profiles remain paper-local. Neither
collective-field damping nor damping of the velocity-resolved distribution
follows from the common kinetic-Poisson contract.

The shared kinetic core now proves the exact quadratic remainder in the
Vlasov linearization and identifies the linear equation as its first
variation. It also differentiates the same Fourier phase twice to recover the
Poisson sign. The certified initial setup retains the source equations and
their link to the operational-transform data. A normalized Gaussian
equilibrium realizes the full source domain with zero disturbance; a
separate positive integrable Cauchy-profile control solves the first-order
kinetic equation but has a nonzero finite-amplitude nonlinear residual. The
latter tests the invalid linear-to-nonlinear converse, not Landau's
Maxwellian damping calculation or Poisson self-consistency.

The p. 27 field route now imports the actual contour bound, not field decay
as its output. Positive decrement and the Fourier spatial derivative derive
the potential and electric-field limits. The p. 29 distribution route uses
`f(u,t) = integral f(v,t) dv_y dv_z`, with integrability and the reduced
equilibrium derivative explicitly retained. Its numerator at `p = -iku` is
the residue; local analyticity supplies continuity for the punctured-plane
residue limit and retains the analytic-pole interpretation. An actual
vanishing asymptotic remainder and a nonzero residue derive nondecay, rather
than supplying nondecay as an input. The residue may vanish, and `ku = 0`
gives a constant leading term rather than an oscillation. Both qualifications
are exposed in the formal reconstruction, not quoted as explicit source
assumptions. The zero-disturbance Maxwellian counterexample satisfies the
source kinetic and Poisson equations but has only a canceled candidate pole.

The adjacent nonsmooth-data no-damping assertion remains a separate,
unproved source calculation input. It is not derived from the entire-data
contour estimate, and this implementation does not claim to validate that
assertion by a regularity theorem. Source anchors for these two paragraphs
have been corrected to p. 29; equation (21) belongs to the later half-space
problem, not to this marginal asymptote.

The global entire-data premise is distinct from local analyticity of the
p-plane numerator. It now requires transverse integrability, an actual
complex extension analytic at every point, agreement on every real velocity,
and equality to the operational reduced initial datum. The normalized
Maxwellian realizes the condition with zero disturbance; an unrelated
constant entire function fails the actual-data matching condition.

The source's scales are no longer independent positive labels:
`omega_0 = sqrt(4*pi*n*e^2/m)` and
`a = sqrt(thermalEnergy/(4*pi*n*e^2))`. Lean derives their positive values,
squares, and `omega_0*a = sqrt(thermalEnergy/m)`. Both wavelength branches and
the independent half-space setup retain this equilibrium calibration; the
latter does not acquire an initial-value or entire-data prerequisite.

Equations (16)-(20) specify estimated mode rates, not an exact solution with
those rates. Their positive decrement derives decay of the explicit complex
mode `exp(-gamma*t)*exp(-i*omega*t)`. Transfer to the actual electric field
requires a separately stated envelope for its difference from the estimated
mode. No such numerical error theorem is attributed to the source. For every
positive epsilon, two actual smooth modes have logarithmic decay rates
differing by epsilon while the faster estimate fails to bound the slower
signal at late time. This is a counterexample to rate-only inference, not a
claim that these arbitrary modes solve Landau's kinetic problem.

The tenth source-only consumer exercises actual free streaming and Poisson
closure without importing this paper. A positive Gaussian cosine disturbance
in two identical, oppositely charged populations has number density
`1 + exp(-pi*t^2)*cos(2*pi*x)/2`. Its density moment relaxes while Fourier
velocity amplitudes remain nonzero and evolution is reversible. The
single-species zero-potential probe solves linear kinetics but fails Poisson.
This is not Landau's fixed-ion field-damping solution or a BGK trapped wave.

The generic entropy layer is intentionally not imported. Landau establishes
damping of a selected collective field while retaining undamped
velocity-resolved motion; the 1946 paper does not derive entropy increase,
microscopic irreversibility, collisional relaxation, or equilibration.

## Acceptance Criteria

- The original paper is archived and checksum-audited.
- Every substantive claim and inference step has an original-paper anchor.
- Normal-mode insufficiency is not itself treated as the initial-value
  solution.
- Contour inversion, integration by parts, integrated kinetic/Poisson
  identities, transverse interchange, pole analysis, and asymptotic
  calculations retain exact proposition-valued inputs. Equations (8)-(10)
  are checked deductions from lower inputs, not stored quotient conclusions.
- Equations (6)-(10) retain the evolving distribution, prescribed initial
  datum, equilibrium derivative, transformed distribution, transformed
  potential, wave number, charge, and mass as physical data. Time and velocity
  integrals are definitions using Lebesgue measure, not supplied functional
  fields. Future-time and Cartesian coordinate coverage, actual integrability,
  initial data, and transverse marginal identities are explicit. The inverse
  uses finite vertical contours and a symmetric limit at positive times.
  Initial data are separate; the endpoint half-value diagnostic is a formal
  reconstruction, not a claim printed by Landau.
- Equation (8) follows from the actual time-derivative transform and integrated
  kinetic equation. Actual velocity integral linearity and transformed Poisson
  closure give equation (9), and transverse reduction gives equation (10),
  only on the established raw right-half-plane domain. A named output has a
  countermodel that fails equation (6). The named transform witness retains
  `p=1`, `u=0`, positive inverse-contour and physical-constant domains, a
  nonzero transformed-distribution value, and real time/velocity coordinates;
  it is not a `Unit`-carrier or truth-value placeholder.
- Scalar transform controls establish an actual ballistic Laplace resolvent,
  a divergent left-half-plane time integrand with a finite analytic
  continuation, the symmetric endpoint value `1/2` rather than the initial
  value `1`, and a contour limit without whole-line absolute integrability.
  Future-support extensionality alone also admits the incorrect zero
  functional. None of these controls claims a full self-consistent plasma.
- An independent internal client builds a damped complex signal with transform
  `(3+2i)/(p+2+4i)` on `Re(p)>-2`, tests prehistory independence and clock
  calibration, and verifies an actual transform at `p=-1`. Thus the library
  does not falsely equate every left-half-plane continuation with divergence.
  The same client rationalizes the transform on `Re(p)=1` and invokes common
  inverse-contour uniqueness under explicit inversion hypotheses. Its two
  expressions disagree at the removed point `p=-2+4i`; agreement everywhere
  in the complex plane is neither assumed nor needed.
- The prescribed initial perturbation is not conflated with the evolving
  perturbation to which the one-sided transform is applied.
- The transformed distribution and field are explicitly tied to the evolved
  state rather than conjoined with an unrelated abstract dynamics witness.
- The deterministic adapter includes both existence and uniqueness and is not
  satisfied vacuously by an empty evolution relation.
- The mode state contains the actual Cartesian distribution and Poisson
  potential. Its evolution relation quantifies over admissible operational
  readouts with the same input data and both density integrals defined;
  neither evolution nor uniqueness is an arbitrary supplied predicate.
  Finished route outputs retain the actual kinetic distribution and selected
  electric field, without reconstructing stronger calculation inputs.
- The nonzero dielectric denominator is required on the whole common inverse
  contour, not merely at one sample. Actual smooth positive signals
  `exp(-t)` and `2exp(-t)-3exp(-2t)+2exp(-3t)` start at one and both have
  Laplace value `1/2` at `p=1`, but their values at `t=log(3)` are
  `1/3` and `11/27`.
- A normalized three-dimensional Maxwellian and two nonnegative initial
  particle distributions reconstruct the same selected `k=1` coefficient
  but different `k=2` coefficients. Actual Poisson closure and electric-field
  derivatives hold, while the complete fields differ by `1/2` at `x=pi/4`.
  These are initial electrostatic data, not claimed full kinetic solutions.
- At zero wave number, two distinct constant potentials obey the same
  zero-disturbance Poisson equation and give the same zero field. This tests
  potential gauge freedom, not a failure of electric-field uniqueness.
  No selected-mode theorem claims global PDE well-posedness, reconstruction
  of unrepresented modes, or nonlinear evolution.
- The retarded-response adapter includes an actual initial-time/later-time
  witness; past support alone is not allowed to satisfy it vacuously.
- The long-wave frequency result retains imported-result provenance, while
  Landau's decrement calculation retains paper-derivation provenance.
- Long- and short-wavelength conclusions retain their distinct regimes.
- The short-wave result retains Landau's ordered asymptotic regime:
  decrement eventually exceeds frequency, frequency over wave number tends to zero, and
  decrement over wave number tends to infinity. Growth statements alone do
  not supply those relations. All limits vary the real wave number at fixed
  Maxwellian parameters rather than projecting freely assigned predicates.
- The same branch retains the printed value-level equation (19),
  `xi * exp(xi^2 / 2) = (k * a)^2 / sqrt(2 * pi)`, including
  `xi = gamma / (omega_0 * k * a)`, and both equation-(20) formulas
  `omega = pi * v_th * k / xi` and `gamma = v_th * k * xi`, with
  `v_th = omega_0 * a`. Equation (20) is derived from equation (19) and the
  separately supplied principal-phase relation `gamma * omega = pi * v_th^2 * k^2`.
  The phase congruence alone also admits every higher positive odd multiple
  of pi; it does not select the nearest root. A pointwise strict inequality
  `omega < gamma` requires `xi^2 > pi`, not merely `ka > 1`.
  An inhabited countermodel has positive dominant damping while violating
  the printed formulas, so dominance is not silently substituted for the
  source calculation.
- The auxiliary limits `xi -> infinity`, `k/xi -> infinity`, and
  `xi^2/log(ka) -> 4` remain explicit mathematical inputs for the actual
  implicit approximate equation. The observable limits follow in Lean,
  including `gamma/(omega log(ka)) -> 4/pi`. This coefficient refines the
  source's logarithmic statement; it is not quoted from the paper and does
  not claim an exact-root asymptotic error estimate.
- For every positive relative tolerance, the leading and corrected frequency
  estimates realize the shared controlled-approximation predicate on an
  explicitly nonempty small-k interval. They do not have exactly the same
  predictions. This is comparison of retained estimates, not a physical
  accuracy theorem for Vlasov dynamics.
- Actual-function controls retain physical Maxwellian calibration while
  rejecting principal-phase selection from the congruence, dominance from
  a coarse short-wave point, relative hierarchy from separate rate growth,
  and long-wave validity from a small algebraically extrapolated damping ratio.
- Smooth-data field damping does not become a statement about every initial
  datum.
- The moving-pole velocity-distribution result depends on the initial-value
  solution, not on the derivative-discontinuous initial-data branch.
- Collective-field damping is not identified with damping of the full
  velocity-resolved distribution.
- No entropy, irreversibility, collision, or equilibration conclusion is
  inferred from collisionless field damping.
- The positive-imaginary-frequency prescription remains part of the
  half-space solution rather than an arbitrary principal-value convention.
- Equations (24)-(26), (35), (37), (39), (41), and (44)-(46) retain actual
  real or complex amplitudes, frequencies, dielectric values, velocity
  reflection, sign-dependent contour orientations, imported Fourier
  integration, the physical zero-mode identity, the `2/3` asymptotic power,
  both resonance profiles, and the source-specific positive spatial
  decrement. These formulas propagate through the half-space, penetration,
  and complete-paper semantic atoms rather than remaining disconnected
  definitions.
- The negative and positive dielectric branches use distinct external
  frequencies, and equation (24) proves that they lie below and above the
  plasma frequency respectively. A dielectric-sign label does not supply
  this physical frequency response.
- The exact source wall field is nonzero, while both near-resonance
  approximations give zero at the wall. Landau explicitly identifies this
  approximation failure, and the formalization must retain it as a
  substantive logical distinction.
- Far-distance and near-resonance asymptotics remain distinct.
- The deferred general numerical evaluation does not erase the analytic
  asymptotic conclusions actually obtained.
- Countermodels separate field damping from distribution damping, smooth-data
  conclusions from nonsmooth data, nonsmooth-data sensitivity from the
  moving-pole distribution result, unique evolution from retarded response,
  determinism from mere existence, short-wave growth from decrement
  dominance, and causal contour selection from an unprescribed resonant
  integral.
- The finite plasma witnesses retain equations (16)-(17) with positive
  plasma frequency, wave number, and Debye-Huckel scale and `ka < 1`;
  initial/late field and distribution amplitudes with the imaginary
  `p = -iku` pole; two ordered wave-number samples with frequency,
  decrement, and cross-multiplied ratio growth; and separate derivative-jump,
  initial-data-pole, and moving-pole values. These non-implications must not
  regress to truth-value or constructor-label placeholders.
- The causal and contour witnesses retain real-valued initial/evolved
  amplitudes `1` and `2`, an occurring unit stimulus and response at opposite
  time order, two distinct real forward continuations, and two admissible
  bypass orientations `-1` and `1` with zero contour residual. Unique
  evolution, forward existence, and resonant-integral admissibility therefore
  cannot supply retarded support, determinism, or a selected causal contour
  by truth-table construction.
- Every route has a semantic realization theorem and the exhaustive route
  theorem covers the complete declared route family.
- Exhaustive semantic coverage starts from sixteen raw paper-local setups,
  calculations, imported-frequency, and numerical-scope inputs, constructs
  all ten routes in source order, and accepts no completed route certificate
  as a premise.
- Normal-mode, Laplace, continuation, damping, wavelength, regularity,
  half-space, and penetration calculations are independent
  implication-valued contracts applied only at their result steps.
- Entire-data, long-wave, short-wave, half-space, imported-frequency, and
  numerical-scope claims are independent local inputs rather than
  consequences of predecessor routes.
- The source map has checked guards for its exact predecessor graph, local
  input boundary, result-step premises, and consumption of certified
  predecessor outputs.
- Source, policy, build, formal-logic, and axiom audits pass.
