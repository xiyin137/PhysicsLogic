# Collisionless Kinetic-Poisson Self-Consistency

`PhysicsLogic/Framework/CollisionlessKineticPoisson.lean` captures the narrow
technical overlap between Landau's original 1946 electronic-plasma paper and
Bernstein, Greene, and Kruskal's original 1957 nonlinear-plasma-wave report.

The shared proof-free context retains a selected physical description, plasma,
primary distribution, background distribution, electrostatic potential,
regime, kinetic-equation branch, and background treatment. Its nonvacuous
result requires all of the following at those actual selected objects:

1. A valid physical regime and a description of the selected plasma.
2. Compatible equation and ion-background treatments.
3. The actual selected primary distribution, background distribution, and
   electrostatic potential.
4. The collisionless approximation.
5. The collisionless kinetic equation.
6. The electrostatic Poisson equation.
7. The independent self-consistency bridge joining those two equations.

## Actual Kinetic Realization

`ElectrostaticKinetic` now supplies a concrete one-dimensional realization
using actual real phase-space functions, mathematical derivatives, and
Lebesgue velocity integrals. A species has a signed charge and a positive
mass. The full residual is

```text
R[F, phi] = partial_t F + v partial_x F - (q/m) partial_x phi partial_v F.
```

For a homogeneous reference distribution, Lean proves the exact expansion

```text
R[F0 + a f, a phi] = a L[f, phi] - a^2 (q/m) partial_x phi partial_v f.
```

The linearized equation is therefore the actual derivative at zero
amplitude. It is not silently identified with the nonlinear equation. The
same core differentiates the complex spatial Fourier phase, derives its
second derivative, and checks the sign in the Fourier Poisson equation.
Its finite-species model keeps fixed background charge distinct from the
integrated dynamical species. Nonvacuity requires an inhabited positive
population, nonnegative integrable distributions, genuine differentiability,
the kinetic equations, and the actual Poisson charge balance.

The stationary calculation uses `E = m v^2/2 + q phi`. A differentiable
energy profile solves the kinetic equation by the chain rule. The stronger
local version requires agreement in neighborhoods of the selected position
and velocity only, so disconnected or direction-dependent branches are not
forced into one global profile. Turning-point matching, orbit topology, and
physical stability are still separate obligations.

Landau's source readout retains the normalized three-dimensional Maxwellian,
its fixed-ion compensation, all longitudinal slices of equation (4), the
actual three-dimensional charge integral in equation (5), and equality with
the data used in equations (6)-(10). A normalized Gaussian with zero initial
disturbance inhabits this source domain. BGK's printed equations require
`HasDerivAt` witnesses for the actual source functions and equality between
the selected velocity integrals and their mathematical integrals. Additional
nonnegativity and an inhabited population then realize the exact shared
Vlasov-Poisson model.

Physical controls include a nonzero, positive integrable first-order
disturbance whose nonlinear residual is `1/2`, a neutral homogeneous
two-species plasma, a positively populated stationary but nonneutral plasma,
and a positive integrable distribution with an incorrectly assigned zero
spatial derivative. These distinguish actual kinetics, linearization,
positivity, and Poisson closure without claiming to solve either paper's
remaining analytic problem.

Landau's branch uses a time-dependent Fourier component, stationary
neutralizing ions, an evolved electron perturbation, and an equilibrium
electron reference. His source-sensitive explanation independently retains the
one-sided operational-transform equations (6)-(10). Collective electric-field
damping does not imply damping of every velocity-resolved distribution.

The BGK branch uses a stationary nonlinear wave frame with distinct electron
and ion populations. Its source-sensitive explanation independently retains
the printed stationary kinetic, Poisson, energy, and distribution equations
(1)-(4), including equation (4)'s separate positive/negative velocity-direction
energy branches and connected orbit components. Disconnected trapped wells
therefore remain distinct, while passing components remain common across
potential intervals. BGK's paper-local orbit result additionally retains opposite
electron/ion trapping thresholds, genuine turning points, a forbidden
separating barrier, equal directional occupation within each trapped well,
independently assignable disconnected populations, and freely asymmetric
passing-direction populations. None of those trapped-orbit semantics is added
to the common kinetic-Poisson contract: Landau's linear initial-value branch
does not independently use them. Trapped-particle nonnegativity, singular
first-order surrogates, collision effects, perturbative stability, and
actual-plasma existence do not follow from the common setup.

Physical finite countermodels reject a missing Poisson closure, restored
collisions, interchanged ion-background roles, a stationary wave relabeled as
a linear initial-value problem, the wrong Fourier-Poisson sign, the wrong
two-species Poisson sign, negative trapped populations, analyticity
substitution, falsely damped velocity distributions, invented actual-plasma
existence, and a source-sensitive explanation without its independent source
derivation.

The free-streaming Fourier API now proves the actual time derivative,
unit-modulus evolution at each velocity, composition, and reversal.
Landau's paper-local asymptotic route uses the actual longitudinal marginal
and a nonzero residue, while its collective route imports a contour estimate
and derives decay of the Fourier potential and its spatial gradient. The
source's contour and initial-regularity claims are not generic consequences
of the shared Vlasov-Poisson equations.

The entire initial marginal, Maxwellian frequency/Debye calibration, and
wavelength estimates remain in the Landau client. Its half-space branch uses
the same equilibrium scales without importing initial-value dynamics.
An estimated mode's decay does not supply an exact field bound without a
separate error hypothesis; arbitrary rate-close smooth modes demonstrate the
failure of that stronger inference. These additions do not impose Landau's
Maxwellian or asymptotic assumptions on the BGK client or the common core.

The Landau wavelength client now derives actual parameter-family limits
from explicit auxiliary mathematical inputs. The complex phase condition
and nearest-root selection remain distinct, and large-k decrement dominance
is eventual rather than a consequence of `ka > 1` alone. Its leading and
corrected frequency functions instantiate the existing
`ScaleAndRegime.ApproximationContext` on a nonempty interval with an explicit
relative tolerance. This reusable paradigm does not turn comparison of two
estimates into accuracy for an exact plasma solution. The phase branches,
Maxwellian estimates, and auxiliary xi equation remain paper-local because
BGK does not independently need them.

The separate `PlasmaPhysics` consumer constructs a nonuniform positive
Gaussian cosine perturbation in two equal oppositely charged populations.
It computes their actual velocity integrals, proves a time-dependent
nonlinear self-consistent solution, and separates number-density phase
mixing from microscopic modulus decay and irreversibility. Removing the
dynamical positive population leaves a linear kinetic solution but violates
the fixed-ion Fourier Poisson equation. This independent probe imports no
paper module or prebuilt control and does not establish either source's
remaining damping or trapped-wave analysis.

Primary-source anchors: Landau 1946, journal pp. 25-29, equations (2)-(20)
and the unnumbered transverse-marginal formulas on p. 29;
Bernstein-Greene-Kruskal 1957, original report p. 1, equations (1)-(4), and
its abstract's collision/stability qualification.
