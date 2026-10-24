# Frozen-Library Validation: Langevin 1908

## Scope And Baseline

This is a new source-grounded application of the existing library, not a
new active paper module or an extension designed to pass its own test.
The target is the central argument in section II of the original paper,
pp. 531-532. Historical comparisons and experimental interpretation in
sections I and III are outside this test's claimed coverage.

The 999 production Lean files are frozen at the start of this experiment.
Their digest is SHA256 of the compact JSON sorted list of relative path
and SHA256-content pairs, including `PhysicsLogic.lean` and recursively
all `PhysicsLogic/**/*.lean`:

`fc944dc32af55ebfb7c2f6bacb2919f5c01b1329209c315d51673acad0222be0`

This is a prospective frozen-API exercise after choosing and reading the
source, not a blinded evaluation or evidence that the model was unfamiliar
with Langevin. No production semantic module may change during this test.

## Acceptance Conditions

1. Download and visually inspect the original, including article boundaries.
2. Use actual probability integrals, derivatives and physical parameters;
   leave averaging/ODE calculations explicit when not proved locally.
3. Separate equipartition, Stokes drag, position-force closure, relaxation,
   and the initial-position/displacement closure.
4. Derive the source's mean-square displacement conclusion conditionally;
   preserve the transient and correlation corrections before specialization.
5. Construct an inhabited dynamical ensemble distinguishing symmetric
   zero-mean forcing and maintained kinetic energy from the required
   position-force correlation, not just a table of unrelated values.
6. Exercise existing public moment theorems in checked downstream proofs;
   audit actual dependencies and exclude paper and diagnostic imports.
7. Verify source regressions and the external source-only consumer build,
   then compare the production digest with the frozen baseline.

The test is successful only if these deductions clarify what the argument
needs without calling missing closures derived facts. A successful test
does not certify microscopic Brownian dynamics, experimental agreement,
all of Langevin's article, or comprehensive library maturity.

## Implemented Argument

`tests/consumer/PhysicsLogicConsumer/Langevin1908.lean` contains 26
source-authored theorems. With `theta=RT/N`, `zeta=6*pi*viscosity*radius`,
`D=theta/zeta`, and `tau=mass/zeta`, the conditional chain is:

1. Normalized probability data and genuinely differentiable Newton dynamics,
   plus an explicit averaging/interchange input,
   equipartition, and `E[x(t) X(t)]=0` give the position-moment ODE.
2. Its explicitly supplied solution has derivative
   `d E[x(t)^2]/dt = 2D + C exp(-t/tau)` on nonnegative elapsed times.
3. Checked integration and the library's actual cross-moment theorem yield
   `E[(x(t)-x(0))^2] = 2Dt + C tau (1-exp(-t/tau)) - 2E[x(0)(x(t)-x(0))]`.
4. Vanishing initial-position/displacement correlation removes only the
   last term. A nonzero relaxation mode never vanishes at finite time.
   The absolute error after replacing both corrections is bounded by
   `|C| tau + 2|E[x(0)(x(t)-x(0))]|` for `t>=0`.
5. The exact stationary specialization `C=0`, together with that separate
   displacement closure, yields the printed mean-square law and positive,
   normalized spreading at positive observation time.

The source does not specify a stochastic force law sufficient to derive
the closures from its qualitative language. The test does not silently
introduce Gaussian white noise or independence. It separately proves that
independence plus centering would suffice for the displacement closure.
Pointwise dynamics and both moment derivatives require differentiability;
Lean's default derivative at nondifferentiable points cannot supply them.

## Discriminating Example

A two-point probability law assigns equal weights to `s=+1` and `s=-1`.
The actual trajectories `x(t)=(1+t)s`, velocities `v=s`, and forces
`X=6*pi*s`, with unit mass, viscosity, radius and thermal energy, satisfy
Newton's equation, its averaged equation, and equipartition. The force is
symmetric and has zero mean, but `E[x(0)X]=6*pi`, not zero. The force is
correlated and balances drag; it is not molecular white noise.

At time one, displacement is symmetric with zero mean and mean square one.
Nevertheless `E[x(1)^2]-E[x(0)^2]=3`, because the retained cross moment is
one. The checked public moment identity derives this difference. This
isolates the proposed inference from sign symmetry, not an inconsistency
of the full Brownian theory under stronger statistical assumptions.

## Reuse And Limits

Five audited consumer/API pairs exercise three existing public theorems:
cross-moment retention, independence-based cancellation, and nonvacuous
spreading. The source chain and the discriminating example actually depend
on those results; another consumer's use cannot satisfy their audit.
Twenty-one source contracts and twenty-six mutations protect the physical
definitions, probability normalization, differentiability, both closures,
nonnegative time domain, correction terms, printed coefficient, and
dynamical example.

The full thermal-drag wrapper was deliberately not asserted here: its
child interface includes a diffusive-transport result. A second-moment law
alone is not a Gaussian transition law or diffusion PDE. The successful
reuse is at the physically justified moment level, not a declaration that
every Brownian interface fits every Brownian argument.

The standard external-consumer stage rebuilds this file in an isolated,
source-only Lake package, audits all elaborated declarations for foundational
axioms, and excludes paper or production-diagnostic dependencies. The final
verification checkpoint records the post-test production digest separately;
future changes to the library must not be confused with this frozen run.
