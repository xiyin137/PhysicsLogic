# Dürr-Goldstein-Zanghì 1992 Formalization Target

## Primary source

Detlef Dürr, Sheldon Goldstein, and Nino Zanghì, *Quantum Equilibrium and the
Origin of Absolute Uncertainty*, Journal of Statistical Physics 67 (1992),
843-907.

The archived original is:

- `references/paradigm/quantum-foundations/durr-goldstein-zanghi-1992/durr-goldstein-zanghi-1992.pdf`

The authors' TeX deposited with the full published paper is also retained:

- `references/paradigm/quantum-foundations/durr-goldstein-zanghi-1992/durr-goldstein-zanghi-1992.tex.gz`
- `references/paradigm/quantum-foundations/durr-goldstein-zanghi-1992/durr-goldstein-zanghi-1992.tex`

## Required formal content

`PhysicsLogic/Papers/DurrGoldsteinZanghi1992.lean` must distinguish:

1. the nonrelativistic Schrodinger evolution, actual configuration, the
   original equations (3.8)-(3.10)
   `v_k = (hbar / m_k) Im(grad_k psi / psi)` with positive `hbar` and mass
   and nonzero wave amplitude, and deterministic first-order history;
2. initial quantum equilibrium from arbitrary nonequilibrium;
3. the common guided continuity evolution from the imported uniqueness
   calculation that propagates density equality, with the printed equation
   (3.15) ensemble continuity, equation (3.16) equivariance, equation
   (3.17) `J = |psi|^2 v`, equation (3.18)
   `J_k = hbar/(2 i m_k)(psi* grad_k psi - psi grad_k psi*)`, wave-current
   continuity, current-divergence substitution, initial agreement, and
   common-flow assembly all kept distinct;
4. the equations (5.17)-(5.18) effective branch
   `Psi(x,y) = psi(x) Phi(y) + Psi_perp(x,y)` with disjoint environment
   support and actual `Y in supp Phi`, versus the equation (5.19)
   conditional wave `psi_Y(x) = Psi(x,Y)`;
5. the equation (6.1) conditional-probability formula
   `P(X = x | Y) = |psi_Y(x)|^2 / sum_z |psi_Y(z)|^2`, the source footnote
   requiring normalization, and its separate conditional-independence output;
6. equal-time product-wave statistics, weak-law per-test failure bounds,
   their finite union bound, and separately selected single-world empirical frequencies;
7. the separate typicality route from quantum equilibrium as a measure over
   initial universal configurations to statistics for a typical initial
   configuration of the one actual universe;
8. random-system selection, retained records, and multitime statistics;
9. absolute uncertainty as a limit on environment-grounded information,
   without denying the actual configuration;
10. quantum equilibrium as a typicality measure rather than an ensemble of
   universes or an ontically random dynamics;
11. the distinction from thermodynamic equilibrium and the nonrelativistic
    scope of the paper.

## Acceptance criteria

- Every substantive claim and inference step has a primary-source anchor.
- Every declared route has a compositional semantic realization theorem.
- Continuity uniqueness, probability disintegration, weak-law, and multitime
  calculations remain explicit theorem hypotheses.
- Source-map calculation contracts are premise-free hypotheses. The
  equivariance setup is derived only from the checked guided-dynamics result,
  initial density agreement, ensemble continuity, wave-current continuity,
  current-velocity substitution, and common-flow calculation.
- The equal-time setup is assembled only from the checked conditional result,
  a separately sourced product-wave input, and an explicit nonempty test
  domain with normalized measures and a strict total failure budget. The random-system setup is
  assembled only from the checked conditional result and separately sourced
  environment-recorded selection.
- Every nonempty result step reconstructs its exact `ClaimsHold` premises
  before applying the paper-local theorem; route dependencies name only
  direct predecessor outputs actually consumed by that step.
- The shared guided-density framework is used only for the equivariance
  inference independently present in Bohm 1952.
- The actual paper's equation locators are checked against the archived
  original: ensemble continuity is (3.15), equivariance is (3.16), the
  current identity is (3.17), and the antisymmetric complex current is
  (3.18); neither (3.12), (3.14), nor (3.15) may be mislabelled as those
  later results.
- The selected guidance law uses the imaginary, not real, part of the complex
  amplitude ratio and the exact positive `hbar / m` coefficient. Zero-wave
  nodes, wrong mass coefficients, reversed currents, linear rather than
  squared densities, and missing current-divergence substitution are rejected
  by inhabited source-shaped countermodels.
- Concrete source models realize positive traveling-wave velocity/current,
  their time-reversed negative values, and a stationary real wave with
  positive Born density but zero guidance velocity and current.
- The selected environment realizes conditional amplitudes `(3,4)` and exact
  probabilities `(9/25,16/25)`, while only one subsystem configuration is
  actual. Selecting the alternative environment changes both amplitudes and
  probabilities; nonzero wave rescaling changes normalization but not the
  conditional distribution.
- A normalized pair of linear-amplitude weights, an unoccupied environment
  branch, overlapping branch support, autonomous subsystem evolution, and
  multiple actual configurations are independently rejected even when
  relevant weaker physical facts remain true.
- Equivariance does not imply relaxation from arbitrary nonequilibrium.
- A conditional wave identity does not imply autonomous subsystem evolution.
- An ensemble of universes does not stand in for single-world empirical
  frequencies.
- `TypicalitySelectionContext` keeps the measure-relative typicality claim,
  the empirical-frequency relation, and the configuration-specific property
  distinct. Born-reference identification derives the property bridge;
  conditional-to-global disintegration and actual typicality selection remain
  separate inputs.
- The source's "overwhelming majority" qualifier is not silently strengthened
  to an exact measure-one claim or to universality.
- Everett 1957 independently exercises the same minimal selection logic with
  memory sequences and an exceptional-set limit. The shared contract retains
  only the bridge shape; neither paper's physical state, measure, limiting
  strength, or statistical property is imported into the other.
- Deterministic histories and quantum statistics do not imply ontic
  randomness.
- Absolute uncertainty does not imply that the actual configuration fails to
  exist.
- The earlier value-backed boundaries remain, alongside actual measure,
  transport, and empirical-test controls. The
  original five paper-local countermodels retain:
  initial/later equilibrium and nonequilibrium densities, conditional and
  subsystem wave labels tied through the actual environment configuration, a
  finite universal measure and one-world frequency, a determinate
  configuration history with quantum statistics, and an
  irreducible uncertainty-resolution bound with an actual configuration.
  Autonomous evolution, ontic randomness, and other missing physical bridges
  are proposition-valued relations on the selected data, not stored proof
  fields or `Unit` truth-table fixtures.
- The shared context owns the selected wave, ensemble, two times, and regime;
  its `selectedModel` retains both density maps and the common
  guided-evolution relation exactly.
- The established shared result is defined by exact selected semantics and
  direct nonvacuous equivariance. It reconstructs all nine claims without
  turning preservation of equilibrium into relaxation from arbitrary
  nonequilibrium.
- The 1992 adapter grounds the selected initial-agreement and common-flow
  setup without using propagation, later agreement, route applicability, or
  established equivariance, and transfers all nine claims only after that
  grounding is combined with the technical route.
- The quantum-equilibrium route projects to
  `NonvacuousGuidedDensityEquivarianceAt` through a named paper theorem.
  Direct mutation of any selected index or retained semantic family falsifies
  that completed proposition, not only exact selected semantics.
- `DGZGuidedDensityEquivarianceDerivation` retains the section 3 chain:
  guided dynamics, ensemble guidance-continuity, Schrödinger current-
  continuity, `J = |psi|^2 v`, substitution to wave guidance-continuity,
  common-flow identification, initial equality, and propagation uniqueness.
- The source adapter derives `commonGuidedContinuityEvolutionAt`; it cannot
  use an established equivariance endpoint or ordinary explanation as a
  substitute for the current and continuity calculations.
- The selected wave and ensemble directly affect initial density agreement,
  while both selected times and the nonrelativistic regime directly affect
  the common guided-evolution premise; the adapter scopes that premise to all
  five selected indices rather than accepting an unscoped relation.
- The active formalization contains no `sorry`, `admit`, or custom axiom.

## Conditioned Empirical Tests

Section 7, equations (7.3)-(7.7), first bounds disagreement of a finite
family of bounded probes. `EmpiricalAgreementData` computes each empirical
mean and its normalized reference integral. Its nonempty sampling domain,
positive tolerance, actual conditional product law, normalized initial and
conditional measures, and nonnegative summed failure budget are explicit.
The imported weak law supplies per-test bounds. A checked finite union bound
then supplies the joint bound, not agreement of the selected configuration.
A strict budget below one exhibits an agreeing state in the same fiber.

Equations (7.13)-(7.16) retain the integral identity relating conditional and
unconditional failure. The result controls every admitted environment; the
averaged bound alone is weaker. The actual initial configuration is a
separate typicality premise. Identifying the reference measure with the
subsystem Born law derives the property bridge, and indicator probes give
literal relative frequencies, not density-valued placeholders.

The six conditioned-test boundaries have actual finite models showing:
joint product statistics can have a positive-probability
exception; three individual 1/3 failure bounds can have joint failure 1;
an environment of probability 1/100 can have conditional failure 1 despite
global failure 1/100; a different reference does not identify Born agreement;
and empty samples or test families do not realize the nonvacuous contract.
The positive two-coordinate model has computed disagreement 1/9 and an
actual disintegration identity. These are probability diagnostics, not full
continuous Bohmian dynamics. The general weak-law convergence as sample
size tends to infinity remains an imported calculation; the route records
its chosen finite-sample bounds. An empirical histogram does not establish
the joint independence hypothesis, and no unrestricted all-times statement
is inferred.

## Actual Born-Measure Transport

Section 3's finite-measure footnote now has an actual realization: squared
complex waves define Born measures, and the selected configuration map
pushes forward both the initial Born law and initial ensemble law. Initial
equality then gives later equality. Normalization propagates, while later
wave measurability is an explicit prerequisite for square integrability.
The original current/continuity-to-flow construction remains a named input;
the adapter no longer accepts its desired later equality as the calculation.

A constructed hbar = 2, mass = 1 oscillator uses a coherent Gaussian centered
at sin(t), with the calculated phase and guidance velocity cos(t). Its actual
Schrodinger equation, current, continuity equation, and configuration maps
are checked. Equivariance does not make this Born law stationary. Initial
agreement does not preserve an untransported ensemble. Conjugating a state
preserves its instantaneous Born law but reverses its guidance; this is not
an assertion that timewise conjugation solves the same forward evolution.

An integer-displaced ensemble has the same nonconstant, genuinely random
modular-position record law but is not in full Born equilibrium. A separate
embedding hypothesis reflects exact fine-grained equality, without assuming
globally invertible dynamics through nodes. These controls do not establish
general relaxation, replace subsystem disintegration or typicality, or add
claims to the original paper's universal-system calculation.

## One Measure Across Selected Times

Original author PDF p. 37, equation (7.17), uses the same initial Born
measure for a finite collection of observation times. The new independent
conditional route takes every selected time's conditioned reliability and
disintegration as explicit inputs. It does not infer all those inputs from
the earlier single-time result. Initial and environment-relative subsystem
Born identifications remain explicit, as does a nonempty time selection.

`TimeAgreementData` derives the union bound from the sum of the timewise
failure budgets. The following source statement about most times is
reconstructed by bounding the expected fraction of disagreeing times and
applying Markov's inequality. Its confidence cost is the average budget
divided by a specified tolerated fraction, not the summed joint budget.
Neither route assumes independence or selects the actual configuration.
Strict confidence budgets below one instead prove existence of suitable
configurations. No claim about an unrestricted infinite collection is added.

The finite controls use the same three-state empirical readouts at each
time. Each configuration fails at one of three times, so agreement at most
times coexists with no configuration agreeing at every time. Changing the
initial law separately for each time can make each reported failure zero
while the joint failure under the common law is one. Empty time collections
are excluded from the substantive domain. These three boundaries bring the
DGZ fidelity matrix to 29.
