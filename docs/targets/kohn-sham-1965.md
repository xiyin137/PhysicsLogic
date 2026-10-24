# Kohn-Sham 1965

## Primary Source

- W. Kohn and L. J. Sham, *Self-Consistent Equations Including Exchange and
  Correlation Effects*, Physical Review 140 (1965), A1133-A1138.
- `references/paradigm/condensed-matter/kohn-sham-1965/` contains the original
  APS article, provenance, metadata, and checksum.

The formalization follows the original six-page paper, including its
appendices and note added in proof, rather than a later textbook account.

## Target

Parse the paper's principal logical routes:

1. import the exact Hohenberg-Kohn ground-density variational principle;
2. decompose the universal functional into noninteracting kinetic and
   exchange-correlation terms;
3. introduce the local exchange-correlation approximation and derive the
   effective potential, one-electron equations, occupied-orbital density, and
   total-energy formula;
4. derive the exchange-only factor `2/3` relative to Slater's potential;
5. preserve the distinct slow-variation and high-density accuracy claims,
   together with the finite-surface and large-gap limitations;
6. formalize the alternative exact-exchange, local-correlation route and its
   different surface assessment;
7. formalize the finite-temperature occupation and low-temperature
   specific-heat route;
8. formalize the weak-field spin-response and susceptibility route;
9. formalize the rapid-density-oscillation correction while retaining the
   unavailable beyond-RPA kernel as an open obligation, including equation
   (A2.2)'s one-half-weighted double integral of the exchange-correlation
   kernel times the squared two-point density difference and the explicit
   correction to the second term of Hohenberg-Kohn equation (83);
10. formalize the note-added-in-proof exact one-particle formulation while
    keeping the absence of an explicit exact exchange-correlation potential
    formula visible.

## Logical Cautions

- The Hohenberg-Kohn principle is an imported exact result, not re-proved in
  this paper.
- The local exchange-correlation formula is an approximation. Stationarity of
  that approximate functional does not establish minimization of the exact
  functional.
- Density reconstruction from occupied orbitals does not itself establish
  the orbital differential equations.
- Accuracy in the slow-variation and high-density limits does not imply
  global accuracy.
- Slow variation and high density are separate limiting cases; neither branch
  is required in order to obtain the other branch's controlled conclusion.
- The finite-temperature extension imports the finite-temperature
  density-functional foundation.
- The rapid-oscillation energy correction is first order only under the
  paper's small-density-modification condition.
- A named rapid-oscillation kernel correction does not supply equation
  (A2.2)'s squared-density-difference formula, and that formula is not
  identified with the erroneous product of half-displacement differences
  printed in Hohenberg-Kohn equation (83).
- An exact functional can yield a formally exact one-particle system without
  supplying an explicit usable formula for its effective potential.
- A known explicit potential formula is not a premise of the exact orbital
  route. Its derivative, representation, and analytic conditions are. The
  author's availability statement is retained separately, not proved as a
  mathematical nonexistence result.
- A normalized orbital need not be an eigenstate, and normalized occupied
  slots need not be orthogonal. Complex norm-squares, including spin, define
  the density; literal complex squares do not.
- Fixed-number Euler variations determine a potential only up to an additive
  constant. Eigenvalues shift by the same constant.
- Stationarity need not be a ground minimum. A correct ground-state update
  need not be self-consistent; repeated correct updates need not converge.
- Density equality alone does not fix the kinetic energy of arbitrary
  determinants. Selected-reference identifications must remain explicit.
- The actual finite quantum countermodels supplement retained gradient,
  density, surface-error, kernel, and density-modification controls. They are
  not claimed to solve the original continuum Coulomb problem.

## Lean Semantics

`PhysicsLogic/Papers/KohnSham1965.lean` keeps the ground-state, thermal, spin,
and rapid-oscillation vocabularies paper-local. The finite-N ground branch
uses actual complex spin orbitals, second derivatives on `R^3`, weak kinetic
domains, norm and overlap integrals, Coulomb integrals, and density functional
variations. The ground reference is orthonormal and lowest occupied, with
its density and kinetic-energy identification stated separately.

Actual derivatives of external, Hartree, kinetic, and correction terms,
reference Euler equations, integrability, and constrained-variation
separation are lower mathematical inputs. Constrained stationarity then
derives the potential gauge and local orbital equations. Positive electron
number and integral normalization are derived, as are the local and exact
total-energy formulas. No local/exact orbital or total-energy conclusion is
stored in the lower calculation package. Exact stationarity follows from
the imported minimum and differentiability through a density-domain bridge.

Nonlocal exchange is an actual complex density-matrix operator with a
negative Coulomb kernel and an exchange energy with factor `-1/2`. The
nonlocal approximate functional is distinct from exact `G`. Its own
selected family and density, orbital variational correspondence,
kinetic/exchange identifications, and Fock contraction remain explicit. The
nonlocal energy formula is derived from these lower inputs and actual
Hamiltonian expectations. Uniform-gas, response, asymptotic, and extension
calculations retain their separately qualified hypotheses.

Both orbital routes retain actual local-functional domain conditions, with
exchange-correlation or correlation as appropriate. External, Hartree, and
local correction energies must be integrable at the selected density and
along every admitted variation near zero; the scalar potential derivative
must actually exist. Nonlocal occupied-orbital Fock actions and the two
exchange-energy integrals are separately integrable. Totalized Lean values
are not a substitute for these analytic existence conditions.

The independent consumer in
`tests/consumer/PhysicsLogicConsumer/CondensedMatter.lean` proves an actual
three-site constrained density minimum and calls four public framework
results without importing paper modules or production controls. It tests
real reuse rather than counting an import. Twenty-seven fidelity boundaries
include physical phase/orthogonality/kinetic/stationarity controls and an
actual repulsive Hartree ground-update cycle with no density limit.

The thermal branch uses the public `FiniteCanonicalData` API with the
grand-energy generator `(epsilon - mu) n`, `n` in `{0,1}`. Probabilities,
occupation entropy, number variance, and the grand free-energy identity are
computed. A product probability law has the actual independent Gibbs
marginals. The complex orbital spectrum is countable, orthonormal and
complete under explicit weak-domain and summability inputs. The integrated
density is the sum of occupations, not the number of available modes.

Actual unrestricted density variations retain the chemical-number term.
The resulting potential difference is fixed by `mu - mu_ref`; energy and
chemical potential shift together. Exact Mermin minimization uses its own
density and internal functional, separately from approximate stationarity.
The thermal solution is derived from lower component variations and
reference physics, not projected from an assumed solution.

Caloric data come from the same density-dependent functionals. The actual
partial-temperature entropy is distinguished from the total Helmholtz
slope until fixed mean number removes chemical work. The literal printed
plus signs in (3.13) and (3.15) are separate propositions: differentiating
`G = G_s + F_xc` and `f_xc = f - f_0` gives the opposite intermediate signs,
which cancel in the printed final coefficient. This is a consistency audit,
not an asserted author-approved erratum. The actual energy-count measure,
DOS normalization, component remainders, differentiability, and derivative
error bounds enter the controlled entropy and heat-capacity results.

Eight thermal boundaries test finite mode count, mean versus sharp number,
equal density with unequal ensemble entropy, zero-temperature substitution,
chemical work, both printed signs, and entropy-versus-heat asymptotics. An
independent three-mode consumer computes a grand mean number one and
variance `2/3`; conditioning on exactly one particle recovers the canonical
sector. Seven elaborated API uses cover normalization, means and entropy.

The rapid-oscillation framework now retains the density readout, two-point
exchange-correlation kernel, and double spatial integral. Its
`ExchangeCorrelationKernelCorrectionFormula` states the factor-one-half
kernel integral with `(n(r) - n(r'))^2`, and
`CorrectedExchangeCorrelationEquation` conjoins that formula with the
corrected local exchange-correlation energy equation. The checked projection
`corrected_exchange_correlation_equation_retains_a2_two_kernel_formula`
exposes this content directly. This follows the A1138 correction to
Hohenberg-Kohn equation (83), without retroactively changing the formula
printed in the 1964 paper.

The exact ground-density premise realizes
`PhysicsLogic.Framework.DensityFunctionalContext`. This is the narrow shared
technical component derived by Hohenberg-Kohn 1964 and explicitly reused by
Kohn-Sham 1965: exact energy attainment and minimization over the declared
fixed-particle-number density domain, with the correct selected density
explicitly retained as admissible in that domain. Orbitals, exchange-correlation
functionals, local-density approximation, temperature, spin, and response
corrections remain paper-local.
The paper adapter explicitly constructs the shared context at the selected
interacting state, external potential, and particle number. It uses that
context's exact named `selectedModel` and proves its
`SelectedGroundDensitySemanticsAt` certificate before any orbital or
local-density machinery is introduced. It instantiates the imported
Hohenberg-Kohn foundation as a selected `VariationalCalculationAt`, then
constructs `GroundDensityVariationalRouteApplicableAt` from exact semantics,
the selected ground-state and selected-density-admissibility setup, and that
calculation. Thus the imported
implication cannot realize the shared result vacuously in the absence of a
selected exact ground state.
The same A1133 equation (2.1) inputs directly realize
`DirectStructuralGroundDensityVariationalExplanationAt`. The selected
state-potential-density-number constraint necessitates both exact attainment
and fixed-number minimization before the local exchange-correlation or orbital
routes begin. This source-facing theorem calls the applicable route directly;
it does not use the later established or nonvacuous endpoint as a premise.
The source-sensitive theorem uses the distinct typed token
`importedHohenbergKohnVariationalFoundation`. Its interpretation contains the
selected interacting setup and the explicit
`HohenbergKohnVariationalFoundation` premise. It does not claim that Kohn and
Sham independently derived the minimum. The shared finite converse guarantees
that a complete ordinary route and identical minimum cannot be relabeled as
this imported provenance without the imported source premise itself.
The established result is exact selected semantics together with
`NonvacuousGroundDensityVariationalAt`, where the selected admissible
density attains and minimizes the exact functional directly at one model.
The framework's route-shaped finite witness and exhaustive direct mutations
make all four selected indices and seven retained semantic families matter to
that proposition itself. The complete calculation route is recoverable from
these outputs, but is not stored in the meaning of the result.
The paper uses its actual `GroundStateFramework` as the theory object and a
structured interacting ground system as the represented world. The imported
Hohenberg-Kohn foundation establishes the exact model-level energy and scoped
minimum. A separate paper-local interpretation and
`TheoryModelGroundingAt` theorem prove the theory/model and model/world
bridges; only then are they combined into
`TheoryModelGroundedGroundDensityVariationalAt`. No local-density or orbital
approximation is used in this grounding theorem. Its paper-local
`SharedGroundDensityGroundingSetup` contains only the interacting ground-state,
fixed-particle-number, and selected-density representability premises. It maps
to `SelectedGroundDensitySetupAt`, so grounding cannot succeed with a false
physical setup and does not presuppose energy attainment or minimization.
The proof-free shared model retains the selected state, potential, derived
density, particle number, density and particle-number maps, ground-state and
admissible-density predicates, and all three route-used energy functions. A
candidate with changed indices cannot define a new selection, and the same
fixed context parameterizes the paper interpretation and grounding route.
The shared claim language separately retains exact selected semantics, the
selected exact ground-state setup, imported variational calculation, route
applicability, physical-energy attainment, scoped minimum, combined
variational principle, and established route. The paper adapter transfers all
eight claims to both the 1965 theory and represented interacting ground
system.

Kohn-Sham does not independently rederive Hohenberg-Kohn's nondegenerate
density-determination theorem. Consequently that stronger adapter remains in
the 1964 paper-local formalization and is not a constructor of the shared
density-functional component.

Equation (2.2), the exact universal decomposition, belongs to the imported
exact-foundation branch before the local approximation is chosen. The
Hartree-Fock-like exact-exchange/local-correlation equations and the
note-added-in-proof exact formulation reuse that exact input directly; neither
route consumes the completed local-density approximation merely because it
uses an occupied-orbital convention.

`SourceMap.lean` records sixty-nine claims in eight separately qualified routes with original page
anchors. Named audits lock the exact predecessor graph and the local,
accuracy/nonlocal, independent-extension, and formal-exact premise lists.
`Coverage.lean` interprets every source atom and proves semantic certificates
for every route. Every derived claim is rebuilt from its checked premise map
through `atomOfPremise`; no route-output extraction or ignored-premise helper
supplies a conclusion. The exhaustive theorem constructs all eight route
certificates from raw ground-state, thermal, spin, and rapid-oscillation
inputs.

## Non-Goals

- proving the Hohenberg-Kohn theorem;
- proving all continuum existence, representability, and functional-analytic
  calculation inputs;
- constructing the exact exchange-correlation functional;
- proving uniform-electron-gas formulas or response kernels;
- proving quantitative accuracy for particular atoms, molecules, or solids.

## Remaining Depth

Continuum representability, existence of the complete summable spectral
reference, integral and functional calculus, and controlled DOS estimates
remain analytic inputs. The product occupation law and mode entropy sum do
not claim a full unbounded-operator/Fock-space entropy construction. A finite
discrete reference is not automatically the bulk low-temperature limit.
Spin, gradient-accuracy, and rapid-oscillation routes still need deeper
realizations and independent source-convention review. The exact-exchange
thermal alternative mentioned but not developed in section III is not
supplied. A general SCF convergence theorem requires additional hypotheses;
the checked Hartree cycle rules out inferring it from correct ground updates.

## Acceptance

- The original APS paper is archived and source-audited.
- Exact, approximate, deferred, expected, and open-obligation claims remain
  distinct.
- Every route terminates in substantive Lean theorems and has an exhaustive
  semantic certificate.
- Every result step applies only its checked premise map, and exhaustive
  coverage starts from raw paper-local inputs rather than assumed route
  certificates.
- The local and nonlocal self-consistent routes consume the exact
  ground-density foundation explicitly.
- Ground-state density uses actual complex spin norm-squares. Orthogonality,
  weak kinetic domains, positive number, lowest occupation, and selected
  noninteracting kinetic identification are explicit and route-used.
- Local energy domains, genuine scalar derivatives, and nonlocal Fock
  integrability are retained in the selected solution. Removing those
  conditions is a tested source mutation, not a harmless algebraic change.
- Local and exact orbital equations follow from actual constrained density
  variations and a noninteracting reference up to a constant potential gauge.
  Energy formulas follow from the same normalized orbitals and integrability.
- The nonlocal Fock contraction preserves its factor of two, selected
  kinetic/exchange identifications, approximate correlation, and separate
  density; the resulting energy formula subtracts both Hartree and exchange.
- Formal exactness uses a derivative of `G - T_s` on the same admitted domain
  and does not assume a known explicit formula or a completed local route.
- Actual finite quantum countermodels distinguish normalization,
  orthogonality, eigenstates, stationarity, minima, self-consistency,
  convergence, and total energy. Their physical scope is stated explicitly.
- An independent quantum consumer proves its own density minimum and uses
  the public framework in elaborated proofs without paper imports.
- Thermal occupations are actual Gibbs probabilities; the complete spectral
  reference has complex orbitals, weak domains, summability, and mean-number
  calibration, with no identification of mode count and particle number.
- Grand stationarity, fixed-number thermodynamics, literal printed signs,
  and controlled differentiated low-temperature estimates remain distinct.
  No completed thermal solution or heat formula is stored as a calculation.
- Independent grand and canonical ensembles have computed probabilities,
  conditioning, entropy, and number fluctuations through public API reuse.
- The slowly-varying and high-density accuracy conclusions are derived by
  separate theorems and separate source-map dependencies; neither branch
  inherits the other branch's regime or calculation premise.
- The exact universal decomposition is retained upstream of the local
  approximation, and the nonlocal and formal-exact alternatives do not inherit
  the completed local route.
- The shared density-functional module is realized by both 1964 and 1965
  paper-local semantics without absorbing later paper-specific machinery.
- The imported exact route fixes the selected interacting state, external
  potential, and particle number before constructing `selectedModel`; every
  retained-field mutation fails that context's exact semantics.
- The imported Hohenberg-Kohn foundation explicitly retains admissibility of
  the correct density and derives the direct nonvacuous variational route.
- Equation (2.1)'s imported exact inputs directly realize the typed structural
  explanation of ground-energy attainment and fixed-number minimization,
  without importing the later orbital approximation into that explanation.
- Every retained shared density-functional claim, not only the final energy
  and minimum outputs, is transferred through explicit theory/model and
  model/world bridges.
- Equation (A2.2) retains its factor-one-half double integral, the
  exchange-correlation kernel, and squared two-point density difference; a
  checked countermodel keeps nonzero kernel and density contrast while
  falsifying the formula. A separate countermodel keeps a supplied correction
  while explicitly violating the small-density-change condition and the
  first-order energy equality.
- Countermodels use value-level source-shaped witnesses. No Kohn-Sham
  countermodel predicate may be defined as constant `True` or `False`, and no
  regime truth table may replace the gradient, density, surface-error,
  functional-derivative, kernel, or correction data.
- All source, policy, build, formal-logic, and axiom audits pass.
