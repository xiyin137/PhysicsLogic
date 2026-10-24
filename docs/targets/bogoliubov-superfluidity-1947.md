# Bogoliubov 1947 Formalization Target

## Primary Source

N. Bogolubov, *On the Theory of Superfluidity*, Journal of Physics USSR
**11** (1947), 23-32.

The original English journal scan and searchable extracted text are archived
under
`references/paradigm/condensed-matter/bogoliubov-superfluidity-1947/`.
The scan, rather than a later textbook reconstruction, fixes the source map.

## Formalization Boundary

The Lean file parses the physical logic of the paper. It does not prove the
operator algebra, solve the linear equations, evaluate the depletion
integral, or solve the two-body Schrodinger problem. Those pieces enter as
explicit proposition-valued calculation contracts. Lean checks which setup
and established predecessor results each contract consumes and exactly which
physical conclusions it supplies.

## Required Routes

1. **Microscopic setup** (p. 24, equation (1)): identical bosons, the exact
   kinetic-plus-pair-potential Hamiltonian and second-quantized equation,
   bosonic commutation rules, momentum basis, fixed-density thermodynamic
   limit, condensate rest frame, macroscopic zero-momentum occupation, weak
   interaction, and weak excitation.
2. **Interaction stability** (pp. 25-26, equations (6)-(9)): positivity of the
   zero-momentum Fourier transform, reality of the selected spectrum,
   instability for the opposite sign at long wavelength, restriction to the
   stable interaction class, and equivalence with the stated thermodynamic
   stability condition.
3. **Linearized dynamics** (pp. 24-26, equations (2)-(6)): condensate and
   fluctuation split, c-number treatment of the macroscopically occupied
   mode, omission of second and higher fluctuation powers, retained linear
   equations, and the collective positive spectrum formula, retaining
   equation (6 prime) as
   `E(f) = sqrt(2 T(f) (N0/V) v(f) + T(f)^2)`
   together with `T(f) = |f|^2 / (2m)`, positive mass/density domain, and
   nonnegative radicand.
4. **Canonical diagonalization** (pp. 26-28, equations (10)-(16)): the linear
   canonical transformation, preservation of bosonic commutation relations,
   diagonal retained Hamiltonian, ground-state plus independent-excitation
   energy, Bose quasiparticles, and noninteraction only within the truncation.
5. **Spectral asymptotics** (p. 26, equations (8)-(9), and p. 29): linear
   sound spectrum at low momentum, molecular kinetic energy at high momentum,
   continuity between the limits, collective rather than molecular identity,
   the phonon limit, and absence of a separate phonon-roton species split.
6. **Equilibrium threshold** (pp. 28-29, equations (17)-(18)): equality of
   molecular and quasiparticle total momentum, momentum conservation,
   nonconservation of quasiparticle number, residual equilibration,
   equilibrium occupations, their positivity condition, and the strictly
   positive minimum of energy per momentum.
7. **Frictionless relative motion** (p. 29): condensate and quasiparticle-gas
   rest-frame exchange, subthreshold moving-frame positivity, forbidden
   selected excitation creation and momentum transfer, stationary force-free
   relative motion, and the selected frictionless-motion interpretation.
8. **Molecular momentum distribution** (pp. 29-30, equations (19)-(28)):
   normalization, comparison of molecular and quasiparticle expectation
   values, inverse-transformation formula, condensate delta weight,
   continuous nonzero-momentum component, and zero-temperature depletion.
9. **Approximation scope** (p. 30, equation (29)): small depletion,
   weak-coupling inequalities, low finite temperature, weak excitation, and
   exclusion of hard short-range repulsion from the original approximation.
10. **Exact pair-scattering extension** (pp. 30-31, equations (30)-(34)):
    identification of the Born kernel, the exact zero-density two-body
    Schrodinger problem and boundary condition, the proposed replacement,
    finite-radius dilute-gas spectrum, leading free energy, virial pressure,
    and recovered thermodynamic-stability equivalence.
11. **Hard-core and attraction assessment** (pp. 31-32): hard-sphere model,
    positive hard-core contribution, weak attractive correction, lowering of
    the effective interaction, and the distinct encouraging and hindering
    effects of repulsion and attraction.
12. **Real-liquid scope** (p. 32): retain the proposed continuation and its
    dependence on semi-phenomenological free energies of slightly
    nonequilibrium states; explicitly do not record it as an exact microscopic
    derivation.
13. **Complete scoped result**: assemble the motion, approximation,
    force-assessment, and real-liquid leaves while retaining all inherited
    routes and qualifications.

## Exact Dependency Graph

The certified predecessor graph is:

`microscopic setup -> interaction stability -> linearized dynamics ->`
`canonical diagonalization -> spectral asymptotics -> equilibrium threshold`.

The threshold then branches to frictionless motion and molecular momentum
distribution. Distribution feeds approximation scope. Interaction stability
and approximation scope jointly feed the exact pair-scattering extension.
That extension branches to the hard-core/attraction assessment and the
qualified real-liquid scope. The complete result consumes the four terminal
branches.

Every implication-shaped calculation is introduced without premises. A
separate result step applies it to certified predecessor output. This keeps an
imported calculation from masquerading as a conclusion of its antecedent.
Coverage follows the same boundary: every non-root result step reconstructs
the exact declared predecessor and local calculation atoms from `ClaimsHold`
before applying its paper-local theorem. Route certificates establish only
that predecessor routes are available; they are not mined for conclusions.
The complete route uses one checked four-premise map, and exhaustive coverage
starts from the microscopic setup plus the eleven local calculation or
assessment inputs rather than assuming completed route certificates.

## Logical Cautions

- The exact many-body Hamiltonian is a starting point; the spectrum is
  obtained only after a controlled weak-excitation truncation.
- Positivity of the interaction transform does not itself perform the
  linearization or canonical diagonalization.
- Linearized dynamics does not itself supply a canonical transformation, and
  diagonalization does not itself supply the two spectral limits.
- A named spectrum-formula predicate does not count as equation (6 prime):
  `PrintedCollectiveSpectrumFormulaAt` must retain the molecular kinetic
  term, condensate number density, Fourier interaction, radicand, and
  positive square-root energy for every nonnegative momentum magnitude.
- Positive quasiparticle energy does not imply conservation of quasiparticle
  number.
- A calculated threshold does not by itself establish frictionless relative
  motion or the molecular depletion distribution.
- A condensate-plus-continuum distribution does not by itself show that
  depletion is small enough for the approximation.
- The original weak-potential approximation excludes hard short-range
  repulsion. The later exact pair-scattering replacement is a distinct route.
- An exact zero-density two-body scattering input is not an exact derivation
  of a real liquid.
- The selected quasiparticle channel does not exclude every possible
  dissipative mechanism.
- The paper's continuous quasiparticle branch does not contain Landau's
  separate roton species.

## Shared Extraction

Together with Landau 1941, only the equilibrium threshold and selected
relative-motion chain earns
`Framework/SubthresholdExcitationStability.lean`.

The exact Hamiltonian, weak-coupling truncation, Bogoliubov transformation,
quasiparticle statistics, occupation distribution, molecular depletion,
two-body scattering replacement, hard-core model, attraction correction, and
semi-phenomenological real-liquid scope remain paper-local. The expanded
formalization does not widen the shared component.

The adapter retains the collective quasiparticle gas as selected excitation
content, ties it to the calculated spectrum, and projects only the completed
threshold and motion relations. Theory/model/world grounding remains
independent of the positive threshold and stability outputs. It consumes the
exact selected model and `SelectedQuasiparticleSubthresholdSetup`: a realized
collective spectrum plus actual condensate-quasiparticle-gas motion below the
selected threshold. Explicit conditional transfer bridges then connect that
inhabited model to theory and world.

The source-facing
`bogoliubov_source_inputs_make_shared_subthreshold_route_applicable` theorem
begins from the microscopic setup and the six successive paper-local
calculations for interaction stability, linearization, diagonalization,
spectral asymptotics, equilibrium threshold, and frictionless motion. It
executes that full source chain to construct the shared route, accepts no
`EstablishedFrictionlessMotion` or terminal shared stability endpoint, and
does not import the sibling molecular-distribution/depletion branch or any
later real-liquid extension. The ordinary structural theorem consumes that
route. The stronger
`weak_gas_diagonalization_realizes_source_structural_frictionless_motion_explanation`
also proves `bogoliubovSubthresholdExcitationDerivationObtains` for the typed
microscopic weak-gas diagonalization and equilibrium-threshold derivation.
Thus the common endpoint does not erase Bogoliubov's source route. The
terminal-motion and ordinary source adapters remain compatibility paths.

## Acceptance

- All 24 source atoms have proposition-valued paper-local semantics.
- All 13 routes have compile-checked semantic certificates, and the exhaustive
  theorem covers every route constructor.
- The exact predecessor graph and every result-step premise are audited.
- Controlled approximation, paper derivation, interpretive inference, author
  expectation, and open validity scope remain distinct.
- Countermodels block every major shortcut between neighboring physical
  stages, selected-channel-to-universal stability, and
  pair-scattering-to-exact-real-liquid inference. Their finite readouts
  retain positive weak-gas and condensate domains, independent interaction,
  linearization, diagonalization, and asymptotic residuals, positive
  quasiparticle energy with nonconserved number, a positive nonzero-momentum
  spectrum radicand with an incorrect square-root energy, equilibrium
  occupation and condensate-continuum counts, finite depletion, selected and
  other dissipation, and separate pair, binary-collision, hard-core, and
  real-liquid residuals. No constant proposition or assumed countermodel
  conclusion substitutes for these data.
- `linearized_dynamics_retains_printed_collective_spectrum_formula` exposes
  equation (6 prime) from the exact selected stability result and
  linearization contract, while
  `named_linearized_dynamics_does_not_supply_printed_collective_spectrum`
  retains the kinetic and positive-radicand data but blocks them from
  supplying the square-root spectrum formula.
- The existing shared adapter retains exact selected semantics and does not
  acquire paper-local microscopic or extension claims.
- The source-facing Bogoliubov adapter executes every microscopic-to-motion
  stage directly and realizes the structural explanation without a terminal
  paper or shared endpoint.
- The provenance-sensitive adapter additionally establishes Bogoliubov's
  typed derivation relation; the framework countermodel proves that a complete
  common route and ordinary explanation cannot reconstruct it.
- The shared established result is output-led, and setup-bounded grounding
  cannot manufacture the omitted threshold or no-dissipation conclusions.
- Source, policy, focused build, full build, formal-logic, HTML, and axiom
  audits pass.
