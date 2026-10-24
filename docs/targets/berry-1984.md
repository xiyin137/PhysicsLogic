# Berry 1984 Formalization Target

## Primary Source

M. V. Berry, *Quantal Phase Factors Accompanying Adiabatic Changes*,
*Proceedings of the Royal Society of London A* **392** (1984), 45-57.

The original author-hosted scan is archived as:

- `references/paradigm/quantum-mechanics/berry-1984/berry-1984.pdf`
- DOI `10.1098/rspa.1984.0023`
- SHA-256
  `297596e8eccfa2a36bdb2792f1cb1cea6ddfc68516582865b73af144e5fe0b80`

No author TeX is known. Source anchors use original journal pagination.

## Required Formal Content

`PhysicsLogic/Papers/Berry1984.lean` must distinguish and connect:

1. a parameter-dependent Hamiltonian, discrete instantaneous spectrum,
   selected eigenstate, and closed parameter circuit;
2. nondegeneracy along the circuit and transport slow enough for the
   adiabatic approximation;
3. return to the initial eigenray rather than literal equality of state
   vectors;
4. separate dynamical and circuit-dependent geometrical phase factors;
5. interference as the bridge from the phase factor to observability;
6. the connection line integral and its dependence on local phase convention;
7. the off-diagonal spectral formula, Stokes transformation, and
   gauge-invariant curvature flux;
8. surface independence away from degeneracies and the higher-dimensional
   phase two-form;
9. the line-bundle holonomy interpretation reported in the paper;
10. the near-degeneracy two-level linear Hermitian reduction;
11. codimension three for generic Hermitian degeneracies and codimension two
    for real symmetric ones;
12. the half-monopole curvature, solid-angle phase, and real-wavefunction
    sign rule;
13. the arbitrary-spin magnetic-field calculation;
14. the dependence on spin projection rather than total spin, including
    both fermionic and bosonic predictions;
15. the split-beam interference proposal and cancellation of dynamical phase;
16. the transported-box construction of the Aharonov-Bohm phase;
17. level and once-winding-circuit independence of that phase;
18. the paper's explicit statement that the box construction need not be
    adiabatic and uses single-valued wavefunctions;
19. nontrivial isospectral examples and the fact that close level approach
    is not necessary;
20. the qualification that degeneracies organize but do not completely
    determine geometrical phase, and the extension to Hermitian wave
    eigenproblems outside quantum mechanics.

## Shared-Layer Decision

### Canonical Operator And Eigenframe Realization

`Berry1984/TwoLevelGeometry.lean` reconstructs the canonical reduced model
from original journal pp. 46-50, equations (2), (6), and (10)-(19). Its radius
is computed as `sqrt(X^2+Y^2+Z^2)`, not supplied independently. The actual
complex Hamiltonian is Hermitian, with complementary nonzero Hermitian
projectors `P+ = I/2 + H/R` and `P- = I-P+`, each idempotent and trace one.
Their matrix eigenvalue equations give the two energies `+R/2` and `-R/2`.

The Hamiltonian derivatives are Lean `deriv` values of those same entries.
The off-diagonal spectral numerator is the antisymmetric trace of
`P+ (d_i H) P- (d_j H)`. Its evaluated curvature is `R/(2R^3)`; reversing
the spectral branch reverses the actual numerator. This calculation uses
positive computed radius and does not treat the degenerate point as a
regular eigenlevel. The selected paper result binds this operator geometry
to the existing coordinates, matrix entries, energies, and curvature readout.

The canonical real circuit is `(sin(2a),0,cos(2a))`, for `0 <= a <= pi`.
Its normalized eigenvector `(cos(a),sin(a))` has zero local connection but
returns with the opposite sign. The periodic complex frame
`(cos(a)+i sin(a)) (cos(a),sin(a))` is a normalized eigenstate of the same
Hamiltonian and represents the same ray; its connection is `-1` and its
closed-frame phase integral gives `-1`. This does not construct a globally
single-valued eigenvector on all punctured parameter space.

The twelve independent fidelity boundaries now include actual eigenray return
without eigenvector return, a zero nonperiodic local connection without a
trivial periodic-frame phase, and a trace-one matrix at degeneracy that is
not an idempotent spectral projector. The general-system two-level
approximation, physical adiabatic evolution, and arbitrary-surface
integration remain separate inputs, not consequences of these diagnostics.

The independent off-axis client uses `(X,Y,Z)=(3,4,12)`, radius `13`, and
eigenvector `(25,3+4i)` with squared norm `650`. It verifies the actual
matrix eigenvalue `13/2` and curvature `(3,4,12)/4394` without production
countermodel witnesses. It is a new concrete client, not a held-out paper.

### Operator Inputs Before Formula Outputs

The main degeneracy calculation no longer supplies equations (13) and (17)
as a completed numerical package. Its selected readout instead supplies the
canonical matrix entries, a positive radius computed from the coordinates,
the actual branch eigenvalue equations, and the spectral trace readouts with
the denominator `(E+ - E-)^2` from equation (11).

Trace-one spectral projectors identify each branch energy. The resulting
energy gap equals the computed radius. An actually nonzero coordinate,
derived from positive radius, then identifies each radial curvature
coefficient. This yields equations (13) and (17) before the source route
assembles the printed formula package. General physical reduction and the
phase-integration/sign inputs in equations (18)-(19) remain separate.

One countermodel retains the canonical Hamiltonian and both spectral values
while swapping their projector assignments. Another retains the actual
branch eigenvalue equations but doubles the curvature readout coefficient.
They reject, respectively, branch identification from an unordered spectrum
and curvature identification from the spectrum alone.

The independent off-axis readout obtains its curvature coefficients from
the actual upper/lower spectral traces, divided by its nonzero X coordinate.
Its operator-input proof recovers the coefficients `+1/4394` and `-1/4394`
through the public deduction, without supplying these final coefficient
values as record fields. Its phase values are explicit test inputs, not an
independent surface-integration or physical-adiabaticity result.

### Existing Shared Interfaces

Berry 1984 and Hannay 1985 independently demonstrate the narrow shared
`PhysicsLogic.Framework.AdiabaticHolonomy` pattern:

- a parameter-dependent family and a closed slow cycle;
- instantaneous eigenvector representatives, their phase-convention
  redundancy relation, and convention-indexed curvature values;
- a cycle-dependent invariant obtained from connection or curvature data;
- a separate bridge from the invariant to a paper-specific observable.

Quantum eigenstates, dynamical phase, spectral denominators, two-level
degeneracies, spin, flux lines, and interference remain paper-local.

The shared proof-free model retains eight selected indices, the three maps of
the representation context, and all eleven relation families used by the
route. The shared context owns those eight selected indices. Berry names the
exact model and proves by definitional equality that its
twenty-two semantic components are retained before route assembly.
The established shared route must also project to
`NonvacuousAdiabaticHolonomyAt`, so the slow closed circuit, selected
representative, both invariant routes, orbit condition, duration independence,
interference significance, and physical curvature value hold directly at one
Berry model rather than only through implication-valued route contracts.

The ordinary raw-input adapter
`berry_holonomy_route_realizes_structural_adiabatic_holonomy_explanation`
derives `DirectStructuralAdiabaticHolonomyExplanationAt` from the adiabatic
setup/evolution, spanning-surface setup, spectral-curvature calculation, and
separate interference bridge. The stronger source-sensitive adapter records
the same pp. 45-48 derivation in
`BerryAdiabaticHolonomyDerivationObtains`; it stores neither
`AdiabaticCycleResult` nor `CurvatureResult`. From that source relation,
`berry_holonomy_source_derivation_realizes_source_structural_adiabatic_holonomy_explanation`
derives `DirectSourceStructuralAdiabaticHolonomyExplanationAt` without
consuming an established or nonvacuous endpoint. The explained phenomenon
retains the selected geometrical phase, spectral curvature, and interference
significance, while the quantum spectral derivation remains Berry-local.

Berry's transported-box route and Aharonov-Bohm 1959 independently also earn
the narrower `PhysicsLogic.Framework.FieldFreeMagneticInterference` route.
Both use coherent alternatives in a region excluding magnetic-field support,
a closed circuit around that support, a gauge-invariant circulation phase,
and a separate interference readout. Berry's route remains distinct from his
adiabatic theorem: the paper explicitly states that the exact transported-box
construction need not be adiabatic.

For this route Berry constructs a named twenty-nine-component model: twelve
selected objects and all seventeen relation families used by setup,
circulation, recombination, and interpretation. Exact retention is certified
before route assembly. A named adapter maps the paper's transported-box setup
to the shared selected field-free setup and is reused by both route assembly
and grounding. Its grounding in quantum spectral theory and the selected
interferometric system therefore requires the physical box setup but consumes
no phase calculation, readout calculation, interpretation bridge, or completed
result. The established proposition records the realized setup and outputs;
its implication-valued route is reconstructed by checked projections.

The source-anchored transported-box adapter from original journal pp. 52-54
also proves `NonvacuousFieldFreeMagneticInterferenceAt` from the established
route plus explicit distinct-path and selected gauge-equivalence witnesses.
Thus the genuinely different transported/reference paths, excluded flux line,
loop phase, interference readout, and flux dependence hold together at one
model; the universal gauge-invariance statement cannot pass through an empty
gauge orbit.

Berry's field-free route now has its own typed source token,
`transportedBoxDiracPhaseCircuit`. The raw relation contains the pp. 52-54
box and excluded-flux setup, exact Dirac-phase eigenstate and loop-phase
calculation, explicit single-valuedness and nonnecessity of adiabaticity,
reference-box observation bridge, and unequal-path and selected-gauge
witnesses. It contains no `AharonovBohmResult`, shared route, established
endpoint, or explanation. The adapter reconstructs route applicability from
that relation before proving the source-sensitive structural explanation.
The source token is distinct from both Berry's general adiabatic-cycle token
and Aharonov and Bohm's split-electron-beam token.

The transported-box route must additionally realize
`RepresentativeIndependentInterferometricFluxPhaseAt`. Its field-free box region,
excluded flux line, confined field, and enclosed flux define the selected
physical configuration represented by the selected gauge orbit of vector
potentials. The loop phase must be representative-independent, while box
recombination and phase- and flux-sensitive readouts remain separate
obligations. A generic countermodel must retain representative independence
without either readout. This projection neither imports Berry's adiabatic
curvature argument, asserts a performed box experiment, nor treats local
gauge representatives as distinct physical states.

Berry and Arovas-Schrieffer-Wilczek 1984 independently earn the weaker
`PhysicsLogic.Framework.AdiabaticCyclePhase` route. Berry maps the selected
family, parameter domain, circuit, level, and geometrical phase into the
shared model together with all nine relation families used by the route. A
definitional theorem proves exact retention of those fourteen context-owned
components, and direct mutations of any selected family, domain, circuit,
level, phase, or relation family violate the shared selected semantics.
Berry then proves a separate interpretation through quantum adiabatic
spectral theory and the selected interferometric quantum system. The grounding
theorem `berry_cycle_phase_model_inputs_establish_theory_model_grounding`
takes Berry's `AdiabaticCycleSetup` together with explicit paper-local
theory-use and world-representation propositions. The named
`berry_adiabatic_setup_realizes_shared_selected_cycle_phase_setup` theorem
maps that source-level setup to the exact shared setup before grounding. The
grounding body consumes no evolution calculation, phase output, route
applicability, or established phase. The combined route derives the
interpretation propositions from the
quantum-system, parameter-dependence, slow-traversal, prepared-eigenstate,
in-domain-cycle, and closed-cycle premises independently of the phase
calculation. It does not import the stronger curvature or representation
semantics from `AdiabaticHolonomy`.

The established Berry cycle route must additionally expose
`berry_adiabatic_route_exhibits_nonvacuous_shared_cycle_phase`, anchored to
pp. 45-47 and eqs. (1)-(6). It must delegate to the shared projection and
certify that parameter dependence, the slow closed circuit, sector
transport, return, additional geometrical phase, dynamical distinction, and
traversal-rate independence hold directly at Berry's selected model rather
than only as an implication-valued calculation.

The same pp. 45-47 route must expose
`berry_adiabatic_route_realizes_structural_cycle_phase_explanation`. The
shared typed constraint retains Berry's selected system, parameter domain,
circuit, level, and geometrical phase and is satisfied only by the complete
slow-cycle route. The distinct phase phenomenon retains the additional phase,
its dynamical distinction, and traversal-rate independence. This projection
does not consume Berry's later curvature, gauge-representation, interference,
or observability routes.

The same source range also earns a distinct provenance token,
`BerryAdiabaticCycleDerivation.instantaneousEigenstateTransportAndPhaseSeparation`.
The raw relation `BerryAdiabaticCycleDerivationObtains` requires exactly
Berry's `AdiabaticCycleSetup` and `AdiabaticEvolutionCalculation`.
`berry_adiabatic_inputs_make_shared_cycle_phase_route_applicable` constructs
the common route directly from those inputs, and
`berry_spectral_inputs_realize_source_structural_cycle_phase_explanation`
combines the raw source relation with that route. Neither theorem consumes an
established cycle-phase endpoint, and neither imports Berry's later curvature,
interference, spin, or transported-box results. The shared finite countermodel
shows that the completed common endpoint cannot reconstruct this Berry source
token.

The paper adapter separately proves the complete shared route-applicability
proposition from Berry's adiabatic, curvature, and interference inputs. The
named
`spectral_curvature_calculation_realizes_shared_representation_semantics`
theorem proves both curvature invariance under phase convention and the
single-orbit premise needed to derive a physical representative-independent
curvature value; the selected prepared eigenvector supplies the required
representative existence. The named
`interference_observability_realizes_shared_significance_bridge`
theorem exposes the paper-local interference interpretation before route
assembly. The final shared realization theorem consumes the complete
proposition. The output-led established result retains the realized
interference significance and reconstructs the implication-valued bridge from
that output rather than storing the bridge itself.
`berry_routes_exhibit_nonvacuous_shared_adiabatic_holonomy` must delegate to
the shared projection from the established Berry route.

The paper-local `toAdiabaticHolonomyInterpretation` further separates Berry's
selected spectral calculation from the quantum adiabatic spectral theory that
uses it and the interferometric quantum system it represents. The grounding
theorem
`berry_holonomy_model_inputs_establish_theory_model_grounding` takes the
paper-local adiabatic-cycle setup, theory-use, and world-representation
propositions explicitly and delegates to the shared setup-bounded grounding
constructor. Its body uses no evolution calculation, curvature calculation,
interference bridge, route applicability, established calculation, or interference
significance. The later combined theorem derives the interpretation inputs
from the paper's quantum-system, Hamiltonian-return, prepared-eigenstate,
in-domain-cycle, and closed-cycle premises while independently deriving the
technical route.
`established_berry_holonomy_realizes_every_shared_claim` exhaustively checks
the selected semantics, setup, calculation, significance bridge, route
applicability, physical significance, representative-independent curvature,
direct nonvacuous holonomy, and established-result claims.
`berry_routes_transfer_every_shared_holonomy_claim` then transfers each of
those nine claims to both theory and world from the complete grounded route.

At the paper-local route level, every nonempty result step reconstructs its
exact selected propositions from its checked `ClaimsHold` map before applying
the matching paper-local theorem. The curvature calculation consumes the
adiabatic result from its own declared premise list, and the degeneracy and
spin calculations consume the curvature result from theirs. Their local
surface, two-level, and spin setups contain only the new physical conditions
introduced at those stages. The final scope route likewise reconstructs all
five substantive outputs and the local scope assessment from its own declared
premises. Route certificates establish predecessor availability only; they are
not replayed as semantic atoms.

The curvature route also retains original p. 47 equations (6) and (9) as
`PrintedEquationsSixAndNinePhaseFormula`. The selected geometrical
phase has an explicit real value, the imported connection line integral has a
complex value, and the imported curvature surface integral has a real value:
Lean checks the equalities `gamma = i * lineIntegral` and
`gamma = -surfaceIntegral` without pretending to construct those
integrals. `retainPrintedPhaseFormula` exposes that formula only from
the exact adiabatic-result, curvature-setup, and curvature-calculation
premises, and the final curvature result consumes it.

The three downstream applications now retain their own selected value-level
formula packages rather than stopping at named monopole, spin-phase, and
flux-coupling predicates. `TwoLevelDegeneracyFormulaReadout` keeps journal
equation (12)'s four complex matrix entries, equation (13)'s radius and
energy pair, equation (17)'s opposite curvature-vector coefficients,
equation (18)'s two complex phase-factor equalities, and equation (19)'s
`-1`/`+1` real-circuit outputs. The phase-factor equations deliberately use
`Complex.exp`; they do not choose a real logarithm branch that Berry did not
choose.

`SpinFormulaReadout` keeps equation (21)'s `E_n(B)=k hbar B n`,
equation (26)'s `n/B^3` curvature coefficient, equation (27)'s
`exp(i gamma_n)=exp(-i n Omega)` phase factor, and equation (28)'s
`cos^2(n pi (1-cos theta))` split-beam contrast. The readout is tied to the
same selected magnetic-field circuit, projection, spin phase, curvature, and
experiment used by the route. `TransportedBoxFluxFormulaReadout` keeps
equation (30)'s circulation-flux equality, equation (34)'s
`-i q/hbar` connection coefficient, and both equalities in equation (35),
including `gamma=q Phi/hbar`; it is tied to the selected box, flux,
potential, and Aharonov-Bohm phase. The route graph exposes these packages as
`degeneracyFormula`, `spinFormula`, and `aharonovBohmFormula` only from the
exact setup/calculation inputs, and the corresponding result steps consume
them.

Every local setup and the final scope assessment is an independent source
hypothesis. The implication-valued adiabatic, curvature, degeneracy, spin, and
Aharonov-Bohm calculations, together with the interference, holonomy, and
observation bridges, are likewise supplied independently. Only the result
steps apply those contracts to the selected physical inputs and inherited
outputs recovered from `ClaimsHold`. The source-map audits pin the exact
predecessor graph, independent setup and contract boundaries, exact result
premise lists, and transitive predecessor consumption.

## Acceptance Criteria

- Every substantive claim and inference has an original-paper anchor.
- All six routes terminate in checked Lean theorems and have exhaustive
  semantic realization.
- The adiabatic approximation is visible rather than hidden in a citation.
- Gauge-dependent connection data is not identified with gauge-invariant
  curvature.
- The printed equations (6) and (9) are value equalities with the complex
  `i` factor and curvature-flux minus sign, retained from the exact
  curvature inputs rather than replaced by an opaque flux label; a reduced
  countermodel keeps the connection-line-integral phase and nonzero
  curvature flux while falsifying the surface-flux equality.
- The downstream two-level, spin, and transported-box routes retain the
  selected formulas from equations (12)-(13), (17)-(19), (21), (26)-(28),
  and (30), (34)-(35), with complex phase-factor equalities rather than
  unjustified real-angle branch choices.
- The downstream formula readouts are tied to the paper context's selected
  coordinates, matrix entries, energy branches, phase factors, spin data,
  fringe contrast, charge, flux, circulation, and connection coefficient.
- Checked consequences expose the two-level energy gap, opposite monopole
  coefficients, distinct real-circuit signs, zero-projection spin energy and
  curvature, and the equation-(30)-to-(35) flux-phase calculation; three
  finite countermodels keep the positive-domain Hermitian matrix, spin
  monopole/phase data, or nonzero transported-box flux and circulation-phase
  relation while falsifying the missing radius/energy, energy, or
  circulation-flux equality.
- Gauge invariance on a redundancy orbit is not identified with physical
  representative independence without the explicit single-orbit premise.
- The field-free flux projection keeps representative independence separate
  from its recombination and interference-readout obligations.
- The interference interpretation is exposed as the paper-local realization
  of the shared significance bridge.
- The complete shared adiabatic-holonomy route is exposed separately from the
  established shared conclusion.
- The established Berry route exposes the direct nonvacuous shared holonomy
  proposition.
- The selected calculation, containing quantum theory, and represented
  interferometric system are distinct, with exhaustive checked theory/world
  transfer for all nine shared claims.
- Exact selected-model membership and the inhabited slow-cycle setup are
  retained in theory membership and world representation. Model entailment is
  claim-specific, and checked converses show both that exact selection without
  setup cannot ground and that grounding does not supply the technical route.
- The weaker adiabatic-cycle phase route has its own checked
  theory/model/world grounding rather than borrowing the stronger holonomy
  interpretation.
- The weaker route exposes a named direct nonvacuity certificate delegated to
  `NonvacuousAdiabaticCyclePhaseAt` and anchored to the original pp. 45-47
  derivation.
- The same source-backed route exposes the typed structural explanation, and
  terminal phase predicates without the selected slow-cycle setup do not
  satisfy its constraint.
- The pp. 45-47 instantaneous-eigenstate derivation has its own source token
  and direct source-sensitive explanation; a common cycle-phase endpoint does
  not reconstruct that provenance.
- Exact cycle-phase model membership is retained in model entailment, theory
  membership, and world representation. Exact selection without the slow-cycle
  setup cannot ground, while setup-bounded grounding need not supply any phase
  output.
- `grounded_berry_cycle_phase_transfers_every_shared_claim` transfers every
  retained cycle-phase claim through that weaker route.
- The generic two-level result remains distinct from its real-symmetric and
  spin specializations.
- Local setups and the final scope assessment remain independent source
  hypotheses rather than disguised consequences of earlier route outputs.
- Implication-valued calculation and interpretation or observation contracts
  remain independent hypotheses rather than fake derived nodes in the source
  graph.
- Every result step applies exactly its selected physical inputs, certified
  predecessor outputs, and independent contracts.
- Curvature, degeneracy, spin, and final-scope routes recover inherited
  results from checked `ClaimsHold` premise maps; route certificates certify
  availability only, rather than restating results as setup conjuncts or free
  theorem parameters.
- The Aharonov-Bohm construction preserves the paper's explicit
  nonadiabatic and single-valued-wavefunction qualifications.
- The transported and reference boxes expose the complete shared field-free
  magnetic-interference route and distinct theory/model/world grounding.
- The transported-box route exposes a direct nonvacuity certificate anchored
  to pp. 52-54, with its distinct-path and selected gauge-orbit witnesses
  explicit; the shared finite witness fails under all twelve selected-object
  mutations and all seventeen retained-relation mutations.
- A named certificate transfers that route's complete shared claim family to
  adiabatic spectral theory and the represented interferometric system.
- The final conclusion preserves the limits of the degeneracy analogy and
  the wider Hermitian-wave applicability.
- Source, policy, build, formal-logic, and axiom audits pass.
