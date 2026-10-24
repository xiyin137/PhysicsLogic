# Heisenberg 1927 Formalization Target

## Primary Source

W. Heisenberg, *Uber den anschaulichen Inhalt der quantentheoretischen
Kinematik und Mechanik*, *Zeitschrift fur Physik* **43** (1927), 172-198.

The complete original German article, a checked OCR reading aid, and a
supplementary NASA English translation are archived under:

- `references/paradigm/quantum-mechanics/heisenberg-uncertainty-1927/`

The original journal article is authoritative. The translation is reading
support only. Source anchors use the original journal pagination.

## Formal Scope

`PhysicsLogic/Papers/Heisenberg1927.lean` and its source-map and coverage
modules formalize the article as eighteen distinct logical routes:

1. **Operational microscope.** A specified gamma-microscope procedure grounds
   the physical meaning of electron position, performs a state-changing
   intervention, and combines wavelength resolution with uncertain recoil.
   The order-Planck accuracy product requires the p. 198 correction involving
   wave and corpuscular requirements, beam divergence, and recoil direction.
   The formal proposition now exposes positive real magnitudes for the
   position error `q1` and recoil accuracy `p1`, identifies the comparison
   scale as Planck's constant, and applies the paper-local qualitative
   same-order relation to the explicit product `p1 * q1`.
2. **Operational kinematics.** Collision and Doppler procedures define the
   relevant position and velocity claims. A stationary state retains ensemble
   position and momentum distributions, but not an undisturbed orbit or an
   instantaneous momentum function.
3. **Energy-time measurement.** Franck-Hertz and Stern-Gerlach procedures,
   phase loss, field deflection, and aperture diffraction yield the qualified
   energy-accuracy times duration relation.
4. **Selected Gaussian transformation.** A localized amplitude representing a
   selected position determination is transformed by the Dirac-Jordan rule.
   The resulting exact product belongs to that Gaussian convention and is not
   a universal state-dispersion theorem. The checked source route separately
   exports the literal equations (3)-(6) package from the established
   Gaussian result rather than treating a named transform as the formula.
5. **Experiment-relative value context.** An experiment selects a
   representation and a known/unknown partition. Equal partitions permit
   exact interderivation; changed partitions retain only a statistical
   relation.
6. **Sequential transitions.** Two transition fields compose coherently when
   no intermediate state is determined. Intermediate determination selects a
   state, destroys phase information, and replaces the coherent expression by
   an incoherent probability sum.
7. **Operational/Gaussian role distinction.** The microscope accuracy claim
   and selected-packet calculation are certified independently before their
   physical roles are compared.
8. **High-excitation classical limit.** A generic high-excitation packet does
   not remain a permanent classical orbit. The harmonic spectrum is now
   recorded as a conditional consequence of a permanently periodic packet,
   then the generic nonharmonic spectrum rejects that permanence and the
   packet spreads, with the harmonic oscillator retained as the exception.
9. **Repeated-observation trajectory.** This route does not consume the
   selected Gaussian result. The operational equation-(1) result and the
   high-excitation obstruction feed packet evolution, statistical prediction,
   outcome selection, relocalization, and a trajectory defined empirically at
   recorded positions. Classical equations hold only within stated accuracy;
   quantum and classical statistical laws are not identified.
10. **Free-packet spreading.** The exact-position idealization is kept
    separate from a finite packet whose center follows the classical solution
    while its width grows with time, mass, and initial width. This is where
    the selected Gaussian equations (3)-(6) re-enter.
11. **Grating classicality.** Quantum and classical ensemble distributions
    can differ macroscopically, but localizing one grating impact changes the
    momentum and wavelength regime before an individual-path comparison can
    be made.
12. **Transition-time resolution.** Repeated energy determinations localize a
    radiative jump only within a finite time window; shrinking the window
    eventually prevents the two energies from being distinguished.
13. **Causality and observation.** Exact relations may be retained while
    complete present knowledge is unavailable. The classical causal premise
    is therefore blocked in the selected context, and the formalism is stated
    as describing relations among observations.
14. **Addendum and scope.** Equation (1) remains qualitative, the simple
    Compton route is free-electron scoped, bound electrons require care,
    microscopic reasoning does not automatically transfer to macroscopic
    systems, and mathematical simplicity is not promoted to literal ontology.
15. **Qualified resonance fluorescence.** Energy separation destroys the
    phase relation and periodic interference term while retaining measured
    energy conservation. The result also consumes Heisenberg's p. 198 warning
    that the resonance discussion is not fully correct.
16. **Weak quantization.** If disturbances restrict energy determination to
    less than one system period, discrete stationary energy loses operational
    meaning, and the paper rejects a further ontic off-level-energy question.
17. **Coupled rotor and rack.** The coupled compound and decoupled rotor have
    distinct Hamiltonians, periods, and energy questions. A light rack does
    not erase interaction energy, and rotor-energy measurement requires a
    decoupling that can change the subsystem energy.
18. **Complete paper.** A final assembly consumes the outputs of all seventeen
    substantive routes and retains the article's proof-stage corrections.

The source map contains 54 proposition-valued claims and 54 explicit argument
steps. Calculational claims are marked as paper derivations or deferred
calculations according to their actual role; the library does not silently
replace them with mathematical proofs.

## Dependency Discipline

The route graph distinguishes local experimental setups from inherited
physics:

- the sequential-transition route consumes the experiment-relative value
  result;
- the repeated-observation route consumes the operational equation-(1) result
  and the high-excitation result, not the selected Gaussian result;
- free-packet and grating routes consume the exact prior results named by the
  paper rather than restating them as assumptions;
- jump timing and weak quantization consume the energy-time result;
- causality consumes the operational, sequential-transition, and
  repeated-observation results;
- qualified resonance consumes the addendum-and-scope result;
- the coupled-rotor route consumes weak quantization;
- the complete route consumes every substantive route output.

Coverage certificates establish inherited availability only. At every selected
result step, coverage recovers the actual predecessor proposition from the
exact checked `ClaimsHold` map; it does not extract a precomputed witness
from a route certificate or accept established results as independent theorem
parameters. Premise-free source steps use a separate conclusion-only helper,
every nontrivial step uses one premise-aware helper, and transitive
dependencies are also certified. Exact predecessor, dependency-closure, and
declared-output theorems pin down the route graph. A single dependency-aware
route helper now covers both root and downstream routes, while
`all_routes_are_semantically_realizable` constructs the full eighteen-route
coverage proof from the paper-local setups, calculations, and assessments in
source order. The exhaustive theorem therefore accepts no completed route
certificate as an input.

## Shared-Layer Boundary

The paper directly realizes the performed-state-change relation
`StateChangeMeasurementContext.DisturbsAt` in
`PhysicsLogic/Philosophy/Measurement.lean`. This adapter contains only
performance and state inequivalence; it does not invent indication,
pre-existing value, or record-access semantics.

The equation-(1) predicate is no longer a label-only framework field.
`operationalAccuracyProductOfOrderAt` is a definition built from the
selected position-resolution and uncontrolled-recoil roles, positive
real-valued accuracy magnitudes, an explicit Planck-constant scale role,
and a regime-indexed qualitative same-order relation. The source does not
supply numerical constants for `~`, so that relation remains paper-local
and primitive, with the checked requirement that it compares positive
quantities.

Together with Einstein 1905, the position-definition route realizes the two
directional procedure-grounded meaning claims in
`PhysicsLogic/Philosophy/Observability.lean`: physical meaning requires some
specified procedure, and the selected valid microscope procedure grounds
meaning for electron position.

Together with Ozawa 2003, the microscope route also realizes
`PhysicsLogic/Framework/OperationalErrorDisturbance.lean`. The shared model
retains the selected run, separate error and disturbance representations, the
paper-local tradeoff calculation, qualitative and microscopic scope, a bridge
from preparation to interaction input, and explicit non-identification with
prepared-state dispersion.

The established shared endpoint stores those setup and result facts directly
and reconstructs its implication-valued calculation and scope interfaces from
them. The separate theory/model/world grounding proof consumes the selected
`GammaMicroscopeSetup` and its preparation-to-input bridge, but not the
corrected microscope mechanism, error or disturbance representation,
order-Planck tradeoff, qualitative scope, or established endpoint.

The same source-native route directly proves
`microscope_route_realizes_structural_operational_tradeoff_explanation`.
Its typed constraint retains the complete selected microscope instance, while
the distinct phenomenon retains only the position/momentum- and apparatus-
indexed accuracy/recoil tradeoff. Route satisfaction still requires the p. 198
correction, qualified scope, and explicit separation from the p. 180 Gaussian
prepared-state role; the proof does not consume the established shared
endpoint.

The paper deliberately does not import
`PhysicsLogic/Framework/StateDispersionUncertainty.lean`. Kennard's and
Robertson's shared route concerns dispersions of a prepared state. Neither the
microscope estimate nor one selected Gaussian equality licenses that upgrade.

The remaining operational-kinematics, transition, classical-limit,
free-packet, grating, jump-time, resonance, weak-quantization, rotor, causal,
and scope semantics remain paper-local until independent source comparisons
justify narrower reusable components.

## Logical Cautions

- Measurement disturbance alone does not supply an accuracy-product estimate.
- Positive accuracy and Planck-scale magnitudes alone do not supply the
  qualitative order relation.
- Discontinuous recoil alone does not supply the corrected microscope
  mechanism.
- The microscope and selected Gaussian results do not imply one another.
- One Gaussian equality does not establish a universal state theorem.
- A named selected Gaussian relation does not supply equation (6)'s
  value-level accuracy product.
- An ensemble distribution does not supply an undisturbed stationary orbit.
- Exactness of one selected quantity does not make every quantity exact.
- Coherent composition does not imply phase loss from an intermediate
  measurement.
- High excitation alone does not establish a classical orbit.
- A proposed permanent packet does not make its harmonic-spectrum consequence
  an unconditional observed fact.
- A classical packet center does not eliminate packet spreading.
- A macroscopic ensemble difference does not refute one classical path.
- Energy-time resolution does not supply an exactly observed transition time.
- A fixed phase does not supply definite energy.
- A finite subperiod measurement does not preserve discrete-energy meaning.
- A light rack does not erase rotor-rack interaction energy.
- A resonance calculation does not override the paper's later correction.
- Exact conservation does not provide complete present-state knowledge.
- Statistical prediction does not decide whether chance is ontic.
- A microscopic argument does not automatically transfer to a macroscopic
  apparatus or system.

## Acceptance Criteria

- All 54 source-map atoms have paper-local proposition-valued semantics.
- All 18 routes have checked semantic realization theorems, and the exhaustive
  theorem covers every route constructor from raw paper-local inputs rather
  than assumed route certificates.
- Root calculations and dependent routes retain the exact predecessor graph
  stated above.
- Exact dependency-closure and declared-output audits prevent transitive
  Gaussian or operational dependencies from being silently swapped.
- Downstream setup steps are local; predecessor outputs enter calculations or
  conclusions rather than being smuggled into setup claims.
- Every dependent coverage theorem recovers inherited physics from the exact
  selected-step `ClaimsHold` map, while route certificates establish only
  availability.
- The complete result recovers and consumes every substantive route output
  from its checked premise list.
- The microscope result consumes its declared disturbance step through
  `microscope_inputs_and_disturbance_establish_operational_uncertainty`
  rather than silently recomputing disturbance.
- Equation (1) exposes the product of the selected operational magnitudes
  and retains the source's qualitative `p1 q1 ~ h` relation without
  upgrading it to a later prepared-state dispersion theorem.
- The selected Gaussian route exports equations (3)-(6) as a separate
  source-visible claim reconstructed from the checked established result, and
  a finite countermodel keeps positive position accuracy, momentum accuracy,
  and Planck scale while falsifying equation (6)'s printed product.
- All twenty paper-local countermodels now use physical readouts. The
  microscope witnesses retain positive wavelength/recoil or disturbance but
  omit beam divergence or the factor-two order bound; separate apparatus and
  packet values witness independence of the microscope and Gaussian routes.
  A two-state packet family satisfies equation (6) only for the selected
  Gaussian. Conserved energy/momentum coexist with a nonzero position spread,
  and a normalized statistical prediction leaves multiple admissible ontic
  accounts and the microscopic-to-macroscopic transfer residual open.
- The later witnesses retain normalized stationary ensembles, two-quantity
  accuracy, coherent path amplitudes versus the incoherent sum, high
  excitation with anharmonic spreading, a classical packet center with
  increasing width, distinct grating reflection probabilities with an
  unrefuted individual path, a positive energy-time resolution without a
  recorded jump, fixed phase with energy spread, a subperiod interval, a
  light but coupled rack, and a nonzero proof-stage resonance correction.
  No constant proposition, truth table, or assumed countermodel conclusion
  replaces these operational, statistical, and dynamical distinctions.
- Deferred calculations remain visibly deferred in the source map.
- The p. 198 microscope and resonance corrections are logical dependencies,
  not adjacent prose.
- Repeated observation consumes the operational equation-(1) result while the
  selected Gaussian relation first re-enters at the free-packet route.
- Operational accuracy remains distinct from prepared-state dispersion.
- The shared operational model remains a nonvacuous, fully indexed selected
  run whose grounding is bounded by the gamma-microscope setup but independent
  of its quantitative and scope outputs and of technical completion.
- The corrected microscope inputs directly realize the typed structural
  explanation without consuming the established or nonvacuous shared result.
- Source, policy, build, HTML, formal-logic, and axiom audits pass.

## Non-Goals

- proving the diffraction, recoil, transform, spectrum, packet, grating,
  transition, resonance, or rotor calculations;
- deriving modern operator-domain uncertainty theorems;
- endorsing a particular interpretation of quantum mechanics;
- converting operational disturbance into preparation uncertainty;
- treating Heisenberg's historical assertions as modern axioms outside their
  explicit paper-local scope;
- proving a universal micro-to-macro measurement theory.
