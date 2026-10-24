# State-Dispersion Uncertainty

`PhysicsLogic/Framework/StateDispersionUncertainty.lean` is the narrow shared
technical component earned independently by Kennard 1927 and Robertson 1929.

Its route requires:

1. a valid description, selected system, prepared state, and two selected
   observables;
2. a paper-local calculation identifying two values as dispersions of that
   state for those observables;
3. a paper-local calculation identifying the lower bound for the selected
   observable pair and state;
4. a paper-local calculation establishing that the represented dispersion
   product is bounded below by that value.

The proof-free model retains nine selected physical indices: description,
system, state, two observables, two dispersions, lower bound, and regime. It
also retains exactly the six proposition-valued relation families used by the
route: validity, state preparation, observable selection, dispersion
representation, the state-dependent lower-bound relation, and the product
inequality. The context owns one value for every retained index and constructs
a unique `selectedModel`; the selected-semantics proposition is equality with
that model rather than reconstruction from the candidate's own indices.

The route must consume that selected-semantics certificate before the setup
and calculations can apply. The output-led established result instead retains
exact selected semantics together with
`NonvacuousStateDispersionUncertaintyAt`: validity, state preparation, both
observable selections, both represented dispersions, the selected
state-dependent lower bound, and the product inequality all hold at one
model. It stores no implication-valued calculation or route proposition. A
checked theorem reconstructs the complete route from these inhabited outputs
when a downstream claim needs that view.

## Structural Explanation Projection

`StateDispersionStructuralConstraint` and
`StateDispersionLowerBoundPhenomenon` are distinct proof-free types. Each
retains the selected description, system, state, observables, dispersion
values, bound value, and regime. The constraint contains no proposition that
the values represent state spreads, that the bound belongs to the selected
pair, or that the product inequality holds. The phenomenon obtains only when
both dispersion representations, the state-dependent bound identification,
and the product relation all hold.

`toStructuralExplanationContext` makes satisfaction depend on the exact
selected model and complete source-ordered route: valid prepared state, both
observable selections, dispersion readout, lower-bound calculation, and
product calculation. The necessity theorem applies those calculations
directly and consumes neither `EstablishedStateDispersionUncertaintyAt` nor
`NonvacuousStateDispersionUncertaintyAt`.

Kennard and Robertson expose independent adapters from their existing direct
route theorems. Kennard retains his doubled-variance precision convention and
positivity route; Robertson retains his rms, commutator, and Schwarz route.
The shared explanation identifies neither mathematical mechanism with the
other and does not import either mechanism into the framework vocabulary.

## Source-Sensitive Derivation Projection

The ordinary structural explanation deliberately forgets how the route was
derived. `StateDispersionDerivationConstraint` adds exactly one typed
paper-local derivation and an independent proposition
`derivationObtains sourceDerivation` to the neutral prepared-state constraint.
It still stores no represented-dispersion output, bound identification, or
product inequality. `toSourceSensitiveStructuralExplanationContext` requires
the exact selected model, the realized derivation, and the complete shared
route before the selected lower-bound phenomenon can be explained.

Kennard's derivation token is
`generalAmplitudeFactorizationWithNonnegativeRemainder`. Its realization
requires the paper's `PrecisionSetup` and `GeneralPositivityCalculation`,
matching the general amplitude factorization and explicitly nonnegative
remainder on journal pp. 338-339. The theorem
`general_amplitude_factorization_realizes_source_structural_state_dispersion_bound_explanation`
constructs the stronger explanation directly from those source contracts.

Robertson's distinct token is
`schwarzCommutatorWithIntegrationByParts`. Its realization requires the
one-particle linear-operator setup and the raw Schwarz-commutator calculation,
matching the Hermitian rms definitions, integration by parts, Schwarz
inequality, and commutator reduction on journal pp. 163-164.
`robertson_source_inputs_make_shared_dispersion_route_applicable` constructs
the common route before `EstablishedGeneralCommutatorUncertainty` is packaged,
and
`schwarz_commutator_route_realizes_source_structural_state_dispersion_bound_explanation`
uses that raw route.

The generic accessor proves that every source-sensitive explanation exposes
its derivation relation. A separate checked projection forgets only that
relation and retains the ordinary prepared-state dispersion-bound explanation.
A finite countermodel retains the complete route,
the established shared uncertainty, and the ordinary structural explanation
while making the source relation false. Thus equality of prepared-state
outputs cannot reconstruct Kennard's factorization or Robertson's
Schwarz-commutator derivation.

Separate paper-local interpretations state which theory uses the exact model,
which physical system it represents, and what each shared claim means at
theory and world level. Generic grounding requires the combined exact-selected
and valid prepared-state/two-observable setup. It does not consume either
dispersion readout, the state-dependent lower-bound calculation, the product
calculation, route applicability, or an established result. A countermodel
proves that universally true theory/world claim predicates cannot ground a
model whose prepared-state setup is false. The grounded result combines this
independent certificate with the separately established direct outputs.

Both paper adapters now expose named exhaustive transfer certificates.
`grounded_kennard_uncertainty_transfers_every_shared_claim` and
`grounded_robertson_uncertainty_transfers_every_shared_claim` prove that every
retained setup, calculation, interpretation, bound, and established-result
claim is entailed by the selected paper theory and true in the represented
physical system. The certificates consume grounded results; they do not turn
the technical calculation into a theory-use or world-representation premise.
Policy forbids both paper interpretations and their grounding theorems from
depending on the established result or paper-local inequality calculations.

Kennard and Robertson each construct a named exact shared model and prove a
retention certificate before applying the route. Kennard realizes the model
relations with transformation-related coordinate and momentum amplitudes,
doubled-variance precision values, a canonical lower bound, and a
factorization-plus-positivity calculation. Robertson realizes them with
Hermitian means and rms deviations, a calculated commutator expectation, a
half-absolute-commutator bound, and a Schwarz calculation. Those mechanisms
and normalizations remain paper-local.

The paper-local countermodels now preserve those differences without
truth-table frameworks. Kennard retains the Gaussian precision product,
general-amplitude factorization and remainder counts, amplitude components
and density, alternative versus joint exact observations, disturbance events,
and packet-center and initial-spread values. Robertson retains the product
and normalized-commutator values, angular component and quantum-number data,
Schwarz-pair availability, expectation/rms values, zero versus positive
state-dependent bound, saturation, and analyzed momentum power. No
candidate-label or `Unit`-carrier truth table replaces these distinctions.

## Source-Valued Kennard And Robertson Witnesses

The shared prepared-state contract remains deliberately narrow, but separate
source-valued witnesses independently retain the original papers' formulas,
distinct proof routes, and scope boundaries.

Kennard's coordinate and momentum amplitudes each produce their selected
square-modulus probability densities. His precision SQUARED is twice the
variance:

```text
coordinate precision^2 = 2 * coordinate variance
momentum precision^2 = 2 * momentum variance
precision product >= h / (2 pi)
rms product >= h / (4 pi).
```

The main paper module now gives these numerical relations actual meaning:
normalization, means, and centered second moments are integrals of the same
amplitude values. Equation (26) uses the positive Fourier exponent and
`1/sqrt(h)`. The minimum setup explicitly selects zero quadratic phase;
the imported Gaussian width calculation then yields equality by checked
algebra, separately from the arbitrary-state argument.

For the general route, `M0` uses the same `q_m`, `q_i`, and `p_m` as `M`.
The factor is `f=M/M0`, not an independently assigned function. Fourier moment
identities and integration by parts are explicit calculation outputs; their
combination with normalization and doubled variance cancels the factor
current and gives

```text
R = integral |f'|^2 |M0|^2 >= 0
p_i^2 = h^2/(2*pi^2) * (1/(2*q_i^2) + R)
(q_i*p_i)^2 - (h/(2*pi))^2 = h^2/(2*pi^2) * q_i^2 * R.
```

Lean derives the lower bound, and a positive remainder gives a strict bound.
The shared adapter consumes this deduction without adding Fourier or Gaussian
conventions to the neutral shared framework. Finite-moment and calculus-domain
obligations remain explicit, and no universal `L2` realization is claimed.
Actual normalized Gaussian controls test the doubled variance, phase-dependent
current and derivative energy, and failure of cancellation with an unmatched
reference mean. A literal reading of the printed nonzero-phase coefficients
is flagged rather than silently repaired; the zero-phase and general routes
do not use it. The older counting witnesses remain limited tests of
case-coverage reasoning, not continuum uncertainty proofs.

Exact coordinate and momentum observations are mutually exclusive
alternatives; a limited disturbing joint measurement requires a separate
interpretive premise. Classical packet-center motion does not eliminate
positive initial coordinate and momentum spread.

Robertson instead defines root-mean-square deviations for selected Hermitian
observables and obtains

```text
Delta A * Delta B >= |<[A,B]>| / 2
canonical lower bound = h / (4 pi).
```

The paper route retains the original doubled Schwarz construction, not just
a single centered covariance. Its two norm squares are twice the respective
variances, and its antisymmetric overlap reduces to the ordered commutator
expectation. Lean derives the final half-absolute-commutator bound using
nonnegative rms values. The remaining calculation only calibrates commutator
readouts, while an explicit definitional agreement connects the derived
numerical inequality to the shared product relation. This deepens the
paper-local proof without adding operator-specific assumptions to the
neutral shared interface.

The printed proof requires a normalized prepared state, operators linear in
momenta, vanished integration-by-parts boundary terms, and the Schwarz
inequality. The extension to polynomial momentum operators is claimed, not
proved in the letter. The angular-momentum branch retains the third-component
mean, total square, transverse variances, and

```text
l(l+1) >= m(m+1).
```

One inhabited state has zero commutator expectation and zero lower bound
while both transverse dispersions remain positive. A distinct extremal state
with `m = l > 0` saturates the angular inequality. Neither prepared-state
result is an apparatus-error or measurement-disturbance law.

Thirty-four physically discriminating mutations reject incorrect probability
density, normalization, factorization, Gaussian scope, alternative-observation
scope, initial spread, Hermiticity, boundary assumptions, Schwarz input,
printed proof domain, commutator value, angular quantum numbers, zero-bound
scope, and extremal saturation. Explicit epistemic-status propositions retain
the unsupported stronger claims as unestablished.

The framework deliberately excludes:

- measurement procedures, apparatus, intervention, error, and disturbance;
- Fourier or Jordan transforms and Gaussian saturation;
- commutators, Hermiticity, integration by parts, and Schwarz's inequality;
- canonical-conjugacy and angular-momentum specializations;
- a claim that the selected bound is strictly positive in every state;
- a measurement-error, disturbance, or joint-measurement explanation;
- a converse from theory-level or world-level declarations to the technical
  calculation.

Heisenberg 1927 therefore does not realize this framework. Its gamma-ray
microscope route is formalized directly through
`Philosophy/Measurement.lean`.

Strict positivity remains a context-level optional predicate rather than a
field of the exact model. This is necessary for Robertson's
state-dependent commutator bound, which may vanish without invalidating the
general theorem.

Countermodels separate state/observable selection from dispersion readouts,
represented dispersions and a bound from the product calculation, a general
bound from strict positivity, implication-valued calculations from an
applicable route, technical completion from theory/model/world grounding, and
an exactly selected grounded setup from the dispersion calculation and route.
They also separate declared theory/world claims from reconstruction of the
calculation route, and the common completed route from paper-local derivation
provenance.
A false-validity model declares both dispersion representations, the selected
bound, and the product inequality, so the phenomenon obtains while route
satisfaction and structural explanation fail. Conversely, the zero-bound
model realizes the complete structural explanation while strict positivity is
false. Explanation therefore supplies neither its own premises nor a positive
lower bound in every state.
The finite audit model now realizes the complete prepared-state route. It has
distinct left and right observables, distinct role-matched dispersions, a
selected lower bound, and a valid product inequality. Direct activity
theorems show that changing any of the nine context-owned indices or six
retained relation families falsifies a route-used fact. The exact mutation
theorems independently reject every changed model. Changing the optional
strict-positivity predicate does not alter the exact model, by design.

A separate false-setup model can satisfy all three implication-valued
calculation contracts vacuously but cannot satisfy either
`NonvacuousStateDispersionUncertaintyAt` or theory/model/world grounding. The
retained finite model satisfies the direct proposition, and exhaustive direct
mutation theorems show that changing any one of its nine indices or six
relation families destroys that proposition itself.
