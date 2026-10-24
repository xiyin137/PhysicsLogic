# Kennard 1927 Formalization Target

## Primary Source

E. H. Kennard, *Zur Quantenmechanik einfacher Bewegungstypen*,
*Zeitschrift fur Physik* **44** (1927), 326-352.

The complete original German article and checked OCR reading aid are archived
under:

- `references/paradigm/quantum-mechanics/kennard-uncertainty-1927/`

No author TeX source is available.

## Formal Scope

`PhysicsLogic/Papers/Kennard1927.lean` captures:

1. a selected canonical quantum system, prepared state, coordinate and
   momentum observables, and transformation-related amplitudes;
2. the construction of alternative coordinate and momentum probability
   curves from those amplitudes, retaining Kennard's pointwise
   square-modulus density relation rather than only a generated-curve label;
3. actual normalization, first-moment and centered-second-moment integrals,
   with the SQUARE of Kennard's precision equal to twice the variance;
4. the selected zero-quadratic-phase Gaussian width calculation and the
   checked derivation of saturation at `h/(2*pi)`;
5. the separate general factorization and positivity calculation leading to
   equation (27);
6. interpretation of the two probability curves as alternatives for mutually
   exclusive exact observations;
7. the separately qualified joint-observation discussion, including
   disturbance and the merging of classical error with statistical spread;
8. the selected simple motions whose packet centers and precision propagation
   retain classical form while initial canonical dispersion remains;
9. the author's expectation of additional departures when noncommutative
   multiplication changes the form of the equations.

## Actual Moment And Factorization Logic

`CanonicalAmplitudePair` carries actual complex functions and real numerical
readouts selected from the same framework data. `NormalizedAmplitude`,
`AmplitudeMeanFormula`, and `AmplitudePrecisionFormula` require the appropriate
integrals to exist; they are not free predicates attached to names.
The transformation relation retains equation (26)'s positive Fourier kernel
and `1/sqrt(h)` normalization. The source uses `epsilon=h/(2*pi*i)` on p. 331.

The p. 339 reference amplitude is

```text
M0(q) = C0 exp[-(q-q_m)^2/(2*q_i^2) - i*k*q], k=2*pi*p_m/h.
f(q) = M(q)/M0(q), C0 != 0.
N = integral |M|^2, V = integral (q-q_m)^2 |M|^2.
J = integral Im(conj(M)*M'), D = integral |M'|^2.
C = integral Im(conj(f)*f') |M0|^2, R = integral |f'|^2 |M0|^2.
```

The imported analytical calculation supplies finite-domain regularity, the
Fourier identities `p_m=-h*J/(2*pi)` and
`p_i^2+2*p_m^2=h^2*D/(2*pi^2)`, and the integrated factorization identities

```text
J = C-k*N
D = N/q_i^2 - V/q_i^4 + k^2*N - 2*k*C + R.
```

Lean uses `N=1` and `V=q_i^2/2` to derive `C=0`, the exact remainder balance,
and the precision-product bound. Nonnegativity of `R` is a theorem about the
actual integral of squared norms. A positive `R` gives strict inequality.
`GeneralPositivityCalculation` supplies none of these final conclusions.
The terminal factorization output retains the actual factorization, canceled
current, and numerical balance; its shared adapter consumes the derived bound.

Differentiability, integrability of derivative and current terms, boundary
decay, and the exact integration identities remain explicit obligations.
The domain has positive finite `q_i` and positive `h`, not every normalized
amplitude without moment or regularity restrictions. The continuum controls
compute normalization, variance, phase current, derivative energy, and the
actual quotient remainder using imported Gaussian mathematics; they do not
assert a general Fourier or unbounded-operator theorem.

### Printed Nonzero-Phase Formula Caution

The scan on p. 338 prints a quadratic phase `b^2*(q-q_m)^2` but a precision-
product correction proportional to `b^2*q_i^4`. Under a literal reading with
actual phase coefficient `gamma=b^2`, the derivative moment instead gives a
correction proportional to `gamma^2=b^4`. For the normalized control with
`h=2*pi`, `q_i=1`, and `b=2`, Lean computes `2*D=65`, whereas the literal
printed width expression gives `17`. This is an explicit diagnostic of that
reading, not a claim to have located an author-approved erratum. The
formalization uses an explicit actual phase coefficient, never assumes both
printed formulas simultaneously, and restricts Gaussian saturation to the
unambiguous zero-phase branch. The separate p. 339 argument is unaffected.

## Shared Framework Boundary

Together with Born 1926, Kennard independently earns:

- `PhysicsLogic/Framework/AmplitudeOutcomeProbability.lean`

Kennard's adapter selects the coordinate representation, coordinate
amplitude, exact coordinate observation, and coordinate probability curve.
The common route stops at an admissible amplitude, a paper-local weight
calculation, and a separate paper-local probability interpretation. It does
not identify Kennard's alternative exact-observation semantics with Born's
scattering-frequency semantics. The shared state relation is only selection:
Kennard's adapter supplies the stronger paper-local preparation predicate,
while Born need not inherit it. The output-led established result contains
exact selected semantics and all eight direct setup/output relations; it
reconstructs the calculation, interpretation bridge, and complete route from
those facts rather than storing implication wrappers. Typed countermodels
separate setup, calculation, interpretation, conclusion, and
theory/model/world grounding, while an
eight-index and eight-relation mutation audit checks exact model retention.
Kennard's paper-local calculation now additionally retains
`probability density = Complex.normSq (amplitude value)` for both selected
representations, and the coordinate shared adapter consumes that formula
instead of treating curve generation as sufficient by name.
The established result also projects to
`NonvacuousAmplitudeOutcomeProbabilityAt`, where all eight route-used
relations hold together at one selected situation; a false setup can keep
implication-valued calculation contracts true without satisfying it.
Grounding consumes Kennard's prepared coordinate-amplitude and exact-
observation setup, but not generation of the probability curve, its outcome
interpretation, the complete route, or the established shared result.

The raw transformation and alternative-observation inputs separately realize
the ordinary structural amplitude-probability explanation. Kennard's typed
`transformationAndAlternativeExactObservation` relation then reconstructs the
raw route and realizes the stronger source-sensitive explanation. This keeps
the common amplitude-to-probability logic available without pretending that
Kennard's exact-observation argument and Born's scattering argument are the
same derivation.

Together with Robertson 1929, Kennard independently earns:

- `PhysicsLogic/Framework/StateDispersionUncertainty.lean`

The adapter maps Kennard's doubled-variance precision values, canonical lower
bound, and positivity calculation to the neutral prepared-state dispersion
route. Transformation amplitudes, Gaussian formulas, exact-observation
language, joint-measurement interpretation, and simple-motion dynamics remain
paper-local.

From the pp. 338-339 precision definitions and positivity output, the adapter
directly constructs the output-led shared result: exact selected semantics
plus `NonvacuousStateDispersionUncertaintyAt`. The direct proposition keeps the
valid prepared state, both selected observables, both represented precision
values, the canonical lower bound, and the product relation together at one
model without identifying Kennard's convention with Robertson's. The terminal
`EstablishedGeneralKennardInequality` keeps the assembled precision setup,
factorization, nonnegative remainder, and lower-bound output, but not the
implication-valued positivity calculation that produced them. The separate
`established_general_inequality_realizes_shared_state_dispersion_uncertainty`
adapter therefore consumes only terminal outputs.

The same source-ordered applicable route now directly realizes
`RouteStructuralStateDispersionBoundExplanationAt`. Its typed constraint
contains no represented-precision, lower-bound, or product output, and the
adapter consumes neither shared terminal endpoint. This explains why the
selected prepared-state inequality follows from Kennard's route; it does not
explain an apparatus error-disturbance product or identify his precision
convention with Robertson's rms deviations.

The stronger source-sensitive adapter records the typed derivation
`generalAmplitudeFactorizationWithNonnegativeRemainder`. The relation
`kennardStateDispersionDerivationObtains` requires the pp. 338-339 precision
setup and general factorization/positivity calculation, and
`general_amplitude_factorization_realizes_source_structural_state_dispersion_bound_explanation`
uses those raw inputs directly. It consumes neither
`EstablishedGeneralKennardInequality`, the established shared uncertainty,
nor the ordinary structural explanation. Thus the neutral lower-bound result
does not erase how Kennard obtained it.

The adapter assigns Kennard's selected description, system, state, canonical
observables, two precision values, bound, and regime to context-owned fields.
The resulting unique model also contains all six route-defining relation
families. Its retention theorem is consumed by the shared applicability proof,
so the paper-local meanings cannot be replaced while preserving only labels.

The shared result is separately grounded in transformation-and-wave mechanics
and the selected canonical quantum system. Completing the inequality
calculation alone does not manufacture those theory/model/world bridges.
The grounding theorem requires only exact retention and the valid prepared
state with coordinate and momentum selected. It does not require the
dispersion readouts, canonical lower bound, positivity calculation, product
inequality, or established shared result.

## Logical Cautions

- Gaussian saturation for one selected amplitude does not establish the
  general inequality.
- Gaussian coordinate density does not determine momentum phase current,
  derivative energy, or vanishing of the factor remainder.
- The reference Gaussian must match the selected momentum mean to cancel
  the factor current. Factorization alone is insufficient.
- The nonzero-phase printed parameter formulas are not silently repaired.
- Two probability curves do not make their exact observations simultaneous.
- A prepared-state dispersion formula does not supply measurement
  disturbance.
- The joint-observation interpretation is not the derivation of equation
  (27).
- Classically formed packet-center motion does not remove initial quantum
  dispersion.
- The noncommutative scope extension remains an author expectation.

## Acceptance Criteria

- Gaussian equality and general inequality remain separate routes.
- Measurement interpretations remain separate from the state-dispersion
  calculation.
- Every route terminates in a substantive Lean theorem.
- Every source-map atom has paper-local proposition-valued semantics.
- Every route has a checked semantic realization theorem.
- Implication-shaped transformation, Gaussian, positivity, alternative,
  joint-observation, simple-motion, and noncommutative-scope calculations are
  premise-free source contracts. Page order is not represented as a fake
  logical edge.
- Precision, Gaussian, and alternative-observation source-local setup steps
  are premise-free. Separate assembly steps consume the exact dual-probability
  or precision predecessor outputs and reconstruct the corresponding full
  proposition-valued setups from checked premise maps.
- Every substantive result step is rebuilt from its exact checked premise
  map. In particular, the general inequality recovers the precision setup
  from the dependency graph rather than accepting it as a free theorem
  parameter, and the shared result is reconstructed from the checked general
  inequality.
- Exhaustive coverage starts from thirteen raw paper-local setup and
  calculation contracts and constructs all seven route certificates in
  dependency order via `all_routes_are_semantically_realizable` instead of
  assuming completed routes.
- The shared adapter exposes the complete route and explicit grounding.
- Its established result stores the inhabited setup, represented precision
  values, bound, and product output rather than implication-valued calculation
  contracts; the complete route is recovered by theorem.
- The amplitude-probability adapter separately exposes its selected setup,
  weight calculation, interpretation bridge, calculated probability curve,
  and exact-observation probability assignment.
- `dual_probability_description_retains_density_formulas` projects the
  coordinate and momentum square-modulus density formulas from the
  established dual-probability route, while a countermodel blocks a named
  generated curve from supplying either formula.
- `probability_curve_density_formula_is_nonnegative` derives pointwise
  nonnegativity from the retained square modulus without importing a
  normalization or integration proof.
- The five paper-local countermodels retain a Gaussian precision product and
  the separate factorization/remainder counts needed for the general result,
  amplitude components and a mismatched density sample, alternative exact
  coordinate and momentum observations with zero joint exact observations,
  a state-dispersion bound with zero disturbance events, and classical
  packet-center motion with positive initial spreads. No `Unit`-carrier truth
  table replaces these value-level distinctions.
- Its shared finite model realizes
  `NonvacuousAmplitudeOutcomeProbabilityAt`; direct activity theorems make
  all eight selected indices and all eight relation families destroy that
  direct complete route independently of whole-model equality.
- Theory/model/world grounding is independent of the inequality route and its
  conclusion.
- The shared applicability theorem consumes the exact-model retention
  certificate.
- The shared state-dispersion finite witness realizes the complete inequality
  route with distinct observables and dispersions; direct activity theorems
  cover all nine selected indices and all six retained relation families.
- The Kennard output directly establishes
  `NonvacuousStateDispersionUncertaintyAt`; a false setup cannot fake it
  through implication-valued calculations, and direct mutation theorems make
  every one of the nine selected indices and six retained relation families
  destroy it.
- The direct applicable route realizes the typed structural explanation
  without consuming the established or nonvacuous shared endpoint. A
  false-validity output model fails the explanation, which remains distinct
  from operational measurement disturbance.
- The source-sensitive explanation retains Kennard's nonnegative-remainder
  derivation token and is built from the pp. 338-339 source inputs. A complete
  common route and ordinary explanation cannot reconstruct that token when
  its independent realization relation is false.
- A false prepared-state setup cannot be theory/model/world grounded even if
  every declared theory and world claim is true.
- The grounded adapter transfers every retained uncertainty claim to
  transformation-and-wave mechanics and the selected canonical system.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving Fourier transforms, Gaussian integrals, or positivity analytically;
- identifying Kennard's precision convention with every later convention;
- deriving Heisenberg's intervention-disturbance argument;
- turning the selected simple motions into a general dynamics framework.
