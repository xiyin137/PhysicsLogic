# Robertson 1929 Formalization Target

## Primary Source

H. P. Robertson, *The Uncertainty Principle*, *Physical Review* **34**
(1929), 163-164.

The complete original two-page article and checked OCR reading aid are
archived under:

- `references/paradigm/quantum-mechanics/robertson-uncertainty-1929/`

No author TeX source is available.

## Formal Scope

`PhysicsLogic/Papers/Robertson1929.lean` captures:

1. a normalized prepared wavefunction, selected Hermitian observables, their
   means, and root-mean-square deviations, with the printed normalization,
   expectation-integral means, and squared-rms integrals retained as real
   equalities over explicit wavefunction conjugation, operator action,
   centered operators, and a selected complex integral, together with their
   Hermiticity-motivated vanishing imaginary parts;
2. the one-particle and momentum-linear operator scope of the displayed
   proof, separated as a local setup from the earlier mean/rms definitions;
3. coefficient conditions, vanishing integration-by-parts boundary terms,
   the original doubled vectors, their twice-variance norms, and the actual
   Schwarz inequality. Writing `u=(A-A0)psi`, `v=(B-B0)psi`, the printed
   bilinear pairing uses `f=(conj(u),u)` and `g=(v,-conj(v))`.
   The conjugate-first notation in Lean has the same integrand, checked
   pointwise. Integration by parts identifies its antisymmetric overlap
   with the ordered commutator expectation;
4. calculation of the commutator expectation and the state-dependent
   half-absolute-commutator lower bound, including the normalized
   `AB - BA = h C / (2 pi i)` operator-action formula and the checked
   `h |C0| / (4 pi)` value;
5. the general product inequality deduced from the two doubled norms,
   Schwarz, the commutator reduction, and nonnegative rms values. The raw
   calculation supplies only `GeneralCommutatorCalibrationAt`, not the
   desired product inequality. The setup's
   `DispersionProductReadoutAgreementAt` identifies the selected relation
   with that numerical inequality. The terminal result retains the scoped
   setup and direct outputs rather than the calculation contract;
6. specialization to canonically conjugate variables and recovery of the
   explicit `h / (4 pi)` Heisenberg lower bound, with unit coefficient
   magnitude as a local value-level setup and the general commutator result
   consumed separately;
7. the angular-momentum commutator application and quantum-number
   inequality, retaining the printed `M_x M_y - M_y M_x =
   -h M_z / (2 pi i)` action formula, `M_z`, `M^2`,
   transverse rms-square, zero longitudinal dispersion, oriented bound, and
   `l(l+1) >= m(m+1)` formulas while keeping the angular-state setup
   independent of the general result until the calculation step;
8. saturation and maximal restrictiveness for an extremal magnetic state,
   with `m = l` and equality of the reduced quantum-number relation checked
   as real equations;
9. the author's stated extension from momentum-linear operators to
   polynomial operators;
10. actual complex `2 x 2` Hermitian observables and normalized states with
    `[X,Y] = 2 i Z`, a saturated positive bound, a negative commutator
    expectation with the same positive absolute bound, and a complex
    equatorial state whose nonzero dispersions are `4/5` and `3/5` even
    though the commutator expectation and bound vanish;
11. actual Hermitian `3 x 3` integer-spin angular operators satisfying
    `[J_x,J_y] = i J_z`, with the original `l=1,m=0` branch giving
    `Delta J_x^2 = Delta J_y^2 = 1` and zero bound, and the `l=1,m=1`
    branch giving `Delta J_x^2 = Delta J_y^2 = 1/2`,
    `<J^2> = l(l+1) = 2`, and exact saturation;
12. finite doubled-pair controls: the spin-up Pauli example has norms `2,2`
    and overlap `2i`, whereas changing the negative conjugate to a positive
    one erases that overlap. The equatorial state's ordinary centered
    overlap is `-12/25`, while the doubled overlap vanishes and its doubled
    norms are `32/25,18/25`. Single-vector Schwarz saturation does not
    imply saturation of the source's doubled Schwarz pairing.

## Shared Framework Boundary

Together with Kennard 1927, Robertson independently earns:

- `PhysicsLogic/Framework/StateDispersionUncertainty.lean`

Robertson's adapter existentially reconstructs the paper-local commutator and
mean data behind the neutral lower-bound value. The shared framework retains
the prepared state, two observables, represented dispersions, selected bound,
and product inequality without defining commutators or operator analysis.
The paper-local route now additionally retains
`NormalizedPreparedStateFormulaAt`, `MeanRmsFormulaPackageAt`,
`CenteredSchwarzProofFormulaPackageAt`,
`GeneralCommutatorFormulaPackageAt`,
`HeisenbergLowerBoundFormulaAt`, and `AngularMomentumFormulaPackageAt`;
none of those source-specific normalization or angular formulas is promoted
into the shared interface.
Every terminal shared state-dispersion adapter consumes the established paper
result alone and extracts its direct outputs; none replays the Schwarz
calculation contract. The separate provenance adapter intentionally precedes
that terminal package and consumes the raw source setup and calculation.

The adapter assigns Robertson's selected description, system, state, two
observables, two rms dispersions, state-dependent bound, and regime to
context-owned fields. The resulting unique model also contains all six
route-defining relation families, and its retention theorem is consumed by the
shared applicability proof. Strict positivity is not a model field, because
the commutator expectation and hence the lower bound may vanish in a valid
state.

Angular momentum, conjugate-variable normalization, integration by parts,
Schwarz's inequality, and the polynomial-operator scope statement remain
paper-local. Integration, operator domains, and spherical-harmonic
calculations remain explicit imported mathematics; their displayed value
equalities are no longer replaced by relation names.

From the pp. 163-164 rms definitions and the retained commutator-Schwarz
outputs, the adapter directly constructs the output-led shared result: exact
selected semantics plus `NonvacuousStateDispersionUncertaintyAt`. The direct
proposition keeps the
valid prepared state, both selected observables, both represented rms
deviations, the state-dependent lower bound, and the product relation
together at one model without importing Robertson's operator mathematics into
the shared component.

The same direct applicable route now realizes
`RouteStructuralStateDispersionBoundExplanationAt` without consuming either
shared terminal endpoint. Its proof-free constraint contains no represented-
dispersion, bound-identification, or product output. A complete zero-bound
route still realizes the explanation, preserving Robertson's explicit
state-dependence and blocking any inference to universal strict positivity or
apparatus-level measurement disturbance.

The stronger source-sensitive adapter records
`schwarzCommutatorWithIntegrationByParts`. The relation
`robertsonStateDispersionDerivationObtains` requires the pp. 163-164
one-particle linear-operator setup and raw Schwarz-commutator calculation.
`robertson_source_inputs_make_shared_dispersion_route_applicable` constructs
the common route directly from those premises, and
`schwarz_commutator_route_realizes_source_structural_state_dispersion_bound_explanation`
adds the typed provenance. Neither theorem consumes
`EstablishedGeneralCommutatorUncertainty`, the established shared endpoint,
nor the ordinary structural explanation.

The shared model is grounded in operator quantum mechanics and the selected
prepared system from exact retention and the valid prepared-state and
two-observable setup alone. Grounding does not require the rms readouts,
commutator calculation, state-dependent bound, Schwarz inequality, product
inequality, or established shared result.

## Logical Cautions

- The doubled Schwarz pairing is not the single-vector covariance. Its
  squared norm product has a factor four, and its negative conjugate is
  essential to extracting the commutator.
- The numerical product bound follows from the displayed proof inputs and
  must not be smuggled back into the commutator calibration contract.
- Finite matrix controls test the algebraic distinctions; they do not
  realize the source's momentum-linear differential operators or remove
  their domain and boundary assumptions.
- Definitions of means and rms deviations do not supply the commutator
  inequality.
- Removing complex conjugation can turn a normalized complex wavefunction
  into a nonnormalized expression.
- Hermiticity is necessary for real observable means; a non-Hermitian
  observable can have a genuinely imaginary expectation.
- A raw second moment is not the variance when the state mean is nonzero.
- A nonzero observable commutator can have zero expectation in a normalized
  state with two strictly positive dispersions.
- The same noncommuting observables can give different bounds in different
  states; a negative commutator expectation still has a positive absolute
  bound.
- Named commutator and angular-output relations do not supply the printed
  value-level formula packages.
- A Schwarz calculation contract can hold vacuously when its setup is false;
  it does not by itself constitute an established uncertainty result.
- A calculated commutator need not give a strictly positive bound in every
  state.
- The conjugate-variable specialization is not the general theorem.
- An angular uncertainty inequality does not imply saturation.
- The displayed proof for momentum-linear operators does not itself prove the
  polynomial extension.
- Robertson's result is a prepared-state dispersion theorem, not an
  intervention-disturbance theorem.

## Acceptance Criteria

- Definition, general proof, conjugate specialization, angular application,
  saturation, and scope routes remain distinct.
- Every route terminates in a substantive Lean theorem.
- Every source-map atom has paper-local proposition-valued semantics.
- Every route has a checked semantic realization theorem.
- Conjugate, angular, and extremal-state setups remain local; their
  implication-valued calculations are premise-free raw contracts, and their
  result steps consume exact checked predecessor inputs explicitly.
- The general proof assembles
  `OneParticleLinearOperatorProofSetup` only from checked mean/rms definitions
  plus `OneParticleLinearOperatorProofLocalSetup`; coverage does not mine
  predecessor certificates for physics atoms.
- The polynomial extension remains an author-scope branch from raw
  expandability and assessment inputs rather than a fabricated deduction from
  the completed general route.
- The all-routes theorem reconstructs every certificate from raw inputs and
  `ClaimsHold`, not from completed route-certificate assumptions.
- Imported Schwarz and operator calculations remain explicit hypotheses.
- `EstablishedGeneralCommutatorUncertainty` retains the complete setup and
  direct result, including the printed general formula package, but not
  `SchwarzCommutatorCalculation`; every shared consumer accepts that terminal
  result alone.
- The conjugate branch derives `h / (4 pi)` from the retained general
  `h |C0| / (4 pi)` formula plus unit coefficient magnitude, rather than
  accepting only a named Heisenberg-value predicate.
- The angular branch retains the selected component and quantum-number
  equations, and the extremal branch checks that `m = l` makes the reduced
  relation an equality.
- The thirty-four independently inhabited fidelity boundaries retain the older
  formula, proof-scope, and vacuity distinctions while additionally separating
  conjugated from unconjugated normalization, normalized from unnormalized
  states, Hermitian from imaginary-mean observables, centered variance from
  the raw second moment, source-ordered from sign-reversed commutators,
  absolute from signed bounds, operator noncommutation from state expectation,
  positive state dispersions from positive bounds, state dependence from a
  universal bound, state uncertainty from apparatus disturbance, and the
  actual integer-spin zero-magnetic and extremal-saturation branches. No
  candidate-label, false-setup, or `Unit`-carrier truth table replaces these
  value-level distinctions.
- The shared adapter exposes the complete route and explicit grounding.
- Its established result stores the inhabited setup, represented rms
  deviations, state-dependent bound, and product output rather than
  implication-valued calculation contracts; the complete route is recovered
  by theorem.
- Theory/model/world grounding is independent of the commutator-inequality
  route and its conclusion.
- The shared applicability theorem consumes the exact-model retention
  certificate.
- The shared state-dispersion finite witness realizes the complete inequality
  route with distinct observables and dispersions; direct activity theorems
  cover all nine selected indices and all six retained relation families.
- The Robertson output directly establishes
  `NonvacuousStateDispersionUncertaintyAt`; a false setup cannot fake it
  through implication-valued calculations, and direct mutation theorems make
  every one of the nine selected indices and six retained relation families
  destroy it.
- The direct applicable route realizes the typed structural explanation
  without consuming the established or nonvacuous shared endpoint. Terminal
  outputs with false validity do not explain themselves, and explanation does
  not imply strict positivity.
- The source-sensitive explanation retains Robertson's
  integration-by-parts/Schwarz/commutator derivation token and starts from the
  raw pp. 163-164 inputs. A complete common route and ordinary explanation
  cannot reconstruct that token when its independent realization relation is
  false.
- A false prepared-state setup cannot be theory/model/world grounded even if
  every declared theory and world claim is true.
- The grounded adapter transfers every retained uncertainty claim to
  operator quantum mechanics and the selected prepared system.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- formalizing Hilbert spaces or unbounded-operator domains;
- proving integration by parts or Schwarz's inequality;
- proving angular-momentum representation theory;
- promoting the stated polynomial extension beyond its source status;
- identifying the result with Heisenberg's microscope argument.
