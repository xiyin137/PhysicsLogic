# Reciprocal Transport

`PhysicsLogic/Framework/ReciprocalTransport.lean` is the narrow shared
technical contract independently realized by Onsager 1931 and Casimir 1945.

## Shared route

For one selected near-equilibrium process and field, the context owns the
exact field value and separately states which fields are paper-admissible. Its
unique `selectedModel` retains:

- the field-reversal map and time-reversal parity assignment;
- the full kinetic-coefficient family;
- equilibrium fluctuations;
- microscopic reversal relating dynamics at the selected field to reversed
  dynamics at the reversed field;
- admissibility of that field reversal;
- an intermediate regression window;
- the separate macroscopic regression hypothesis;
- the parity- and field-reversed correlation calculation.

A paper-local coefficient calculation converts those premises into

`L_ij(H) = epsilon_i epsilon_j L_ji(-H)`.

The route does not infer the regression hypothesis from microscopic
reversibility and does not replace field-paired reversal by same-field
reversibility. Equal-parity and opposite-parity specializations are checked
separately. Same-field reciprocity additionally requires a reversal-invariant
field.

`EstablishedReciprocalTransportAt` is exactly the context-owned selected
semantics together with a direct `NonvacuousReciprocalTransportAt`
proposition. The latter stores the actual reversible setup, intermediate
regression facts, correlation result, universal field-reversed coefficient
relation, and selected off-diagonal instance. It stores neither calculation
implication. The complete route and both calculation interfaces are
reconstructed from those direct facts.

## Structural explanation boundary

`FieldReversedReciprocityConstraint` is proof-free. It retains the selected
process, source and reversed fields, distinct variable pair, reversal map,
time-reversal parity assignment, and kinetic-coefficient family, but no
coefficient equality. Its separate typed scope fixes the process and field
pair within which the explanation is asserted.

Satisfaction requires the exact selected model and complete
`RouteApplicableAt`: reversible near-equilibrium setup, the explicit
intermediate regression window, the independent ensemble-regression premise,
and the paper-local correlation and coefficient calculations. Applying those
stages yields `FieldReversedReciprocityPhenomenonAt`, which contains both the
universal parity-sensitive field-reversed law and its witnessed off-diagonal
instance. The derivation does not consume `EstablishedReciprocalTransportAt`
or `NonvacuousReciprocalTransportAt`.

Onsager realizes this explanation from his zero-field fluctuation and heat
calculations. Casimir's adapter begins before `SharedSetupAt` and
`RegressionScopeResult`: it takes the parity and field-paired reversal facts,
the regression-scope premises and independent hypothesis, an actual
correlation-reversal result, and the coefficient calculation. A finite model
with reciprocal coefficients but false near-equilibrium setup and regression
shows that the output can obtain without the route or explanation. The result
does not imply arbitrary response symmetry, same-field reciprocity at nonzero
field, or validity outside the declared regression window.

The ordinary structural explanation intentionally forgets which primary-
paper route established the common constraint. The source-sensitive variant
replaces that constraint by
`FieldReversedReciprocityDerivationSourceConstraint`, which retains the same
proof-free transport data together with a typed paper-local derivation and a
proposition-valued realization relation. Onsager selects
`zeroFieldHeatFluctuationRegressionAndCorrelationSymmetry`; its relation
contains the raw fluctuation setup, near-equilibrium heat process,
reversal-fixed zero field, regression and intermediate-time window,
correlation symmetry, coefficient identification, heat calculation, and
coefficient-equality bridge. Casimir selects
`parityFieldReversalIndependentRegressionAndCoefficientIdentification`; its
relation contains the selected zero or magnetic field, parity calculation,
near-equilibrium fluctuations, microscopic and admissible field reversal,
regression-scope setup, independent regression hypothesis and assessment,
correlation reversal, and coefficient calculation.

Both paper adapters rebuild `RouteApplicableAt` from those raw inputs and
invoke
`source_derivation_and_applicable_route_realize_source_structural_field_reversed_reciprocity_explanation`
directly. The source accessor exposes the paper-local relation, while the
conservative refinement forgets only that provenance and retains the ordinary
microscopic-field-reversal explanation. The finite theorem
`completed_transport_and_route_without_source_derivation_have_no_source_structural_explanation`
establishes the endpoint, complete route, and ordinary structural explanation
while assigning `False` to an independent source relation. Reciprocal outputs
therefore cannot manufacture derivational provenance.

## Physical-symmetry projection

The shared reversible setup now has a deductive adapter to
`Philosophy/Symmetry`. `MicroscopicFieldReversalTransformation` retains the
selected process together with separate source and target fields.
`toMicroscopicFieldReversalSymmetryContext` interprets the paper's
microscopic relation as law invariance and the independently retained
field-reversal admissibility as physical-transformation status. The direct
projection additionally records that the selected field and its reversal are
admissible in the same field-pair scope and that the transformation actually
maps the former to the latter.

This is a premise-level result, not a synonym for reciprocity. A finite model
realizes the complete physical reversal symmetry while its macroscopic
regression law is false and its off-diagonal coefficients violate the
field-reversed reciprocal relation. Thus physical symmetry, regression, the
correlation calculation, and coefficient reciprocity remain four distinct
logical stages.

## Paper realizations

Onsager's Part I adapter selects zero-field anisotropic heat conduction. It
proves that zero field is fixed by reversal, uses time-even
energy-displacement variables, consumes the microscopic-lag-to-relaxation
window, and derives ordinary zero-field reciprocity.

Casimir's adapter separately realizes zero- and magnetic-field routes. It
constructs a distinct exact context for each field, retains even and odd
variables, explicitly pairs the selected field with its reversal, and supplies
the independent intermediate-time regression result. Both adapters invoke the
same physical-symmetry projection: Onsager at a reversal-fixed zero field and
Casimir for simultaneous microscopic and magnetic-field reversal.
Thermomolecular pressure, current-representative ambiguity, four-poles, and
the Hall specialization remain paper-local.

The paper-local countermodels now retain the physical distinctions behind
that boundary. Onsager exhibits a two-channel matrix whose symmetric part
gives nonnegative entropy production for every pair of forces while its cross
coefficients are unequal, and a positive-population, positive-rate chemical
cycle whose three stationarity equations hold despite unequal reverse-pair
fluxes. Separate real-valued witnesses keep ensemble versus pathwise
regression, the microscopic/macroscopic time window, zero- versus nonzero-
field coefficients, Coriolis cross terms, Part-I heat versus general
transport scope, the missing regression bridge, finite spiral sensitivity,
and the positive chemical formula domain visible. Casimir's witnesses retain
five of the six parity/field equations while violating the sixth, two
different current representatives with the same divergence, symmetric and
asymmetric four-pole transfer coefficients, and a nonzero virtual entropy
displacement whose variations cancel while cross coefficients remain
unequal. None of these cautions is represented by a constant proposition or
an enum truth table.

## Audit boundary

The proof-free model has fourteen observable components. Mutation tests change
each component independently. A dedicated countermodel also makes a second
field admissible and proves that admissibility does not make it the exact
field selected by the context. Additional countermodels show that:

- same-field reversal does not imply reversal between `H` and `-H`;
- a macroscopic regression law outside the intermediate window is not an
  applicable route;
- implication-valued calculations can be vacuous without setup;
- field-reversed reciprocity does not imply same-field reciprocity;
- physical microscopic field-reversal symmetry does not imply regression or
  reciprocal coefficients;
- a model without the selected reversible setup cannot be grounded;
- setup-complete grounding does not supply the regression hypothesis,
  correlation result, coefficient relation, or technical route;
- technical completion does not supply theory/model/world grounding.
- established transport, the complete route, and the ordinary explanation do
  not supply a paper-local source derivation.

Onsager's grounding proof consumes the selected fluctuation setup, near-
equilibrium condition, and reversal-invariant zero field. Casimir's consumes
the selected reversible setup at zero or magnetic field. Neither consumes the
regression result or either paper's correlation and coefficient calculations.
Policy separately requires the two raw derivation relations and forbids the
source theorems from consuming established, nonvacuous, or ordinary structural
endpoints.
