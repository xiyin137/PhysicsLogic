# Higgs 1964

## Primary Source

- Peter W. Higgs, *Broken Symmetries and the Masses of Gauge Bosons*,
  Physical Review Letters **13** (1964), 508-509,
  DOI `10.1103/PhysRevLett.13.508`.
- `references/paradigm/qft/higgs-1964/` contains the APS version of record,
  extracted reading text, provenance, and checksums.

No author TeX exists. Source anchors use the original journal pagination.

The shared-route anchors are the linearized small-oscillation equations
(2a)-(2c), the massive vector equation (4), the residual massless fields in
the SU(3) example, and the p. 509 qualification that quantized particle-mass
conclusions are conjectures based on linearized classical equations.

## Target

Parse seven source-ordered routes:

1. define the locally gauge-invariant two-scalar U(1) model and select a
   nonzero broken vacuum;
2. linearize the classical field equations and obtain a transverse vector
   with mass proportional to the coupling and vacuum value;
3. identify the longitudinal vector mode with the Goldstone scalar in the
   zero-coupling limit;
4. extend the selection rule to semisimple groups, with massive broken
   directions and massless residual directions;
5. retain the expected further breaking, incomplete multiplets, composite
   scalar extension, and deferred detailed phenomenology;
6. retain the explicit statement that nothing is proved about the quantized
   theory and that particle masses are conjectural;
7. combine the routes without converting linearized classical equations into
   an all-orders quantum result.

## Logical Cautions

- The calculation is performed on linearized classical field equations.
- The zero-coupling mode identification is distinct from the finite-coupling
  mass calculation.
- Residual unbroken generators retain massless gauge fields.
- The incomplete-multiplet and further-breaking claims are expectations.
- Quantized particle masses are explicitly classified as conjectures.

## Lean Semantics

`PhysicsLogic/Papers/Higgs1964.lean` defines the U(1), linearized, coupling
limit, semisimple, outlook, and quantization-scope routes. Together with
Englert-Brout 1964 it realizes `Framework/GaugeFieldMassGeneration.lean`.
Its small-oscillation selection, linearized field-equation calculation, and
classical-versus-quantized scope qualification remain explicit in the adapter
rather than being replaced by a route label. The Lagrangian, equations, field
redefinition, SU(3) example, and mass formulas remain paper-local. The U(1)
`gaugeBosonMass` is now separate from the selected
`semisimpleGaugeBosonMass`; the SU(3)-style component pattern is not silently
identified with the earlier U(1) bare mass.

The linearized U(1) route now also retains a componentwise value-level
shadow of original p. 508 equations (3)-(4): the transformed-vector
component equals the gauge component minus the selected Goldstone-gradient
term, the transformed vector divergence vanishes, and the field-strength
divergence plus the massive-vector term vanishes. The Goldstone-gradient
coefficient in the transformed vector variable is `(e phi_0)^(-1)`, the
mass-squared coefficient in equation (4) is `e^2 phi_0^2`, and the stated
bare vector mass is `e phi_0`, on the explicit nonzero coupled branch. The
derivative values remain imported mathematical data and the equation
derivation remains in the transformed-field-equation calculation; the new
equalities prevent that calculation name from standing in for the printed
equations and mass coefficients.

The adapter assigns all eleven selected physical values in its paper-local
context and uses that context's unique `selectedModel`. All eleven index
mutations and all fourteen
route-relation mutations fail the original context's exact selected
semantics; a candidate cannot certify itself by choosing alternate data. The
shared `NonvacuousGaugeFieldMassGenerationAt` endpoint now drops
that exact equality certificate and retains the setup, mass and invariance
outputs, broken-direction response, residual masslessness, longitudinal
response, and qualified scope directly on one model. Distinct generator and
gauge-field roles are premises of that setup. It stores no implication-valued
calculation or bridge contract; those contracts are reconstructed from the
outputs. A false-setup countermodel blocks vacuous
implication-only success, while typed finite mutations show that each of the
eleven selected values and fourteen relation families destroys the direct
endpoint. The semisimple setup states explicitly that the broken and residual
generators, and their massive and massless gauge fields, are distinct. The
shared established result is exactly selected semantics plus the model-native
nonvacuous result.
The shared setup is consumed by
`shared_gauge_mass_setup_recovers_semisimple_extension_setup`, which restores
the common semisimple premises while leaving representation choices
paper-local. The replayed semisimple calculation produces its own selected
mass, and `SemisimpleMassiveDirectionBridge` consumes that mass result before
the broken-direction conclusion is exported.
Its grounding adapter accepts the selected shared setup independently of the
mass result; it neither consumes nor manufactures a technical conclusion.

The complete semisimple route now also realizes
`DirectMechanisticGaugeFieldMassGenerationExplanationAt`. The typed mechanism
uses the broken-direction gauge field as component, the Goldstone-limit
longitudinal response as activity, the selected nonzero broken vacuum with
distinct residual directions as organization, and the selective
massive/massless gauge-field pattern as phenomenon; the semisimple mass
calculation supplies prediction. It does not explain why the vacuum was selected, identify the
semisimple component mass with the U(1) bare mass, or upgrade the linearized
classical calculation into a proved quantized-particle result.

`SourceMap.lean` records twenty-one atoms in seven routes. `Coverage.lean`
interprets every atom and certifies every route. Its exhaustive theorem starts
from the fourteen raw paper-local setup, calculation, bridge, expectation,
deferral, assessment, and conjecture inputs and constructs the seven route
certificates in dependency order.

The outlook and quantization-scope atoms are propositionally distinct rather
than duplicated labels. `PhenomenologicalOutlookExpectation` carries further
breaking, photon, incomplete-multiplet, and composite-scalar expectations,
while `PhenomenologicalOutlookDeferral` carries only the deferred detailed
phenomenology. `ClassicalScopeAssessment` records the classical treatment and
missing quantized proof, while `QuantumMassConjecture` separately records the
mass conjectures, their linearized basis, and the independent lowest-order
agreement.

The source graph keeps each downstream physical setup local to its own stage.
The broken U(1) vacuum is consumed explicitly by the linearized calculation;
the established linearized result is consumed explicitly by the zero-coupling
and semisimple routes; the semisimple selection is consumed explicitly by the
phenomenological outlook; and the linearized, zero-coupling, and semisimple
outputs are explicit inputs to the quantization-scope assessment. Semantic
coverage uses predecessor certificates only to establish dependency
availability; every result step reconstructs its inherited and local
propositions from the exact checked premise map rather than extracting
outputs from a completed certificate or accepting them again as free theorem
parameters. The final assessment similarly reconstructs all six established
route outputs from the complete-step premise map.
The vacuum selection, linearized calculation, zero-coupling bridge,
semisimple calculation, outlook expectation, outlook deferral, classical-scope
assessment, and quantum-mass conjecture remain independent implication-shaped
contracts. Only their result steps apply them to the exact inherited outputs
and local setups.

## Classical Equation And Quantum-Pole Audit

The equation-(4) countermodel retains nonzero coupling, vacuum order, and
transformed vector, together with zero vector divergence. Its field-strength
divergence is `0`, so the actual equation-(4) left-hand side is `1` rather
than `0`. A Boolean name for a mass calculation therefore cannot substitute
for the displayed equation and its `e^2 phi_0^2` coefficient.

The independent classical-versus-quantum witness sets `e = phi_0 = 1`,
transformed vector `B = 1`, vector divergence `0`, and field-strength
divergence `-1`. It therefore solves the actual linearized massive-vector
equation and has classical mass square `1`. Its independently selected
inverse propagator is `D^{-1}(s) = s`; at the proposed quantum mass square
`s = 1` it is `1`, not `0`, even though the candidate residue is positive.
Thus the classical calculation does not itself establish the quantum vector
pole. These are logical countermodel values, not propagator data or a claim
that Higgs's actual quantized model lacks a massive particle.

The semisimple-direction witness retains the separate U(1) mass, positive
broken-direction mass, and zero residual-direction mass. Residual masslessness
is therefore a checked physical mass value, not a generator-role truth table.

## Acceptance

- The original APS paper and extracted text are checksum-audited.
- Every claim and substantive inference has a journal-page anchor.
- All seven routes terminate in checked semantic certificates.
- The source graph has an exact checked predecessor structure from broken
  vacuum through linearized mass, its zero-coupling and semisimple branches,
  the semisimple outlook, and the three-input quantization scope.
- Outlook expectation, deferred phenomenology, classical proof scope, and
  quantum mass conjecture are distinct proposition-valued contracts rather
  than duplicated source-map labels.
- Implication-shaped selections, calculations, bridges, expectations,
  deferrals, and assessments are independent hypotheses; result steps alone
  apply them to exact selected inputs.
- Downstream setup steps are route-local; established predecessor physics is
  consumed by calculation and conclusion steps through explicit dependencies.
- Semantic coverage reconstructs all inherited vacuum, linearized-mass,
  zero-coupling, semisimple, outlook, and quantization-scope outputs from
  checked step premise maps before assembling the complete result; route
  certificates are used only for dependency availability.
- Approximate, deformational, interpretive, expected, deferred, open, and
  conjectural status is preserved.
- The linearized route separately exports the p. 508 equation-(3)-(4)
  coefficient bundle, and a named gauge-mass calculation cannot substitute
  for the displayed `e^2 phi_0^2` coefficient.
- The remaining paper-local countermodels retain the source physics rather
  than truth-value tokens: a nonzero coupled vacuum with the transformed-field
  relation and vanishing divergence can still falsify equation (4); a correct
  finite-coupling vector mass can coexist with a massive uncoupled scalar and
  failed Goldstone-longitudinal identification; a correct U(1) mass can
  coexist with a zero broken-direction mass and a massive residual direction;
  a separately checked positive broken mass can coexist with a genuinely
  massless residual direction; and a solved classical equation with the exact
  mass coefficient need not provide a zero of an independently selected
  quantum inverse propagator. No mass-status or generator-role truth table
  supplies these distinctions. The two grounding non-implications reuse the
  shared framework's completed-route and grounded-without-route
  countermodels.
- The shared adapter proves context-owned exact model retention and
  independent grounding, and its semisimple route proves the shared
  nonvacuity certificate.
- The direct nonvacuous endpoint is independent of exact model equality; a
  false-setup countermodel and exhaustive eleven-index/fourteen-relation
  mutation audits protect that distinction.
- Source, policy, build, formal-logic, and axiom audits pass.
