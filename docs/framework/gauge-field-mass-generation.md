# Gauge-Field Mass Generation

`PhysicsLogic/Framework/GaugeFieldMassGeneration.lean` is earned
independently by Englert-Brout 1964 and Higgs 1964.

## Shared Route

The shared route selects:

1. a locally gauge-invariant system in a qualified regime;
2. a broken vacuum with nonzero order parameter;
3. one generator rotating the vacuum and one residual generator stabilizing it;
4. distinct generators and distinct gauge fields associated with those two
   directions;
5. a paper-local mass calculation retaining generated mass and gauge
   invariance;
6. a paper-local bridge identifying the broken-direction massive field and
   its longitudinal-mode source;
7. a separate residual-masslessness calculation and scope assessment.

The exact selected model retains eleven selected physical values and fourteen
proposition-valued relation families. Exact selection remains separate from
the direct physical endpoint.

`NonvacuousGaugeFieldMassGenerationAt` drops exact context equality and
keeps the actual setup and the realized mass, invariance, broken-direction,
residual-massless, longitudinal, and scope outputs. Unequal broken/residual
generators and unequal associated gauge fields are part of the setup. The
endpoint stores no implication-valued calculation or bridge contract.

`EstablishedGaugeFieldMassGenerationAt` is exactly selected semantics plus
that direct endpoint. `established_gauge_mass_exposes_complete_route`
reconstructs the calculation, bridge, residual, and scope contracts from the
realized outputs, so downstream route clients lose no information without
confusing a derivation contract with its physical conclusion.

A false-setup countermodel makes all calculation contracts true vacuously
while the direct endpoint fails. A route-shaped finite model inhabits the
endpoint, and typed mutation theorems show that changing any of the eleven
selected values or fourteen relation families destroys it.

## Mechanistic Explanation

The direct endpoint projects into `Paradigm/ExplanationModes` through four
typed roles. `BrokenDirectionGaugeFieldComponent` retains the selected gauge
field, vacuum-moving generator, group, and system.
`BrokenVacuumMassGenerationActivity` retains the vacuum order,
longitudinal-mode source, and selected mass datum; its activity relation is
the physical longitudinal response. The separate mass calculation belongs to
prediction. `BrokenResidualVacuumOrganization`
retains the locally gauge-invariant nonzero-order vacuum together with
distinct broken/residual generators and associated gauge fields.
`SelectiveGaugeFieldMassGenerationPhenomenon` retains the massive broken
direction, massless residual direction, generated mass, and longitudinal
source.

`nonvacuous_gauge_mass_generation_realizes_mechanistic_explanation` consumes
the complete direct endpoint before establishing `MechanisticallyExplains`.
A finite countermodel keeps the selected component, longitudinal activity,
massive/massless production, longitudinal response, and prediction true while
making the selected system invalid. Without the organized broken vacuum, the
mechanistic conclusion fails. The projection therefore explains selective
gauge-field mass generation conditional on a broken vacuum. It does not
explain the origin of symmetry breaking, identify one universal scalar model,
or strengthen either paper's approximation and quantum scope.

Theory-model grounding is setup-bounded. It requires exact selected semantics
and the shared gauge-mass setup, but it does not require or imply a mass
calculation, massive broken direction, residual masslessness, longitudinal
response, qualified scope, or complete technical route. A false-setup model
cannot be grounded, while a setup-complete model with false mass outputs can
be grounded independently.

## Source-Sensitive Explanation

`GaugeFieldMassGenerationConstraint` is the proof-free ordinary constraint: it
retains the selected broken/residual generators, vacuum and order parameter,
massive and residual gauge fields, longitudinal mode, generated mass, and
regime, but no proof or terminal output.
`GaugeFieldMassGenerationSourceConstraint` conservatively adds a typed
paper-local derivation token and a proposition-valued claim that the
derivation obtains. Satisfaction additionally requires that claim and the
complete applicable shared route.

Englert-Brout's source token denotes the eleven raw inputs forming the assumed
broken vacuum, lowest-order polarization, compact-generator selection, chiral
input consumed by the final scope route, rotated-vacuum interpretation, and
qualified scope. Higgs's distinct token denotes eleven raw inputs forming the
broken U(1) vacuum, linearized classical calculation, zero-coupling mode
conversion, semisimple selection, and classical plus conjectural quantum
scope. Their raw-input adapters first build
`GaugeFieldMassGenerationRouteApplicableAt`; that route then yields the
ordinary mechanistic explanation, the ordinary structural explanation, and,
together with the realized source token, the source-sensitive structural
explanation.

The necessitated phenomenon is the same selected massive broken direction,
massless residual direction, generated mass, and longitudinal response for
both papers. The checked accessor recovers the source relation, while
`source_structural_gauge_field_mass_generation_explanation_entails_ordinary_explanation`
forgets only that provenance and retains the same selective gauge-mass route
and phenomenon. The derivations are not thereby identified. The
`completed_gauge_mass_route_without_source_derivation_has_no_source_structural_explanation`
countermodel realizes the complete shared route and phenomenon while making
the source predicate false. Thus shared output cannot manufacture derivational
provenance.

## Paper Boundaries

Englert-Brout supplies a lowest-order broken-vacuum polarization route and a
compact-group rotating/stabilizing-generator distinction. Higgs supplies a
linearized classical field-equation route and a semisimple broken/residual
direction distinction. Their polarization tensors, Lagrangians, Ward
identities, mass formulas, group-specific examples, approximation scopes, and
quantum-status qualifications remain paper-local.

The adapters do not identify a simple-model mass with a non-Abelian component
mass. Englert-Brout retains an `abelianGeneratedMass` for the one-parameter
calculation and a separate selected `generatedMass` for the compact-group
mass matrix. Higgs retains the U(1) `gaugeBosonMass` and a separate
`semisimpleGaugeBosonMass` for the SU(3)-style component pattern. In each
adapter, shared setup reconstructs the paper-local group setup, the
group-level calculation produces the selected mass and maintained gauge
invariance, and a named mass-to-direction bridge supplies the massive broken
field. Residual masslessness and the longitudinal bridge remain separate
outputs.

## Logical Cautions

- A broken vacuum does not calculate a gauge-field mass.
- A massive broken direction does not make residual fields massive.
- A mass output does not supply the longitudinal-mode bridge.
- Mass, residual, longitudinal, and scope outputs do not reconstruct the
  organized broken vacuum required for a mechanistic explanation.
- The mechanism explains gauge-field mass generation conditional on a broken
  vacuum, not why the vacuum broke.
- A completed shared route and selective mass phenomenon do not establish
  either paper-local derivation.
- An Abelian or U(1) mass is not automatically the selected mass of a
  compact or semisimple broken component.
- Implication-valued calculations can hold with false setup; the direct
  endpoint rejects that case.
- Grounding requires the selected broken-vacuum setup but not a gauge-mass
  conclusion.
- A completed technical route does not supply theory/model/world grounding.
- Grounding and declared theory/world claims do not reconstruct the technical
  route.

The two paper adapters now witness these boundaries with source-shaped finite
models. Englert-Brout retains a non-null momentum, reduced polarization
components, Abelian pole mass, compact generator-square expectation, broken
Ward term, longitudinal residue, pseudovector mass, vector subtraction, and
typed perturbative status. Higgs retains one transformed-vector component,
its divergence and field-strength divergence, the two uncoupled masses and
Goldstone identification, broken and residual direction masses, and typed
classical-versus-quantized status. These values make the invalid converses
meaningful under renaming; no Abelian formula, chiral subtraction, or
linearized-field equation is promoted into the shared framework.

## Independently Audited Source-Valued Mass Witnesses

The neutral inference and paper-adapter interfaces remain unchanged. An
independently governed physical witness layer now retains the original
calculations as explicit value-level predicates, without asserting that
their formulas follow from the common route.

Englert-Brout's Abelian branch takes `e = 2`, `v = 3`, and momentum `(1,0)`.
Its longitudinal polarization vanishes, the transverse component is `36`,
and the imaginary Fourier coefficient retains the literal `(2 pi)^4`
normalization. Its Abelian mass square is `e^2 v^2 = 36`. The separate
compact-group branch instead has broken generator expectation `-9`, broken
mass square `9`, and residual expectation and mass square zero. A third,
chiral branch retains positive fermion mass and longitudinal Ward residue,
massive pseudovector mass square `16`, and an ordinary vector that remains
massless. The broken vacuum is assumed, the calculation is lowest order,
and no all-orders quantum result is claimed.

Higgs's classical U(1) branch separately retains
`B = A - (ev)^(-1) dphi = 5 - (1/6) 6 = 4`, zero transformed divergence,
and the explicit field equation `-144 + 36 B = 0`. The vector mass is `6`,
whereas radial curvature `4` gives scalar mass `12`; neither determines the
other. The zero-coupling limit restores the uncoupled massless scalar, while
the independent semisimple branch has broken component mass square `16` and
residual mass square zero. Gauge invariance persists throughout. Independent
mutations reject longitudinal polarization, missing Fourier normalization,
conflated Abelian/compact masses, massive residual directions, missing Ward
residue, the wrong gradient coefficient, omitted field-strength divergence,
equal scalar/vector masses, and a nonzero-coupling Goldstone limit.
