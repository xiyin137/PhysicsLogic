# Canonical Generator Bracket Closure

`PhysicsLogic/Framework/CanonicalGeneratorBracketClosure.lean` is earned
independently by Dirac 1950 and Anderson-Bergmann 1951.

## Actual Canonical Actions

The `CanonicalConstraintAction` realization retains a ring of actual
observables, their evaluation on phase points, the Poisson operation, a
selected physical patch, and the constraint functions. Weak equality means
equal values on the resulting constraint surface. First-order equality also
retains every observable's bracket action at the selected point. The
`CanonicalPair` realization computes the bracket from polynomial partial
derivatives and proves that those derivatives are actual derivatives of
the evaluated functions.

Dirac pp. 130-131, 136, and 141 use a complete first-order constraint
description. `ConstraintCompletenessAt` makes that local representability
condition explicit: each weakly vanishing function has the same value and
bracket actions as a finite constraint-linear combination at each surface
point. Poisson's identity and the product rule then derive first-class
closure. No closure result is stored in the representation input. The source
adapter supplies the existing equation-(43) calculation; integrability and
orbit dimension still require their own inputs.

Anderson-Bergmann pp. 1021-1022 instead start with an invariant transformation
commutator and canonical extension. The action of a generator bracket is
derived from that commutator using the Poisson identity. Products of primary
constraints have zero value and action on the primary surface, so quadratic
additions preserve its canonical transformation without being globally equal
generators. The adapter derives the existing function-group calculation.
Hamiltonian compatibility, later constraint completion, and the continuum
field representation are not inferred.

`NonvacuousCanonicalActionClosureAt` additionally requires an actual surface
point and a generator with nonzero action on a selected observable, together
with the existing shared nonvacuous bracket-closure result.

The computed controls distinguish weak value from action, first-order
equality from global equality, and equality of surface actions from
substitution into arbitrary subsequent brackets. The singular description
`q^2+p^2=0` makes both `q` and `p` pass the constraint-bracket test while
`{q,p}=1`; it fails the completeness input rather than disproving the guarded
theorem. The independent consumer proves completeness for `p=2`, derives
`{p-2,q(p-2)}=-(p-2)`, and verifies nonzero action and Hamiltonian translation.
Its changing canonical position readout is not asserted to be gauge invariant.
No physical-state equivalence or inequivalence is inferred from that change.

The context owns one selected canonical system, admissible-generator
predicate, and paper-local bracket-result relation. Its unique proof-free
`selectedModel` stores those three values and all three context selection
relations. The setup evaluates the relations retained by the model. Exact
semantics is additionally equality with the context-induced model, so a
candidate cannot select itself by supplying a different system, family,
bracket relation, or selection semantics. A separate calculation must then
show that the selected family is nonempty and that every pair of its
generators has an admissible bracket representative. The established result
retains exact selected semantics and that direct nonvacuous output, rather
than storing the implication-valued calculation contract. The complete setup,
calculation, and route are reconstructed from those retained facts. The
model-native
`NonvacuousCanonicalGeneratorBracketClosureAt` proposition then projects the
selected system, selected family relation, selected bracket relation,
inhabited family, and pairwise closure directly from the proof-free model,
rather than accepting an implication-valued calculation whose setup might be
false.

The complete route also realizes
`DirectStructuralCanonicalGeneratorBracketClosureExplanationAt`. Its typed
constraint and distinct phenomenon both retain the selected system,
admissible-generator family, and bracket relation. Constraint satisfaction
additionally requires the exact selected canonical setup and paper-local
closure calculation; the phenomenon records only an inhabited family and
pairwise admissible bracket representatives. A finite countermodel preserves
the latter closure while deleting canonical-system selection, so occurrence
does not reconstruct the structural explanation. No gauge, symmetry,
Hamiltonian-closure, or integrability interpretation is inferred.

## Source-Sensitive Provenance

The framework also separates a shared closure phenomenon from the original
derivation that earns it. A proof-free
`CanonicalGeneratorBracketSourceConstraint` retains the exact selected model,
a source-derivation token, and a relation stating that the derivation obtains.
`source_derivation_and_applicable_route_realize_source_structural_canonical_generator_bracket_closure`
requires that relation together with the raw applicable route and executes the
route calculation directly. It does not reconstruct the result from an
established endpoint or an ordinary structural explanation. The resulting
source-sensitive explanation exposes its derivation and, by
`source_structural_canonical_generator_bracket_closure_explanation_entails_ordinary_explanation`,
forgets only that provenance while retaining the same selected canonical
route and bracket-closure phenomenon. It also entails nonvacuous closure,
while a finite countermodel has complete closure and its ordinary explanation
but no selected source derivation. Thus the endpoint does not determine its
provenance.

Dirac's source token denotes the p. 141 argument that combines a weak
constraint representative with the Poisson identity around equation (43).
Its narrow paper-local calculation stops at first-class pairwise closure,
before the p. 142 integrability and orbit argument. Anderson-Bergmann's token
denotes the p. 1022 commutator of invariant transformations, its canonical
expansion modulo terms quadratic in primary constraints, and equation (5.6).
Its narrow calculation stops at the invariant-generator function group,
before the separate Hamiltonian-bracket calculation on p. 1023. The two source
relations independently realize the same framework phenomenon without being
identified with one another.

## Source-Sensitive Constraint-Generator Composition

`SourceSensitiveCompletedConstraintGeneratorHandoffAt` composes this
framework with `ConstraintConsistencyCompletion` without reducing their
explanations to common output labels. It requires exact selection of both
external child contexts, the actual selected completed constraint and
generator, the source-ordered physical handoff, an independent
source-sensitive consistency explanation, an independent source-sensitive
generator explanation, and a third independently realized paper-local
handoff derivation.
`SourceSensitiveCompletedConstraintGeneratorClosureAt` additionally retains
both inhabited technical results. Separate projection theorems recover each
of the three derivations, and forgetting provenance retains the ordinary
ordered composition.

Dirac's handoff first completes the selected weak constraint family and then
uses the equation-(43) Poisson identity for its selected first-class
representative. Its Hamiltonian-bracket handoff predicate is false, so this
route never borrows Anderson and Bergmann's stronger premise. Their
generator-first handoff instead retains the invariant function-group
calculation, descriptor-dependent extension, quadratic-primary ambiguity,
independent Hamiltonian-bracket compatibility, and subsequent completion.
`source_sensitive_generator_first_composition_requires_hamiltonian_brackets`
proves that source-sensitive provenance does not eliminate that separate
physical obligation.

An inhabited countermodel keeps the ordinary completed composition, Dirac's
completion-first order, the absence of Hamiltonian-bracket compatibility,
and both independently sourced child explanations while making the selected
handoff derivation false. The source-sensitive composed result is then
impossible: neither child explanation reconstructs the third argument.

Dirac realizes the model data by the first-class constraints and
`poissonBracketResult` selected in section 9, with the closure argument on
p. 141 around equation (43). Anderson-Bergmann realizes them by invariant
canonical generators and `generatorPoissonBracketResult`; their pairwise
function-group conclusion occurs on p. 1022 after equation (5.6). Their
paper adapters independently realize ordinary and source-sensitive structural
explanations by constructing the applicable routes from their narrow original
calculations. Their separate p. 1023 Hamiltonian-closure calculation
remains paper-local, as do
Dirac's integrability, gauge interpretation, and both papers' stronger
constraint consequences.

The shared claim family has eight cases: exact selected semantics, setup,
selected family and bracket, calculation, route applicability, nonemptiness,
pairwise closure, and the established result. Both adapters transfer all eight
through explicit theory/model/world grounding. Grounding requires an actual
canonical-generator setup together with pre-calculation theory-use,
representation, and conditional-transfer inputs, but assumes no bracket
calculation or output. A false-setup model cannot be grounded. A separate
setup-complete, nonclosed model can be grounded and can declare every
theory/world claim while the route remains false. The false-setup model still
has a vacuously true implication-valued calculation and therefore fails the
direct nonvacuous proposition. Direct
mutation theorems change each of the three selected data values and each of
the three context selection relations independently, and now prove that every
change destroys the model-native nonvacuous result. A concrete finite model
exhibits admissible left and right generators together with an admissible
bracket result. Route-activity theorems separately show that every mutation
changes a predicate consumed by setup, while an exact-retention audit rejects
every changed model.

The paper-local boundary witnesses preserve what closure does and does not
buy. Anderson-Bergmann retains a nonempty invariant-generator family, an
available bracket representative, and Hamiltonian-bracket closure while a
selected completed constraint evolves from value zero to value one. Dirac's
first-class witness uses a value-sensitive relation on two phase points that
represent distinct physical states, so first-class relatedness does not by
itself supply physical-state identification. These tests do not encode
closure or gauge interpretation by a status label or `Unit` truth table.
