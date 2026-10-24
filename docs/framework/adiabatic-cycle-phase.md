# Adiabatic Closed-Cycle Phase

`PhysicsLogic/Framework/AdiabaticCyclePhase.lean` extracts the minimal
closed-cycle phase logic independently used by Berry 1984 and
Arovas-Schrieffer-Wilczek 1984.

The shared setup requires:

- a family depending on a parameter space;
- a selected closed cycle in that space;
- sufficiently slow traversal;
- a selected sector transportable along the cycle;
- return of the family to an equivalent form.

A paper-local calculation must then establish:

- an additional cycle phase;
- its distinction from the ordinary dynamical phase;
- independence from traversal duration.

The proof-free context owns the selected family, parameter space, cycle,
sector, and phase as well as all nine relation families used by the route. Its
semantic-retention proposition identifies a candidate with that one
context-selected model; a candidate cannot choose its own physical indices.
Separate five-index and nine-relation sensitivity theorems, combined into the
fourteen-component audit, prove that replacing any selected object or relation
violates exact semantics.

The output-led established proposition is exactly selected semantics plus all
six setup facts and all three phase outputs in
`NonvacuousAdiabaticCyclePhaseAt`. Its eight-constructor
claim type includes the distinction from the dynamical phase explicitly.
Countermodels show that setup alone does not produce a phase and that an extra
phase without duration independence does not realize the shared result.

The complete route also realizes
`DirectStructuralAdiabaticCyclePhaseExplanationAt`. Its typed constraint
retains the selected family, parameter space, cycle, sector, and phase. It is
satisfied only by the exact selected model with the complete slow closed-cycle
setup and phase calculation. The distinct phenomenon retains the selected
family, cycle, sector, and phase together with phase production, dynamical-
phase distinction, and traversal-duration independence. Berry and
Arovas-Schrieffer-Wilczek independently realize this narrow projection from
their paper-local routes.

## Source-Sensitive Provenance

The ordinary structural explanation deliberately forgets which primary-paper
derivation established the shared route. The proof-free
`AdiabaticCyclePhaseSourceConstraint` restores that information by retaining
the exact selected cycle-phase model, a paper-local derivation token, and the
raw proposition that the named derivation obtains. The generic theorem
`source_derivation_and_applicable_route_realize_source_structural_adiabatic_cycle_phase`
combines that raw source proposition directly with route applicability. It
does not consume an established result, a nonvacuity projection, or the
ordinary structural explanation.
The accessor
`source_structural_adiabatic_cycle_phase_explanation_exposes_derivation`
recovers the paper-local relation, while
`source_structural_adiabatic_cycle_phase_explanation_entails_ordinary_explanation`
forgets only that relation and retains the same slow-cycle route and
nondynamical-phase phenomenon.

Berry's source relation is the discrete nondegenerate instantaneous-eigenstate
transport and dynamical/geometrical phase-separation argument on pp. 45-47,
eqs. (1)-(6). It excludes the later curvature, gauge, interference, spin, and
Aharonov-Bohm calculations. Arovas-Schrieffer-Wilczek's source relation is the
normalized localized-quasihole transport and state-inner-product phase
derivative on p. 722, eqs. (5)-(7). It excludes the later density, charge,
two-quasihole exchange, and statistical-potential calculations.

The source-sensitive explanation entails the direct nonvacuous cycle-phase
content. Its converse fails: a finite completed-cycle model realizes the
common route and ordinary structural explanation while its source relation is
false. A shared endpoint therefore cannot reconstruct which derivation
produced it.

The implication-valued phase-calculation contract and complete technical route
are reconstructed afterward by checked projections. They are not stored in
the established result. A
separate countermodel has a vacuously true phase-calculation implication while
setup is false, and proves that this does not yield the direct proposition.
All three terminal phase predicates nevertheless hold in that model, so the
phase phenomenon obtains while the structural explanation fails. Terminal
phase properties therefore do not reconstruct parameter dependence or the
slow closed-cycle setup.

A finite Bool model realizes the direct proposition and the output-led
established result. Exhaustive index and
relation enums show that changing any of the five selected physical values or
any of the nine relation families destroys direct semantics. The older
fourteen-component audit remains useful for exact context-selected model
retention, but it is no longer the only evidence that the fields matter.

The selected calculation model is also kept distinct from the theory that uses
it and the physical system it represents. Berry grounds the model in quantum
adiabatic spectral theory and a selected interferometric quantum system.
Arovas-Schrieffer-Wilczek grounds it in quasihole adiabatic transport and a
selected Hall quasihole. Both clients name their exact fourteen-component
models and prove definitional semantic-retention certificates. Their
paper-local setup adapters combine those certificates with Berry's full
adiabatic-cycle setup or the Hall paper's represented normalized slow
quasihole transport. Their interpretations identify the theory and world and require the exact named
model, but do not assume the established technical result. The shared
`toTheoryModelContext` additionally retains exact selected semantics in model
entailment, theory membership, and world representation.

`theory_model_inputs_establish_grounding` consumes the exact selected
slow-cycle setup, explicit paper-local theory use and world representation,
and conditional transfers of model claims. It consumes no phase calculation,
route applicability, or established phase. Both paper adapters
delegate to this constructor through named model-input grounding theorems.
Grounding and the phase calculation are therefore independent inputs.

Both papers expose named certificates transferring every shared setup,
calculation, phase-separation, duration-independence, applicability, and
established-result claim through `theoryEntails` and `trueIn`.
They also expose named direct-nonvacuity certificates delegated to the generic
projection, anchored to Berry pp. 45-47 and Arovas-Schrieffer-Wilczek p. 722.

Further countermodels show that exact selection without setup cannot ground,
that selected setup can ground while every phase output remains false, and
that a completed cycle-phase calculation does not
by itself identify a containing theory or represented world, and that merely
declaring the final phase claim at theory and world level does not reconstruct
the missing paper-local setup and calculation. A positive converse model has
complete grounding for the exact selected model while its phase calculation
and technical route are false.

The component deliberately does not require a local connection, curvature,
gauge convention, representative orbit, interference experiment, electric
charge interpretation, or statistics interpretation. Berry's stronger
connection-and-curvature route remains in `Framework/AdiabaticHolonomy`;
Arovas-Schrieffer-Wilczek supplies separate paper-local bridges from the
cycle phase to fractional charge and exchange statistics.
