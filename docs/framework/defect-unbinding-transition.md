# Defect-Unbinding Transition

`PhysicsLogic/Framework/DefectUnbindingTransition.lean` captures the narrow
first-transition route independently realized by the original
Halperin-Nelson 1978 and Young 1979 papers.

## Reuse boundary

The two papers share the following inference:

1. a selected low-temperature phase has bound defect pairs, suppressed
   defect fugacity, and nonzero long-distance rigidity;
2. a paper-local recursion calculation gives growing fugacity and vanishing
   stiffness in the higher-temperature regime;
3. a distinct paper-local bridge interprets that flow as defect unbinding,
   occurrence of the new phase, and loss of long-distance rigidity.

Halperin-Nelson's quadratic-fugacity calculation and Young's self-consistent
vector-Coulomb-gas calculation are not identified. Their approximation scope,
critical exponents, elastic formulas, correlation laws, substrate analyses,
and later disclination claims remain paper-local.

The output-led `EstablishedDefectUnbindingTransitionAt` proposition is exact
selected semantics together with
`NonvacuousDefectUnbindingTransitionAt`. This direct endpoint requires the
selected ordered phase, suppressed ordered-regime fugacity, ordered rigidity,
both higher-regime flow outputs, defect unbinding, the unbound phase, and lost
rigidity to hold together at one calculation model. An implication-valued
interpretation bridge is therefore not enough by itself. The complete route is
reconstructed from those realized facts; it is not stored inside the result.

The same direct endpoint realizes
`DirectMechanisticDefectUnbindingExplanationAt`. Four typed roles remain
distinct: the bound defect pair is the component; fugacity growth together
with stiffness loss is the activity; the selected ordered-to-unbound phase
data form the organization; and defect unbinding into the new phase with lost
long-distance rigidity is the phenomenon. Halperin-Nelson's quadratic-
fugacity route and Young's self-consistent vector-Coulomb-gas route
independently realize this narrow mechanism. It is not a realization of the
generic RG contracts, which require scale-indexed flow or prediction data not
retained here.

## Source-sensitive mechanism

The ordinary mechanistic projection retains only the roles genuinely repeated
by both papers. It therefore cannot by itself identify which recursion
derivation produced the selected flow. The proof-free
`DefectUnbindingDerivationSourceActivity` retains the same flow activity
together with a typed paper-local derivation and an independent proposition
asserting that the derivation obtains.

Halperin-Nelson realizes its source activity from the smooth triangular-solid
setup, phonon/dislocation elastic decomposition, lattice Burgers-vector and
neutrality calculation, recursion through quadratic order in fugacity,
unbinding bridge, and explicit perturbative-fugacity scope. Young realizes a
different source type from bound-pair screening, self-consistent coupling and
fugacity equations in the triangular vector Coulomb gas, the flow and
unbinding bridge, and an independent three-elastic-constant periodic-substrate
derivation that is checked against the general vector-gas recursions.

Neither theorem consumes an established transition or the ordinary
mechanistic explanation. The checked theorem
`source_mechanistic_defect_unbinding_explanation_entails_ordinary_explanation`
forgets only derivation provenance and recovers
`DirectMechanisticDefectUnbindingExplanationAt` from the same bound pair,
flow activity, phase organization, unbinding production, and rigidity-loss
prediction. A finite converse model completes the common route, establishes
the transition, and realizes the ordinary mechanism while setting an
independent source relation to false. Thus the shared endpoint cannot
reconstruct either derivation or identify the two source routes.

## Source-sensitive composition

The neutral-defect, logarithmic-thermodynamic, and transition stages also
compose through `NeutralLogarithmicDefectUnbindingHandoff`. The ordinary
`NonvacuousNeutralThermodynamicsGroundedDefectUnbindingAt` endpoint requires
all three nonvacuous child results, exact selected-description/regime/species
alignment, and the paper-local screening/flow handoff. It does not infer
unbinding from neutrality or from a bare logarithmic free-energy estimate.

The stronger
`SourceSensitiveNeutralThermodynamicsGroundedDefectUnbindingAt` retains that
ordinary endpoint together with the source-sensitive neutral,
thermodynamic, and transition explanations and one separately typed
derivation for the cross-stage handoff. Kosterlitz-Thouless supplies a new
dielectric-breakdown/dissociation transition token and a scalar-vortex
composition token; Halperin-Nelson supplies its smooth-solid,
quadratic-fugacity, equations-(3)--(5) handoff token; Young supplies its
self-consistent physical/general vector-gas, recovery, equations-(25)
handoff token. A checked forgetful theorem recovers the ordinary composition.
A finite countermodel keeps the ordinary composition and all three child
source explanations while making the handoff derivation false, so completed
stage outputs cannot manufacture provenance for their paper-local join.

## Exact model

`DefectUnbindingCalculationModel` is proof-free. It retains eight selected
indices: the description, two phases, two regimes, defect species, fugacity,
and stiffness. It also retains all eight relation families used by the route:

- regime validity and phase occurrence;
- bound defect pairs;
- flow to zero and flow to large coupling;
- defect-pair unbinding;
- presence and loss of long-distance rigidity.

The context itself owns the selected description, ordered and unbound phases,
ordered and unbound regimes, defect, fugacity, and stiffness.
`selectedModel` is generated from those eight values and the context's eight
relation families. Each paper binds those fields to its paper-local objects,
uses that unique model, and proves `SelectedDefectUnbindingSemanticsAt` by
reflexivity. Route applicability consumes this certificate through
`SelectedBoundDefectPhaseAt`; a caller cannot choose a different candidate
model and certify it merely because its own fields agree with themselves.

The 17-case `DefectUnbindingClaim` family exposes exact semantics, the bound
phase and each of its premises, both high-regime flow outputs, the
interpretation bridge, route applicability, all three transition outputs, and
the direct nonvacuous endpoint and established transition.

## Grounding and separation

The calculation, theory using it, and represented solid remain distinct.
`theory_model_inputs_establish_grounding` consumes the exactly selected,
inhabited ordered bound-defect phase, paper-local theory use, world
representation, and conditional claim transfer. It cannot consume the
high-regime flow calculation, interpretation bridge, applicable route, or
established transition. Grounding exposes its bound-phase setup explicitly.

Countermodels establish that bound pairs do not produce the high-regime
flow, an implication-valued bridge can be vacuous without that flow, the flow
does not supply its physical interpretation, one defect species does not
establish another defect transition, selected-regime validity is not global
validity, technical completion does not manufacture grounding, and grounding
or declared theory/world claims do not reconstruct the route. A direct
countermodel additionally proves that a vacuous bridge does not establish the
nonvacuous endpoint. Exact selection without an inhabited bound phase cannot
ground the model, while an inhabited bound phase can be grounded with every
unbinding output false. A stronger mechanistic countermodel retains the
selected high-regime flow, defect unbinding, new phase, and rigidity loss but
removes the ordered bound-defect organization, so terminal outputs do not
manufacture a mechanism. One 16-field mutation audit changes every retained index
and relation independently and proves that each changed model fails the
context-owned exact-semantics certificate. A separate finite Bool model and
16-component direct audit show that every selected index and relation is also
active in the nonvacuous endpoint itself.

The two paper-local formula countermodels retain their distinct physical
domains and partial recursion content. Halperin-Nelson keeps positive elastic
and critical scales, nonnegative fugacity, the bulk and fugacity flows, and
the inverse-elastic coupling definition while falsifying the independent
shear flow and critical elastic relation. Young keeps the admissible critical
domain, fugacity flow, reduced-variable definitions, and both near-critical
flow equations while falsifying the inverse-stiffness flow and the
critical-coefficient/separatrix relations. The non-implications therefore
remain meaningful without their formula names.
