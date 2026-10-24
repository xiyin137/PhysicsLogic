# Parent-Action Dual Reduction

`PhysicsLogic/Framework/ParentActionDualReduction.lean` is the narrow shared
technical component independently realized by Rocek-Verlinde 1991 and de la
Ossa-Quevedo 1992.

Its route selects a description, system, symmetry, original action, parent
action, dual action, auxiliary field, constraint field, and validity regime.
The route then requires:

1. a valid original description of the selected system;
2. a selected symmetry acting on the original action;
3. a parent action that gauges that symmetry;
4. a constraint field imposing flatness of the auxiliary field;
5. admissible gauge fixing;
6. a paper-local calculation showing that constraint-field elimination
   recovers the original action;
7. a separate paper-local calculation showing that auxiliary-field
   elimination produces the dual action.

The proof-free exact model retains all nine selected indices and the eight
relation families used by this route. The established result is output-led:
it retains exact selected semantics and
`NonvacuousParentActionDualReductionAt`, the model-native conjunction in
which validity, system description, symmetry action, parent gauging,
flatness, gauge fixing, original recovery, and dual production all hold
directly at the selected model. Checked projections reconstruct the complete
setup, both implication-valued calculations, and route applicability from
those direct facts.

The framework additionally gives the two eliminations separate typed
realization semantics. Both begin from a
`ParentActionReductionMicrodescription`, which retains the selected original
description, system, symmetry, original and parent actions, fields, and
regime. Constraint-field elimination realizes a
`RecoveredOriginalActionDescription` exhibiting the selected original-action
behavior. Auxiliary-field elimination independently realizes a
`ProducedDualActionDescription` exhibiting the selected dual-action behavior.
Each result contains a checked `DerivationBridge`, direct realization, micro
support, and macro exhibition. The combined
`DirectParentActionDualDerivationalReductionsAt` proposition is exactly the
conjunction of these two derivations; it is not an original-to-dual
equivalence proposition.

The source-sensitive layer is stricter. A
`ParentActionDualReductionSourceDescription` retains only the exact selected
model and one typed paper-local derivation. Separate proposition-valued
relations state whether that derivation obtains. The original and dual
`RealizationContext` instances require the shared parent setup, the realized
source derivation, and the appropriate elimination calculation before their
selected output can be exhibited. The generic theorem
`source_derivation_and_applicable_route_realize_both_derivational_reductions`
executes both branches directly; it does not consume an established or
nonvacuous parent-action endpoint. Each branch exposes its retained
derivation relation and conservatively entails its corresponding ordinary
derivational reduction after erasing provenance. Their conjunction entails
the ordinary two-branch conjunction without adding an original-to-dual
equivalence conclusion.

The component now also has a distinct structural-explanation boundary. Its
ordinary constraint is the proof-free
`ParentActionReductionMicrodescription`; its phenomenon is the paired
`ParentActionDualReductionPhenomenon`, containing only the recovered
original action, produced dual action, and regime. The raw
`ParentActionDualReductionRouteApplicableAt` route realizes this explanation
directly and entails `NonvacuousParentActionDualReductionAt`; it does not
consume the established endpoint or either output-led derivational
reduction. The source-sensitive
`ParentActionDualReductionExplanationSourceConstraint` adds one typed
paper-local derivation and its proposition-valued realization relation.
Rocek-Verlinde's abelian first-order parent eliminations and de la
Ossa-Quevedo's non-abelian parent path-integral eliminations therefore realize
different source-sensitive explanations of the same narrow paired-output
phenomenon. Every source-sensitive explanation forgets to the ordinary one,
while a checked false-source model retains the completed outputs and ordinary
explanation but has no source-sensitive explanation. None of these
explanations asserts original-to-dual equivalence or global CFT duality.

Theory/model/world grounding requires the same valid system, symmetry,
gauged parent action, flatness constraint, and admissible gauge fixing. It
consumes neither elimination output and does not supply the technical result.
Only the separately grounded and established certificates yield the grounded
shared reduction.

Rocek and Verlinde realize the route with a compact abelian sigma-model
isometry, a gauge field, and a flatness multiplier. de la Ossa and Quevedo
realize it with a selected subgroup of a non-abelian isometry group, a
non-abelian parent path integral, and the corresponding flatness multiplier.
The shared symmetry type deliberately permits these distinct realizations.

The component does not assert:

- global equivalence of the original and dual path integrals;
- physical duality or conformal-field-theory equivalence;
- conformal invariance, a beta-function result, or a dilaton shift;
- any Buscher rule, determinant, measure, or field transformation;
- compactness, multiplier periodicity, holonomy cancellation, or an
  orbifold relation;
- survival of isometries in the dual model;
- an N=2 supersymmetric or Legendre-transform extension.

Those conclusions and qualifications remain paper-local. In particular,
Rocek-Verlinde add compact-U(1) data before deriving a global CFT
interpretation, whereas de la Ossa-Quevedo explicitly leave the multiplier
range, full duality group, and global CFT equivalence unresolved.

Countermodels show that implication-valued eliminations without the flatness
setup do not make the route applicable and do not establish the direct
nonvacuous proposition, a common parent reduction does not imply physical
equivalence, each typed derivational reduction can hold while the other is
false, and theory/model/world grounding is impossible without the local
parent-action setup. A setup-complete grounded model can still lack both
elimination outputs, route applicability, the direct nonvacuous proposition,
and the established result. A separate converse model retains the established
outputs and both output-led derivational reductions while making the
paper-local source relation false, so no source-sensitive reduction follows.
The same model retains the ordinary paired-output structural explanation while
failing the source-sensitive structural explanation.
The retained Bool model realizes the direct conjunction. Separate
mutation theorems show that changing any selected description, system,
symmetry, action, field, multiplier, or regime, or replacing any one of the
eight physical relation families by `False`, destroys that proposition. The
seventeen-component theorem packages the complete direct sensitivity audit
without appealing only to whole-model inequality.

Both paper adapters scope every shared relation to their exact selected
construction. Rocek-Verlinde's abelian action, gauge field, multiplier, and
bosonic regime cannot be exchanged for another paper-local value inside the
shared route; the same holds for de la Ossa-Quevedo's selected subgroup,
non-abelian parent action, gauge field, multiplier, and local regime. Their
broader paper-local relations remain available outside the adapter. Rocek and
Verlinde derive the shared route from their bosonic first-order setup and
calculation. de la Ossa and Quevedo derive it from the nonabelian parent setup,
parent path-integral construction, and elimination calculation. These raw
routes realize separate typed source reductions before any established shared
endpoint is formed. Each paper also retains the compatibility projections
from its established local result to the direct nonvacuous proposition and
the older output-led reductions. Neither adapter thereby supplies global path-integral
equivalence, quantum or empirical equivalence, conformal equivalence, or a
physical-duality relation.
