# Constraint Consistency Completion

`PhysicsLogic/Framework/ConstraintConsistencyCompletion.lean` is the narrow
shared technical component earned independently by Dirac 1950 and
Anderson-Bergmann 1951.

Its proof-free calculation model stores:

1. the constrained system;
2. the selected Hamiltonian dynamics;
3. one selected primary constraint;
4. the selected primary-constraint family;
5. the selected completed-constraint family.

The checked route requires that the context-owned primary constraint actually
belongs to the primary family, exclusion
of a contradictory consistency condition, and a paper-local calculation that
includes every primary constraint and preserves every completed constraint
under the selected dynamics. Established consistency is output-led: it stores
exact model selection plus the direct nonvacuous completion result, not the
implication-valued calculation or route. Those predecessor views are
reconstructed from the direct outputs. In particular, the selected primary
constraint belongs to the completed family and is preserved by the selected
dynamics.

`NonvacuousConstraintConsistencyCompletionAt` is the direct model-native
stopping point. It requires the selected dynamics and both selected families,
an actual primary member, exclusion of contradiction, primary inclusion, and
preservation of every completed constraint directly at one model. It does not
identify constraints as gauge, classify them, or import either paper's
downstream generator analysis.

Structural explanation is separate from that output-led endpoint.
`ConstraintConsistencyConstraint` retains the exact selected Hamiltonian
setup and all relation families needed to interpret it, but no paper
derivation, inclusion, or preservation output. Its applicable route realizes
`DirectStructuralConstraintConsistencyCompletionExplanationAt`, the ordinary
explanation shared by the two papers. `ConstraintConsistencySourceConstraint`
wraps that ordinary constraint and adds an independently realized typed
paper derivation. Its route realizes the stricter
`DirectSourceStructuralConstraintConsistencyCompletionExplanationAt`; that
source-sensitive explanation exposes the derivation and entails the ordinary
one when provenance is forgotten. The distinct
`CompletedConstraintConsistencyPhenomenon` retains the selected dynamics and
constraint families whose direct occurrence is primary-family inclusion plus
preservation of every completed constraint. The generic necessity theorem
executes the applicable route in both modes; neither mode consumes an
established or nonvacuous completion result.

Dirac identifies these data with his Hamiltonian evolution, primary
constraints, and completed weak constraint equations. Anderson-Bergmann
identifies them with canonical evolution, primary constraints, and the
iteratively completed constraint family. Their Legendre constructions,
constraint classifications, multiplier results, generator algebras, finite
counts, gauge interpretations, applications, and quantization claims remain
paper-local.

The source witnesses also remain paper-local. Dirac's witness is the
constraint-linear Hamiltonian and iterative type-II consistency calculation
of pp. 133 and 135-136, especially equations (22)-(25). Anderson-Bergmann's
witness is the canonical primary-constraint construction at p. 1020 equation
(4.8) and the invariant-generator/Hamiltonian-bracket completion following
equation (5.13) on p. 1023. Their typed derivations are not identified.

The separate `CanonicalGeneratorBracketClosure` framework imports this
component to form an ordered, source-sensitive constraint-generator
composition. Its selected handoff retains this exact completion context and
its source-sensitive explanation, the separately selected generator context
and its own source-sensitive explanation, and a third independently realized
paper-local joining argument. Dirac completes the weak family before
first-class Poisson closure and does not require Hamiltonian-bracket
compatibility; Anderson and Bergmann first establish invariant-generator
closure, separately close the Hamiltonian bracket, and only then complete
the constraints. An inhabited shared countermodel retains both completed
child results and both child explanations while withholding the handoff
derivation, proving that completion does not silently reconstruct the
source-specific composition.

Countermodels separate initial satisfaction from preservation, preservation
from family inclusion, family inclusion from preservation of generated
constraints, technical completion from gauge interpretation, and technical
completion from theory/model/world grounding. The gauge boundary is now
route-native: a completed consistent family retains the applicable route and
its actual completed primary member while a system- and constraint-indexed
gauge-redundancy judgment remains false. A sensitivity countermodel also
changes the selected primary constraint independently of the dynamics and
both families. An empty-family countermodel proves that universally quantified
inclusion and preservation laws can both hold while no selected primary
constraint exists and the route remains inapplicable. It now also separates
that vacuous implication-valued calculation from the direct nonvacuous
proposition. A separate finite model exercises a real initial-to-final
evolution and shows that changing any of the five selected data or six
relation families destroys the direct proposition itself.

A stronger converse countermodel retains the complete output-led consistency
result, its reconstructed applicable route, and the ordinary structural
explanation while making the paper-local derivation relation false. No
source-sensitive explanation then exists. Thus ordinary completion logic does
not manufacture a paper-specific source history.

Theory/model/world grounding requires the exact selected dynamics and
families, an actual member of the primary family, and exclusion of the
contradictory branch. It consumes no inclusion, preservation, completion
calculation, applicable route, or established result. One countermodel proves
that exact selection with an empty primary family cannot ground; another
grounds a complete selected setup while preservation and the completion route
remain false.

The paper-local negative tests now retain the underlying constrained dynamics
rather than instantiating a large `Unit`-carrier framework. Dirac's witness
has one primary constraint with value zero on the initial surface, one
canonical evolution step, and final value one. Anderson-Bergmann's witness
retains the same initial/final distinction together with one invariant
generator, one bracket representative, and one Hamiltonian-bracket closure
while the completed constraint still fails preservation. Its descriptor
bound is also explicit: one first-derivative descriptor permits at most two
constraints but a model with only one remains admissible, so the bound alone
does not recover the electromagnetic total. No proposition pair or
`Unit`-carrier truth table replaces these distinctions.
