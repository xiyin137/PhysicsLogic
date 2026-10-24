# Tripartite Sharing Constraint

`PhysicsLogic/Framework/TripartiteSharingConstraint.lean` extracts the
inequality pattern independently used by Coffman-Kundu-Wootters 2000 and
AMPS 2012.

## Shared Route

A selected tripartite setup has an ordered triple of literally pairwise-
distinct subsystems, two paper-local real-valued demand functions, and one
real-valued joint-capacity function. Every function is evaluated on that exact
tripartition. A paper-local calculation
establishes that the sum of the selected demands is bounded by the selected
capacity. A separate dominant-demand input places the first demand at or above
that capacity. The checked route then excludes a strictly positive second
demand. No global positivity assumption is built into the setup.

The proof-free `TripartiteSharingModel` retains five indices and five semantic
components: `validAt`, `tripartiteSystem`, `firstDemand`, `secondDemand`, and
`jointCapacity`. The paper-local `TripartiteSharingContext` owns the selected
description, three subsystem roles, and regime and derives one exact
`selectedModel` with
`modelAt`. `SelectedTripartiteSharingSemanticsAt` is equality to that model.
Consequently, a candidate cannot select its own indices or relations merely by
presenting internally consistent labels. Route applicability consumes the
exact-selection certificate before the setup and sharing bound.

`EstablishedTripartiteSharingConstraintAt` is output-led without erasing the
conditional nature of the theorem. It stores exact selected semantics, the
actual tripartite setup, the actual sharing bound, and the checked implication
from a dominant first demand to exclusion of a positive second demand. The
route wrapper is reconstructed from those direct facts. Dominance itself is
still required only by the separate nonvacuous endpoint.

The ten shared claims distinguish exact semantic retention, the exact selected
setup, the physical setup itself, literal pairwise subsystem distinction,
sharing bound, route applicability, dominant demand, conditional exclusion of
a positive competing demand, and the established constraint. The tenth claim
is the direct
`NonvacuousTripartiteSharingConstraintAt` endpoint: setup, bound, dominant
demand, and actual exclusion all hold at one model. It deliberately drops the
context-selection equality, which is bookkeeping for exact paper semantics
rather than another physical conclusion.

The complete bound-plus-dominance route also realizes
`DirectStructuralTripartiteSharingExclusionExplanationAt`. Its typed
constraint retains the selected description, ordered subsystem triple, both
demand values, joint capacity, and regime. It is satisfied only when the
exact tripartite setup and sharing bound hold and the first demand reaches or
exceeds the capacity. The distinct phenomenon retains the selected triple and
competing demand and requires that demand not to be strictly positive. CKW's
saturated monogamy route and AMPS's old-hole entropy route independently
realize this explanation. A finite countermodel has a valid distinct triple
and an excluded positive competing demand but no sharing bound, so occurrence
of the exclusion alone does not reconstruct the explanation.

## Source-Sensitive Provenance

`TripartiteSharingSourceConstraint` pairs the exact shared model with a typed
paper-local derivation and its proposition-valued realization relation. The
generic theorem
`source_derivation_route_and_dominant_demand_realize_source_structural_tripartite_exclusion`
requires the realized source token, the complete applicable sharing route,
and the dominant demand separately. It does not infer provenance from the
bound, exclusion, established result, nonvacuous endpoint, or ordinary
structural explanation.

CKW's source relation retains the pure three-qubit/tangle setup, the two
spin-flip trace bounds, the summed trace/determinant identity, the composite
tangle identification, and exact selected-pair saturation. AMPS's source
relation instead retains the old-hole condition, postulates 1/2/4, selected
late-mode accessibility, strong subadditivity, the unitary-radiation entropy
principle, the no-drama interior-pair principle, and pure-pair factorization.
The shared theorem therefore records genuine reuse without identifying these
derivations.

Every source-sensitive explanation exposes its derivation relation and
conservatively entails the ordinary dominant-demand exclusion explanation
after forgetting only that provenance. A further converse theorem projects it
to the ordinary nonvacuous sharing endpoint. A finite provenance countermodel has
the complete sharing route, dominant demand, exclusion, and ordinary
structural explanation while its source relation is false; no source-sensitive
explanation exists there.

## Source-Sensitive Composition

`EntangledPairTripartiteSharingHandoff` owns and exactly selects both its
bipartite entanglement context and its tripartite sharing context. Exact
ordered subsystem placement, equality between the actual positive pair
witness and its selected demand, and the paper-local pair-to-demand
calculation are separate obligations.

`SourceSensitiveEntangledPairSharingHandoffAt` strengthens that physical
handoff with three independently realized derivations: the paper-local
bipartite entanglement explanation, the paper-local tripartite exclusion
explanation, and a distinct paper-local derivation of their actual handoff.
`SourceSensitiveEntanglementGroundedTripartiteSharingAt` additionally retains
the ordinary inhabited dominant-pair composition. Each derivation can be
projected independently; forgetting provenance recovers the ordinary
composition.

CKW realize the constructive dominant-`AB` endpoint with separate spin-flip
entanglement, trace/determinant monogamy, and tangle-to-demand saturation
derivations. AMPS instead realize a competing-`BC` handoff with separate
thermal pure-pair, old-hole strong-subadditivity, and entropy-identification
derivations. Its positive pair witness and the independently established
sharing exclusion then give a checked contradiction. No dominant AMPS
endpoint or CKW contradiction is manufactured.

A finite countermodel retains the complete ordinary dominant composition and
both source-sensitive child explanations while making only the pair-to-demand
derivation false. Consequently, independently sourced child arguments do not
manufacture source provenance for their composition.

## Paper Realizations

CKW select distinct qubits A, B, and C, use the A-B and A-C tangles as the
demands, and use the A-(BC) tangle as the capacity. AMPS select distinct early
radiation, outgoing-mode, and interior-partner roles, with the latter two
indexed by the selected Hawking mode, and use entropy combinations, with strong
subadditivity as the sharing bound, old-hole entropy decrease and pair purity
as the dominant demand, and thermality as the positive competing demand.

The framework does not identify tangle with entropy.

The primary-source anchors are deliberately narrow. CKW's published Eq. (12)
is `tau_AB + tau_AC <= tau_A(BC)`, and its Eq. (15) single-excitation family
saturates that bound. AMPS display
`S_AB + S_BC >= S_B + S_ABC`, identify `A`, `B`, and `C`, and then combine
old-hole entropy decrease, the pure `BC` pair, and thermal `B` to obtain the
contradiction. These are the two independent instances that earn the shared
inference.

## Grounding

Each paper constructs a named context-derived calculation model and proves an
exact semantic-retention certificate by reflexivity. CKW's model retains its
tangle functions; AMPS's model retains its selected entropy combinations.
`theory_model_inputs_establish_grounding` then uses the actual selected
tripartite setup, paper-local theory use, world representation, and the two
conditional claim-transfer bridges. It does not consume a sharing bound,
dominance, route applicability, or the desired exclusion.

CKW supplies its opening scope and selected pure-state fact to realize the
valid, pairwise-distinct A-B-C setup; monogamy is not a grounding premise.
AMPS supplies the old-hole condition to realize the valid, pairwise-distinct
early-radiation/outgoing-mode/interior-partner setup, but grounding consumes no
strong-subadditivity, entropy-decrease, pair-purity, separation, or thermality
input. Each paper separately exposes a named theorem transferring every shared
claim through `theoryEntails` and `trueIn`; the transfer theorem takes the
dominant demand explicitly because the direct tenth claim cannot be
manufactured from the conditional result alone.

The grounded result projects the complete technical route and the two
interpretation bridges independently. Countermodels show that theory/world
declarations do not reconstruct the inequality route and that a completed
technical result does not supply theory/model/world grounding. A positive
countermodel supplies setup-bounded grounding while the sharing bound, and
hence the route, is false. The converse model has a bound, dominance, and the
exclusion output but collapses the three subsystem roles, so it cannot be
grounded. A separate model has setup and a sharing bound but no dominant
demand; it satisfies the output-led conditional established result while
failing the direct endpoint. A further structural countermodel has the actual
distinct setup and exclusion output but no sharing bound, so it has no
route-bounded explanation. Direct mutation theorems show both that changing
any selected component fails exact selected semantics and that all ten
realized components change the direct endpoint itself.

The internal finite audit model is stronger than record sensitivity. It has
three literally distinct subsystem roles, a valid tripartite setup, positive
first demand and positive joint capacity, and a saturated sharing bound. The
first demand equals the capacity, so the checked theorem actually excludes a
positive competing demand and proves
`NonvacuousTripartiteSharingConstraintAt`. Separate direct-activity theorems
show that every index mutation and every predicate or demand/capacity mutation
falsifies that direct endpoint itself.

A separate one-subsystem countermodel can declare its generic tripartite
predicate true but cannot satisfy pairwise subsystem distinction, setup, or
route applicability.

## Exclusions

The component defines no density matrix, entanglement measure, black hole,
qubit, strong-subadditivity theorem, horizon, or firewall. Countermodels keep
the sharing calculation, dominance input, and competing demand logically
separate.

The paper-local countermodels now preserve the source distinctions at the
value level. CKW keeps three distinct qubit roles, a normalized pure-state
readout, and nonnegative pair/composite tangles while falsifying the monogamy
inequality; a second readout keeps positive pair tangles and a nonnegative
residual while falsifying the three-way decomposition. Its extension witness
satisfies the three-qubit bound but fails the corresponding four-qubit
bound, reflecting the paper's explicitly conjectural arbitrary-`n` step.
AMPS keeps positive early/late Hilbert-space dimensions with `L < E`, a
correct occupation prediction and error bounded by `L/E`, but nonzero
projection-action and late-eigenstate defects. Its backreaction witness
keeps a positive packet separation while the horizon signal cone reaches the
packet and the later-merge influence is nonzero. No constant proposition,
enum truth table, or assumed countermodel conclusion is used for these
source distinctions.
