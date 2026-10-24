# Liu, Sinclair, and Srivastava 2018 Formalization Target

## Primary source

Jingcheng Liu, Alistair Sinclair, and Piyush Srivastava,
*Fisher Zeros and Correlation Decay in the Ising Model*,
arXiv:1807.06577v1 (2018).

The original author TeX, source archive, and stable PDF are archived under:

- `references/paradigm/statistical-mechanics/liu-sinclair-srivastava-2018/`

## Required formal content

`PhysicsLogic/Papers/LiuSinclairSrivastava2018.lean` must distinguish:

1. the finite zero-field Ising partition function on bounded-degree graphs,
   including arbitrary pinned vertices;
2. the imported uniqueness theorem for the infinite regular tree from the
   paper's own strict recurrence calculation, and the separate regime-
   selection bridge that turns that imported result into the paper's
   UniquenessIntervalSetup;
3. real correlation decay from its extension to nearby complex interaction
   parameters;
4. the Weitz self-avoiding-walk representation from the complex
   invariant-domain construction;
5. internal recurrence closure from the stronger final exclusion of the
   cancellation ratio `-1`;
6. nonzero pinned child partition functions from exclusion of cancellation
   in the parent partition sum;
7. the zero-unpinned-vertex base calculation from the induction step;
8. the uniform zero-free neighborhood theorem, including arbitrary pinning;
9. the Fisher interaction parameter from the Lee-Yang field or fugacity
   parameter;
10. the external Barvinok and Patel-Regts approximation bridge from the
    paper's zero-free theorem;
11. zero-freeness from thermodynamic analyticity, existence of a phase
    transition, or the converse implication to correlation decay.

## Shared-infrastructure decision

The paper directly realizes the mature regime-validity semantics in
`Paradigm/ScaleAndRegime.lean`: the zero-field Ising description is used only
in the bounded-degree tree-uniqueness regime selected by the paper.

Comparison with Peters and Regts 2017 earns only
`Framework/FinitePartitionNonvanishing.lean`: both papers prove a
complexity-zero base case and a one-step finite-graph extension, then use the
same natural-number induction to obtain uniform partition nonvanishing. This
framework also supplies a finite edge-indexed binary-configuration kernel;
this paper uses its separately defined complex zero-field Ising sum
`Z_G(beta; pins) = sum_{sigma compatible with pins} beta^{# disagreeing edges}`.
Graph degree and the number of unpinned vertices are calculated from the
actual edges and prescribed spins, and `partitionNonzeroAt` means nonvanishing
of that pinned source sum rather than an uninterpreted proposition. This
paper now constructs a proof-free model retaining the nearby interaction,
bounded-degree arbitrarily pinned graph class, complex-neighborhood parameter
domain, number of unpinned vertices, and pinned-partition nonvanishing
relation. It certifies those exact selections and constructs the shared
route-applicability proposition explicitly from that certificate, its pinned
base calculation, and pinned one-step calculation before invoking the shared
induction theorem.
It exposes the resulting output-led
`EstablishedFinitePartitionNonvanishingAt` proposition, which retains selected
data, base, step, and uniform nonvanishing directly and reconstructs the
complete route, before its Fisher-zero theorem projects uniform
nonvanishing for the selected nearby interaction. The additional theorem
`pinned_induction_exhibits_nonvacuous_shared_finite_partition_nonvanishing`
requires an explicit admissible graph with zero unpinned vertices and reaches
the direct endpoint with an actual nonzero base partition value; the universal
induction is not allowed to hide an empty selected parameter scope.

The source-sensitive adapter retains a distinct typed
`correlationDecaySawTreePinnedSpinInduction` derivation. Its realization
relation includes the uniqueness setup, correlation-decay calculation,
complex contraction extension, invariant-domain construction, SAW-tree
recurrence, pinned-ratio control, parent-cancellation calculation, pinned
base and induction step, nearby interaction, and an actual zero-unpinned
graph. The adapter derives the shared base/step route from those propositions
and then realizes the source structural explanation. The relation contains no
shared route, established result, nonvacuous endpoint, or explanation.

The shared framework now connects this finite result to
`Paradigm/ThermodynamicLimit.lean` only conditionally: an application must
separately select an admissible size-indexed family and prove a
`FiniteRegularityBridgeAt`. This paper supplies neither a thermodynamic-limit
family nor that interpretation, so its zero-free theorem remains a
finite-graph result and carries no limiting regularity conclusion.

The selected calculation is also grounded in the bounded-degree zero-field
Ising theory and represented finite Ising graph family. Grounding requires the
interaction to lie in the paper's complex neighborhood and an actual
zero-unpinned admissible graph, but no base nonvanishing or induction output.
It transfers only the selected finite-base scope, selected finite-partition
data, finite base, induction step, applicable route,
uniform nonvanishing, established result, and direct nonvacuous base
realization. The adapter now proves exhaustively that the completed pinned
induction plus an explicit zero-unpinned graph realizes all eight claims and
exposes a named grounded transfer theorem for exactly those claims. It does
not transfer finite regularity or any thermodynamic-limit conclusion.

This grounding is constructed before the pinned nonvanishing base and
induction step, but after the finite base scope is inhabited. For each
arbitrarily fixed nearby interaction, the adapter constructs a context
that owns that interaction and requires equality with its unique
`selectedModel`, thereby retaining the exact pinned graph class,
complex-neighborhood parameter domain, unpinned-vertex complexity, and
partition relation. It separately requires the selected interaction to lie
in the complex neighborhood. Recurrence, cancellation, base-case, and
induction calculations enter only the technical route. A typed shared
countermodel grounds a calculation and declares every theory/world claim while
the induction step and complete route remain false.

The recurrence and analytic physics remain paper-local. This paper uses Ising
likelihood ratios, a self-avoiding-walk tree, and pinned spins; Peters-Regts
use hard-core occupation ratios, induced vertex subsets, and a double-log
coordinate. Comparison with Lee and Yang 1952 still rejects a shared
partition-zero or phase-transition framework because Lee-Yang use zero
accumulation to control limiting thermodynamic analyticity and phase
boundaries.

## Value-level countermodel audit

The nine checked witnesses retain the paper's actual Ising configuration sums
and source distinctions. At interaction `1/2`, one edge has unpinned sum `3`,
first-spin-pinned sum `3/2`, and oppositely-pinned sum `1/2`; the corresponding
actual unpinned-spin counts are two, one, and zero. An unpinned nonzero sum at
interaction zero does not keep the oppositely-pinned sum nonzero, while a
nonzero oppositely-pinned term at interaction `-1` does not prevent
cancellation of the unpinned sum. The
tree-uniqueness witness selects `Delta = 3` and `beta = 1`, strictly inside
`(1/3, 3)`, with real derivative zero and a 50-percent contraction bound,
while a nearby interaction at distance one in a radius-two neighborhood has
derivative 100 percent. The pinned witness has one unpinned parent and
zero-unpinned children with `Z+ = 1`, `Z- = -1`, `R = -1`, and parent
`Z = 0`; both pinned contributions are nonzero, but their sum cancels. The
self-avoiding-walk witness keeps internal effective arity two, initial and
internal ratio one in `(0, 2)`, and final effective arity three with output
`-1`. The finite zero-free witness has one admissible pinned graph and one
nonzero partition value, but no thermodynamic family, transition witness,
correlation-decay converse, interpolation bridge, or approximation algorithm.
No proposition pair or `Unit`-carrier truth table replaces these value-level
distinctions.

## Acceptance criteria

- The original v1 TeX and PDF anchor all substantive claims and transitions.
- Every source-map route has a compile-checked semantic realization theorem.
- The source map has 21 claims and 21 steps: 14 premise-free source
  contracts and 7 exact semantic joins. Dependent coverage reopens the
  declared ClaimsHold map and never extracts physics conclusions from a
  route certificate.
- Tree uniqueness, complex analytic estimates, the Weitz recurrence, and
  external algorithmic technology remain explicit hypotheses.
- The complex spin-configuration sum, actual graph degree, prescribed-spin
  restriction, disagreeing-edge interaction exponent, and number of
  unpinned vertices are Lean definitions rather than uninterpreted labels.
- The main Fisher result has a checked projection proving nonvanishing of the
  actual complex pinned zero-field Ising configuration sum.
- The final zero-free theorem is derived by checked induction on the number of
  unpinned vertices.
- The established shared induction result retains the pinned base-and-step
  route, including the exact graph class, parameter domain, complexity, and
  partition relation, and is used by the paper-local zero-free theorem.
- Each pointwise induction context owns the arbitrarily fixed nearby
  interaction, and changing it fails that context's exact selected semantics.
- The established induction is grounded in the paper's finite Ising
  description without adding a thermodynamic interpretation.
- The named model-grounding theorem consumes neither the pinned base nor the
  recurrence induction step or established nonvanishing result, and it
  explicitly supplies the exact selected-calculation certificate.
- The established induction plus an explicit admissible zero-unpinned graph
  realizes every shared finite claim, and the grounded adapter transfers each
  claim to the selected theory and finite graph family.
- A direct nonvacuous endpoint records an actual zero-unpinned graph and
  nonzero partition value rather than only a universal theorem over the graph
  class.
- Internal invariant-domain closure does not silently imply final exclusion
  of `-1`.
- Nonzero pinned contributions do not silently imply a nonzero sum.
- Zero-freeness does not silently imply phase transition, thermodynamic
  analyticity, correlation decay, or an approximation algorithm.
- The active formalization contains no `sorry`, `admit`, or custom axiom.
- All source, policy, build, formal-logic, and axiom audits pass.
