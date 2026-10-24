# Peters and Regts 2017 Formalization Target

## Primary source

Han Peters and Guus Regts,
*On a conjecture of Sokal concerning roots of the independence polynomial*,
arXiv:1701.08049v1 (2017).

The original author TeX, source payload, and stable PDF are archived under:

- `references/paradigm/statistical-mechanics/peters-regts-2017/`

## Required formal content

`PhysicsLogic/Papers/PetersRegts2017.lean` must distinguish:

1. the finite multivariate independence polynomial from its univariate
   hard-core specialization;
2. the fundamental vertex recurrence from the occupation-ratio definition
   and the special cancellation value `-1`;
3. the elementary magnitude-and-angle zero-free theorem from the main
   tree-threshold theorem;
4. regular-tree recurrence dynamics from the parabolic-bifurcation input used
   to establish optimality, without making that tree route depend on the
   finite-graph occupation-ratio route;
5. selection of the double-log coordinate from the derivative estimates that
   prove uniform contraction below threshold;
6. real contraction from its complex extension and the convex reduction from
   unequal multivariate inputs to a diagonal input;
7. internal recurrence arity at most `Delta - 1` from the final root, whose
   degree may be `Delta`;
8. invariant-domain closure from the stronger final cancellation exclusion;
9. the empty-graph base from the vertex-subset induction step;
10. the multivariate tube theorem from the univariate exhaustion that creates
    one open Sokal domain;
11. the external Patel-Regts interpolation theorem from the paper's own
    zero-free result;
12. the local multivariate tube theorem from the appendix counterexample to
    the literal coordinatewise product-domain extension;
13. strict inclusion below the threshold from any claim that the endpoint is
    uniformly included;
14. finite-graph zero-freeness from thermodynamic analyticity, a
    phase-transition theorem, or a converse to correlation decay.

## Shared-infrastructure decision

Comparison with Liu, Sinclair, and Srivastava 2018 earns only
`Framework/FinitePartitionNonvanishing.lean`.

Both papers independently require a finite edge-indexed binary-configuration
kernel and choose a finite graph complexity. The hard-core specialization is
the actual complex-valued independent-set polynomial
`Z_G(lambda) = sum_{I independent} product_{v in I} lambda_v`; graph simplicity
and maximum degree are computed from the encoded edges, and the constant
assignment is required to give the same complex activity at every vertex.
`partitionNonzeroAt` is defined as nonvanishing of this polynomial rather than
stored as an uninterpreted proposition. Both papers then prove a
complexity-zero partition base case, and prove a one-step extension using
paper-local recurrence, invariant-domain, and cancellation calculations.
This paper now constructs a proof-free model retaining the assignment,
bounded-degree graph class, graph-indexed complex-tube domain, vertex count,
and multivariate partition-nonvanishing relation. It certifies those exact
selections before constructing the shared route-applicability proposition
from its paper-local base and step, then exposes an output-led
`EstablishedFinitePartitionNonvanishingAt` result retaining selected data,
base, step, and uniform nonvanishing directly. The
multivariate tube theorem consumes the established result through its named
uniform-nonvanishing projection. The additional theorem
`vertex_subset_induction_exhibits_nonvacuous_shared_finite_partition_nonvanishing`
requires an explicit graph in the selected tube with vertex count zero and
then reaches the direct shared endpoint. The universal induction alone is not
allowed to hide an empty admissible graph scope.

The source-sensitive adapter retains the typed
`doubleLogInvariantDomainVertexSubsetInduction` derivation. Its realization
relation includes the threshold setup, double-log coordinate and contraction
calculations, complex invariant-domain construction, occupation-ratio
calculation, domain control, final-root cancellation, empty-graph base, vertex-subset
step, and an actual vertex-count-zero graph in the selected tube. The adapter
reconstructs the shared route from those paper-local propositions before
realizing the source structural explanation; the relation contains no shared
route, established result, nonvacuous endpoint, or explanation.

The shared framework's thermodynamic-limit adapter is intentionally not
realized here. It would additionally require an admissible size-indexed
family and a `FiniteRegularityBridgeAt` interpreting partition nonvanishing as
regularity of finite thermodynamic descriptions. The paper establishes no
such bridge and therefore no limiting regularity or phase-transition claim.

The extraction deliberately excludes the physical and analytic content of
the steps. Peters-Regts use hard-core occupation ratios, a double-log
coordinate, and induced vertex subsets. Liu-Sinclair-Srivastava use Ising
likelihood ratios, a self-avoiding-walk tree, and pinned-spin graphs. No shared
correlation-decay, recurrence, invariant-domain, or partition-zero framework
is claimed.

The selected assignment calculation is also grounded in the hard-core theory
and represented finite hard-core graph family. Grounding consumes an actual
vertex-count-zero bounded-degree graph whose assignment lies in the selected
complex tube, but no base nonvanishing or induction output. Assignment
admissibility remains graph-indexed exactly as in the theorem. The semantic
transfer includes only the selected finite-base scope, selected
finite-partition data, finite base, induction step,
applicable route, uniform nonvanishing, established result, and direct
nonvacuous base realization. The adapter now proves exhaustively that the
completed vertex-subset induction plus an explicit vertex-count-zero graph
realizes all eight claims and exposes a named grounded transfer theorem for
exactly those claims; it excludes finite regularity and every
thermodynamic-limit claim.

Grounding is constructed before the empty-graph nonvanishing calculation and
vertex-subset step, but after the finite base scope is inhabited. For each
arbitrarily fixed admissible assignment, the adapter constructs a
context that owns that assignment and requires equality with its unique
`selectedModel`, thereby retaining the paper's exact graph class, graph-indexed
assignment domain, vertex-count complexity, and partition relation. That
certificate is independent of the selected finite hard-core theory and
represented finite graph description. The base case and induction step enter
only the separate technical route. A typed shared countermodel grounds a
calculation and declares every theory/world claim while the induction step and
complete route remain false.

## Value-level countermodel audit

The eight checked witnesses retain the paper's hard-core configuration sum,
recurrence, and threshold distinctions. The one-edge graph has three
independent configurations at unit activity but four unrestricted binary
configurations. Its constant-activity partition is nonzero while the
site-dependent assignment `(1, -2)` cancels; the same finite polynomial also
vanishes at uncontrolled constant activity `-1/2`. The real-contraction
witness selects `Delta = 3`,
exact threshold `4`, and activity `1`, with real derivative 50 percent and
contraction margin 25 percent, while a nearby derivative of 100 percent
violates the same bound. The occupation-ratio witness retains
`R * denominator = lambda`: internal neighbor count two has denominator and
ratio one, while final neighbor count three has denominator and ratio `-1`.
The strict-domain witness has one univariate nonzero graph but a two-level
regular tree with two distinct in-domain activities, root ratio `-1`, and
multivariate partition value zero. It also has a nearby threshold zero, no
endpoint neighborhood, no interpolation bridge, and no approximation
algorithm. No proposition pair or `Unit`-carrier truth table replaces these
value-level distinctions.

## Acceptance criteria

- The original v1 TeX and PDF anchor every substantive claim and transition.
- Every source-map route has a compile-checked semantic realization theorem.
- The source map has 37 claims and 37 sourced steps. Twenty-four setup,
  implication-valued calculation, imported bridge, and scope contracts remain
  independent source atoms.
- Every one of the thirteen dependent result steps reopens its exact
  `ClaimsHold` map before applying a paper-local theorem; no finite-graph,
  threshold, domain, or algorithmic fact is extracted from a route
  certificate.
- Derivative estimates, complex-analysis results, convexity, Weitz-style
  recurrence, parabolic bifurcation, and interpolation technology remain
  explicit hypotheses.
- The complex independence polynomial, actual graph edges, bounded degree,
  independent-set restriction, occupied-site product, and constant-activity
  specialization are Lean definitions rather than uninterpreted model labels.
- The main Sokal result has a checked projection proving nonvanishing of the
  actual complex constant-activity independent-set sum.
- Lean checks the finite graph induction through the shared
  finite-partition-nonvanishing framework.
- The established shared induction result retains the empty-graph base and
  vertex-subset step, including the exact graph class, graph-indexed tube
  domain, vertex-count complexity, and partition relation used by the final
  tube theorem.
- Each pointwise induction context owns the arbitrarily fixed assignment, and
  changing it fails that context's exact selected semantics.
- The established induction is grounded in the finite hard-core description
  without promoting it to thermodynamic regularity.
- The named model-grounding theorem consumes neither the empty-graph base nor
  the vertex-subset induction step or established nonvanishing result, and it
  explicitly supplies the exact selected-calculation certificate.
- The established induction plus an explicit admissible vertex-count-zero
  graph realizes every shared finite claim, and the grounded adapter transfers
  each claim to the selected theory and finite graph family.
- A direct nonvacuous endpoint records an actual complexity-zero graph and
  nonzero partition value rather than only a universal theorem over the graph
  class.
- The final root cancellation argument is not collapsed into internal
  invariant-domain closure.
- The univariate domain result is not silently promoted to its false literal
  multivariate product-domain analogue.
- The active formalization contains no `sorry`, `admit`, or custom axiom.
- All source, policy, build, formal-logic, and axiom audits pass.
