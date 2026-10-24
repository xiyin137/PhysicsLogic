# Coffman-Kundu-Wootters 2000 Target

## Primary Source

Valerie Coffman, Joydip Kundu, and William K. Wootters, *Distributed
Entanglement*, Physical Review A 61, 052306 (2000),
arXiv:quant-ph/9907047v2.

The local archive contains the original author TeX and stable PDF:

- `references/paradigm/quantum-information/coffman-kundu-wootters-2000/tangle2.tex.gz`
- `references/paradigm/quantum-information/coffman-kundu-wootters-2000/tangle2.tex`
- `references/paradigm/quantum-information/coffman-kundu-wootters-2000/coffman-kundu-wootters-2000.pdf`
- PDF SHA-256:
  `5baa5c51c776fea5f13857d5fdfe77d795082c17b07906dbdc02fd86a27e885e`

## Formal Scope

`PhysicsLogic/Papers/CoffmanKunduWootters2000.lean` captures:

1. the three literally distinct qubit roles A, B, and C, equations (1)-(2)
   for the spin-flipped pair density matrix and ordered four-root tangle
   definition, and the paper's tangle interpretation;
2. the spin-flipped pair-density-matrix calculation through the ordered
   two-eigenvalue formulas, the three-qubit coefficient expansion, the
   ten-index coefficient contraction, equation (7), the unit-trace determinant
   reduction, and the exact trace bounds;
3. the Lean-derived equation-(10) determinant identity and identification of
   `tau_A(BC) = 4 det rho_A`;
4. the checked deduction
   `tau_AB + tau_AC <= tau_A(BC)`;
5. the mixed-state convex-roof extension as a distinct route;
6. the saturating single-excitation family and the resulting sharpness
   assessment;
7. the explicit entanglement-of-formation counterexample to the same additive
   bound;
8. all eight complex amplitudes, the printed four-term diagonal, six-term
   planar, and two-term tetrahedral polynomials, the restricted
   two-dimensional spectral determinant, the derived
   `tau_ABC = 4 * abs(d1 - 2*d2 + 4*d3)` formula, independent qubit-swap
   invariance of each polynomial, and the equation (24) decomposition;
9. the separate interpretation of the invariant residual as three-way
   entanglement;
10. the exactly normalized GHZ state, the complete complex single-excitation
    family, and normalized planar and phase-reversed tetrahedral controls;
11. the arbitrary-number-of-qubits extension as an author conjecture, not a
    proved theorem.

The original source fixes the central anchors. Published Eq. (12), TeX label
`3taus`, states `tau_AB + tau_AC <= tau_A(BC)`. Published Eq. (15), TeX label
`phi`, gives the single-excitation family that saturates the inequality. The
later arbitrary-`n` inequality is explicitly introduced as a conjecture and
remains paper-local.

`SourceMap.lean` now records five independent routes, twenty-five claims, and
twenty-five steps: fifteen premise-free source contracts and ten exact
semantic joins. The selected pure state is explicit rather than hidden inside
the pure setup. The tangle-definition contract now carries separate exact
equations-(1)-(2) readouts for AB and AC, including the standard pair basis,
printed sigma-y matrix, tensor-square action, entrywise conjugation, ordered
nonnegative roots, and max-squared tangle formula. The equations-(3)-(10)
readout is a premise-free source contract, while the pair trace bounds and
summed determinant identity are checked joins derived from that readout before
the monogamy theorem consumes them. Composite identification remains a
separate source output. The alternative-measure and three-way interpretation
bridges are likewise separate premise-free contracts whose applied conclusions
are obtained only by checked joins. `Coverage.lean` reopens every nonempty
`ClaimsHold` map before applying a paper-local theorem.

The residual route retains the same selected state, all eight amplitudes, and
the same ordered AB and AC eigenvalue products already used by the earlier
spin-flip readout. Its exact source polynomials are

```text
d1 = a000^2*a111^2 + a001^2*a110^2
   + a010^2*a101^2 + a100^2*a011^2

d2 = a000*a111*a011*a100 + a000*a111*a101*a010
   + a000*a111*a110*a001 + a011*a100*a101*a010
   + a011*a100*a110*a001 + a101*a010*a110*a001

d3 = a000*a110*a101*a011 + a111*a001*a010*a100

tau_ABC = 4 * abs(d1 - 2*d2 + 4*d3).
```

The determinant calculation is imported only on the actual two-dimensional
range: the full four-dimensional determinant vanishes and cannot replace it.
Lean proves each polynomial invariant under the two generating qubit swaps.
Residual permutation invariance is a concrete selected-state proposition:
the same physical tangle equals four times the polynomial magnitude for the
original coefficient vector and for both generating qubit permutations.
`residual_calculation_establishes_permutation_invariance` proves all three
equalities from the printed coefficient calculation. No independently
asserted symmetry proposition remains in the paper framework or calculation.
The source GHZ amplitudes `a000 = a111 = sqrt(2)/2` give unit normalization
and unit residual. Every complex single-excitation state has zero residual and
satisfies the printed pairwise equality. A normalized planar state has
`d1 = 1/8`, `d2 = 1/16`, and zero residual; a normalized tetrahedral state
has `d3 = 1/16` and unit tangle; reversing one tetrahedral amplitude makes
the polynomial `-1/4` while leaving the tangle positive. Four independently
audited physical countermodels prevent replacing the printed tetrahedron,
restricted determinant, planar cancellation, or absolute value by named
outputs.

## Shared Framework Boundary

CKW 2000 and AMPS 2012 independently realize
`Framework/TripartiteSharingConstraint.lean`.

The shared inference exposes an ordered triple of literally distinct
subsystems, three paper-local real values, a bound on the sum of the first two
by the third, and the checked consequence that a
first demand saturating or exceeding the capacity excludes a strictly positive
second demand. Its proof-free model additionally retains five indices and the
five predicates or functions that give those values their paper-local meaning.
The context, rather than a candidate model, selects the pure state, qubits A,
B, and C, and regime and derives one exact model. CKW instantiates the values
with `tau_AB`, `tau_AC`, and `tau_A(BC)`. AMPS instantiates them with `S_ABC`,
`S_B`, and `S_AB + S_BC`, exactly reproducing its strong-subadditivity
inequality.

The CKW adapter assigns all five selected context values, defines
`sharedTripartiteSharingModel` as the context-owned `selectedModel`, and proves
`tripartite_sharing_model_retains_paper_semantics`. The shared route consumes
this certificate before using the pure-state setup and monogamy bound, so the
selected indices or tangle functions cannot be replaced while preserving exact
semantics. The additional theorem
`saturated_pure_monogamy_exhibits_nonvacuous_shared_tripartite_constraint`
keeps the selected-pair saturation inequality as an explicit hypothesis and
then reaches the direct shared endpoint where the competing pair is actually
excluded; ordinary monogamy alone is not mislabeled as saturation.
The companion
`saturated_pure_monogamy_realizes_structural_tripartite_sharing_explanation`
uses that same source-bounded route to satisfy a typed dominant-sharing
constraint and necessitate the distinct exclusion of a positive competing
pair demand. It imports no AMPS entropy or black-hole meaning.

The stronger theorem
`spin_flip_trace_determinant_and_composite_tangle_realize_source_structural_tripartite_exclusion`
starts from the original paper's pure-state setup, typed equations-(3)-(10)
spin-flip readout, composite-tangle identification, and exact selected-pair
saturation. The readout includes the ordered square-root eigenvalues, the
three-qubit coefficient expansion, the coefficient contraction for the AB
trace, the epsilon convention, the equation-(7) reduction, the unit-trace
determinant identities, and the symmetric AC formula. Its typed source token
is distinct from AMPS's entropy derivation. The helper
`spin_flip_trace_determinant_and_composite_tangle_make_shared_route_applicable`
derives the pair bounds and equation-(10) identity from that source package,
then executes them into the shared route before any packaged monogamy or
shared endpoint is consumed.

`pure_tripartite_model_inputs_establish_theory_model_grounding` grounds that
exact model using CKW's opening scope and selected pure-state fact to establish
the valid, pairwise-distinct A-B-C setup required by grounding. It does not use
the monogamy bound, saturation, or the exclusion conclusion. The output-led
conditional result stores exact semantics, setup, bound, and the checked
exclusion implication directly; the route wrapper is reconstructed. The
technical monogamy route and physical interpretation are combined only in the
later grounded theorem.

The framework does not identify tangle with entropy and does not define
entanglement, density matrices, purity, strong subadditivity, black holes, or
qubits.

The separate bipartite adapter now also gives a source-sensitive structural
explanation of the selected `AB` pair's nonseparability. Its typed source
token retains the opening scope, selected pure state, spin-flip/tangle
definition, selected `AB` readout, positive tangle, and zero-tangle
separability bridge. It does not borrow the later tripartite monogamy token or
turn the tangle calculation into a generic entanglement definition.

`selected_ab_tangle_realizes_source_sensitive_composed_entanglement_sharing`
then joins the actual entangled `AB` pair to the saturated dominant sharing
channel without erasing either source derivation. It separately retains the
spin-flip/tangle witness, the trace/determinant/composite-tangle monogamy
calculation, and a typed `AB`-tangle-to-demand handoff requiring the exact
selected readout, tangle definition, pure-state monogamy, and selected-pair
saturation. Neither an ordinary composed endpoint nor two independently
sourced child explanations supply this third derivation.

## Logical Cautions

- Tangle is the measure for which the proved sharing inequality is stated.
  Entanglement of formation does not satisfy the same additive inequality.
- The mixed-state result uses a convex-roof minimization and convexity input;
  those calculations are explicit hypotheses rather than locally rebuilt
  mathematics.
- Saturation establishes sharpness of the tangle inequality but does not make
  every entanglement measure additive.
- Equation (24) is a calculated decomposition. Calling the residual a
  three-way entanglement measure is represented as a separate interpretation.
- The determinant of the full four-dimensional pair-product operator is zero;
  only its restricted two-dimensional determinant yields the retained
  eigenvalue product.
- The planar `-2`, tetrahedral `4`, and residual absolute value are essential
  source data, not interchangeable conventions.
- The final `n`-qubit inequality is conjectural in the paper.
- The common tripartite endpoint does not reconstruct the spin-flip,
  determinant, or composite-tangle derivation; those are required by the
  source-sensitive theorem.

## Acceptance Criteria

- Every source claim has proposition-valued paper-local semantics.
- Every route has a compile-checked semantic realization theorem.
- The selected AB and AC tangle-definition contracts retain equations (1)-(2)
  rather than only named spin-flip and tangle predicates; a countermodel
  rejects a nominal definition with the wrong max-squared spectrum.
- The residual source contract retains all twelve printed complex-amplitude
  monomials, its exact restricted spectral products, and the checked absolute
  polynomial formula on the same selected state as equations (3)-(10).
- Residual permutation invariance retains three actual equalities for the same
  physical tangle and is proved, not supplied as a paper-framework field or
  source-calculation premise.
- The normalized GHZ, complete single-excitation, planar-cancellation,
  tetrahedral-factor, and negative-polynomial controls compile without
  supplementary proof axioms.
- The source map keeps fifteen independent source contracts separate from ten
  exact-input joins, and coverage cannot ignore a declared premise.
- The pure and mixed inequalities terminate in substantive Lean theorems.
- The shared adapter retains the complete selected setup and inequality.
- The shared adapter retains and certifies all five selected indices and all
  five route-defining predicates and functions.
- Direct mutation theorems reject each of the five index mutations and each
  of the five relation-family mutations from the direct nonvacuous endpoint,
  in addition to the exact-selection audit.
- A nonvacuous saturated finite model has positive demand and capacity,
  realizes the complete route, and makes every index and relation family
  directly falsify the endpoint when changed.
- The saturated pure-state route realizes the typed structural explanation;
  exclusion without a sharing bound is rejected by a finite countermodel.
- The source-sensitive dominant-pair composition independently retains the
  bipartite witness, sharing exclusion, and exact tangle-to-demand derivation;
  a missing-handoff countermodel rejects composition from child provenance
  alone.
- Theory/model/world grounding is explicit and independent of the monogamy
  calculation.
- `grounded_pure_monogamy_transfers_every_shared_claim` transfers every
  retained tripartite-sharing claim to the selected theory and world.
- Countermodels separate setup from the inequality, the inequality from
  saturation, pairwise entanglement from three-way tangle, and proved
  three-qubit results from the conjectured `n`-qubit extension. A generic
  one-subsystem countermodel additionally shows that a nominal tripartite
  predicate cannot supply three distinct subsystem roles.
- The three paper-local logical-boundary countermodels retain source-shaped
  values: three distinct qubits, unit state norm, and nonnegative tangles
  versus the monogamy inequality; two positive pair tangles versus the
  three-way decomposition; and a valid three-qubit bound versus an explicit
  four-qubit failure of the conjectured extension. No constant proposition,
  enum truth table, or assumed countermodel conclusion is used.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving the general imported density-matrix spectral determinant calculation or
  earlier ten-index coefficient contraction locally;
- proving convexity of tangle or existence of optimal decompositions;
- developing a complete general quantum-information library;
- identifying CKW tangle with AMPS entropy;
- promoting the conjectured arbitrary-`n` inequality to a theorem.

## Finite Density-Matrix Realization

`FiniteThreeQubit` now turns the eight existing complex coefficients into an
actual density operator and computes the AB partial trace. The source's
equation-(1) spin flip uses the printed Pauli matrix and entrywise complex
conjugation. `SpectralRootsAt` checks the characteristic polynomial of the
actual spin-flip product, including multiplicities, before the max-squared
formula is read as tangle. The main `MatrixDomainAt` source contract likewise
requires a positive unit-trace matrix and its actual product spectrum.

Lean checks the singlet's roots `1,0,0,0`, unit tangle, pure-pair determinant
formula, and nonseparability. The original GHZ density matrix reduces to the
explicit mixture of `|00><00|` and `|11><11|`; its roots are `1/2,1/2,0,0`,
its pair tangle is zero, and its marginal entropy is `log 2`. These are
independent uses of the shared finite-state definitions, not tangle labels
used to define separability.

The certified pure-monogamy route now also exposes its tangle-definition
output. Its public fidelity accessor retains the actual AB and AC matrix
domains. Three additional inhabited fidelity boundaries reject fabricated
positive roots, a unit-trace matrix with a negative eigenvalue, and the
inference of GHZ pair entanglement from positive marginal entropy. The
independent certificate now contains 18 boundaries.
