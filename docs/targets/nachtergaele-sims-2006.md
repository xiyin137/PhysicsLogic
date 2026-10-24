# Nachtergaele-Sims Exponential-Clustering Target

## Primary Source

Bruno Nachtergaele and Robert Sims,
*Lieb-Robinson Bounds and the Exponential Clustering Theorem*,
arXiv:`math-ph/0506030v3`, published in
*Communications in Mathematical Physics* **265** (2006), 119-130.

The corrected author TeX, stable PDF, and searchable extraction are archived
under:

- `references/paradigm/condensed-matter/nachtergaele-sims-2006/`

Version 3 is used because version 2 corrected the proof of Theorem 2 and
version 3 contains the authors' improved final bound and proof.

## Formal Scope

`PhysicsLogic/Papers/NachtergaeleSims2006.lean` captures:

1. finite-dimensional local quantum systems on a metric vertex set, local
   algebras, quasi-local norm completion, and a weighted interaction norm;
2. the imported construction of finite- and infinite-volume dynamics;
3. the fundamental-theorem commutator identity, matrix-unit reduction,
   integral inequality, positive iteration, and weighted resummation;
4. the state-independent general and strict-local-support Lieb-Robinson
   bounds and their finite-information-velocity interpretation;
5. the distinction between exponential suppression and exact commutator
   vanishing, plus the overlapping-support and long-time limitations;
6. the complex-time substitution and the explicitly unresolved initial
   complex-time commutator estimate;
7. a gapped ground-state representation, projection condition, analytic
   approximation, Cauchy contour, spectral estimate, Gaussian split,
   commutator integral, and optimized exponential-clustering conclusion;
8. the nondegenerate connected equal-time specialization;
9. uniform finite-volume transfer and direct infinite-system routes;
10. the qualified quasi-degenerate extension and its difficult projection
    condition;
11. the parity-scoped fermionic commutator and anticommutator extension,
    with source and target even-parity hypotheses separately source-mapped.

## Shared Framework Boundary

The local-system route now uses actual star subalgebras and operator norms.
Its metric is a lawful metric on the same sites as the interaction, the
on-site dimensions have full-matrix algebra realizations, and support
distances and cardinalities are computed from actual finite sets. The
finite-subsystem tensor condition requires disjoint local algebras to generate
their joint algebra; the two-spin matrix control proves this property. The
extended weighted norm is the supremum over sites of the sum over incident
interaction supports, with the original `|X|`, operator norm, `N^(2|X|)`, and
`exp(lambda D(X))` factors. Finiteness is explicit; an infinite extended norm
cannot silently be read as a usable finite real number.

The finite two-spin Ising control has the actual weighted norm
`32 exp(lambda)` and satisfies the printed separated-support inequality for
every real time. Its nonzero early-time commutator rejects an exact cone, and
a separate fidelity boundary rejects assigning zero interaction strength to
the same system. General matrix-unit iteration and infinite-volume estimates
remain explicit source mathematical inputs.

The ground-state interface is independently inhabited by an actual one-site
spin model with energies `0, 1`. Its local algebra, finite Hamiltonian sum,
unitary dynamics, positive Hamiltonian, normalized zero-energy vector,
rank-one kernel projection, exact spectral gap, and heat-semigroup
generator are checked together. Its raising/lowering matrix element equals
`exp(-b)`. The exact gap is `1`; the smaller number `1/2` is only a valid
lower bound. This control tests the representation assumptions in v3
pp. 4-5, not the separate spatial clustering estimate.

Together with Lieb and Robinson 1972, this paper earns the narrow shared
component:

- `PhysicsLogic/Framework/FiniteVelocityCommutatorCone.lean`

Together with Hastings and Koma 2006, it also earns:

- `PhysicsLogic/Framework/SpectralGapClustering.lean`

Together with Hastings and Koma 2006, its finite-volume route independently
realizes the neutral property-transfer interface in:

- `PhysicsLogic/Paradigm/ThermodynamicLimit.lean`

The shared paradigm requires a nonempty admissible finite family, pointwise
clustering, uniform control, an explicit relation selecting the limiting
ground state, and a separate preservation bridge. The paper's direct
infinite-system route is not identified with that finite-volume argument.

The papers use different calculations. Lieb and Robinson use a one-site basis,
a differential inequality, an adjoint Green function, and a Fourier contour.
Nachtergaele and Sims use a metric interaction norm, an integral inequality,
and positive iteration. The shared component retains only the common logical
route and its theory/model/world grounding.

The shared clustering component retains only the route from a valid gapped
local-system setup, finite propagation, frequency-gap filtering, and an
explicit ground-sector correction to corrected correlation decay. The
Nachtergaele-Sims contour/analytic-approximation construction and the
Hastings-Koma Gaussian negative-frequency construction remain distinct.

The complex-time question, the physical content of each thermodynamic-limit
alternative, the exact form of the ground-sector correction, nondegenerate
specialization, and fermionic parity rules remain paper-local.

The finite-velocity adapter binds all nine context selections to the paper's
exact physical objects and uses the resulting `selectedModel` with the
context's eleven route-defining relations.
Its exact-retention theorem is an explicit premise of shared route
applicability. The established cone then supplies only its calculated bound
to clustering, through a separate admissibility theorem.

The terminal established and nonvacuous cone results retain the inhabited
setup and realized cone outputs, not the implication-valued cone calculation
and interpretation contracts. Those contracts are reconstructed by theorem
for route-valued shared claims.

The corrected-v3 route also directly proves
`finite_velocity_cone_realizes_structural_information_propagation_explanation`.
The structural constraint retains the selected metric local system,
interaction, observables, supports, bound, and regime; the distinct phenomenon
retains only finite information propagation. The adapter consumes the
paper-local cone route, not the established terminal cone or the later
spectral-gap clustering endpoint.

The source-sensitive theorem
`iterated_commutator_source_inputs_realize_source_structural_information_propagation_explanation`
additionally retains the typed
`commutatorIdentityMatrixUnitsAndPositiveIteration` derivation. Its relation
requires the raw metric-system setup, commutator identity, matrix-unit
expansion, integral inequality, positive iteration, explicit cone result, and
separate physical interpretation. The calculation's `ExplicitConeResult`
contains the general and strict-support bounds, state independence, and
exterior suppression, but not the velocity interpretation or scope. The
helper `finite_velocity_source_inputs_make_shared_route_applicable` builds the
shared route from those raw inputs without consuming the terminal cone.

The same exact-retention theorem and `LocalDynamicsSetupAt` ground the
selected dynamics model before the integral inequality, weighted iteration,
exterior-cone estimate, or finite-velocity interpretation is established.
The final grounded cone combines that independent semantic grounding with the
separately checked route.
No-setup grounding is impossible, while setup-complete grounding does not
manufacture the missing cone calculation.

The clustering adapter likewise binds all fifteen context selections to exact
paper-local objects and uses the resulting
`selectedSpectralGapClusteringModel` with all sixteen route-defining relations;
`spectral_gap_clustering_model_retains_paper_semantics` is an explicit premise
of `exponential_clustering_makes_shared_route_applicable`. The cone
admissibility theorem targets this same exact model.

The clustering model is grounded one stage earlier from that exact-retention
certificate and `GappedLocalSystemSetupAt`, which fixes the representation,
ground state and projection, positive gap, controlled interaction, and
separated local observables. Grounding does not presuppose finite propagation,
frequency filtering, the corrected-correlation calculation, or decay. The
final grounded theorem combines the independent model relation with the full
clustering route.

The completed paper route also proves
`exponential_clustering_exhibits_nonvacuous_shared_spectral_gap_clustering`.
At the selected shared model, the gapped-local setup, finite propagation,
filtering, ground-sector correction, corrected bound, and decay hold together
rather than surviving only through false implication antecedents. The
terminal established and nonvacuous results do not retain the three
implication-valued calculation contracts; those contracts are reconstructed
by theorem when the shared claim vocabulary requests them.

The source-sensitive clustering adapter retains the actual corrected-v3
derivation. `NachtergaeleSimsCorrectedClusteringDerivation` selects
`analyticContourSpectralGaussianCommutatorOptimization`, and its obtaining
relation requires the pp. 4-5 and 7-10 gapped representation, entire-analytic
approximation, Cauchy contour, spectral-gap estimate, Gaussian split,
commutator-integral, and optimization contracts. The theorem
`analytic_contour_inputs_realize_source_structural_corrected_clustering_explanation`
constructs the common route from those premises without consuming the
paper-local clustering endpoint, shared endpoint, or ordinary explanation.

Because this paper's finite propagation is obtained from its already
established commutator cone, it also proves
`exponential_clustering_exhibits_nonvacuous_finite_velocity_supported_shared_spectral_gap_clustering`.
That stronger endpoint retains the direct nonvacuous cone child, exact cone
route, paper-local admissibility bridge, selected gapped setup, and completed
clustering together; the cone is not reduced to a forgotten historical
premise after its bound is consumed.

## Logical Cautions

- Metric separation does not supply interaction-decay control.
- Exponentially small commutators are not exactly zero.
- Exponential clustering does not imply a spectral gap in general.
  The shared clustering countermodel retains the exact all-distance profile
  `(1/2)^distance` at zero gap; corrected and unsubtracted correlations remain
  distinct, and shared propagation/filter boundaries are value-bearing.
- A spectral gap does not supply the target ground-projection condition.
- A finite-volume gap must be uniform before a thermodynamic-limit transfer.
- A bosonic commutator estimate does not supply the odd-fermion
  anticommutator rule.
- The nine paper-local countermodels retain the general zero-time cone bound
  while the stronger separated-support factor vanishes, the positive
  gap/rate/distance domain and printed imaginary-time window, the connected
  one-point subtraction, a gapless exponentially clustered sequence,
  uncontrolled weighted interaction norm, a positive exponentially suppressed
  commutator, nonzero target/adjoint projection residuals, one gapped finite
  volume without uniformity, and the independent odd-fermion anticommutator.
- No proposition-valued existential or enum truth table represents these
  physical distinctions.
- The complex-time route retains an open initial-bound obligation.
- The quasi-degenerate extension remains conditional on a projection
  condition that the authors warn may be difficult to verify.

## Acceptance Criteria

- Every main deductive route terminates in a substantive Lean theorem.
- Every analytical calculation has an exact proposition-valued output used
  by downstream checked deductions.
- Every source-map atom has paper-local semantic content.
- Every named route has a checked semantic realization theorem.
- Raw setups, calculations, imported inputs, interpretations, and open-scope
  statements enter as premise-free source hypotheses; only result steps
  compose them.
- Each composed result reconstructs its exact named `ClaimsHold` premises
  before invoking the corresponding paper-local theorem.
- Imported, derived, approximate, interpretive, and unresolved statuses stay
  distinct.
- The finite-velocity route realizes the shared framework without importing
  paper-local spectral or fermionic semantics into it.
- The finite-volume thermodynamic route realizes the shared transfer setup,
  transfer bridge, and established limiting property without identifying it
  with the paper's direct infinite-system route.
- `grounded_finite_velocity_cone_transfers_every_shared_claim` transfers every
  one of the ten retained finite-velocity claims, including exact selected
  semantics, through full theory and world judgments for the named model.
- Finite-velocity model grounding cannot reconstruct the commutator route or
  any of its calculated cone outputs.
- The shared 20-component mutation theorem directly rejects every changed
  selected index or relation under exact semantics.
- The corrected-v3 finite-velocity route establishes the model-level
  nonvacuous commutator-cone proposition.
- That route directly realizes the typed finite-information-propagation
  explanation without consuming either terminal cone or clustering result.
- The source-sensitive explanation records the corrected-v3 commutator-
  identity, matrix-unit, integral-inequality, and positive-iteration route;
  matching terminal cone outputs alone do not reconstruct it.
- The clustering source explanation separately records the analytic-contour,
  spectral, Gaussian, commutator-integral, and optimization route; matching
  corrected-decay outputs do not reconstruct that derivation.
- Every one of the nine selected values and eleven relation families changes
  that completed proposition in the finite activity audit.
- Local-dynamics grounding remains independent of the completed commutator
  calculation and interpretation.
- The clustering route realizes the shared framework without identifying the
  two papers' filter calculations or ground-sector corrections.
- The grounded clustering certificate transfers all thirteen retained shared
  claims through full theory-entailment and represented-world judgments for
  the exact selected gapped-local-system model.
- Gapped-system model grounding cannot reconstruct propagation, filtering, or
  corrected correlation decay.
- The shared clustering mutation theorem directly rejects every independently
  changed one of its fifteen indices and sixteen semantic relations under
  exact semantics, and the route-shaped direct audit rejects those same 31
  mutations for completed nonvacuous clustering itself.
- The source-sensitive propagation/clustering composition separately retains
  the weighted metric commutator-iteration source and the analytic-contour
  clustering source. Its paper-local joining proof includes both printed
  finite-velocity formulas, the target ground-projection condition, Cauchy
  contour, Gaussian commutator integral, optimized decay exponent, and the
  original restricted imaginary-time inequality. It does not identify the
  argument with Hastings-Koma's finite-volume correction, assume graph or
  translation invariance, or extend the bound to arbitrary imaginary time.
- Countermodels enforce all listed non-identifications.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- constructing the quasi-local algebra in Lean;
- proving thermodynamic convergence of the dynamics;
- proving the interaction-norm iteration or explicit numerical bound;
- formalizing the spectral theorem, contour integral, or Gaussian estimates;
- proving the exponential-clustering theorem's analytical lemmas;
- proving uniform finite-volume gaps for a concrete model;
- solving the open complex-time estimate;
- identifying the effective cone with relativistic microcausality.
