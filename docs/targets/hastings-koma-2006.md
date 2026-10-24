# Hastings-Koma Spectral-Gap Clustering Target

## Primary Source

Matthew B. Hastings and Tohru Koma,
*Spectral Gap and Exponential Decay of Correlations*,
arXiv:`math-ph/0507008v3`, published in
*Communications in Mathematical Physics* **265** (2006), 781-804.

The author TeX, stable PDF, and searchable extraction are archived under:

- `references/paradigm/condensed-matter/hastings-koma-2006/`

Version 3 is used because the authors revised Appendix A and the interaction
assumptions. The PDF supplies stable pagination; the TeX supplies exact
theorem and equation tracing.

## Formal Scope

`PhysicsLogic/Papers/HastingsKoma2006.lean` captures:

1. generic graph-metric lattice systems, local Hamiltonians, finite local
   Hilbert spaces or fermionic Fock descriptions, and weak-star ground-state
   limits;
2. power-law and exponential interaction assumptions as separate regimes;
3. time slicing, support-chain iteration, the corresponding
   Lieb-Robinson bounds, and their finite information-velocity
   interpretation in both interaction regimes;
4. actual finite Hamiltonian matrices and spectral projections, a possibly
   quasi-degenerate ground band whose splitting tends to zero, and a
   volume-independent positive gap above it;
5. spectral decomposition and the Gaussian negative-frequency filter;
6. corrected bosonic clustering from real-time propagation, gap filtering,
   a separately named finite-volume family and transfer bridge, uniform
   finite-volume control, and explicit transfer through the selected
   infinite-volume ground-state limit, while retaining the printed corrected
   correlation
   `omega(A_X B_Y) - 1/2[omega(A_X P_0 B_Y) + omega(B_Y P_0 A_X)]`,
   the power-law and exponential decay branches, and
   `tilde eta = eta / (1 + 2 v_eta / Delta E)`,
   `tilde mu = mu / (1 + 2 v_mu / Delta E)`;
7. distinct corrected fermionic bounds for the chosen vector-state limit and
   the normalized ground-sector average, with removal of the latter's
   correction by its trace identity;
8. self-similarity as the additional route removing bosonic ground-sector
   matrix elements;
9. imported finite-range U(1)-symmetric XXZ and Hubbard decay results and
   their translation-based exponential upgrade;
10. the controlled finite-volume degeneracy extension;
11. the real-time-only, nonconverse, optimized-rate, and correction scope.

## Shared Framework Boundary

Together with Lieb-Robinson 1972 and Nachtergaele-Sims 2006, the appendix
supplies another realization of:

- `PhysicsLogic/Framework/FiniteVelocityCommutatorCone.lean`

Together with Nachtergaele-Sims 2006, the main argument earns:

- `PhysicsLogic/Framework/SpectralGapClustering.lean`
- `PhysicsLogic/Framework/CorrelationDecayChannel.lean`

The two papers also independently realize the neutral finite-volume property
transfer interface in:

- `PhysicsLogic/Paradigm/ThermodynamicLimit.lean`

For Hastings-Koma the paper-local route retains actual finite-volume corrected
correlations, a uniform estimate with vanishing finite-volume error, and
separate weak-star limits for expectations and projected bilinear terms. The
transfer is derived from those limits. The normalized ground-sector trace is
not identified with an arbitrary normalized ground vector. The shared paradigm does not contain
the lattice Hamiltonian, spectral filter, correction term, or decay formula.
The actual finite spectral sectors also supply their unitary generators.
The local restriction intertwines the original finite-volume evolution with
this generated evolution, and a certified bosonic-clustering conclusion
recovers the same Hamiltonian and generator. Imaginary-time contractivity
has an explicit nonnegative-Hamiltonian premise. The three-level family
`0, 1/(n+1), 2` realizes generated dynamics, a uniformly gapped shrinking
ground band, and a band projection that is not the exact kernel projection
at any finite volume. The latter distinction is an independent fidelity
boundary for the original v3 pp. 5-6 uniform-gap definition.
The paper-local `CorrectedBosonicClusteringFormulaReadout` now
retains the original v3 pp. 5-6 theorem statement as a quantified value-level
formula. Its selected scalar component keeps the two ground-sector
projection terms separate, retains the positive gap and velocity-dependent
tilde-rate definitions, and selects either the power-law
`[1 + dist(X,Y)]^(-tilde eta)` branch or the exponential
`exp[-tilde mu dist(X,Y)]` branch according to the selected
interaction class. The formula is attached to the exact selected
interaction, state, projection, observables, supports, gap, propagation
bound, and correlation bound; it is not moved into the shared clustering
interface. A finite countermodel retains the full positive formula domain,
exponential interaction class, and both tilde-rate relations while falsifying
the selected printed inequality.

The source formula now also retains its all-positive-separation domain and
realizes `CorrelationDecayChannel` with the ground-sector-corrected bosonic
correlation as its selected channel. The shared algebraic and exponential
envelopes prove large-distance suppression of that corrected channel only;
they do not supply decay of the unsubtracted correlation or the separate
self-similarity strengthening. The source-sensitive channel explanation
retains a distinct typed token for the printed corrected-correlation formula,
keeps the selected power-law and exponential branches separate, and requires
an independent nonzero corrected value before claiming a nonvacuous
suppressed channel.

Only the common setup, finite-propagation input, frequency-gap filtering,
specified ground-sector correction, and corrected decay conclusion are
shared. Interaction classes, filter estimates, parity hypotheses, self-similarity,
U(1) model semantics, and degeneracy-growth conditions remain paper-local.

The exponential appendix route constructs a named
`finiteVelocityCommutatorModel`, proves that all nine selected indices and
eleven route-defining relations come from the paper context, and only then
establishes shared applicability. The power-law propagation branch remains
paper-local and does not pass through the exponential commutator-cone
framework.

The terminal shared cone retains the inhabited exponential-dynamics setup,
calculated bound, state independence, exterior-cone suppression, and finite
information velocity. It does not store the support-chain calculation or
interpretation contracts; the framework reconstructs them by theorem when a
route-valued claim requires them.

The exponential branch also directly proves
`exponential_propagation_realizes_structural_information_propagation_explanation`.
Its typed constraint retains the selected lattice system, exponentially
controlled interaction, observables, supports, bound, and regime; the
distinct phenomenon retains only finite information propagation. The adapter
consumes the exponential support-chain route and its physical interpretation,
not the established cone, the power-law branch, or spectral-gap clustering.

The source-sensitive theorem
`exponential_support_chain_source_inputs_realize_source_structural_information_propagation_explanation`
retains the typed `exponentialTimeSlicingAndSupportChainIteration` derivation.
Its obtaining relation requires the raw exponential setup, support-chain
calculation, exponential propagation calculation, and separate velocity
interpretation. The helper
`exponential_source_inputs_make_shared_commutator_route_applicable` constructs
the common commutator-cone route from those inputs without consuming the
terminal cone, the paper's power-law alternative, or clustering.

The exponential model's theory/world grounding separately requires exact
selected semantics and `LocalDynamicsSetupAt`, but not the support-chain
iteration, calculated commutator bound, exterior suppression, or
finite-information-velocity interpretation. The final grounded result
combines that setup-bounded grounding with the complete exponential route.
Grounding without the selected local-dynamics setup is impossible, and
setup-complete grounding still does not supply the propagation calculation.

The clustering adapter binds all fifteen context selections to exact
paper-local objects and constructs the resulting
`selectedSpectralGapClusteringModel` with all sixteen route-defining relations.
`spectral_gap_clustering_model_retains_paper_semantics` is required by
`bosonic_clustering_makes_shared_route_applicable`. The exponential branch
supplies finite propagation through cone admissibility for that model; the
power-law branch supplies the same model-local propagation predicate directly.

Its theory/world grounding separately requires exact selected semantics and
`GappedLocalSystemSetupAt`, including the ground-sector representation,
positive uniform gap, controlled interaction, and separated observables. It
does not use either propagation branch, the Gaussian filter, the bosonic
correction calculation, or corrected decay. Those enter only when the final
grounded clustering theorem combines grounding with the complete route.

The completed bosonic route also proves
`bosonic_clustering_exhibits_nonvacuous_shared_spectral_gap_clustering`.
At its selected model, the gapped setup, propagation input, Gaussian
filtering, ground-sector correction, corrected bound, and decay coexist as a
direct clustering statement rather than only as implication-valued contracts.
The terminal established and nonvacuous shared results retain only those
inhabited facts; the conditional calculation route is reconstructed by
theorem when the shared claim vocabulary requests it.

The source-sensitive clustering adapter records the stronger paper-local
provenance. `HastingsKomaCorrectedClusteringDerivation` selects
`gaussianFilteringRealTimePropagationAndFiniteVolumeTransfer`, whose obtaining
relation requires the finite-volume thermodynamic setup, Gaussian filtering
calculation, transfer bridge, and corrected bosonic calculation. The theorem
`gaussian_filter_and_finite_volume_inputs_realize_source_structural_corrected_clustering_explanation`
reconstructs the filter and limit route from those pp. 10-14 and 17-22 inputs
before invoking the generic source theorem. It consumes neither the terminal
bosonic result, shared clustering endpoint, nor ordinary explanation.

The generic bosonic route still permits either propagation branch. When the
independently established exponential branch is supplied as well,
`exponential_propagation_and_bosonic_clustering_exhibit_nonvacuous_finite_velocity_supported_shared_spectral_gap_clustering`
retains its direct nonvacuous commutator-cone child, exact cone route,
admissibility bridge, gapped setup, and completed clustering together. This
does not identify the paper's distinct power-law route with an exponential
cone.

## Logical Cautions

- A spectral gap does not supply interaction-decay control.
- A propagation bound does not supply a spectral filter.
- Corrected bosonic clustering does not imply decay of the raw correlation.
  The shared witness retains raw correlation one and symmetric forward and
  reverse ground-sector contributions one at every distance, together with
  explicit propagation and filter residuals.
- Finite ground-sector degeneracy does not supply self-similarity.
- Translation is one realization of self-similarity, not its definition.
- The U(1) applications import earlier decay theorems.
- The infinite-degeneracy extension requires quantitative growth control.
- Exponential clustering does not imply a spectral gap.
- The propagation proof is restricted to real time.
- The eight paper-local countermodels retain positive gap and separated
  domain with uncontrolled interaction decay, a valid propagation bound with
  missing filter/ground-sector separation, a vanishing corrected correlation
  with nondecaying raw ground-sector contribution, stretched versus
  exponential decay, the required `q^2` distant copies, degeneracy growth
  relative to volume, and a gapless exponentially clustered sequence.
- No proposition-valued existential or constant proposition represents these
  physical distinctions.

## Acceptance Criteria

- Every main route terminates in a substantive Lean theorem.
- Every source-map atom has paper-local proposition-valued semantics.
- Every route has a checked semantic realization theorem.
- Raw setups, calculations, imported inputs, and interpretation contracts
  enter as premise-free source hypotheses; only result steps compose them.
- Each composed result reconstructs its exact named `ClaimsHold` premises
  before invoking the corresponding paper-local theorem.
- Imported U(1) results and controlled degeneracy assumptions remain explicit.
- Both shared adapters preserve the paper's local physical vocabulary.
- The finite-propagation adapter separately proves model grounding and
  `grounded_exponential_propagation_transfers_every_shared_claim` transfers
  all ten retained commutator-cone claims for the exact named model.
- Model grounding alone cannot reconstruct the finite-velocity commutator
  route.
- The shared 20-component mutation theorem directly rejects every changed
  selected index or semantic relation under exact semantics.
- The exponential branch establishes the model-level nonvacuous
  commutator-cone proposition without absorbing the power-law branch.
- The exponential branch directly realizes the typed finite-information-
  propagation explanation without consuming the terminal cone, power-law
  route, or clustering result.
- Its source-sensitive explanation additionally records exponential time
  slicing and support-chain iteration; an ordinary explanation with the same
  final bound cannot reconstruct that derivation.
- The corrected-clustering source explanation separately records Gaussian
  filtering and finite-volume transfer; the shared corrected-decay endpoint
  cannot reconstruct that paper-local derivation.
- The checked bosonic source-map output retains
  `CorrectedBosonicClusteringFormulaAt` beside the shared
  established clustering endpoint, including the ground-sector subtraction,
  the selected power-law or exponential branch, both explicit branch
  definitions, and the tilde-rate definitions.
- The selected formula domain is nonempty and keeps positive separation,
  positive gap and bare decay parameters, nonnegative velocity scales, and a
  nonnegative prefactor; a name-only corrected-clustering predicate cannot
  certify the printed bound.
- Both selected branch specializations are checked: the power-law route
  yields the `[1 + dist(X,Y)]^(-tilde eta)` inequality and the
  exponential route yields the `exp[-tilde mu dist(X,Y)]`
  inequality at the selected separation.
- Exponential propagation plus corrected bosonic clustering establishes the
  stronger finite-velocity-supported clustering endpoint without absorbing
  the power-law branch.
- Every one of the nine selected values and eleven relation families changes
  that completed proposition in the finite activity audit.
- Exponential-dynamics grounding remains independent of the completed
  propagation calculation and interpretation.
- The grounded bosonic-clustering certificate transfers all thirteen retained
  shared claims through full theory-entailment and represented-world judgments
  for the exact selected gapped-local-system model.
- The source-mapped bosonic route explicitly depends on the checked
  thermodynamic-transfer claim; its correction calculation no longer assumes
  the limiting decay it is meant to help establish.
- Gapped-system model grounding alone cannot reconstruct propagation,
  filtering, or bosonic clustering.
- The shared clustering mutation theorem directly rejects every independently
  changed one of its fifteen indices and sixteen semantic relations under
  exact semantics, and the direct route-shaped audit rejects those same 31
  mutations for completed nonvacuous clustering itself.
- The source-sensitive propagation/clustering composition requires a separate
  exponential support-chain source and the Gaussian-filter/finite-volume
  clustering source. Its paper-local joining proof preserves Gaussian
  ground-sector separation, the nontrivial symmetric bosonic correction,
  uniform thermodynamic transfer, and the printed corrected-correlation
  formula. The power-law branch does not acquire an exponential cone, and
  corrected decay does not become decay of the raw correlation.
- Countermodels enforce all listed non-identifications.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- constructing the lattice operator algebras in Lean;
- proving the support-chain estimates or Gaussian integral lemma;
- proving weak-star convergence or the thermodynamic limit;
- reproving Koma's earlier U(1) decay theorems;
- proving a spectral gap for the XXZ or Hubbard models;
- identifying effective propagation with exact relativistic causality.
