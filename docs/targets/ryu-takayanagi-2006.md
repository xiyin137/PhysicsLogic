# Ryu-Takayanagi 2006

## Primary Source

- Shinsei Ryu and Tadashi Takayanagi, *Holographic Derivation of
  Entanglement Entropy from AdS/CFT*, arXiv:hep-th/0603001v1, submitted
  February 28, 2006.
- `references/paradigm/string-theory/ryu-takayanagi-2006/` contains the
  original v1 PDF, author-source archive, extracted TeX and figures, metadata,
  provenance, and checksums.

## Target

Parse the paper's central logical routes:

1. define the boundary-region entropy problem and the static holographic
   setup;
2. state the anchored codimension-two minimal-area rule as the paper's
   proposal, rather than as a proved consequence of AdS/CFT;
3. combine the proposal with an explicit area calculation and normalization
   to obtain the region entropy;
4. check the rule exactly for a vacuum interval in `AdS3/CFT2`;
5. retain the finite-temperature BTZ and massive-theory geodesic checks as
   separate calculations;
6. derive the higher-dimensional ultraviolet area divergence and universal
   term from the corresponding surface calculation;
7. retain the strong/free comparison as qualitative evidence rather than an
   exact equality;
8. interpret the finite-temperature surface approaching the horizon as
   reproducing thermal and black-hole entropy;
9. preserve the proposal status, the exact and qualitative checks, and the
   open higher-dimensional proof and time-dependent-extension obligations.

## Logical Cautions

- Anchoring and codimension do not select a minimal surface.
- The proposal selects a particular surface for a particular boundary region;
  it does not say that every anchored codimension-two surface is minimal.
- Minimality does not supply the entropy dictionary or the normalization.
- The `AdS3/CFT2` calculation is an exact check of the proposed rule, not a
  derivation of the rule in all dimensions.
- The universal static-area proposal and the paper-local area/geodesic
  calculations are sourced contracts or direct calculation facts, not
  conclusions earned merely by listing one selected setup. The check/result
  step is where the proposal, setup, and calculation are applied together.
- The higher-dimensional strong/free comparison is qualitative.
- Finite-temperature horizon contact is an interpretation requiring its own
  bridge; it is not implied by a bare area equality.
- The paper's static prescription is not silently promoted to a covariant
  time-dependent formula.

## Lean Semantics

`PhysicsLogic/Papers/RyuTakayanagi2006.lean` defines paper-local regions,
boundaries, bulk surfaces, observables, regimes, entropy and area values,
surface selection, geodesic and higher-dimensional calculations, and scope
qualifications.

The paper realizes `Framework/HolographicRegionEntropy.lean` through:

- a paper-local minimal-surface proposal supplying the surface-selection and
  area-entropy bridges while also retaining the printed value-level relation
  `S_A = Area(gamma_A)/(4 G_N)` with positive Newton constant and
  nonnegative area;
- explicit area and normalization calculations;
- a named theorem assembling the complete shared bridge-and-calculation
  applicability proposition;
- a structural-explanation adapter consuming that proposal, selected setup,
  area calculation, and normalization directly, without an established shared
  entropy premise;
- a source-sensitive explanation adapter using
  `RTHolographicEntropyDerivation.staticMinimalAreaProposalAndSelectedAreaCalculation`;
  `rtHolographicEntropyDerivationObtains` requires the original static
  proposal, selected setup, area calculation, and normalization before
  `rt_area_calculation_realizes_source_structural_holographic_entropy_explanation`
  can retain that provenance;
- a checked theorem consuming that applicability result to derive the shared
  established entropy proposition while retaining the complete route;
- a paper-local `HolographicRegionEntropyInterpretation` identifying the RT
  framework as the theory using the selected bulk area model and the selected
  boundary region as its represented world;
- a named `holographicEntropyModelAt` retaining the two descriptions, region,
  boundary, surface, regime, values, observable maps, duality dictionary, and
  every geometric and numerical relation used by the shared route;
- a separate context for each paper-local calculation, owning that exact
  region, boundary, surface, regime, area value, and entropy value, with
  `holographicEntropyModelAt` equal to its `selectedModel`;
- a reflexive exact semantic-retention certificate consumed before route
  applicability;
- a checked `rt_inputs_realize_selected_holographic_region_setup` theorem
  combining exact retention with the paper's declared static holographic
  setup;
- a checked `rt_entropy_model_inputs_establish_theory_model_grounding`
  theorem consuming that setup but no proposal, minimality, area calculation,
  normalization, bridge, or established entropy result;
- exhaustive transfer of all twenty-five exact-selection, setup, bridge,
  calculation, selected-surface, normalized-area, boundary-entropy, and
  established-result claims to the RT theory and represented boundary region.

The geodesic, cutoff, central-charge, higher-dimensional, strong/free, and
horizon calculations remain paper-local hypotheses. The shared component
does not prove or define the proposal.

`SourceMap.lean` records eight source-anchored routes. `Coverage.lean`
interprets every atom and proves a semantic certificate for every route.

## Non-Goals

- proving the Ryu-Takayanagi proposal;
- proving geodesic-length, minimal-surface-area, or black-hole-entropy
  calculations;
- defining AdS, CFT, von Neumann entropy, or Newton's constant generically;
- promoting the qualitative strong/free comparison to exact agreement;
- deriving a covariant time-dependent prescription;
- treating every example or later extension in the holographic-entropy
  literature as part of the 2006 paper.

## Printed-Formula Domain Audit

The interval and static-area countermodels retain positive AdS, Newton,
system, interval, cutoff, and area scales while withholding the printed
geodesic and area-over-four-`G` formulas. No constant named-output predicate
replaces these distinctions.

## Acceptance

- The original v1 PDF and author TeX are archived and checksum-audited.
- Every main route terminates in a substantive Lean theorem.
- The selected surface is region- and regime-indexed.
- Proposal, exact check, qualitative comparison, interpretation, and open
  obligation retain distinct epistemic statuses.
- The source-map proposal and calculation contracts are independent
  hypotheses; downstream result steps apply them only through the exact
  checked premise lists declared by their source-map rules.
- Route certificates certify dependency closure and derivability only;
  coverage extracts proposal, setup, calculation, comparison, and scope
  propositions from `ClaimsHold`, never from certificate-declared outputs.
- The six routes with derived conclusions are premise-aware, while the two
  source-only root routes remain premise-free; all eight routes are
  constructed exhaustively from raw paper-local inputs without assuming route
  certificates.
- Every claim and inference step has a primary-source anchor and semantic
  realization.
- The printed static formula is a quantified proposition over declared
  holographic setups, is retained from the exact conjectural proposal rather
  than introduced as a free calculation, and has a reduced countermodel
  showing that a name-only area proposal cannot supply it.
- The shared holographic-region-entropy component is realized independently
  by Ryu-Takayanagi 2006 and Lewkowycz-Maldacena 2013.
- The established entropy retains and exposes the complete shared
  calculation-applicability route.
- The original proposal and selected value calculations realize the typed
  structural explanation of the selected boundary/bulk entropy agreement;
  terminal outputs or an unselected region do not supply that explanation.
- The source-sensitive explanation preserves the static-proposal provenance
  and cannot be reconstructed from a completed ordinary explanation with a
  false source relation.
- The selected bulk area model transfers its entropy conclusion to the
  boundary theory and is sound in the represented boundary world only through
  an independent exact-model grounding certificate.
- Every selected index and all fifteen route-used relation and map families
  are retained, directly affect a route-used proposition in the nonvacuous
  framework witness, and are covered by the exact mutation audit.
- No region or surface candidate can establish selected semantics by choosing
  its own indices; selection is fixed by the per-calculation context.
- The normalized bulk-area value and boundary region entropy value remain
  distinct shared claims until the paper-local area-entropy bridge is used.
- Source, policy, build, formal-logic, and axiom audits pass.
