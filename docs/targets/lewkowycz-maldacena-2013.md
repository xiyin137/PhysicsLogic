# Lewkowycz-Maldacena 2013

## Primary Source

- Aitor Lewkowycz and Juan Maldacena, *Generalized Gravitational Entropy*,
  arXiv:1304.4926v1, submitted April 17, 2013.
- `references/paradigm/string-theory/lewkowycz-maldacena-2013/` contains the
  original v1 PDF, author-source archive, extracted TeX and figures, metadata,
  provenance, and checksums.

## Target

Parse the paper's central replica-gravity routes:

1. prepare an unnormalized density matrix by Euclidean evolution and state
   its normalization;
2. construct smooth integer replica geometries computing trace powers;
3. use an explicit continuation hypothesis and replica calculation to recover
   the entropy of the normalized density matrix;
4. retain the scalar perturbation as an independent perturbative check of
   replica-entropy and area changes;
5. state replica symmetry, its codimension-two fixed surface, and contraction
   of the replica circle;
6. keep analytic continuation, preservation of periodic modes, and controlled
   mild singularities as explicit assumptions about the original geometry;
7. use the near-defect Einstein-equation calculation to derive vanishing
   traces of both extrinsic curvatures and hence minimality;
8. use the local cone calculation to obtain generalized gravitational entropy
   from the selected surface area;
9. translate the boundary subregion replica construction through an explicit
   AdS/CFT interpretation bridge;
10. separately interpret reflection-symmetric Euclidean preparation as
    bipartite entanglement;
11. retain the noninteger-continuation, time-dependent, higher-derivative, and
    nontrace-extrinsic-curvature limitations.

## Logical Cautions

- Smooth integer replicas do not justify a noninteger continuation.
- Replica symmetry is an explicit assumption, not a consequence of the
  density-matrix construction.
- The Einstein-equation argument establishes vanishing traces of the two
  extrinsic curvatures; it does not require every component of each
  extrinsic-curvature tensor to vanish.
- Minimality does not imply the cone area formula.
- Generalized gravitational entropy becomes boundary entanglement entropy
  only through the subregion AdS/CFT bridge.
- The scalar example checks a perturbative case but does not establish the
  continuation in general.
- The static Einstein-gravity derivation does not establish time-dependent or
  higher-derivative prescriptions.

## Lean Semantics

`PhysicsLogic/Papers/LewkowyczMaldacena2013.lean` defines paper-local density
matrices, replica geometries, surfaces, observables, area and entropy values,
continuation predicates, Einstein and cone calculations, AdS/CFT translation,
reflection preparation, and scope obligations.

Continuation and calculation premises are indexed by the geometry, density
matrix, entropy value, or physical regime they qualify. The minimal-surface
and cone routes produce named intermediate propositions that are consumed by
the later AdS/CFT route rather than restated as unrelated assumptions.

The source map separately exposes five facts that older coverage could have
hidden beside a predecessor certificate: replica-entropy continuation near
one, scalar-example local data, replica-fixed-surface local data, near-defect
Einstein equations, and the selected AdS/CFT area/entropy output data. Each
dependent setup or result is now rebuilt from its exact `ClaimsHold` premise
map before the paper-local theorem is applied.

The paper realizes `Framework/HolographicRegionEntropy.lean` through:

- a replica-gravity derivation of the surface-selection bridge;
- a cone calculation plus AdS/CFT translation realizing the area-entropy
  bridge;
- a named theorem assembling the complete shared bridge-and-calculation
  applicability proposition from the certified minimal-surface and cone-area
  predecessor outputs;
- a separate structural-explanation adapter rebuilding the route directly
  from replica fixed-surface, continuation, near-defect Einstein, cone, and
  AdS/CFT calculations rather than packaged minimal-surface or generalized-
  entropy outputs;
- a source-sensitive refinement using
  `LMHolographicEntropyDerivation.replicaFixedSurfaceEinsteinConeAndSubregionBridge`;
  `lmHolographicEntropyDerivationObtains` requires the raw replica,
  continuation, Einstein, cone, AdS/CFT, area, and normalization inputs
  before
  `replica_calculations_realize_source_structural_holographic_entropy_explanation`
  can retain their provenance;
- a checked theorem consuming that applicability result to derive the shared
  established entropy proposition while retaining the complete route;
- a paper-local `HolographicRegionEntropyInterpretation` identifying the LM
  replica-gravity framework as the theory using the selected area model and
  the selected boundary region as its represented world;
- a named `holographicEntropyModel` retaining the two descriptions, region,
  boundary, replica surface, regime, values, observable maps, duality
  dictionary, and every geometric and numerical relation used by the shared
  route;
- an exact context owning the selected boundary region, its boundary, replica
  fixed surface, asymptotically-AdS regime, area value, and entropy value,
  with `holographicEntropyModel` equal to that context's `selectedModel`;
- a reflexive exact semantic-retention certificate consumed before route
  applicability;
- a checked
  `subregion_inputs_realize_selected_holographic_region_setup` theorem
  combining exact retention with the translated AdS/CFT subregion setup;
- a checked
  `replica_entropy_model_inputs_establish_theory_model_grounding` theorem
  consuming that setup but no replica calculation, minimal-surface result,
  cone calculation, AdS/CFT entropy bridge, or established entropy result;
- exhaustive transfer of all twenty-five exact-selection, setup, bridge,
  calculation, selected-surface, normalized-area, boundary-entropy, and
  established-result claims to the LM theory and represented boundary region.

`SourceMap.lean` records nine source-anchored routes, twenty-six claims, and
twenty-six sourced steps. `Coverage.lean` interprets every atom, uses route
certificates only to establish predecessor availability, reopens the exact
declared premise map for every dependent step, and proves a semantic
certificate for every route.

## Non-Goals

- proving existence or uniqueness of the analytic continuation;
- deriving Einstein equations, extrinsic-curvature expansions, or cone action
  terms mathematically;
- proving AdS/CFT;
- proving a general time-dependent covariant entropy rule;
- proving the higher-derivative entropy functional;
- replacing the paper-local replica construction with a generic holography
  wrapper.

## Acceptance

- The original v1 PDF and author TeX are archived and checksum-audited.
- Every main route terminates in a substantive Lean theorem.
- Imported calculations and physical assumptions remain explicit theorem
  parameters.
- Replica symmetry, continuation, Einstein calculation, cone calculation,
  AdS/CFT interpretation, and open extensions remain logically distinct.
- Every claim and inference step has a primary-source anchor and semantic
  realization.
- Premise-free source contracts and local data remain independent hypotheses;
  every dependent result step applies exactly the source-map premises it
  declares.
- The shared holographic-region-entropy component is realized independently
  by Lewkowycz-Maldacena 2013 and Ryu-Takayanagi 2006.
- The established entropy retains and exposes the complete shared
  calculation-applicability route.
- The granular replica and gravitational calculations realize the typed
  structural explanation without `MinimalSurfaceCondition`,
  `GeneralizedGravityAreaEntropy`, or an established shared entropy premise.
- The source-sensitive explanation preserves the replica-gravity provenance
  and cannot be reconstructed from a completed ordinary explanation with a
  false source relation.
- The selected replica-area model transfers its entropy conclusion to the
  boundary theory and is sound in the represented boundary world only through
  an independent exact-model grounding certificate.
- Every selected index and all fifteen route-used relation and map families
  are retained, directly affect a route-used proposition in the nonvacuous
  framework witness, and are covered by the exact mutation audit.
- The normalized cone-area value and boundary region entropy value remain
  distinct shared claims until the AdS/CFT entropy bridge is used.
- Source, policy, build, formal-logic, and axiom audits pass.
