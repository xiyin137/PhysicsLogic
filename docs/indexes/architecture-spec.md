# PhysicsLogic Stable Architecture Spec

This is the concise navigation spec. `blueprint.md` is the active next-stage
mission blueprint; this file is the shorter stable architecture entry point for
contributors and agents.

## Spine

1. `PhysicsLogic.Philosophy`: paradigm, framework, claim, argument, bridge, and
   conflict vocabulary.
2. `PhysicsLogic.MathSupport`: imported or deferred mathematical interfaces.
3. Domain libraries: `SpaceTime`, `Symmetries`, `Quantum`,
   `ClassicalMechanics`, `StatisticalMechanics`, `ClassicalFieldTheory`,
   `GeneralRelativity`, `QuantumFieldTheory`, and `StringTheory`.
   `QuantumFieldTheory` now exposes `QFT.Frameworks` as the public status API
   for UV-complete/local QFT, perturbative derivative EFT, QCD-style
   UV-complete sectors inside a larger EFT, and nonperturbative Wilsonian
   effective actions.
4. `PhysicsLogic.ParticlePhysics`: particle-physics objects that should not be
   hidden inside paper benchmarks. The Standard Model slice now includes
   hypercharge/anomaly data, bare-Lagrangian term taxonomy, gauge-action hooks,
   BRST decomposition, regularized path-integral data, and physical
   coupling/operator definitions.
5. `PhysicsLogic.PaperLogic`: source and benchmark metadata over the
   Philosophy spine. The legacy name is retained for compatibility.
6. `PhysicsLogic.Papers`: benchmark formalizations only.

## Rules

- Papers do not own reusable physics definitions.  A satisfactory paper
  benchmark must still be reconstructible from Lean code alone: theorem
  signatures, typed argument-chain records, claim dependencies, support ids,
  and faithfulness ledgers must expose the source logic without relying on
  docstrings, summaries, notes, or prose metadata.
- Mechanics and statistical-mechanics definitions should be source-aligned
  with the local lecture notes indexed by
  `docs/indexes/foundational-source-design.md`.  Source alignment means the
  Lean interfaces preserve object semantics, hypotheses, limiting regimes,
  support boundaries, and derivation targets from the notes; it does not mean
  copying prose into docstrings or note fields.
- Frontier-paper content that is not a theorem should use the typed forms in
  `PaperLogic.Frontier` (`Conjecture`, `ComputedExample`, `NumericalBound`,
  `SelectionRule`, `ProposedStructure`, `NewConceptRegistration`) rather than
  prose-only notes. Conjecture evidence is proof-carrying and anchored;
  computed examples are evaluator-backed; selection rules derive allowed and
  forbidden cases from a single verdict; and proposed structures register an
  actual Lean carrier plus definition anchor rather than a free predicate.
- Paradigm-level relations should be imported from `Philosophy.Relations`:
  operational equivalence, gauge quotient states, low-energy effectiveness,
  locality, RG flow, and continuum limits belong above technical frameworks.
- Mathematical facts may be imported or tracked, but must not be mislabeled as
  irreducible physics premises.
- Unresolved physics content is represented by `Prop`-typed fields or
  labeled assumptions, never by `Bool` checklists or `True` placeholders.
  A `Prop` field should either state a proposition over the surrounding typed
  data or be an explicit source/assumption record; anonymous flags such as
  `technicalHypotheses : Prop` are maturity debt, not finished interfaces.
- Source-facing StringTheory/book/paper inputs should use `SourceClaim` rather
  than anonymous `field : Prop` flags.
- `FormalClaim.justification` should distinguish substantive derivations,
  imported theorems, assumption discharges, argument-map anchors, and
  source-evidence-only claims.
- Canonical paradigm/framework/concept/claim/bridge/argument/premise ids are
  preferred. Open-string `mk*Id` constructors are legacy compatibility paths
  and mark the result as `legacyString`; new non-canonical ids should use
  `mkAdhoc*Id` with a rationale and source tag.
- `PhysicsLogic.Provenance` has been retired; import `Philosophy` or
  `PaperLogic` directly instead of adding an alias hop.
- The root target `PhysicsLogic` is the unified local build target.
- Local validation uses `lake build PhysicsLogic` and `lake build
  PhysicsLogicTest`; there is no CI requirement.

## Active Validation Gaps

- Canonical concrete examples are still the main positive validation program:
  free Wightman/Klein-Gordon, Schwarzschild black hole, the true
  infinite-dimensional SUSY oscillator/Witten index, and fermionic Fock
  grading. A finite paired-spectrum SUSY-QM validation model now exists, but it
  is not the canonical oscillator.
- Mechanics and statistical-mechanics foundations are now validation blockers
  for paper promotion.  Variational/Hamiltonian mechanics, continuum/fluid
  balance laws, algebraic states, entropy taxonomy, finite ensembles,
  thermodynamic representations, and response forms should land before
  Kolmogorov, AMPS, Coleman2D, cTheorem, or Witten are advertised as
  content-bearing benchmarks.
- Mathematical-debt assumptions should monotonically move toward imported
  Mathlib facts or local proofs.
- Reusable library files should stay at four explicit universes or fewer.
  `Papers/WittenConstraints.lean` no longer needs an explicit universe command
  after deleting the paper-local source-theory and regulated-system schemas.
  Paper examples expose direct claim headers, theorem-name lists, typed
  argument-chain records where the paper logic is multi-step, support ledgers,
  and reader-reconstruction tests rather than a generic maturity wrapper. Bell
  and Weinberg-Witten are theorem-carrier examples; WittenConstraints is a
  partially proved theorem-index benchmark whose full reader reconstruction
  must remain failing until the SU(N) and continuum bridges are theorem-bearing.
- Misconception records may contain prose for review, but their load-bearing
  correction is a `MisconceptionFormalization` with a nonanonymous Lean anchor.
  The catalog also proves that listed corrected claims use audited claim ids.
- AQFT local algebras should use Mathlib's C*-algebra stack.  `AlgebraNet`
  exposes `CStarAlgebra` instances and `StarAlgHom` inclusions, so downstream
  covariance, DHR, and modular-flow maps should not restate star-algebra laws
  as parallel field lists.
- Internal framework bridges should live in domain bridge modules. The first
  Wightman-to-AQFT target bridge is `QFT.Bridges.WightmanAQFT`; it relates
  localized smeared fields, AQFT local observables, two-point functions,
  spacelike commutation, generators, and covariance.
- QFT framework status is now typed by `PhysicsLogic.QFT.Frameworks`.
  Existing and future QFT-facing structures should expose a `QFTFramework`
  view when their UV/completion status matters. Landed views include
  `UVCompleteLocalQFT`, `PerturbativeDerivativeEFT`,
  `WilsonianEffectiveActionFromNonperturbativeTheory`, and `QCDSector`.
- `ParticlePhysics.StandardModel` is still not the full SM, but it now goes
  beyond anomaly cancellation: it has a bare-density term taxonomy, gauge
  action/physical-state quotient hook, BRST decomposition, regularized
  path-integral presentation, physical coupling/operator definitions, and an
  EFT classification that keeps the QCD sector nonperturbative rather than
  merely perturbative derivative-EFT.
  Remaining SM content includes explicit representation theory, covariant
  derivatives, Yukawa matrices, Higgs vacuum structure, anomaly derivations,
  and BRST/BV renormalization proofs.
- `notes : String` fields are commentary only.  Physics semantics must move
  into typed fields, laws, support ids, or anchors as described in
  `notes-policy.md`.
