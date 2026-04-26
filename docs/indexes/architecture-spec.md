# PhysicsLogic Stable Architecture Spec

This is the concise navigation spec. `blueprint.md` remains the comprehensive
design log requested during the redesign; this file is the shorter stable entry
point for contributors and agents.

## Spine

1. `PhysicsLogic.Philosophy`: paradigm, framework, claim, argument, bridge, and
   conflict vocabulary.
2. `PhysicsLogic.MathSupport`: imported or deferred mathematical interfaces.
3. Domain libraries: `SpaceTime`, `Symmetries`, `Quantum`,
   `ClassicalFieldTheory`, `GeneralRelativity`, `QuantumFieldTheory`, and
   `StringTheory`.
4. `PhysicsLogic.PaperLogic`: source and benchmark metadata over the
   Philosophy spine. The legacy name is retained for compatibility.
5. `PhysicsLogic.Provenance`: compatibility facade only; do not add new imports
   solely to create another alias hop.
6. `PhysicsLogic.Papers`: benchmark formalizations only.

## Rules

- Papers do not own reusable physics definitions.
- Mathematical facts may be imported or tracked, but must not be mislabeled as
  irreducible physics premises.
- Unresolved physics content is represented by `Prop`-typed fields or
  labeled assumptions, never by `Bool` checklists or `True` placeholders.
- Canonical paradigm/framework/concept/claim/bridge/argument/premise ids are
  preferred. Open-string `mk*Id` constructors are legacy compatibility paths
  and mark the result as `legacyString`; new non-canonical ids should use
  `mkAdhoc*Id` with a rationale and source tag.
- The root target `PhysicsLogic` is the unified local build target.
- Local validation uses `lake build PhysicsLogic` and `lake build
  PhysicsLogicTest`; there is no CI requirement.

## Active Validation Gaps

- Canonical concrete examples are still the main positive validation program:
  free Wightman/Klein-Gordon, Schwarzschild black hole, the true
  infinite-dimensional SUSY oscillator/Witten index, and fermionic Fock
  grading. A finite paired-spectrum SUSY-QM validation model now exists, but it
  is not the canonical oscillator.
- Mathematical-debt assumptions should monotonically move toward imported
  Mathlib facts or local proofs.
- Universe-heavy files should be simplified as they are touched, following
  `universe-policy.md`.
- `notes : String` fields are commentary only.  Physics semantics must move
  into typed fields, laws, support ids, or anchors as described in
  `notes-policy.md`.
