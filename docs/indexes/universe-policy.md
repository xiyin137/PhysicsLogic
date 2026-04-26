# Universe Policy

PhysicsLogic should avoid universe proliferation unless a definition genuinely
needs polymorphism.

## Defaults

- Concrete physics carriers such as finite coordinate spaces, Hilbert-space
  models, gauge groups, manifolds, spectra, and field configurations should
  live in `Type 0` when possible.
- Framework records may quantify over carriers, but should reuse a small shared
  set of universe variables instead of introducing one universe per field.
- Source/provenance metadata should usually be universe-free.
- `MathSupport` records should prefer `Type 0` carrier parameters unless they
  are thin wrappers over universe-polymorphic Mathlib structures.

## Review Trigger

A file with more than four explicit universe variables needs a justification in
a docstring or a simplification plan. The current scan targets are:

- `PhysicsLogic/Papers/WittenConstraints.lean` -- 13 explicit universes.
- `PhysicsLogic/QFT/Supersymmetry/SYM4d.lean` -- 11 explicit universes.
- `PhysicsLogic/QFT/GaugeTheory/ThetaVacua.lean` -- 8 explicit universes.
- `PhysicsLogic/QFT/GaugeTheory/VectorLike.lean` -- 8 explicit universes.
- `PhysicsLogic/ClassicalFieldTheory/YangMills.lean` -- 8 explicit universes.
- `PhysicsLogic/QFT/Renormalization.lean` -- 7 explicit universes.
- `PhysicsLogic/QFT/GaugeTheory/Instantons.lean` -- 7 explicit universes.
- `PhysicsLogic/QFT/GaugeTheory/GlobalForms.lean` -- 7 explicit universes.
- `PhysicsLogic/ClassicalFieldTheory/GaugeTheory/FlatConnections.lean` -- 7 explicit universes.
- `PhysicsLogic/QFT/GaugeTheory/YangMills.lean` -- 6 explicit universes.
- `PhysicsLogic/ClassicalFieldTheory/GaugeTheory/Bundles.lean` -- 6 explicit universes.

When touching these files, prefer collapsing independent universe parameters
into shared universes or moving witness-heavy support data behind domain records.
The first validation examples deliberately pin their data to low universes
where possible so new code has a concrete pattern that does not amplify the
legacy high-universe surface.

## Current Disposition

- `PhysicsLogic/QFT/Supersymmetry/WittenIndex.lean` no longer declares an
  explicit 14-universe context. The wrapper now lets Lean infer the universes
  from `FourDimensionalN1SYMData`, `CompactifiedSYMRegulator`, and
  `WittenIndexData`, and it adds equality laws tying the regulator theory,
  effective quantum mechanics, and support index to the exact framework data.
- `PhysicsLogic/QFT/Supersymmetry/BoundaryConditions.lean` now uses one universe
  for the boundary object, condition, supercharge labels, spin structures, and
  gauge twists. `Compactification.lean` now uses three universes instead of
  seven and points at the one-universe boundary-condition record. These were
  mechanical universe splits, not physics distinctions.
- `PhysicsLogic/Papers/WittenConstraints.lean` still carries a high-universe
  benchmark input surface. Its file docstring now identifies it as an
  argument-map exception: the source theory, regulator, gauge data, spectra,
  trace expression, and bridge carriers are deliberately independent so hidden
  paper assumptions remain visible. Reusable library wrappers should not copy
  this pattern by default; reduce it when the benchmark is rewritten around
  lower-universe source input records.
