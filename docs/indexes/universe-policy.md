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
a docstring or a simplification plan. The current scan target is:

- `PhysicsLogic/Papers/WittenConstraints.lean` -- 5 explicit universes.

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
  benchmark input surface, but it is now within the argument-map budget. The
  source theory and regulated-system records retain typed fields for gauge
  data, spectra, trace expressions, and bridge carriers while sharing universe
  levels that had no physics meaning. Its `PaperFileManifest` now declares
  `declaredUniverseCount := 5` after collapsing the global-form, center,
  action-value, and vacuum carriers onto existing source-theory universes, and
  it proves the argument-map budget obligation.
- The former reusable outliers now declare four explicit universes or fewer:
  `ClassicalFieldTheory/YangMills.lean`,
  `ClassicalFieldTheory/GaugeTheory/Bundles.lean`,
  `ClassicalFieldTheory/GaugeTheory/FlatConnections.lean`,
  `QFT/Renormalization.lean`, `QFT/GaugeTheory/YangMills.lean`,
  `QFT/GaugeTheory/GlobalForms.lean`, `QFT/GaugeTheory/Instantons.lean`,
  `QFT/GaugeTheory/ThetaVacua.lean`, `QFT/GaugeTheory/VectorLike.lean`, and
  `QFT/Supersymmetry/SYM4d.lean`.
