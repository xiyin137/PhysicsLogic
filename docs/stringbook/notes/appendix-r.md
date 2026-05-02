# Appendix R: Kinematics of holographic correlators

- Status: source-claim package layer retired; formula substrate retained
- Source page start: 816
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/StringTheory/Holography.lean`

## Reading Summary
- Sets up the scalar EAdS/CFT source map with boundary condition `lim_{z->0} z^(Delta-d) phi = phi_0`, using `Delta = d/2 + sqrt((mR)^2 + d^2/4)`.
- Derives the scalar two-point normalization from a cutoff-regulated on-shell action with boundary counterterm, giving coefficient `(2 Delta - d) C_Delta`.
- Extracts the bulk `U(1)` gauge-field dictionary to a conserved boundary current with dimension `Delta_J = d-1`.
- Extracts the bulk graviton dictionary to the CFT stress tensor with dimension `Delta_T = d`, including regularized Einstein-Hilbert + Gibbons-Hawking + local counterterm action package.
- Records tree-level cubic scalar Witten-diagram three-point kinematics with coefficient `-g_3 a_Delta`.
- Introduces Mellin-amplitude representation with constraints `sum_{j != i} delta_ij = Delta_i`, contact-diagram `M = 1`, exchange poles at `Delta + 2k`, and the large-radius Mellin/flat-space transform relation.

## Candidate Formalization Units
- `scalarAdSOperatorDimension`
- `scalarBoundaryRescalingPower`
- `scalarTwoPointCoefficient`
- `scalarBoundaryCountertermCoefficient`
- `adsGaugeCurrentDimension`
- `adsStressTensorDimension`
- `regulatedAdSGravityAction`
- `scalarCubicWittenCorrelator`
- `threePointMellinVariables`
- `contactMellinAmplitude`
- `scalarExchangePoleLocation`
- `mellinFlatSpaceCorrectionBound`

## Retired Source/Support Boundaries
- Retired source/support boundary: `stringHolographyScalarBoundaryCondition`.
- Retired source/support boundary: `stringHolographyScalarTwoPointFunction`.
- Retired source/support boundary: `stringHolographyGaugeCurrentDictionary`.
- Retired source/support boundary: `stringHolographyGravityStressTensorDictionary`.
- Retired source/support boundary: `stringHolographyRegulatedGravityAction`.
- Retired source/support boundary: `stringHolographyWittenCubicThreePoint`.
- Retired source/support boundary: `stringHolographyMellinConstraints`.
- Retired source/support boundary: `stringHolographyMellinContactAmplitudeUnity`.
- Retired source/support boundary: `stringHolographyMellinExchangePoleSeries`.
- Retired source/support boundary: `stringHolographyMellinFlatSpaceLimit`.

## Current Formalization Mapping
- Implemented in `PhysicsLogic/StringTheory/Holography.lean`:
  formula-level substrate for the scalar dimension, source rescaling exponent,
  scalar two-point coefficient, scalar boundary counterterm coefficient,
  current/stress-tensor dimensions, regulated gravity action composition,
  cubic Witten coefficient denominator, three-point Mellin variables, contact
  Mellin normalization, scalar exchange pole locations, and flat-space
  correction bound.
- No Appendix-R arithmetic identity is exported as a theorem.  The current file
  is not counted as a physics derivation of holographic renormalization,
  Witten-diagram integration, Mellin inversion, or the Penedones transform.
  Those remain future theorem-bearing frontiers requiring analytic substrate.

## Subsections
- [x] R.1 The boundary condition on a bulk scalar field (p.816)
- [x] R.2 The two-point function (p.817)
- [x] R.3 Gauge field in AdS (p.818)
- [x] R.4 Gravity in AdS (p.819)
- [x] R.5 Witten diagrams (p.820)
- [x] R.6 Mellin amplitudes (p.821)

## Subsubsections
- (none listed in TOC)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] Stale source/support boundaries removed from `PhysicsLogic/Assumptions.lean`
