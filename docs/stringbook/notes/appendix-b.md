# Appendix B: The path integral

- Status: extraction complete; path-integral typing hardening in progress
- Source page start: 654
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/QFT/PathIntegral/*`, `PhysicsLogic/QFT/BV/*`

## Reading Summary
- Derives canonical discretized phase-space path integral for quantum mechanics and its Lagrangian form after Gaussian momentum integration.
- Gives the Grassmann/Berezin path integral with second-class constraints, Dirac brackets, and anti-periodic thermal boundary conditions for fermionic variables.
- Develops Euclidean instanton saddle analysis using Morse functions, including steepest-descent equations, one-loop determinants, and zero-mode treatment.
- Uses supersymmetric quantum mechanics to connect Witten index, localization to critical points, and Morse complex/homology interpretation.
- Presents Borel resummation and its limits in the presence of additional saddles, then resolves non-perturbative sectors via contour decomposition into Lefschetz thimbles.

## Candidate Formalization Units
- `DiscretizedPhaseSpacePathIntegral`: finite-step discretization data and continuum limit interface.
- `GrassmannPathIntegralData`: Berezin integration and fermionic boundary-condition structure.
- `InstantonSaddleData`: Euclidean saddles, action suppression, and zero-mode counting interfaces.
- `WittenIndexTopologicalInvariance`: Q-exact deformation invariance of supersymmetric index.
- `BorelResummationData`: Borel reconstruction interface with explicit Sokal-Watson remainder control.
- `LefschetzThimbleDecomposition`: decomposition of integration cycles into thimbles with integer intersection numbers.

## Formalization Progress
- Implemented in `PhysicsLogic/QFT/PathIntegral/Nonperturbative.lean`:
  `DiscretizedPhaseSpacePathIntegral`, `InstantonSaddleData`,
  `WittenIndexTopologicalInvariance`, `BorelResummationData`,
  `LefschetzThimbleDecomposition`.
- Implemented in `PhysicsLogic/QFT/PathIntegral/Supergeometry.lean`:
  `GrassmannPathIntegralData`.
- Hardened in `PhysicsLogic/QFT/PathIntegral/Supergeometry.lean`:
  fermionic boundary-condition/constraint checks now use named proposition
  claims on `GrassmannPathIntegralData` instead of Bool flags or detached
  package predicates.
- Hardened in `PhysicsLogic/QFT/PathIntegral/Nonperturbative.lean`:
  discretized/instanton/Witten-index/Borel interfaces now use displayed
  equations, law-bearing support data, and typed parameters instead of Bool
  flags, `= true` guard conditions, or detached package predicates.

## Source/Support Boundaries
- Candidate source/support boundary: `pathIntegralDiscretizedContinuumLimit`.
- Candidate source/support boundary: `pathIntegralInstantonSemiclassicalWeight`.
- Candidate source/support boundary: `pathIntegralWittenIndexMorseComplex`.
- Candidate source/support boundary: `pathIntegralBorelSokalWatsonCriterion`.
- Candidate source/support boundary: `pathIntegralLefschetzThimbleExpansion`.

## Subsections
- [x] B.1 Path integral formulation of quantum mechanics (p.654)
- [x] B.2 Path integral with Grassmann-odd field variables (p.655)
- [x] B.3 Tunneling and instantons (p.658)
- [x] B.4 A supersymmetric model (p.659)
- [x] B.5 Borel resummation (p.668)
- [x] B.6 Lefschetz thimbles (p.670)

## Subsubsections
- (none listed in TOC)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] Source/support boundaries triaged for typed Lean migration
