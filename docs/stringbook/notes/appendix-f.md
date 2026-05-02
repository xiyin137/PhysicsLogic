# Appendix F: Riemann surfaces and modular invariance

- Status: extraction consolidated into law-bearing Lean interfaces
- Source page start: 704
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/QFT/CFT/TwoDimensional/ModularInvariance.lean`, `PhysicsLogic/QFT/TQFT/*`

## Reading Summary
- Reviews conformal Killing structures on sphere and torus, including `PSL(2,C)` on genus 0 and modular identifications on genus 1.
- Identifies torus moduli as upper half-plane quotient by `PSL(2,Z)` and states the associated large-diffeomorphism equivalence.
- Summarizes genus `h ≥ 2` moduli counting, plumbing-fixture construction, and Schottky/period-matrix parameterizations.
- Describes symplectic basis changes of cycles and period-matrix transformation under `Sp(2h,Z)`.
- Frames modular/crossing consistency of higher-genus correlators via pair-of-pants decompositions and elementary moves.

## Candidate Formalization Units
- `SphereConformalKillingGroup`: `PSL(2,C)` action on genus-0 worldsheet.
- `ModularTransformEvaluation`: torus modulus with `PSL(2,Z)` transformation law.
- `TorusOnePointTheory`: torus one-point amplitude with `T` periodicity and
  `S` covariance fields.
- `HigherGenusPlumbingData`: sewing/plumbing interface for genus increase and
  the `6h-6` real-moduli count.
- `PeriodMatrixSymplecticTransform`: period-matrix action under `Sp(2h,Z)`.
- `HigherGenusTheory`: pair-of-pants, elementary-move, and mapping-class
  consistency laws for higher-genus CFT.

## Formalization Progress
- Implemented in `PhysicsLogic/QFT/CFT/TwoDimensional/ModularInvariance.lean`:
  `SphereConformalKillingGroup`,
  `ModularTransformEvaluation`,
  `TorusOnePointTheory`,
  `HigherGenusPlumbingData`,
  `PeriodMatrixSymplecticTransform`,
  `HigherGenusTheory`.
- Retired detached Prop aliases for torus parameterization, torus one-point
  covariance, plumbing coordinates, and modular crossing consistency; the same
  content now lives in typed structure fields.
- Tightened SU(2)₄ categorical fallback data in
  `PhysicsLogic/QFT/TQFT/FusionInstances.lean`:
  `su24_F` is now channel-sensitive through `su24_F_phase` instead of a flat
  `1` value on all compatible channels.
- Added source/support boundary IDs and registry wiring:
  `riemannSurfaceModuliPlumbingCoordinates`,
  `cftTorusOnePointModularCovariance`,
  `cftHigherGenusPantsDecompositionConsistency`.

## Tracked Source/Support Boundaries
- `riemannSurfaceModuliPlumbingCoordinates`
- `cftTorusOnePointModularCovariance`
- `cftHigherGenusPantsDecompositionConsistency`

## Subsections
- [x] F.1 The sphere (p.704)
- [x] F.2 The torus (p.705)
- [x] F.3 Genus $h\geq 2$ (p.706)
- [x] F.4 Modular invariance of 2D CFT (p.708)

## Subsubsections
- (none listed in TOC)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] Source/support boundaries triaged for typed Lean migration
