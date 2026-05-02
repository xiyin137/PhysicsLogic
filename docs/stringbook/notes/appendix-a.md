# Appendix A: Frequently used formulae and conventions

- Status: package source/support boundaries retired; theorem-bearing convention formulas active
- Source page start: 651
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/StringTheory/Conventions.lean`

## Reading Summary
- Appendix A is a conventions index tying together normalization and parameter
  dictionaries used throughout string perturbation theory, D-brane physics, and
  M-theory/AdS-CFT duality formulas.
- Bosonic normalization package includes
  `N_{h,n} = g_s^(n+2h-2)` and sphere normalization `K_{S^2} = 8π/κ^2`.
- Cross-theory coupling conversions include:
  - bosonic `κ = 2π g_s`
  - type-II `κ = (π/2) g_s`
  - heterotic `κ = π g_s`
  - heterotic `g_YM = 2π g_s/sqrt(α') = 2κ/sqrt(α')`
- D-brane conventions include bosonic open/closed map `g_s = g_o^2` and Dp
  tensions in open-string and `κ` normalizations; type-II Dp tensions use
  `T_p = (sqrt(π)/κ)(4π^2 α')^((3-p)/2)`.
- Type-II dimensionless couplings are indexed by D1/D0 tensions and mapped to
  `κ` and `g_s` normalizations.
- M-theory dictionary includes `κ_11^2` relations to `α'`, `g_A`, and `M_11`,
  plus membrane/fivebrane tensions
  `T_M2 = M_11^3/(2π)^2`, `T_M5 = M_11^6/(2π)^5`.
- Appendix formulas cross-feed the QFT and holography lanes through shared
  coupling/normalization conventions.

## Active Formalization Units
- `bosonicAmplitudeGsExponent`
- `sphereCurvatureNormalization`
- `bosonicKappa`, `typeIIKappa`, `heteroticKappa`
- `heteroticYangMillsCoupling`
- `bosonicClosedCouplingFromOpen`
- `bosonicDbraneTensionFromOpen`
- `typeIIDbraneTension`
- `mTheoryMembraneTension`, `mTheoryFivebraneTension`

## Retired Package Units
- `BosonicNormalizationConventionPackage`
- `GravitationalCouplingConventionPackage`
- `BosonicDbraneTensionConventionPackage`
- `TypeIIDbraneTensionConventionPackage`
- `TypeIIDimensionlessCouplingConventionPackage`
- `MTheoryScaleTensionConventionPackage`

The corresponding `stringConventions*` source/support ids have been removed from
the active registry.  Appendix-A convention formulas now live as explicit
formula definitions with derived algebraic facts, not as source-claim packages.

## Current Formalization Mapping
- Implemented in `PhysicsLogic/StringTheory/Conventions.lean`:
  `bosonicAmplitudeGsExponent_handle_shift`,
  `heteroticYangMills_eq_two_kappa_over_sqrt`,
  `bosonicClosedCouplingFromOpen_positive`,
  `bosonicDbraneTensionFromOpen_positive`,
  `typeIID3braneTension_eq_sqrt_pi_over_kappa`, and
  `mTheoryFivebraneTension_eq_membrane_sq_div_two_pi`.

## Subsections
- (none listed in TOC)

## Subsubsections
- (none listed in TOC)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations replaced by formula/theorem content
- [x] Retired package source/support boundaries removed from `PhysicsLogic/Assumptions.lean`
