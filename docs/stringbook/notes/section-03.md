# Section 03: Quantization of the bosonic string

- Status: theorem-bearing substrate partial
- Source page start: 39
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/StringTheory/Quantization.lean`, `PhysicsLogic/StringTheory/Backgrounds.lean`

## Reading Summary
- Formal BRST setup: gauge fixing + ghosts yields nilpotent BRST operator; physical states are BRST-closed modulo BRST-exact representatives.
- Worldsheet specialization: BRST current/charge in \(bc\)+matter CFT, anomaly cancellation tied to total central charge \(c=0\), i.e. \(D=26\) in bosonic critical background.
- Siegel constraint plus BRST closure enforces \(L_0=\widetilde L_0=0\), level matching, and mass-shell relation \(m^2=\frac{4}{\alpha'}(N-1)\).
- Equivalence chain is established between BRST cohomology, light-cone spectrum, and old-covariant quantization; DDF operators provide explicit bridge.
- Background deformation is encoded both as generalized sigma-model couplings \((G,B,\Phi)\) and as CFT deformations; Weyl-invariance conditions lead to spacetime effective equations.

## Candidate Formalization Units
- `BRSTComplex`, closed/exact submodules, and the closed-state quotient setoid
  for BRST cohomology.
- `SiegelConstraint` as vanishing integer left-minus-right level mismatch.
- `ClosedBosonicLevel`, `closedBosonicMassSq`, and mass-level spacing formulas.
- `BackgroundBetaSystem` interface linking worldsheet Weyl conditions to spacetime effective-field equations.

## Formalization Progress
- Implemented in `PhysicsLogic/StringTheory/BosonicQuantization.lean`:
  `BRSTComplex`,
  `BRSTClosedSubmodule`,
  `BRSTExactSubmodule`,
  `BRSTCohomologyRel`,
  `BRSTCohomologySetoid`,
  `BRSTCohomologyClass`,
  `BRSTClosed`,
  `BRSTExact`,
  `brst_exact_is_closed`,
  `ClosedBosonicLevel`,
  `closedBosonicLevelMatched`,
  `SiegelConstraint`,
  `closedBosonicLevelMismatch_zero_iff_levelMatched`,
  `siegelConstraint_implies_levelMatched`,
  `closedBosonicMassSq`,
  `closedBosonicTachyonLevel`,
  `closedBosonicFirstMasslessLevel`,
  `closedBosonicMassSq_zero_iff_massless_level`,
  `closedBosonicMassSq_raiseLevel_gt`.
  The tachyon, first-massless, and raw level-shift mass equalities are kept as
  local Lean checks of the formula substrate rather than exported theorem
  products. Duplicate Section-03 compatibility predicates for physical BRST
  representatives, level matching, Siegel aliases, and mass-shell formulas have
  been retired in favor of the quotient, direct level-mismatch predicate, and
  mass-squared function above.
- Implemented in `PhysicsLogic/StringTheory/Backgrounds.lean`:
  `BackgroundBetaSystem`,
  `BetaEOMIdentification`,
  `betaEOMIdentification_weyl_implies_spacetimeEOM`,
  `zeroSigmaModelBetaData_weylInvariant`,
  `flatCoordinateBackgroundBetaSystem_weyl_implies_spacetimeEOM`,
  `COneLightlikeMomentum`,
  `cOneLightlikeMomentum_massless_relation`,
  `cOneMassShellResidual_eq_zero_of_lightlike`.
- Retired active Section-03 source-claim ids:
  `stringBosonicBrstPhysicalStatesCohomology`,
  `stringBosonicSiegelImpliesLevelMatching`,
  `stringBosonicMassSpectrumFormula`,
  `stringBackgroundWeylBetaVanishing`,
  `stringBackgroundBetaToSpacetimeEom`,
  `stringBackgroundCOneTachyonMassless`.

## Source/Support Boundaries
- None active for the current Section-03 substrate.  The background layer now
  derives beta-to-EOM transport from componentwise identification and derives the
  displayed `c=1` massless relation directly from the lightlike momentum
  condition, without a standalone theorem-target Prop alias.

## Subsections
- [x] 3.1 BRST quantization (p.39)
- [x] 3.2 BRST on the worldsheet (p.42)
- [x] 3.3 Siegel constraint and BRST cohomology (p.45)
- [x] 3.4 Equivalence to light cone gauge (p.49)
- [x] 3.5 Equivalence to old covariant quantization (p.52)
- [x] 3.6 DDF operators (p.53)
- [x] 3.7 Deforming the spacetime background (p.54)
- [x] 3.8 $c=1$ string theory (p.60)

## Subsubsections
- [x] 3.7.1 Generalized Polyakov path integral (p.54)
- [x] 3.7.2 Deforming the matter CFT (p.58)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] Retired source/support boundaries removed from `PhysicsLogic/Assumptions.lean`
