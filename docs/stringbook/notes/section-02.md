# Section 02: The effective string and its quantization

- Status: source-claim wrappers retired for Regge and criticality formulas
- Source page start: 25
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/StringTheory/EffectiveString.lean`

## Reading Summary
- Introduces Nambu-Goto action from worldsheet embedding with diffeomorphism redundancy and derives long-wavelength transverse massless modes in static gauge.
- Extracts classical Regge scaling \(E^2 = 4\pi T J\) for folded rotating strings, motivating hadronic/string connections.
- Builds effective string expansion via induced metric and extrinsic curvature; clarifies which lower-weight corrections are removable/topological.
- Establishes classical equivalence of Nambu-Goto and Polyakov formulations via worldsheet metric equation of motion and conformal gauge.
- First quantization attempt via gauge-fixed Polyakov path integral identifies Weyl anomaly cancellation at \(D=26\) as criticality condition.

## Candidate Formalization Units
- `NambuGotoData`: Nambu-Goto action data with reparameterization invariance.
- `PolyakovData`: Polyakov action data with reparameterization invariance.
- `ReggeTrajectory`: rotating-string energy-spin relation.
- `BosonicWeylCriticalityData`: matter/ghost central charges plus anomaly
  cancellation laws.

## Formalization Progress
- Implemented in `PhysicsLogic/StringTheory/EffectiveString.lean`:
  `NambuGotoData`,
  `ReggeTrajectory`,
  `PolyakovData`,
  `BosonicWeylCriticalityData`.
- Formula-level Lean content now derives the folded rotating closed-string Regge
  relation from `E = 2πT/ω` and `J = πT/ω²`, and derives
  `bosonicTotalC D = 0 ↔ D = 26` from the total central charge
  `c_total = D - 26`.  Criticality is now expressed by the explicit
  central-charge formula or by `BosonicWeylCriticalityData`.
- The NG/Polyakov equivalence boundary now requires
  `NambuGotoPolyakovEquivalenceData`: a selected worldsheet metric for each
  embedding, stationarity of the Polyakov action under metric variations, and
  equality of the two action values at that metric.
- The former source/support boundary IDs `stringEffectiveReggeTrajectory` and
  `stringBosonicCriticalDimension` are retired.  The NG/Polyakov equivalence
  remains a typed relation, not an active theorem, until the metric
  equation-of-motion and gauge-fixing argument are formalized.

## Source/Support Boundaries
- No active source/support boundary remains for the Regge trajectory or bosonic
  critical dimension in this file.
- `NambuGotoPolyakovEquivalent` is an open derivation target over the
  metric-stationarity data above rather than a source/support row.

## Subsections
- [x] 2.1 Nambu-Goto theory (p.25)
- [x] 2.2 The effective string (p.27)
- [x] 2.3 Polyakov's formalism (p.29)
- [x] 2.4 A first attempt at quantization (p.30)
- [x] 2.5 Critical string theory (p.34)

## Subsubsections
- (none listed in TOC)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] Regge and critical-dimension source/support boundaries retired after formula proofs
