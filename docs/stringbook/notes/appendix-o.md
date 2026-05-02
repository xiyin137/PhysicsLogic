# Appendix O: Anomalies

- Status: string anomaly package source/support boundaries retired; coefficient theorems active
- Source page start: 789
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/QFT/PathIntegral/Anomalies.lean`, `PhysicsLogic/StringTheory/Anomalies.lean`

## Reading Summary
- Derives the 2D axial anomaly for a massless Dirac fermion in a background `U(1)` field, including the contact-term origin and coefficient `∂_μ j_A^μ = (1/2π) ε^{μν} F_{μν}`.
- Derives the 4D axial anomaly and the chiral gauge anomaly from triangle diagrams with dimensional regularization and chirality-projector structure.
- Analyzes multi-`U(1)` chiral anomalies, local-counterterm ambiguity in `d'_{abc}`, and the ambiguity-free anomaly polynomial `I_6`.
- States the general even-dimensional gauge-anomaly descent relations and the chiral-fermion anomaly-polynomial normalization.
- Develops gravitational anomalies in `d = 4k+2`, including descent-form packaging and the A-hat-genus polynomial form.
- Provides explicit 10D Majorana-Weyl gravitational-anomaly coefficients and applies them to type-IIB and type-I/heterotic anomaly-cancellation structures.

## Candidate Formalization Units
- `TwoDAxialAnomalyData`, `FourDAxialAnomalyData`: coefficient-level axial-current divergence data with anomaly laws.
- `U1ChiralGaugeAnomalyData`: 4D chiral `U(1)` effective-action variation data with its anomaly law.
- `MultiU1ChargeData`, `MultiU1LocalFunctionalShiftData`: cubic charge coefficients and local-counterterm shift laws.
- `GaugeDescentData`, `ChiralFermionGaugeAnomalyPolynomialData`: general gauge-descent and anomaly-polynomial law data.
- `GravitationalDescentData`, `GravitationalAnomalyPolynomialData`, `D10MajoranaWeylAnomalyData`: gravitational anomaly data including explicit 10D MW coefficients.
- `Anomaly12Coefficients`, `typeIIBTotalAnomalyCoefficients`,
  `typeIHeteroticFactorizedPolynomial`, `greenSchwarzCounterVariation`:
  superstring anomaly-cancellation coefficient formulas.

## Source/Support Boundaries
- Retired the QFT-lane anomaly candidate legacy source/support entries and
  source/support-discharge definitions. The coefficient, descent, and
  anomaly-polynomial laws now live as fields on Appendix-O data structures.
- Retired string package ids: `stringAnomalyTypeIibCancellation`,
  `stringAnomalyTypeIHeteroticFactorization`,
  `stringAnomalyGreenSchwarzCancellation`.

## Current Formalization Mapping
- Implemented in `PhysicsLogic/QFT/PathIntegral/Anomalies.lean`:
  `TwoDAxialAnomalyData`,
  `FourDAxialAnomalyData`,
  `U1ChiralGaugeAnomalyData`,
  `MultiU1ChargeData`,
  `MultiU1LocalFunctionalShiftData`,
  `GaugeDescentData`,
  `ChiralFermionGaugeAnomalyPolynomialData`,
  `GravitationalDescentData`,
  `GravitationalAnomalyPolynomialData`,
  `D10MajoranaWeylAnomalyData`.
- Implemented in `PhysicsLogic/StringTheory/Anomalies.lean`:
  `Anomaly12Coefficients`,
  `d10MajoranaWeylHalfCoefficients`,
  `d10GravitinoCoefficients`,
  `d10SelfDualFourFormCoefficients`,
  `typeIIBTotalAnomalyCoefficients_eq_zero`,
  `typeIIBAnomalyPolynomial_eval_eq_zero`,
  `typeIHeteroticTotal_dim496_factorizes`,
  `greenSchwarzCounterVariation`.

## Subsections
- [x] O.1 Axial anomaly (p.789)
- [x] O.2 Gauge anomaly (p.792)
- [x] O.3 Gravitational anomaly (p.794)
- [x] O.4 Anomaly cancellation in superstring theories (p.799)

## Subsubsections
- (none listed in TOC)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] String and QFT anomaly package source/support boundaries retired from `PhysicsLogic/Assumptions.lean`
