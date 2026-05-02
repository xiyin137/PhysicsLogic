# Section 22: D1-D5 system and AdS$_3$/CFT$_2$

- Status: extraction complete; law-structure hardening in progress
- Source page start: 507
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/StringTheory/AdS3CFT2.lean`
- QFT target: `PhysicsLogic/QFT/CFT/TwoDimensional/ConformalManifolds.lean`
- QFT target: `PhysicsLogic/QFT/CFT/TwoDimensional/CurrentAlgebras.lean`
- Deleted wrapper module: `PhysicsLogic/StringTheory/AdS3CFTBridge.lean`

## Reading Summary
- Derives the low-energy D1-D5 gauge-theory description, emphasizing Coulomb vs
  Higgs branches, FI-induced lifting of the Coulomb branch, and the ADHM
  relation to instanton moduli.
- Connects D1/D5 charges to instanton number (`n=Q1` on `T^4`,
  `n=Q1+Q5` on K3), and records moduli-space dimensions and central-charge
  matching `c=6Q1Q5`.
- Develops the near-horizon decoupling geometry `AdS_3 x S^3 x M_4`,
  conformal-manifold/U-duality structure, and attractor relation for axion-dilaton
  data.
- Identifies the role of the symmetric-product orbifold CFT locus and its
  relation to FI/B-field/RR deformations.
- Formalizes bosonic AdS3 WZW/current-algebra/spectral-flow data, including
  representation ranges and mass-shell relations.
- Extends to superstrings in purely `(NS,NS)` flux with
  `hatSL(2)_k x hatSU(2)_k x M_4`, then tracks mixed `(NS,NS)`/`(R,R)` flux
  deformation, RR-deformation SFT recursion, and semiclassical/quantum
  mass-shift relations.

## Hardening Notes
- Replaced boolean marker fields by named proposition aliases
  (`AdS3CftClaim` / `CftClaim`) in
  `PhysicsLogic/StringTheory/AdS3CFT2.lean` and
  `PhysicsLogic/QFT/CFT/TwoDimensional/CurrentAlgebras.lean`.
- Updated mixed-flux and NSNS package clauses from `field = true/false`
  constraints to logical predicates (`field`, `¬ field`) to prevent
  truth-value smuggling.
- Replaced residual string-tag placeholders in
  `PhysicsLogic/StringTheory/AdS3CFT2.lean` (branch structure, near-horizon
  geometry/flux labels, conformal-manifold/orbifold labels, bosonic spectrum
  labels, NSNS worldsheet labels) with claim-typed physics predicates.
- Deleted the empty `PhysicsLogic/StringTheory/AdS3CFTBridge.lean`
  compatibility boundary after its cross-lane bridge wrappers were retired.
  Section-22 cross-lane work now has to happen in the string substrate or the
  shared 2D-CFT substrate, not in paper-flavored package restatements.
- Retired the string-lane detached Section-22 package predicates. D1-D5,
  AdS3 WZW, NSNS, mixed-flux, RR-SFT, WZW-reduction, and end-to-end
  semiclassical/quantum matching equations now live as fields on their
  corresponding law structures; the induced RR mass-shift formula remains a
  Lean theorem.
- Retired the QFT-lane AdS3 current-algebra and mixed-flux package predicates.
  Their equations and source claims now live as fields on typed CFT law
  structures; the induced RR mass-shift formula and end-to-end consequences
  remain Lean theorems.
- Retired the QFT-lane D1-D5 conformal-manifold package predicates. Charge
  positivity, gcd/U-duality arithmetic, attractor, and symmetric-orbifold locus
  equations now live as fields on the D1-D5 CFT data structures.

## Candidate Formalization Units
- `D1D5InstantonChargeData`
- `D1D5BranchStructureData`
- `D1D5InstantonModuliDimensionData`
- `D1D5NearHorizonData`
- `D1D5CentralChargeData`
- `D1D5ConformalManifoldData`
- `D1D5SymmetricOrbifoldData`
- `AdS3BosonicWZWData`
- `AdS3BosonicSpectralFlowData`
- `AdS3BosonicSpectralFlowOperatorData`
- `AdS3BosonicPhysicalSpectrumData`
- `AdS3BosonicMassShellData`
- `AdS3NSNSSuperstringBackgroundData`
- `AdS3NSNSSuperstringMassShellData`
- `AdS3MixedFluxData`
- `AdS3MixedFluxMuKDefinitionData`
- `AdS3MixedFluxLongStringTransitionData`
- `AdS3MixedFluxPulsatingTurningPointData`
- `AdS3MixedFluxPulsatingIntegralQuantizationData`
- `AdS3MixedFluxPulsatingBohrSommerfeldData`
- `AdS3MixedFluxPulsatingCompositionalData`
- `AdS3MixedFluxPulsatingData`
- `AdS3MixedFluxPulsatingThresholdData`
- `AdS3MixedFluxSftRrDeformationData`
- `AdS3MixedFluxMassShiftFromFourPointData`
- `AdS3MixedFluxPulsatingMassShiftConsistencyData`
- `ads3_mixed_flux_pulsating_mass_shift_formula`
- `AdS3MixedFluxFiniteKWzwFourPointReductionData`
- `AdS3MixedFluxWzwOpeStructureConstantData`
- `AdS3MixedFluxRrTwoStringBracketData`
- `AdS3MixedFluxSftRrSecondOrderCompositionalData`
- `AdS3MixedFluxRrSpectrumCorrectionCompositionalData`
- `AdS3MixedFluxRrSpectrumFromSecondOrderData`
- `AdS3MixedFluxSemiclassicalQuantumMatchData`
- `ads3_mixed_flux_semiclassical_quantum_match_consistency_from_compositional`
- `AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderData`
- `ads3_mixed_flux_semiclassical_quantum_match_consistency_from_second_order`
- `D1D5ConformalManifoldGeometryData` (QFT lane)
- `D1D5AttractorTauData` (QFT lane)
- `D1D5SymmetricProductOrbifoldData` (QFT lane)
- `AdS3Sl2BosonicWzwData` (QFT lane)
- `AdS3Sl2SpectralFlowData` (QFT lane)
- `AdS3Sl2SpectralFlowOperatorData` (QFT lane)
- `AdS3Sl2RepresentationSpectrumData` (QFT lane)
- `AdS3Sl2MassShellData` (QFT lane)
- `AdS3NsnsWorldsheetMatterData` (QFT lane)
- `AdS3NsnsAffineLevelShiftData` (QFT lane)
- `AdS3NsnsSpinFieldGsoData` (QFT lane)
- `AdS3NsnsSl2SpectralFlowData` (QFT lane)
- `AdS3NsnsSl2SpectralFlowOperatorData` (QFT lane)
- `AdS3NsnsSuperstringMassShellData` (QFT lane)
- `AdS3MixedFluxWorldsheetData` (QFT lane)
- `AdS3MixedFluxMuKDefinitionCftData` (QFT lane)
- `AdS3MixedFluxPulsatingTurningPointCftData` (QFT lane)
- `AdS3MixedFluxPulsatingIntegralQuantizationCftData` (QFT lane)
- `AdS3MixedFluxPulsatingBohrSommerfeldCftData` (QFT lane)
- `AdS3MixedFluxPulsatingSpectrumCompositionalData` (QFT lane)
- `AdS3MixedFluxPulsatingSpectrumData` (QFT lane)
- `AdS3MixedFluxPulsatingThresholdCftData` (QFT lane)
- `AdS3MixedFluxSftRrDeformationCftData` (QFT lane)
- `AdS3MixedFluxMassShiftFromFourPointCftData` (QFT lane)
- `AdS3MixedFluxPulsatingMassShiftConsistencyCftData` (QFT lane)
- `ads3_mixed_flux_pulsating_mass_shift_formula_cft` (QFT lane)
- `AdS3MixedFluxFiniteKWzwFourPointReductionCftData` (QFT lane)
- `AdS3MixedFluxWzwOpeStructureConstantCftData` (QFT lane)
- `AdS3MixedFluxRrTwoStringBracketCftData` (QFT lane)
- `AdS3MixedFluxSftRrSecondOrderCompositionalCftData` (QFT lane)
- `AdS3MixedFluxRrSpectrumCorrectionCompositionalCftData` (QFT lane)
- `AdS3MixedFluxRrSpectrumFromSecondOrderCftData` (QFT lane)
- `AdS3MixedFluxSemiclassicalQuantumMatchCftData` (QFT lane)
- `ads3_mixed_flux_semiclassical_quantum_match_consistency_from_compositional_cft` (QFT lane)
- `AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderCftData` (QFT lane)
- `ads3_mixed_flux_semiclassical_quantum_match_consistency_from_second_order_cft` (QFT lane)

## Source/Support Boundaries
- Candidate source/support boundary: `stringAdS3D1D5InstantonChargeMap`.
- Candidate source/support boundary: `stringAdS3D1D5BranchStructure`.
- Candidate source/support boundary: `stringAdS3D1D5InstantonModuliDimension`.
- Candidate source/support boundary: `stringAdS3D1D5NearHorizonGeometry`.
- Candidate source/support boundary: `stringAdS3D1D5CentralCharge`.
- Candidate source/support boundary: `stringAdS3D1D5ConformalManifoldUduality`.
- Candidate source/support boundary: `stringAdS3D1D5SymmetricOrbifoldLocus`.
- Candidate source/support boundary: `stringAdS3BosonicWzwLevelRadius`.
- Candidate source/support boundary: `stringAdS3BosonicSpectralFlow`.
- Candidate source/support boundary: `stringAdS3BosonicPhysicalSpectrum`.
- Candidate source/support boundary: `stringAdS3BosonicMassShell`.
- Candidate source/support boundary: `stringAdS3NsnsSuperstringWorldsheet`.
- Candidate source/support boundary: `stringAdS3NsnsSuperstringMassShell`.
- Candidate source/support boundary: `stringAdS3MixedFluxParameterization`.
- Candidate source/support boundary: `stringAdS3MixedFluxMuKDefinition`.
- Candidate source/support boundary: `stringAdS3MixedFluxLongStringSpectrumTransition`.
- Candidate source/support boundary: `stringAdS3MixedFluxPulsatingTurningPoint`.
- Candidate source/support boundary: `stringAdS3MixedFluxPulsatingIntegralQuantization`.
- Candidate source/support boundary: `stringAdS3MixedFluxPulsatingBohrSommerfeld`.
- Candidate source/support boundary: `stringAdS3MixedFluxPulsatingShift`.
- Candidate source/support boundary: `stringAdS3MixedFluxPulsatingThresholdPole`.
- Candidate source/support boundary: `stringAdS3MixedFluxSftRrDeformation`.
- Candidate source/support boundary: `stringAdS3MixedFluxMassShiftFromFourPoint`.
- Candidate source/support boundary: `stringAdS3MixedFluxFiniteKWzwFourPointReduction`.
- Candidate source/support boundary: `stringAdS3MixedFluxWzwOpeStructureConstants`.
- Candidate source/support boundary: `stringAdS3MixedFluxRrTwoStringBracketStructure`.
- Retired the QFT-lane D1-D5 conformal-manifold candidate source/support boundary
  entries; their laws now live on typed D1-D5 data structures.
- Retired the QFT-lane AdS3 current-algebra and mixed-flux candidate
  source/support entries and pass-through definitions. The typed law structures
  and the induced mass-shift Lean theorems remain as the active paper-parsing
  substrate.

## Subsections
- [x] 22.1 The D1-D5 system and its low energy effective theory (p.507)
- [x] 22.2 Supergravity description and the decoupling limit (p.512)
- [x] 22.3 The conformal manifold and U-duality (p.514)
- [x] 22.4 The role of the symmetric product orbifold CFT (p.517)
- [x] 22.5 Bosonic strings in AdS$_3$ (p.520)
- [x] 22.6 Superstrings in purely (NS,NS) AdS$_3\times S^3\times M_4$ (p.527)
- [x] 22.7 The effect of RR flux (p.532)

## Subsubsections
- [x] 22.5.1 Current algebra and spectral flow (p.521)
- [x] 22.5.2 Short and long strings (p.523)
- [x] 22.5.3 Physical string spectrum (p.525)
- [x] 22.6.1 The worldsheet SCFT and GSO projection (p.527)
- [x] 22.6.2 Spectral flow of the supersymmetric $\setbox \z@ \hbox {\mathsurround \z@ $\textstyle {SL}(2)_k$}\mathaccent "0362{{SL}(2)_k}$ (p.530)
- [x] 22.6.3 Superstring spectrum (p.530)
- [x] 22.7.1 Semi-classical limit (p.533)
- [x] 22.7.2 String field theory description of the RR flux deformation (p.534)
- [x] 22.7.3 RR flux correction to superstring spectrum (p.537)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] Source/support boundaries mapped; QFT conformal-manifold and current-algebra pass-throughs retired
