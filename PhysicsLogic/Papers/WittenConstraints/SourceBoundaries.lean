import PhysicsLogic.Papers.WittenConstraints.Supports
import PhysicsLogic.QFT.GaugeTheory.FlatConnectionsOnTori
import PhysicsLogic.QFT.Supersymmetry
import PhysicsLogic.QFT.Supersymmetry.WittenIndex

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenConstraints

open PhysicsLogic.PaperLogic
open PhysicsLogic.QFT.GaugeTheory
open PhysicsLogic.QFT.Supersymmetry

structure SUNSectorCountSourceBoundary
    (framework : WittenIndexFramework) where
  gaugeRank : ℕ
  dualCoxeterNumber : ℕ
  dualCoxeterNumberMatchesGaugeRank :
    dualCoxeterNumber = gaugeRank
  t3Reduction :
    RankedQuantizedVacuumSectorIndexReduction framework 3
  sectorModel :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    GaugeRankQuantizedVacuumSectorModel t3Reduction.quantizedSector gaugeRank
  sectorModelSupportMatches :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    sectorModel.support = sunVacuumSectorCountSupport.id
  t3RepresentativeModel :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    GaugeRankT3ClassicalRepresentativeModel
      t3Reduction.quantizedSector gaugeRank
  t3RepresentativeModelSupportMatches :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    t3RepresentativeModel.support = sunVacuumSectorCountSupport.id
  flatTorusQuantizationBoundary :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary
      t3Reduction.quantizedSector gaugeRank
  flatTorusQuantizationModelMatches :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    flatTorusQuantizationBoundary.rankModel = sectorModel
  flatTorusQuantizationSupportDependencies :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    flatTorusQuantizationBoundary.supportDependencies =
      [ t3FlatHolonomyModuliSupport.id,
        t3FlatSectorQuantizationSupport.id,
        sunVacuumSectorCountSupport.id ]
  sectorCountCertificate :
    SUNQuantizedVacuumSectorCountCertificate t3Reduction gaugeRank
  certificateDualCoxeterMatchesBoundary :
    sectorCountCertificate.dualCoxeterNumber = dualCoxeterNumber
  certificateModelMatchesBoundary :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    sectorCountCertificate.sectorModel = sectorModel
  certificateSupportMatches :
    sectorCountCertificate.support = sunVacuumSectorCountSupport.id
  /-- Paper-level source claim: the quantized `T^3` sectors are resolved by
  the displayed classical flat-torus representatives. -/
  paperClaim_classicalProjectionResolvedByT3Representatives :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    ∀ sector : t3Reduction.quantizedSector.Sector,
      t3Reduction.quantizedSector.classicalFlatConnection sector =
        FlatModuli.t3TripleQuotientEquiv t3Reduction.GaugeGroup
          (t3RepresentativeModel.representative
            (t3RepresentativeModel.labeling.sectorEquivGaugeLabels sector))
  /-- Paper-level source claim: Witten's `SU(N)` sector count is the gauge
  rank `N`, not merely an aligned support id. -/
  paperClaim_sectorCountEqualsGaugeRank :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    t3Reduction.indexComputation.sectorCount.count = gaugeRank
  /-- Paper-level source claim: for `SU(N)`, the same count is the dual
  Coxeter number used by the paper's index formula. -/
  paperClaim_sectorCountEqualsDualCoxeterNumber :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    t3Reduction.indexComputation.sectorCount.count = dualCoxeterNumber

namespace SUNSectorCountSourceBoundary

def toIndexReduction
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    SUNQuantizedVacuumSectorIndexReduction framework :=
  { gaugeRank := boundary.gaugeRank
    t3Reduction := boundary.t3Reduction
    sectorCountCertificate := boundary.sectorCountCertificate
    rankSupport := sunVacuumSectorCountSupport.id }

theorem toIndexReduction_rankSupport
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    (boundary.toIndexReduction).rankSupport =
      sunVacuumSectorCountSupport.id :=
  rfl

theorem certificateSupport_eq_assumption
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    boundary.sectorCountCertificate.support =
      mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN := by
  rw [boundary.certificateSupportMatches]
  rfl

theorem dualCoxeterNumber_eq_gaugeRank
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    boundary.dualCoxeterNumber = boundary.gaugeRank :=
  boundary.dualCoxeterNumberMatchesGaugeRank

theorem certificateDualCoxeterNumber_eq_boundary
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    boundary.sectorCountCertificate.dualCoxeterNumber =
      boundary.dualCoxeterNumber :=
  boundary.certificateDualCoxeterMatchesBoundary

theorem certificateDualCoxeterNumber_eq_gaugeRank
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    boundary.sectorCountCertificate.dualCoxeterNumber =
      boundary.gaugeRank := by
  rw [boundary.certificateDualCoxeterNumber_eq_boundary]
  exact boundary.dualCoxeterNumber_eq_gaugeRank

theorem sectorModelSupport_eq_assumption
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.sectorModel.support =
      mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  rw [boundary.sectorModelSupportMatches]
  rfl

theorem t3RepresentativeModelSupport_eq_assumption
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.t3RepresentativeModel.support =
      mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  rw [boundary.t3RepresentativeModelSupportMatches]
  rfl

theorem t3RepresentativeModel_card_eq_gaugeRank
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    letI : Fintype boundary.t3Reduction.quantizedSector.Sector :=
      boundary.t3RepresentativeModel.toCount.sectorFintype
    Fintype.card boundary.t3Reduction.quantizedSector.Sector =
      boundary.gaugeRank := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact boundary.t3RepresentativeModel.card_eq_gaugeRank

theorem classicalProjection_eq_t3Representative
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    ∀ sector : boundary.t3Reduction.quantizedSector.Sector,
      boundary.t3Reduction.quantizedSector.classicalFlatConnection sector =
        FlatModuli.t3TripleQuotientEquiv boundary.t3Reduction.GaugeGroup
          (boundary.t3RepresentativeModel.representative
            (boundary.t3RepresentativeModel.labeling.sectorEquivGaugeLabels sector)) := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  intro sector
  exact
    boundary.paperClaim_classicalProjectionResolvedByT3Representatives
      sector

theorem flatTorusQuantizationBoundaryModel_eq_sectorModel
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.flatTorusQuantizationBoundary.rankModel =
      boundary.sectorModel := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact boundary.flatTorusQuantizationModelMatches

theorem flatTorusQuantizationBoundarySupportDependencies_eq_paperSupports
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.flatTorusQuantizationBoundary.supportDependencies =
      [ t3FlatHolonomyModuliSupport.id,
        t3FlatSectorQuantizationSupport.id,
        sunVacuumSectorCountSupport.id ] := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact boundary.flatTorusQuantizationSupportDependencies

theorem flatTorusQuantizationBoundaryClassicalHolonomyCarrier_eq_commutingTuple
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.flatTorusQuantizationBoundary.classicalHolonomyCarrier =
      CommutingTuple boundary.t3Reduction.GaugeGroup 3 := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact
    boundary.flatTorusQuantizationBoundary.classicalHolonomyCarrier_eq_commutingTuple

theorem flatTorusQuantizationBoundaryClassicalModuliCarrier_eq_flatModuli
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.flatTorusQuantizationBoundary.classicalModuliCarrier =
      FlatModuli boundary.t3Reduction.GaugeGroup 3 := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact
    boundary.flatTorusQuantizationBoundary.classicalModuliCarrier_eq_flatModuli

theorem certificateModel_eq_boundaryModel
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.sectorCountCertificate.sectorModel =
      boundary.sectorModel := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact boundary.certificateModelMatchesBoundary

theorem certificateModelSupport_eq_assumption
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.sectorCountCertificate.sectorModel.support =
      mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  rw [boundary.certificateModel_eq_boundaryModel]
  exact boundary.sectorModelSupport_eq_assumption

theorem certificateLabeling_eq_model
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness
      boundary.sectorCountCertificate =
      boundary.sectorModel.labeling := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  rw [SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness]
  rw [SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness]
  exact congrArg GaugeRankQuantizedVacuumSectorModel.labeling
    boundary.certificateModelMatchesBoundary

theorem certificateModelCount_eq_indexComputationCount
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.sectorCountCertificate.sectorModel.toCount =
      boundary.t3Reduction.indexComputation.sectorCount := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact
    boundary.sectorCountCertificate.sectorModel_toCount_eq_indexComputationCount

theorem sectorModelCount_eq_indexComputationCount
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.sectorModel.toCount =
      boundary.t3Reduction.indexComputation.sectorCount := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  rw [← boundary.certificateModel_eq_boundaryModel]
  exact boundary.certificateModelCount_eq_indexComputationCount

theorem indexComputationSectorCountSupport_eq_assumption
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.t3Reduction.indexComputation.sectorCount.support =
      mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  calc
    boundary.t3Reduction.indexComputation.sectorCount.support =
        boundary.sectorCountCertificate.support :=
      boundary.sectorCountCertificate.indexComputationSectorCountSupport_eq_support
    _ = mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN :=
      boundary.certificateSupport_eq_assumption

theorem sectorModel_card_eq_gaugeRank
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    letI : Fintype boundary.t3Reduction.quantizedSector.Sector :=
      boundary.sectorModel.toCount.sectorFintype
    Fintype.card boundary.t3Reduction.quantizedSector.Sector =
      boundary.gaugeRank := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact boundary.sectorModel.card_eq_gaugeRank

theorem certificateModel_card_eq_gaugeRank
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    letI : Fintype boundary.t3Reduction.quantizedSector.Sector :=
      boundary.sectorCountCertificate.sectorModel.toCount.sectorFintype
    Fintype.card boundary.t3Reduction.quantizedSector.Sector =
      boundary.gaugeRank := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact boundary.sectorCountCertificate.sectorModel_card_eq_gaugeRank

theorem sectorModel_classicalProjection_eq_base
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    ∀ sector : boundary.t3Reduction.quantizedSector.Sector,
      boundary.t3Reduction.quantizedSector.classicalFlatConnection sector =
        boundary.sectorModel.classicalBase := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  intro sector
  exact boundary.sectorModel.classicalProjection_eq_base sector

theorem certificateModel_classicalProjection_eq_base
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    ∀ sector : boundary.t3Reduction.quantizedSector.Sector,
      boundary.t3Reduction.quantizedSector.classicalFlatConnection sector =
        boundary.sectorCountCertificate.sectorModel.classicalBase := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact
    boundary.sectorCountCertificate.sectorModel_classicalProjection_eq_base

theorem sectorCount_eq_gaugeRank
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.t3Reduction.indexComputation.sectorCount.count =
      boundary.gaugeRank := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact boundary.paperClaim_sectorCountEqualsGaugeRank

theorem sectorCount_eq_dualCoxeterNumber
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.t3Reduction.indexComputation.sectorCount.count =
      boundary.dualCoxeterNumber := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact boundary.paperClaim_sectorCountEqualsDualCoxeterNumber

theorem sectorRank_eq_gaugeRank
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    boundary.t3Reduction.rank = boundary.gaugeRank :=
  boundary.sectorCountCertificate.sectorRank_eq_gaugeRank

end SUNSectorCountSourceBoundary

structure T3RegulatorPreservationSourceBoundary
    (framework : WittenIndexFramework) where
  preservation :
    T3RegulatorPreservesSupersymmetry framework
  /-- Paper-level source claim: the compact regulator is attached to the same
  four-dimensional theory whose breaking is being obstructed. -/
  paperClaim_regulatorTheoryMatches :
    framework.regulator.theory = framework.theory
  /-- Paper-level source claim: the regulated index is computed in the
  effective supersymmetric quantum mechanics produced by the compactifier. -/
  paperClaim_indexSystemMatchesEffectiveQuantumMechanics :
    framework.indexData.system =
      framework.regulator.effectiveQuantumMechanics
  /-- Paper-level source claim: the selected boundary supercharge is fixed by
  the `T^3` boundary action. -/
  paperClaim_selectedPreservedSuperchargeFixed :
    framework.regulator.compactification.boundaryCondition.boundaryActionOnSupercharge
      framework.regulator.compactification.boundaryCondition.condition
      (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
        framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
      framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
        framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge
  /-- Paper-level source claim: the preserved boundary supercharge is the
  selected supercharge in the Witten-index quantum mechanics. -/
  paperClaim_selectedBoundarySuperchargeFeedsIndex :
    framework.boundarySuperchargeToIndexSupercharge
      (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
        framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
      framework.indexData.system.algebra.selectedSupercharge
  bridgeSupport : SupportId
  bridgeSupportMatches :
    bridgeSupport = regulatorToSYMSupport.id
  regulatorBridgeSupportMatches :
    framework.regulator.regulatorBridge.bridgeSupport = bridgeSupport
  finiteVolumeSupportMatches :
    framework.regulator.regulatorBridge.finiteVolumeSupport =
      finiteVolumeRegulatorSupport.id
  boundaryConditionSupportMatches :
    framework.regulator.regulatorBridge.boundaryConditionSupport =
      boundaryConditionSupport.id
  assumptionSupport : SupportId
  assumptionSupportMatches :
    assumptionSupport = t3RegulatorPreservationSupport.id

namespace T3RegulatorPreservationSourceBoundary

def fromFrameworkSupport
    {framework : WittenIndexFramework}
    (bridgeSupportMatches :
      framework.regulator.regulatorBridge.bridgeSupport =
        regulatorToSYMSupport.id)
    (finiteVolumeSupportMatches :
      framework.regulator.regulatorBridge.finiteVolumeSupport =
        finiteVolumeRegulatorSupport.id)
    (boundaryConditionSupportMatches :
      framework.regulator.regulatorBridge.boundaryConditionSupport =
        boundaryConditionSupport.id) :
    T3RegulatorPreservationSourceBoundary framework :=
  { preservation :=
      WittenIndexFramework.t3RegulatorPreservesSupersymmetry framework
    paperClaim_regulatorTheoryMatches :=
      framework.regulator_theory_matches
    paperClaim_indexSystemMatchesEffectiveQuantumMechanics :=
      framework.index_system_matches_effectiveQuantumMechanics
    paperClaim_selectedPreservedSuperchargeFixed :=
      framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge_fixed
    paperClaim_selectedBoundarySuperchargeFeedsIndex :=
      framework.selectedBoundarySuperchargeMapsToSelectedIndexSupercharge
    bridgeSupport := framework.regulator.regulatorBridge.bridgeSupport
    bridgeSupportMatches := bridgeSupportMatches
    regulatorBridgeSupportMatches := rfl
    finiteVolumeSupportMatches := finiteVolumeSupportMatches
    boundaryConditionSupportMatches := boundaryConditionSupportMatches
    assumptionSupport := t3RegulatorPreservationSupport.id
    assumptionSupportMatches := rfl }

def toPreservation
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    T3RegulatorPreservesSupersymmetry framework :=
  boundary.preservation

theorem fromFrameworkSupport_toPreservation
    {framework : WittenIndexFramework}
    (bridgeSupportMatches :
      framework.regulator.regulatorBridge.bridgeSupport =
        regulatorToSYMSupport.id)
    (finiteVolumeSupportMatches :
      framework.regulator.regulatorBridge.finiteVolumeSupport =
        finiteVolumeRegulatorSupport.id)
    (boundaryConditionSupportMatches :
      framework.regulator.regulatorBridge.boundaryConditionSupport =
        boundaryConditionSupport.id) :
    (fromFrameworkSupport bridgeSupportMatches finiteVolumeSupportMatches
      boundaryConditionSupportMatches).toPreservation =
      WittenIndexFramework.t3RegulatorPreservesSupersymmetry framework :=
  rfl

theorem bridgeSupport_eq_regulatorToSYM
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    boundary.bridgeSupport = regulatorToSYMSupport.id :=
  boundary.bridgeSupportMatches

theorem regulatorBridgeSupport_eq_boundary
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.regulator.regulatorBridge.bridgeSupport =
      boundary.bridgeSupport :=
  boundary.regulatorBridgeSupportMatches

theorem regulatorBridgeSupport_eq_regulatorToSYM
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.regulator.regulatorBridge.bridgeSupport =
      regulatorToSYMSupport.id := by
  rw [boundary.regulatorBridgeSupport_eq_boundary,
    boundary.bridgeSupport_eq_regulatorToSYM]

theorem finiteVolumeSupport_eq_regulator
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.regulator.regulatorBridge.finiteVolumeSupport =
      finiteVolumeRegulatorSupport.id :=
  boundary.finiteVolumeSupportMatches

theorem boundaryConditionSupport_eq_t3Boundary
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.regulator.regulatorBridge.boundaryConditionSupport =
      boundaryConditionSupport.id :=
  boundary.boundaryConditionSupportMatches

theorem regulatorBridgeSupportDependencies_eq_paperSupports
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.regulator.regulatorBridge.supportDependencies =
      [finiteVolumeRegulatorSupport.id, boundaryConditionSupport.id,
        regulatorToSYMSupport.id] := by
  simp [RegulatorBridgeData.supportDependencies,
    boundary.finiteVolumeSupport_eq_regulator,
    boundary.boundaryConditionSupport_eq_t3Boundary,
    boundary.regulatorBridgeSupport_eq_regulatorToSYM]

theorem fromFrameworkSupport_supportDependencies_eq_paperSupports
    {framework : WittenIndexFramework}
    (bridgeSupportMatches :
      framework.regulator.regulatorBridge.bridgeSupport =
        regulatorToSYMSupport.id)
    (finiteVolumeSupportMatches :
      framework.regulator.regulatorBridge.finiteVolumeSupport =
        finiteVolumeRegulatorSupport.id)
    (boundaryConditionSupportMatches :
      framework.regulator.regulatorBridge.boundaryConditionSupport =
        boundaryConditionSupport.id) :
    framework.regulator.regulatorBridge.supportDependencies =
      [finiteVolumeRegulatorSupport.id, boundaryConditionSupport.id,
        regulatorToSYMSupport.id] :=
  (fromFrameworkSupport bridgeSupportMatches finiteVolumeSupportMatches
    boundaryConditionSupportMatches).regulatorBridgeSupportDependencies_eq_paperSupports

theorem assumptionSupport_eq_assumption
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    boundary.assumptionSupport =
      mkSupportId AssumptionId.wittenT3RegulatorPreservesSUSY := by
  rw [boundary.assumptionSupportMatches]
  rfl

theorem fromFrameworkSupport_assumptionSupport_eq_assumption
    {framework : WittenIndexFramework}
    (bridgeSupportMatches :
      framework.regulator.regulatorBridge.bridgeSupport =
        regulatorToSYMSupport.id)
    (finiteVolumeSupportMatches :
      framework.regulator.regulatorBridge.finiteVolumeSupport =
        finiteVolumeRegulatorSupport.id)
    (boundaryConditionSupportMatches :
      framework.regulator.regulatorBridge.boundaryConditionSupport =
        boundaryConditionSupport.id) :
    (fromFrameworkSupport bridgeSupportMatches finiteVolumeSupportMatches
      boundaryConditionSupportMatches).assumptionSupport =
      mkSupportId AssumptionId.wittenT3RegulatorPreservesSUSY :=
  rfl

theorem regulatorTheoryMatches
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.regulator.theory = framework.theory :=
  boundary.paperClaim_regulatorTheoryMatches

theorem indexSystemMatchesEffectiveQuantumMechanics
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.indexData.system =
      framework.regulator.effectiveQuantumMechanics :=
  boundary.paperClaim_indexSystemMatchesEffectiveQuantumMechanics

theorem effectiveStateSpaceMatches
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.regulator.effectiveQuantumMechanics.stateSpace =
      framework.regulator.theory.algebraStateSpace :=
  boundary.preservation.effectiveStateSpaceMatches

theorem indexSystemStateSpaceMatchesTargetTheory
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.indexData.system.stateSpace =
      framework.theory.algebraStateSpace :=
  boundary.preservation.indexSystemStateSpaceMatchesTargetTheory

theorem selectedPreservedSuperchargeFixed
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.regulator.compactification.boundaryCondition.boundaryActionOnSupercharge
      framework.regulator.compactification.boundaryCondition.condition
      (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
        framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
      framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
        framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge :=
  boundary.paperClaim_selectedPreservedSuperchargeFixed

theorem selectedBoundarySuperchargeMapsToIndexSupercharge
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.boundarySuperchargeToIndexSupercharge
      (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
        framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
      framework.indexData.system.algebra.selectedSupercharge :=
  boundary.paperClaim_selectedBoundarySuperchargeFeedsIndex

end T3RegulatorPreservationSourceBoundary

structure T3AnalyticControlSourceBoundary
    (data : IndexObstructionData) where
  analyticData : RegulatedWittenIndexAnalyticData data.framework
  analyticDataMatches : analyticData = data.analyticData
  /-- Paper-level source claim: the regulated trace is defined by the Witten
  index data under the analytic hypotheses. -/
  paperClaim_indexDefined :
    WittenIndexDefined data.framework.indexData
  /-- Paper-level source claim: the regulated Witten index is beta-independent
  under the analytic hypotheses. -/
  paperClaim_betaIndependent :
    WittenIndexBetaIndependent data.framework.indexData
  /-- Paper-level source claim: the regulated trace expression computes the
  integer index for every positive trace parameter. -/
  paperClaim_traceFormula :
    ∀ beta, 0 < data.framework.indexData.betaValue beta ->
      data.framework.indexData.traceValue
          (data.framework.indexData.traceExpressionAt beta) =
        data.framework.indexData.indexValue beta
  definitionSupportMatches :
    data.framework.support.definitionSupport = indexDefinitionSupport.id
  spectralSupportMatches :
    data.framework.support.spectralSupport = t3SpectrumDiscreteSupport.id
  deformationSupportMatches :
    data.framework.support.deformationSupport = betaIndependenceSupport.id
  pairingSupportMatches :
    data.framework.support.pairingSupport = positiveEnergyPairingSupport.id
  analyticControlSupportMatches :
    data.analyticControlSupport = t3SpectrumDiscreteSupport.id

namespace T3AnalyticControlSourceBoundary

def toAnalyticData
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    RegulatedWittenIndexAnalyticData data.framework :=
  boundary.analyticData

def toAnalyticControl
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    RegulatedWittenIndexAnalyticControl data.framework :=
  boundary.analyticData.toAnalyticControl

theorem analyticData_eq_data
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    boundary.toAnalyticData = data.analyticData :=
  boundary.analyticDataMatches

theorem analyticControl_eq_data
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    boundary.toAnalyticControl = data.analyticControl := by
  unfold toAnalyticControl IndexObstructionData.analyticControl
  rw [boundary.analyticDataMatches]

theorem analyticSupportBoundary_eq_data
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    boundary.toAnalyticData.supportBoundary =
      data.analyticSupportBoundary := by
  unfold IndexObstructionData.analyticSupportBoundary
  rw [boundary.analyticData_eq_data]

theorem analyticSupportBoundary_eq_framework
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    boundary.toAnalyticData.supportBoundary =
      data.framework.analyticSupportBoundary := by
  rw [boundary.analyticData_eq_data]

theorem definitionSupport_eq_indexDefinition
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    data.framework.indexData.definitionSupport = indexDefinitionSupport.id := by
  calc
    data.framework.indexData.definitionSupport =
        data.framework.support.definitionSupport :=
      boundary.analyticData.supportBoundary.definitionSupportMatches
    _ = indexDefinitionSupport.id := boundary.definitionSupportMatches

theorem traceSupport_eq_assumption
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    data.framework.indexData.traceSupport = t3SpectrumDiscreteSupport.id := by
  calc
    data.framework.indexData.traceSupport =
        data.framework.support.spectralSupport :=
      boundary.analyticData.supportBoundary.traceSupportMatches
    _ = t3SpectrumDiscreteSupport.id := boundary.spectralSupportMatches

theorem betaSupport_eq_betaIndependence
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    data.framework.indexData.betaIndependenceSupport =
      betaIndependenceSupport.id := by
  calc
    data.framework.indexData.betaIndependenceSupport =
        data.framework.support.deformationSupport :=
      boundary.analyticData.supportBoundary.betaIndependenceSupportMatches
    _ = betaIndependenceSupport.id := boundary.deformationSupportMatches

theorem pairingSupport_eq_positiveEnergyPairing
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    data.framework.indexData.positiveEnergyPairingSupport =
      positiveEnergyPairingSupport.id := by
  calc
    data.framework.indexData.positiveEnergyPairingSupport =
        data.framework.support.pairingSupport :=
      boundary.analyticData.supportBoundary.positiveEnergyPairingSupportMatches
    _ = positiveEnergyPairingSupport.id := boundary.pairingSupportMatches

theorem analyticControlSupport_eq_assumption
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    data.analyticControlSupport = t3SpectrumDiscreteSupport.id :=
  boundary.analyticControlSupportMatches

theorem traceFormula
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data)
    (beta : data.framework.indexData.Beta)
    (h_beta : 0 < data.framework.indexData.betaValue beta) :
    data.framework.indexData.traceValue
        (data.framework.indexData.traceExpressionAt beta) =
      data.framework.indexData.indexValue beta :=
  boundary.paperClaim_traceFormula beta h_beta

end T3AnalyticControlSourceBoundary

structure IndexObstructionSupportSourceBoundary
    (data : IndexObstructionData) where
  nonzeroIndexSupportMatches :
    data.nonzeroIndexSupport = nonzeroIndexSupport.id
  obstructionSupportMatches :
    data.obstructionSupport = obstructionSupport.id
  regulatorPreservesSupportMatches :
    data.regulatorPreservesSupport = t3RegulatorPreservationSupport.id
  analyticControlSupportMatches :
    data.analyticControlSupport = t3SpectrumDiscreteSupport.id
  continuumBridgeSupportMatches :
    data.continuumBridgeSupport = continuumVacuumBridgeSupport.id
  /-- Paper-level source/support claim: the obstruction datum has exactly the
  support dependencies used by Witten's nonzero-index obstruction chain. -/
  paperClaim_supportDependenciesComplete :
    data.supportDependencies =
      [ nonzeroIndexSupport.id,
        obstructionSupport.id,
        t3RegulatorPreservationSupport.id,
        t3SpectrumDiscreteSupport.id,
        continuumVacuumBridgeSupport.id ]
  /-- Paper-level claim: once the stated boundaries are supplied, a nonzero
  Witten index obstructs spontaneous supersymmetry breaking. -/
  paperClaim_nonzeroIndexObstructsBreaking :
    IndexObstructsSUSYBreaking data

namespace IndexObstructionSupportSourceBoundary

theorem nonzeroIndexSupport_eq_source
    {data : IndexObstructionData}
    (boundary : IndexObstructionSupportSourceBoundary data) :
    data.nonzeroIndexSupport = nonzeroIndexSupport.id :=
  boundary.nonzeroIndexSupportMatches

theorem obstructionSupport_eq_source
    {data : IndexObstructionData}
    (boundary : IndexObstructionSupportSourceBoundary data) :
    data.obstructionSupport = obstructionSupport.id :=
  boundary.obstructionSupportMatches

theorem regulatorPreservesSupport_eq_assumption
    {data : IndexObstructionData}
    (boundary : IndexObstructionSupportSourceBoundary data) :
    data.regulatorPreservesSupport = t3RegulatorPreservationSupport.id :=
  boundary.regulatorPreservesSupportMatches

theorem analyticControlSupport_eq_assumption
    {data : IndexObstructionData}
    (boundary : IndexObstructionSupportSourceBoundary data) :
    data.analyticControlSupport = t3SpectrumDiscreteSupport.id :=
  boundary.analyticControlSupportMatches

theorem continuumBridgeSupport_eq_assumption
    {data : IndexObstructionData}
    (boundary : IndexObstructionSupportSourceBoundary data) :
    data.continuumBridgeSupport = continuumVacuumBridgeSupport.id :=
  boundary.continuumBridgeSupportMatches

theorem supportDependencies_eq_paperSupports
    {data : IndexObstructionData}
    (boundary : IndexObstructionSupportSourceBoundary data) :
    data.supportDependencies =
      [ nonzeroIndexSupport.id,
        obstructionSupport.id,
        t3RegulatorPreservationSupport.id,
        t3SpectrumDiscreteSupport.id,
        continuumVacuumBridgeSupport.id ] := by
  exact boundary.paperClaim_supportDependenciesComplete

theorem nonzeroIndexObstructsBreaking
    {data : IndexObstructionData}
    (boundary : IndexObstructionSupportSourceBoundary data) :
    IndexObstructsSUSYBreaking data :=
  boundary.paperClaim_nonzeroIndexObstructsBreaking

end IndexObstructionSupportSourceBoundary

structure ContinuumVacuumBridgeSourceBoundary
    (data : IndexObstructionData) where
  continuumBridge : ContinuumIndexVacuumBridge data.framework
  continuumBridgeMatches : continuumBridge = data.continuumBridge
  regulatedVacuumTransfer : RegulatedToTargetVacuumTransfer data.framework
  transferMatches :
    regulatedVacuumTransfer = data.continuumBridge.targetVacuumTransfer
  continuumBridgeSupportMatches :
    data.continuumBridgeSupport = continuumVacuumBridgeSupport.id
  transferContinuumSupportMatches :
    regulatedVacuumTransfer.continuumTransferSupport =
      continuumVacuumBridgeSupport.id
  transferRegulatedVacuumSupportMatches :
    regulatedVacuumTransfer.regulatedVacuumSupport = obstructionSupport.id
  /-- Paper-level source claim: a nonzero regulated index produces a regulated
  supersymmetric-vacuum witness once regulator preservation and analytic
  control are supplied. -/
  paperClaim_regulatedVacuumFromNonzeroIndex :
    T3RegulatorPreservesSupersymmetry data.framework ->
    RegulatedWittenIndexAnalyticControl data.framework ->
      NonzeroWittenIndexWitness data.framework.indexData ->
        RegulatedSupersymmetricVacuumWitness data.framework
  /-- Paper-level source claim: a regulated supersymmetric-vacuum witness
  transfers to a vacuum of the target four-dimensional theory. -/
  paperClaim_targetVacuumFromRegulated :
    RegulatedSupersymmetricVacuumWitness data.framework ->
      HasSupersymmetricVacuum data.framework.theory
  /-- Paper-level source claim: the full continuum bridge turns a nonzero
  regulated index into a target-theory supersymmetric vacuum. -/
  paperClaim_vacuumFromNonzeroIndex :
    NonzeroWittenIndexWitness data.framework.indexData ->
      HasSupersymmetricVacuum data.framework.theory

namespace ContinuumVacuumBridgeSourceBoundary

def toContinuumBridge
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    ContinuumIndexVacuumBridge data.framework :=
  boundary.continuumBridge

def toTargetVacuumTransfer
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    RegulatedToTargetVacuumTransfer data.framework :=
  boundary.regulatedVacuumTransfer

theorem continuumBridge_eq_data
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    boundary.toContinuumBridge = data.continuumBridge :=
  boundary.continuumBridgeMatches

theorem targetVacuumTransfer_eq_data
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    boundary.toTargetVacuumTransfer =
      data.continuumBridge.targetVacuumTransfer :=
  boundary.transferMatches

theorem transferSupportDependencies_eq_data
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    boundary.toTargetVacuumTransfer.supportDependencies =
      data.continuumBridge.targetVacuumTransfer.supportDependencies := by
  rw [boundary.targetVacuumTransfer_eq_data]

theorem continuumBridgeSupport_eq_assumption
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    data.continuumBridgeSupport =
      mkSupportId AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent := by
  rw [boundary.continuumBridgeSupportMatches]
  rfl

theorem transferContinuumSupport_eq_assumption
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    data.continuumBridge.targetVacuumTransfer.continuumTransferSupport =
      continuumVacuumBridgeSupport.id := by
  rw [← boundary.transferMatches]
  exact boundary.transferContinuumSupportMatches

theorem transferRegulatedVacuumSupport_eq_obstruction
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    data.continuumBridge.targetVacuumTransfer.regulatedVacuumSupport =
      obstructionSupport.id := by
  rw [← boundary.transferMatches]
  exact boundary.transferRegulatedVacuumSupportMatches

theorem transferSupportDependencies_eq_obstructionContinuum
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    data.continuumBridge.targetVacuumTransfer.supportDependencies =
      [obstructionSupport.id, continuumVacuumBridgeSupport.id] := by
  simp [RegulatedToTargetVacuumTransfer.supportDependencies,
    boundary.transferRegulatedVacuumSupport_eq_obstruction,
    boundary.transferContinuumSupport_eq_assumption]

def targetVacuumFromRegulated
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    HasSupersymmetricVacuum data.framework.theory :=
  boundary.paperClaim_targetVacuumFromRegulated witness

theorem targetVacuumStateMatchesRegulated
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    (boundary.toTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
        witness.state) =
      data.framework.theory.vacuumCriterion.vacuumState
        (boundary.toTargetVacuumTransfer.targetVacuumLabel witness) :=
  boundary.toTargetVacuumTransfer.targetVacuumStateMatchesRegulated witness

def targetVacuumStateWitnessFromRegulated
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    data.framework.theory.vacuumCriterion.VacuumStateWitness
      (boundary.toTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
        witness.state) :=
  boundary.toTargetVacuumTransfer.targetVacuumStateWitness witness

def targetVacuumIsVacuumFromRegulated
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    data.framework.theory.vacuumCriterion.isVacuum
      (boundary.toTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
        witness.state) :=
  boundary.toTargetVacuumTransfer.targetVacuumIsVacuum witness

theorem vacuumFromNonzeroIndex
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data)
    (witness : NonzeroWittenIndexWitness data.framework.indexData) :
    HasSupersymmetricVacuum data.framework.theory :=
  boundary.paperClaim_vacuumFromNonzeroIndex witness

end ContinuumVacuumBridgeSourceBoundary

end PhysicsLogic.Papers.WittenConstraints
