import PhysicsLogic.StringTheory.SourceClaims
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.StringTheory

set_option autoImplicit false


/-- Open+closed type-II perturbative data on super Riemann surfaces with boundary. -/
structure OpenClosedTypeIIPerturbationData where
  alphaPrime : StringSlope
  openStringNormalizationKo : ScalingDimension
  representativeAmplitude : ComplexAmplitude
  representativeReducedAmplitude : ComplexAmplitude
  boundarySuperRiemannSurfaceTransitionRules : SourceClaim
  supermoduliDimensionRuleApplied : SourceClaim
  boundarySpinStructureSummationIncluded : SourceClaim
  pcoFiberIntegrationAndVerticalCorrections : SourceClaim
  discGhostMatterNormalizationConventionFixed : SourceClaim
  openClosedCouplingDictionaryApplied : SourceClaim
  actionFunctionalInterfaceAllowsComplexValues : SourceClaim
/-- Section 14.1 package:
type-II open+closed amplitudes on BSRS supermoduli with spin-structure sums and
PCO/vertical-integration prescriptions. -/
def OpenClosedTypeIIPerturbationPackage
    (data : OpenClosedTypeIIPerturbationData) : Prop :=
  data.alphaPrime > 0 /\
  data.openStringNormalizationKo = -(1 / data.alphaPrime) /\
  data.boundarySuperRiemannSurfaceTransitionRules /\
  data.supermoduliDimensionRuleApplied /\
  data.boundarySpinStructureSummationIncluded /\
  data.pcoFiberIntegrationAndVerticalCorrections /\
  data.discGhostMatterNormalizationConventionFixed /\
  data.openClosedCouplingDictionaryApplied /\
  data.actionFunctionalInterfaceAllowsComplexValues

/-- Source-claim discharge for Section 14.1 open+closed type-II perturbation package. -/
def open_closed_typeII_perturbation_package_via_source_claim
    (data : OpenClosedTypeIIPerturbationData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsTypeIIOpenClosedPerturbation
      (OpenClosedTypeIIPerturbationPackage data)) :
    OpenClosedTypeIIPerturbationPackage data :=
  h_source.discharge

/-- Disc open-superstring gauge-amplitude data on stacked BPS D-branes. -/
structure DiscOpenGaugeAmplitudeData where
  alphaPrime : StringSlope
  openCoupling : DimensionlessCoupling
  yMGaugeCoupling : CouplingScale
  stackSize : Nat
  chanPatonTraceOrderingIncluded : SourceClaim
  threeGaugeBosonAmplitudeMatchesYangMillsVertex : SourceClaim
  fourGaugeBosonAmplitudeHasGammaFunctionChannelStructure : SourceClaim
  leadingLowEnergyLimitMatchesYangMillsFourPoint : SourceClaim
  alphaPrimeSquaredT8F4CorrectionIdentified : SourceClaim
  noOrderAlphaPrimeFcubeCorrection : SourceClaim
/-- Section 14.2 package:
disc open-superstring amplitudes on a D-brane stack, including Yang-Mills
matching and the first `alpha'^2 t8 F^4` correction. -/
def DiscOpenGaugeAmplitudePackage
    (data : DiscOpenGaugeAmplitudeData) : Prop :=
  data.alphaPrime > 0 /\
  data.openCoupling > 0 /\
  data.stackSize > 0 /\
  data.yMGaugeCoupling = data.openCoupling / Real.sqrt (8 * data.alphaPrime) /\
  data.chanPatonTraceOrderingIncluded /\
  data.threeGaugeBosonAmplitudeMatchesYangMillsVertex /\
  data.fourGaugeBosonAmplitudeHasGammaFunctionChannelStructure /\
  data.leadingLowEnergyLimitMatchesYangMillsFourPoint /\
  data.alphaPrimeSquaredT8F4CorrectionIdentified /\
  data.noOrderAlphaPrimeFcubeCorrection

/-- Source-claim discharge for Section 14.2 disc open-gauge amplitude package. -/
def disc_open_gauge_amplitude_package_via_source_claim
    (data : DiscOpenGaugeAmplitudeData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsTypeIIDiscOpenGaugeAmplitudes
      (DiscOpenGaugeAmplitudePackage data)) :
    DiscOpenGaugeAmplitudePackage data :=
  h_source.discharge

/-- Disc open+closed RR-coupling data for a BPS D-brane. -/
structure DiscOpenClosedRrCouplingData where
  rrClosedAndNsOpenDiscAmplitudeComputed : SourceClaim
  worldvolumeChernSimonsCouplingA_wedge_FpIdentified : SourceClaim
  transverseDisplacementCouplingToF_pPlusTwoIdentified : SourceClaim
  dpBraneCarriesRrChargeUnderC_pPlusOne : SourceClaim
  couplingNormalizationMatchesBoundaryStateDictionary : SourceClaim
/-- Section 14.3 package:
disc amplitudes with one RR closed-string and one NS open-string insertion,
fixing Chern-Simons/worldvolume-displacement RR couplings. -/
def DiscOpenClosedRrCouplingPackage
    (data : DiscOpenClosedRrCouplingData) : Prop :=
  data.rrClosedAndNsOpenDiscAmplitudeComputed /\
  data.worldvolumeChernSimonsCouplingA_wedge_FpIdentified /\
  data.transverseDisplacementCouplingToF_pPlusTwoIdentified /\
  data.dpBraneCarriesRrChargeUnderC_pPlusOne /\
  data.couplingNormalizationMatchesBoundaryStateDictionary

/-- Source-claim discharge for Section 14.3 disc open+closed RR-coupling package. -/
def disc_open_closed_rr_coupling_package_via_source_claim
    (data : DiscOpenClosedRrCouplingData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsTypeIIDiscOpenClosedRrCouplings
      (DiscOpenClosedRrCouplingPackage data)) :
    DiscOpenClosedRrCouplingPackage data :=
  h_source.discharge

/-- Cylinder-channel type-II interaction data between parallel D-branes. -/
structure CylinderTypeIICancellationData where
  nsnsCylinderAmplitudeComputed : SourceClaim
  rrCylinderAmplitudeComputed : SourceClaim
  jacobiThetaIdentityUsedForSectorCancellation : SourceClaim
  parallelBpsBranePotentialCancels : SourceClaim
  antiBraneFlipsRrContributionSign : SourceClaim
  largeDistanceMasslessExchangeExtraction : SourceClaim

/-- Section 14.4 package:
type-II cylinder NSNS/RR exchange structure and BPS-force cancellation for
parallel D-branes. -/
def CylinderTypeIICancellationPackage
    (data : CylinderTypeIICancellationData) : Prop :=
  data.nsnsCylinderAmplitudeComputed /\
  data.rrCylinderAmplitudeComputed /\
  data.jacobiThetaIdentityUsedForSectorCancellation /\
  data.parallelBpsBranePotentialCancels /\
  data.antiBraneFlipsRrContributionSign /\
  data.largeDistanceMasslessExchangeExtraction

/-- Source-claim discharge for Section 14.4 cylinder NSNS/RR cancellation package. -/
def cylinder_typeII_cancellation_package_via_source_claim
    (data : CylinderTypeIICancellationData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsTypeIICylinderNsnsRrCancellation
      (CylinderTypeIICancellationPackage data)) :
    CylinderTypeIICancellationPackage data :=
  h_source.discharge

/-- Kappa-symmetric BPS D-brane action data in flat type-II superspace. -/
structure BpsKappaSymmetricActionData where
  alphaPrime : StringSlope
  openCoupling : DimensionlessCoupling
  braneTension : TensionScale
  supersymmetryInvariantPiAndCalFConstructed : SourceClaim
  dbiPlusWessZuminoAction : SourceClaim
  kappaSymmetryProjectorSquaresToOne : SourceClaim
  staticGaugeAndKappaGaugeFixingImplemented : SourceClaim
  staticGaugeActionContainsGoldstinoAndBornInfeldData : SourceClaim
  t8f4MatchingFixesTension : SourceClaim
/-- Section 14.5.1 package:
flat-space supersymmetric/kappa-symmetric DBI+WZ action and its static-gauge
reduction to maximally supersymmetric worldvolume dynamics. -/
def BpsKappaSymmetricActionPackage
    (data : BpsKappaSymmetricActionData) : Prop :=
  data.alphaPrime > 0 /\
  data.openCoupling > 0 /\
  data.braneTension = 2 / (Real.pi ^ (2 : Nat) * data.alphaPrime * data.openCoupling ^ (2 : Nat)) /\
  data.supersymmetryInvariantPiAndCalFConstructed /\
  data.dbiPlusWessZuminoAction /\
  data.kappaSymmetryProjectorSquaresToOne /\
  data.staticGaugeAndKappaGaugeFixingImplemented /\
  data.staticGaugeActionContainsGoldstinoAndBornInfeldData /\
  data.t8f4MatchingFixesTension

/-- Source-claim discharge for Section 14.5.1 kappa-symmetric BPS action package. -/
def bps_kappa_symmetric_action_package_via_source_claim
    (data : BpsKappaSymmetricActionData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsTypeIIBpsKappaSymmetricAction
      (BpsKappaSymmetricActionPackage data)) :
    BpsKappaSymmetricActionPackage data :=
  h_source.discharge

/-- BPS D-brane couplings to type-II massless closed-string backgrounds. -/
structure BpsBackgroundCouplingData where
  dbiTermIncludesDilatonMetricBAndWorldvolumeF : SourceClaim
  wessZuminoTermIncludesRrPotentialSum : SourceClaim
  rrChargeDensityEqualsTension : SourceClaim
  gravitonDilatonExchangeMatchesCylinderLargeDistance : SourceClaim
  rrCouplingsMatchDiscOpenClosedAmplitudes : SourceClaim
/-- Section 14.5.2 package:
bosonic part of the BPS D-brane action in general backgrounds, including RR
Wess-Zumino couplings and force-cancellation consistency. -/
def BpsBackgroundCouplingPackage (data : BpsBackgroundCouplingData) : Prop :=
  data.dbiTermIncludesDilatonMetricBAndWorldvolumeF /\
  data.wessZuminoTermIncludesRrPotentialSum /\
  data.rrChargeDensityEqualsTension /\
  data.gravitonDilatonExchangeMatchesCylinderLargeDistance /\
  data.rrCouplingsMatchDiscOpenClosedAmplitudes

/-- Source-claim discharge for Section 14.5.2 background-coupling package. -/
def bps_background_coupling_package_via_source_claim
    (data : BpsBackgroundCouplingData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsTypeIIBpsBackgroundCouplings
      (BpsBackgroundCouplingPackage data)) :
    BpsBackgroundCouplingPackage data :=
  h_source.discharge

/-- RR-charge quantization data for electric/magnetic dual D-branes. -/
structure RrChargeDiracQuantizationData where
  kappa : Real
  rrChargeDensityDp : ChargeDensityScale
  rrChargeDensityDual : ChargeDensityScale
  magneticFluxFromDualBraneSource : SourceClaim
  diracQuantizationFromBraneActionSingleValuedness : SourceClaim
  minimalChargeConditionSatisfied : SourceClaim
  typeIIAAndTypeIIBPhysicalCouplingDictionaries : SourceClaim

/-- Section 14.5.3 package:
RR electric/magnetic duality and Dirac quantization of D-brane charges. -/
def RrChargeDiracQuantizationPackage
    (data : RrChargeDiracQuantizationData) : Prop :=
  data.kappa ≠ 0 /\
  data.rrChargeDensityDp * data.rrChargeDensityDual = Real.pi / (data.kappa ^ (2 : Nat)) /\
  data.magneticFluxFromDualBraneSource /\
  data.diracQuantizationFromBraneActionSingleValuedness /\
  data.minimalChargeConditionSatisfied /\
  data.typeIIAAndTypeIIBPhysicalCouplingDictionaries

/-- Source-claim discharge for Section 14.5.3 RR-charge quantization package. -/
def rr_charge_dirac_quantization_package_via_source_claim
    (data : RrChargeDiracQuantizationData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsTypeIIRrChargeDiracQuantization
      (RrChargeDiracQuantizationPackage data)) :
    RrChargeDiracQuantizationPackage data :=
  h_source.discharge

/-- General supersymmetric wrapped-D-brane condition data. -/
structure WrappedBraneSupersymmetryData where
  kappaProjectorConditionImplemented : SourceClaim
  supersymmetryPreservationAsLinearProjectorConstraint : SourceClaim
  matrixUpsilonSquaresToOneAlongConfiguration : SourceClaim
  zeroWorldvolumeFluxLimitRecovered : SourceClaim
/-- Section 14.6 package:
supersymmetric wrapped-D-brane criterion from kappa projector constraints. -/
def WrappedBraneSupersymmetryPackage
    (data : WrappedBraneSupersymmetryData) : Prop :=
  data.kappaProjectorConditionImplemented /\
  data.supersymmetryPreservationAsLinearProjectorConstraint /\
  data.matrixUpsilonSquaresToOneAlongConfiguration /\
  data.zeroWorldvolumeFluxLimitRecovered

/-- Source-claim discharge for Section 14.6 wrapped-brane supersymmetry criterion package. -/
def wrapped_brane_supersymmetry_package_via_source_claim
    (data : WrappedBraneSupersymmetryData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsTypeIIWrappedBraneSupersymmetry
      (WrappedBraneSupersymmetryPackage data)) :
    WrappedBraneSupersymmetryPackage data :=
  h_source.discharge

/-- D2-brane holomorphic-curve BPS configuration data. -/
structure D2HolomorphicCurveBpsData where
  holomorphicEmbeddingInComplexCoordinates : SourceClaim
  projectorConstraintsOnConstantSpinorImplemented : SourceClaim
  quarterBpsFractionInFlatSpace : SourceClaim
  halfBpsFractionInCalabiYauCompactification : SourceClaim
/-- Section 14.6.1 package:
D2-branes wrapping holomorphic curves and corresponding preserved-supercharge
fractions in flat and compactified settings. -/
def D2HolomorphicCurveBpsPackage (data : D2HolomorphicCurveBpsData) : Prop :=
  data.holomorphicEmbeddingInComplexCoordinates /\
  data.projectorConstraintsOnConstantSpinorImplemented /\
  data.quarterBpsFractionInFlatSpace /\
  data.halfBpsFractionInCalabiYauCompactification

/-- Source-claim discharge for Section 14.6.1 D2 holomorphic-curve BPS package. -/
def d2_holomorphic_curve_bps_package_via_source_claim
    (data : D2HolomorphicCurveBpsData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsTypeIID2HolomorphicCurveBps
      (D2HolomorphicCurveBpsPackage data)) :
    D2HolomorphicCurveBpsPackage data :=
  h_source.discharge

/-- D3-brane special-Lagrangian BPS configuration data. -/
structure D3SpecialLagrangianBpsData where
  lagrangianConditionOnEmbedding : SourceClaim
  specialLagrangianPhaseConstraintOnHolomorphicThreeForm : SourceClaim
  constantSpinorProjectorConstraintsImplemented : SourceClaim
  eighthBpsFractionInFlatSpace : SourceClaim
  halfBpsFractionInCalabiYauCompactification : SourceClaim
/-- Section 14.6.2 package:
D3-branes wrapping special-Lagrangian cycles and supersymmetry projectors. -/
def D3SpecialLagrangianBpsPackage
    (data : D3SpecialLagrangianBpsData) : Prop :=
  data.lagrangianConditionOnEmbedding /\
  data.specialLagrangianPhaseConstraintOnHolomorphicThreeForm /\
  data.constantSpinorProjectorConstraintsImplemented /\
  data.eighthBpsFractionInFlatSpace /\
  data.halfBpsFractionInCalabiYauCompactification

/-- Source-claim discharge for Section 14.6.2 D3 special-Lagrangian BPS package. -/
def d3_special_lagrangian_bps_package_via_source_claim
    (data : D3SpecialLagrangianBpsData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsTypeIID3SpecialLagrangianBps
      (D3SpecialLagrangianBpsPackage data)) :
    D3SpecialLagrangianBpsPackage data :=
  h_source.discharge

/-- Worldvolume-flux BPS and BIon configuration data. -/
structure WorldvolumeFluxBionData where
  bpsConditionRelatingTransverseSlopeAndElectricField : SourceClaim
  quarterBpsProjectorConditionForBion : SourceClaim
  bionCoulombLikeProfileExists : SourceClaim
  bionEnergyDensityMatchesFundamentalStringTensionTimesCharge : SourceClaim
  d1WithConstantElectricFieldInterpretedAsF1D1BoundState : SourceClaim
/-- Section 14.6.3 package:
worldvolume flux preserving supersymmetry, including BIon solutions and
fundamental-string charge interpretation. -/
def WorldvolumeFluxBionPackage (data : WorldvolumeFluxBionData) : Prop :=
  data.bpsConditionRelatingTransverseSlopeAndElectricField /\
  data.quarterBpsProjectorConditionForBion /\
  data.bionCoulombLikeProfileExists /\
  data.bionEnergyDensityMatchesFundamentalStringTensionTimesCharge /\
  data.d1WithConstantElectricFieldInterpretedAsF1D1BoundState

/-- Source-claim discharge for Section 14.6.3 worldvolume-flux/BIon package. -/
def worldvolume_flux_bion_package_via_source_claim
    (data : WorldvolumeFluxBionData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsTypeIIWorldvolumeFluxBion
      (WorldvolumeFluxBionPackage data)) :
    WorldvolumeFluxBionPackage data :=
  h_source.discharge

/-- Non-Abelian low-energy effective theory data for coincident D-branes. -/
structure StackedDbraneNonAbelianData where
  stackSize : Nat
  maximallySupersymmetricYangMillsContentRealized : SourceClaim
  scalarCommutatorPotentialPresent : SourceClaim
  fermionYukawaCommutatorCouplingPresent : SourceClaim
  adjointFieldContentFromChanPatonSector : SourceClaim
  commutingScalarVacuaDiagonalizeToBranePositions : SourceClaim
  stretchedStringMassFromEigenvalueSeparation : SourceClaim
/-- Section 14.7 package:
low-energy non-Abelian worldvolume gauge theory for stacked D-branes. -/
def StackedDbraneNonAbelianPackage
    (data : StackedDbraneNonAbelianData) : Prop :=
  data.stackSize > 0 /\
  data.maximallySupersymmetricYangMillsContentRealized /\
  data.scalarCommutatorPotentialPresent /\
  data.fermionYukawaCommutatorCouplingPresent /\
  data.adjointFieldContentFromChanPatonSector /\
  data.commutingScalarVacuaDiagonalizeToBranePositions /\
  data.stretchedStringMassFromEigenvalueSeparation

/-- Source-claim discharge for Section 14.7 stacked D-brane non-Abelian package. -/
def stacked_dbrane_non_abelian_package_via_source_claim
    (data : StackedDbraneNonAbelianData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsTypeIINonAbelianStackedEffectiveTheory
      (StackedDbraneNonAbelianPackage data)) :
    StackedDbraneNonAbelianPackage data :=
  h_source.discharge

/-- D0-brane scattering and BFSS matrix-quantum-mechanics data. -/
structure D0ScatteringBfssData where
  alphaPrime : StringSlope
  typeIIAStringCoupling : DimensionlessCoupling
  d0Mass : InvariantMass
  movingD0CylinderAmplitudeComputed : SourceClaim
  longDistancePotentialStartsAtV4OverR7 : SourceClaim
  lowEnergyLimitGivesMatrixQuantumMechanics : SourceClaim
  suNConstraintGeneratorConditionImplemented : SourceClaim
  bfssHamiltonianAndSuperchargeAlgebra : SourceClaim
  thresholdBoundStateAndWittenIndexOneStatement : SourceClaim
/-- Section 14.8 package:
D0-brane scattering from cylinder amplitudes and the BFSS matrix-QM effective
description of short-distance multi-D0 dynamics. -/
def D0ScatteringBfssPackage (data : D0ScatteringBfssData) : Prop :=
  data.alphaPrime > 0 /\
  data.typeIIAStringCoupling > 0 /\
  data.d0Mass = 1 / (data.typeIIAStringCoupling * Real.sqrt data.alphaPrime) /\
  data.movingD0CylinderAmplitudeComputed /\
  data.longDistancePotentialStartsAtV4OverR7 /\
  data.lowEnergyLimitGivesMatrixQuantumMechanics /\
  data.suNConstraintGeneratorConditionImplemented /\
  data.bfssHamiltonianAndSuperchargeAlgebra /\
  data.thresholdBoundStateAndWittenIndexOneStatement

/-- Source-claim discharge for Section 14.8 D0-scattering/BFSS package. -/
def d0_scattering_bfss_package_via_source_claim
    (data : D0ScatteringBfssData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsTypeIID0ScatteringBfssMatrixQM
      (D0ScatteringBfssPackage data)) :
    D0ScatteringBfssPackage data :=
  h_source.discharge

end PhysicsLogic.StringTheory
