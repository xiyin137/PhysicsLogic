import PhysicsLogic.StringTheory.SourceClaims
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false


/-- Unoriented-string worldsheet parity and spectrum-projection data. -/
structure UnorientedWorldsheetParityData where
  orientationReversingDiffeomorphismsGauged : SourceClaim
  worldsheetParityOmegaDefinedOnCylinderAndPlane : SourceClaim
  physicalStatesProjectedToOmegaInvariantSubspace : SourceClaim
  nsnsBFieldProjectedOutByParity : SourceClaim
  eulerCharacteristicWithCrosscaps : SourceClaim
  unorientedSurfaceDescribedByOrientedDoubleCover : SourceClaim
/-- Section 17.1 package:
unoriented-string construction via gauged orientation reversal and
`Omega`-projected spectrum. -/
def UnorientedWorldsheetParityPackage
    (data : UnorientedWorldsheetParityData) : Prop :=
  data.orientationReversingDiffeomorphismsGauged /\
  data.worldsheetParityOmegaDefinedOnCylinderAndPlane /\
  data.physicalStatesProjectedToOmegaInvariantSubspace /\
  data.nsnsBFieldProjectedOutByParity /\
  data.eulerCharacteristicWithCrosscaps /\
  data.unorientedSurfaceDescribedByOrientedDoubleCover

/-- Source-claim discharge for Section 17.1 unoriented-worldsheet parity package. -/
def unoriented_worldsheet_parity_package_via_source_claim
    (data : UnorientedWorldsheetParityData)
    (h_source : StringSourceClaim
      AssumptionId.stringTypeIUnorientedWorldsheetParityProjection
      (UnorientedWorldsheetParityPackage data)) :
    UnorientedWorldsheetParityPackage data :=
  h_source.discharge

/-- Bosonic crosscap-state and Klein-bottle modular-crossing data. -/
structure CrosscapStateBosonicData where
  alphaPrime : StringSlope
  crosscapBoundaryIdentificationImposed : SourceClaim
  oscillatorGluingConditionsSolved : SourceClaim
  explicitCrosscapStateExponentialForm : SourceClaim
  kleinBottleCrossChannelRelation : SourceClaim
  crosscapNormalizationMagnitudeDetermined : SourceClaim
  mobiusComparisonFixesSignChoice : SourceClaim
  crosscapSourcesMasslessTadpoleWithoutBraneCancellation : SourceClaim
/-- Section 17.2 package:
crosscap-state construction, modular crossing, and normalization/sign data. -/
def CrosscapStateBosonicPackage (data : CrosscapStateBosonicData) : Prop :=
  data.alphaPrime > 0 /\
  data.crosscapBoundaryIdentificationImposed /\
  data.oscillatorGluingConditionsSolved /\
  data.explicitCrosscapStateExponentialForm /\
  data.kleinBottleCrossChannelRelation /\
  data.crosscapNormalizationMagnitudeDetermined /\
  data.mobiusComparisonFixesSignChoice /\
  data.crosscapSourcesMasslessTadpoleWithoutBraneCancellation

/-- Source-claim discharge for Section 17.2 crosscap-state package. -/
def crosscap_state_bosonic_package_via_source_claim
    (data : CrosscapStateBosonicData)
    (h_source : StringSourceClaim
      AssumptionId.stringTypeICrosscapStateAndKleinBottleDuality
      (CrosscapStateBosonicPackage data)) :
    CrosscapStateBosonicPackage data :=
  h_source.discharge

/-- Type-I open/closed `Omega`-projection data from type-IIB parent theory. -/
structure TypeIClosedOpenProjectionData where
  startedFromTypeIIBWithParityInvariantGso : SourceClaim
  omegaActionOnMatterGhostSuperghostSpecified : SourceClaim
  omegaSquaredMatchesFParityInClosedSector : SourceClaim
  rrProjectionRetainsOnlyTwoFormPotential : SourceClaim
  openStripOmegaActionAndDoublingTrick : SourceClaim
  chanPatonOmegaActionUsesCMatrixConstraint : SourceClaim
  openMasslessGaugeBosonsFormSoOrSpAlgebra : SourceClaim
  typeIConsistencySelectsSo32Candidate : SourceClaim
/-- Section 17.3 package:
type-I projection from type-IIB with `Omega` action in open/closed sectors and
Chan-Paton algebra reduction. -/
def TypeIClosedOpenProjectionPackage
    (data : TypeIClosedOpenProjectionData) : Prop :=
  data.startedFromTypeIIBWithParityInvariantGso /\
  data.omegaActionOnMatterGhostSuperghostSpecified /\
  data.omegaSquaredMatchesFParityInClosedSector /\
  data.rrProjectionRetainsOnlyTwoFormPotential /\
  data.openStripOmegaActionAndDoublingTrick /\
  data.chanPatonOmegaActionUsesCMatrixConstraint /\
  data.openMasslessGaugeBosonsFormSoOrSpAlgebra /\
  data.typeIConsistencySelectsSo32Candidate

/-- Source-claim discharge for Section 17.3 type-I open/closed projection package. -/
def type_i_closed_open_projection_package_via_source_claim
    (data : TypeIClosedOpenProjectionData)
    (h_source : StringSourceClaim
      AssumptionId.stringTypeIClosedOpenOmegaProjectionSpectrum
      (TypeIClosedOpenProjectionPackage data)) :
    TypeIClosedOpenProjectionPackage data :=
  h_source.discharge

/-- Type-I tadpole-cancellation data with crosscap and D9 boundary states. -/
structure TypeITadpoleCancellationData where
  d9BraneCount : Nat
  crosscapStateBuiltInNsnsAndRrSectors : SourceClaim
  kleinBottleCrossChannelNormalizationsComputed : SourceClaim
  mobiusComparisonWithD9BoundaryStatePerformed : SourceClaim
  nsnsTadpoleCancellationVerified : SourceClaim
  rrTadpoleCancellationVerified : SourceClaim
  soTypeChanPatonSelectionRequired : SourceClaim
  orientifoldInterpretedAsClosedStringSource : SourceClaim
/-- Section 17.4 package:
massless tadpole cancellation in type-I requires the `SO(32)` D9 system. -/
def TypeITadpoleCancellationPackage
    (data : TypeITadpoleCancellationData) : Prop :=
  data.d9BraneCount = 32 /\
  data.crosscapStateBuiltInNsnsAndRrSectors /\
  data.kleinBottleCrossChannelNormalizationsComputed /\
  data.mobiusComparisonWithD9BoundaryStatePerformed /\
  data.nsnsTadpoleCancellationVerified /\
  data.rrTadpoleCancellationVerified /\
  data.soTypeChanPatonSelectionRequired /\
  data.orientifoldInterpretedAsClosedStringSource

/-- Source-claim discharge for Section 17.4 type-I tadpole-cancellation package. -/
def type_i_tadpole_cancellation_package_via_source_claim
    (data : TypeITadpoleCancellationData)
    (h_source : StringSourceClaim
      AssumptionId.stringTypeITadpoleCancellationSO32
      (TypeITadpoleCancellationPackage data)) :
    TypeITadpoleCancellationPackage data :=
  h_source.discharge

/-- Type-I amplitude normalization data on oriented+unoriented open+closed supermoduli. -/
structure TypeIAmplitudeNormalizationData where
  orientedAndUnorientedWorldsheetClassesIncluded : SourceClaim
  pcoAndSpinStructureFiberBundleIntegration : SourceClaim
  unitarityFixesEulerCharacteristicNormalization : SourceClaim
  omegaInvariantIntermediateStateFactorization : SourceClaim
  openPropagatorNormalizationConstraintApplied : SourceClaim
  omegaInvariantOpenClosedSftExtensionWithCrosscapsAvailable : SourceClaim
/-- Section 17.5 package:
type-I open+closed amplitude normalization on oriented/unoriented moduli space. -/
def TypeIAmplitudeNormalizationPackage
    (data : TypeIAmplitudeNormalizationData) : Prop :=
  data.orientedAndUnorientedWorldsheetClassesIncluded /\
  data.pcoAndSpinStructureFiberBundleIntegration /\
  data.unitarityFixesEulerCharacteristicNormalization /\
  data.omegaInvariantIntermediateStateFactorization /\
  data.openPropagatorNormalizationConstraintApplied /\
  data.omegaInvariantOpenClosedSftExtensionWithCrosscapsAvailable

/-- Source-claim discharge for Section 17.5 type-I amplitude normalization package. -/
def type_i_amplitude_normalization_package_via_source_claim
    (data : TypeIAmplitudeNormalizationData)
    (h_source : StringSourceClaim
      AssumptionId.stringTypeIAmplitudeNormalizationUnorientedOpenClosed
      (TypeIAmplitudeNormalizationPackage data)) :
    TypeIAmplitudeNormalizationPackage data :=
  h_source.discharge

/-- Type-I one-loop vacuum-topology and cancellation data. -/
structure TypeIVacuumAmplitudeData where
  torusKleinBottleCylinderMobiusTopologiesIncluded : SourceClaim
  closedOneLoopOmegaInvariantInterpretation : SourceClaim
  openOneLoopOmegaInvariantInterpretation : SourceClaim
  uvDivergenceAsMasslessClosedExchangeIdentified : SourceClaim
  tadpoleCancellationRemovesMasslessExchangeDivergences : SourceClaim
  supersymmetryImpliesTotalVacuumAmplitudeVanishing : SourceClaim
/-- Section 17.5.1 package:
vacuum amplitude from the four one-loop topologies and tadpole-controlled
consistency. -/
def TypeIVacuumAmplitudePackage (data : TypeIVacuumAmplitudeData) : Prop :=
  data.torusKleinBottleCylinderMobiusTopologiesIncluded /\
  data.closedOneLoopOmegaInvariantInterpretation /\
  data.openOneLoopOmegaInvariantInterpretation /\
  data.uvDivergenceAsMasslessClosedExchangeIdentified /\
  data.tadpoleCancellationRemovesMasslessExchangeDivergences /\
  data.supersymmetryImpliesTotalVacuumAmplitudeVanishing

/-- Source-claim discharge for Section 17.5.1 type-I vacuum amplitude package. -/
def type_i_vacuum_amplitude_package_via_source_claim
    (data : TypeIVacuumAmplitudeData)
    (h_source : StringSourceClaim
      AssumptionId.stringTypeIVacuumAmplitudeTopologyAndCancellation
      (TypeIVacuumAmplitudePackage data)) :
    TypeIVacuumAmplitudePackage data :=
  h_source.discharge

/-- Type-I spacetime effective-action data with gauge/gravity couplings. -/
structure TypeIEffectiveActionData (FieldConfig : Type*) where
  stringCoupling : DimensionlessCoupling
  alphaPrime : StringSlope
  gravitationalCoupling : CouplingScale
  yangMillsCouplingSq : CouplingScale
  effectiveActionFunctional : QFT.PathIntegral.ComplexActionFunctional FieldConfig
  sphereAndDiscDilatonWeightsIncluded : SourceClaim
  gravityAndGaugeCouplingsMatchedToThreePointAmplitudes : SourceClaim
  rrChernSimonsCouplingsToGaugeFieldsIncluded : SourceClaim
  greenSchwarzAnomalyCouplingsPresent : SourceClaim
  actionInterpretedAsFunctionalNotScalarObservable : SourceClaim
/-- Section 17.5.2 package:
type-I massless effective action with gauge/gravity coupling dictionary and
RR Chern-Simons/Green-Schwarz couplings. -/
def TypeIEffectiveActionPackage
    {FieldConfig : Type*} (data : TypeIEffectiveActionData FieldConfig) : Prop :=
  data.stringCoupling > 0 /\
  data.alphaPrime > 0 /\
  data.gravitationalCoupling > 0 /\
  data.yangMillsCouplingSq > 0 /\
  data.sphereAndDiscDilatonWeightsIncluded /\
  data.gravityAndGaugeCouplingsMatchedToThreePointAmplitudes /\
  data.rrChernSimonsCouplingsToGaugeFieldsIncluded /\
  data.greenSchwarzAnomalyCouplingsPresent /\
  data.actionInterpretedAsFunctionalNotScalarObservable

/-- Source-claim discharge for Section 17.5.2 type-I effective-action package. -/
def type_i_effective_action_package_via_source_claim
    {FieldConfig : Type*}
    (data : TypeIEffectiveActionData FieldConfig)
    (h_source : StringSourceClaim
      AssumptionId.stringTypeIEffectiveActionGaugeGravityCouplings
      (TypeIEffectiveActionPackage data)) :
    TypeIEffectiveActionPackage data :=
  h_source.discharge

/-- Type-I BPS D1/D5 brane-spectrum and Chan-Paton-projection data. -/
structure TypeIBpsD1D5Data where
  d1AndD5AllowedByOmegaConsistencyCondition : SourceClaim
  d1ChanPatonProjectionUsesSymmetricMatrix : SourceClaim
  d5ChanPatonProjectionUsesAntisymmetricMatrix : SourceClaim
  d1MasslessWorldvolumeModesAndChiralRamondSpectrumIdentified : SourceClaim
  d1d9SectorHasChiralMasslessFermionsInSo32Vector : SourceClaim
  d5d5SectorCarriesSpGaugeMultipletData : SourceClaim
  d5d9SectorCarriesSixDimensionalHypermultipletData : SourceClaim
/-- Section 17.6.1 package:
BPS D1/D5 branes in type-I from `Omega` projections of type-IIB D-brane sectors. -/
def TypeIBpsD1D5Package (data : TypeIBpsD1D5Data) : Prop :=
  data.d1AndD5AllowedByOmegaConsistencyCondition /\
  data.d1ChanPatonProjectionUsesSymmetricMatrix /\
  data.d5ChanPatonProjectionUsesAntisymmetricMatrix /\
  data.d1MasslessWorldvolumeModesAndChiralRamondSpectrumIdentified /\
  data.d1d9SectorHasChiralMasslessFermionsInSo32Vector /\
  data.d5d5SectorCarriesSpGaugeMultipletData /\
  data.d5d9SectorCarriesSixDimensionalHypermultipletData

/-- Source-claim discharge for Section 17.6.1 type-I BPS D1/D5 package. -/
def type_i_bps_d1_d5_package_via_source_claim
    (data : TypeIBpsD1D5Data)
    (h_source : StringSourceClaim
      AssumptionId.stringTypeIBpsD1D5BraneSpectrum
      (TypeIBpsD1D5Package data)) :
    TypeIBpsD1D5Package data :=
  h_source.discharge

/-- Type-I non-BPS D0-brane projection/stability data. -/
structure TypeINonBpsD0Data where
  constructedFromTypeIibNonBpsBoundaryCondition : SourceClaim
  omegaProjectionRemovesOpenStringTachyon : SourceClaim
  bosonicCollectiveCoordinateModesRetained : SourceClaim
  ramondGoldstinoModesPartiallyRetained : SourceClaim
  d0d9MasslessFermionCount : Nat
  residualZTwoGaugeSymmetryRetained : SourceClaim
  classicallyStableAfterProjection : SourceClaim
/-- Section 17.6.2 package:
type-I non-BPS D0-brane with tachyon projection and `SO(32)` spinor-state
quantization data from D0-D9 fermionic modes. -/
def TypeINonBpsD0Package (data : TypeINonBpsD0Data) : Prop :=
  data.constructedFromTypeIibNonBpsBoundaryCondition /\
  data.omegaProjectionRemovesOpenStringTachyon /\
  data.bosonicCollectiveCoordinateModesRetained /\
  data.ramondGoldstinoModesPartiallyRetained /\
  data.d0d9MasslessFermionCount = 32 /\
  data.residualZTwoGaugeSymmetryRetained /\
  data.classicallyStableAfterProjection

/-- Source-claim discharge for Section 17.6.2 type-I non-BPS D0 package. -/
def type_i_non_bps_d0_package_via_source_claim
    (data : TypeINonBpsD0Data)
    (h_source : StringSourceClaim
      AssumptionId.stringTypeINonBpsD0StabilityAndFermions
      (TypeINonBpsD0Package data)) :
    TypeINonBpsD0Package data :=
  h_source.discharge

/-- Orientifold-plane crosscap/charge dictionary data. -/
structure OrientifoldPlaneData where
  p : Nat
  omegaTimesInvolutionQuotientDefined : SourceClaim
  typeIIBEvenPAndTypeIIAOddPCompatibility : SourceClaim
  opCrosscapStatesDefinedInNsnsAndRrSectors : SourceClaim
  opNormalizationFixedByKleinBottleAndMobiusMatching : SourceClaim
  opPlusMinusFamiliesFromSoSpChoiceIdentified : SourceClaim
  opTensionAndRrChargeRelativeToDpDetermined : SourceClaim
  tDualityMapFromO9ToTwoO8Planes : SourceClaim

/-- Section 17.7 package:
orientifold-plane construction from `Omega * I`, crosscap normalization, and
`O p^+ / O p^-` charge-tension dictionary. -/
def OrientifoldPlanePackage (data : OrientifoldPlaneData) : Prop :=
  data.p ≤ 9 /\
  data.omegaTimesInvolutionQuotientDefined /\
  data.typeIIBEvenPAndTypeIIAOddPCompatibility /\
  data.opCrosscapStatesDefinedInNsnsAndRrSectors /\
  data.opNormalizationFixedByKleinBottleAndMobiusMatching /\
  data.opPlusMinusFamiliesFromSoSpChoiceIdentified /\
  data.opTensionAndRrChargeRelativeToDpDetermined /\
  data.tDualityMapFromO9ToTwoO8Planes

/-- Source-claim discharge for Section 17.7 orientifold-plane package. -/
def orientifold_plane_package_via_source_claim
    (data : OrientifoldPlaneData)
    (h_source : StringSourceClaim
      AssumptionId.stringOrientifoldPlaneCrosscapChargeDictionary
      (OrientifoldPlanePackage data)) :
    OrientifoldPlanePackage data :=
  h_source.discharge

end PhysicsLogic.StringTheory
