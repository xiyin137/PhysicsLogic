import PhysicsLogic.Assumptions
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false


/-- Unoriented-string worldsheet parity and spectrum-projection data. -/
structure UnorientedWorldsheetParityData where
  orientationReversingDiffeomorphismsGauged : Prop
  worldsheetParityOmegaDefinedOnCylinderAndPlane : Prop
  physicalStatesProjectedToOmegaInvariantSubspace : Prop
  nsnsBFieldProjectedOutByParity : Prop
  eulerCharacteristicWithCrosscaps : SourceClaim
  unorientedSurfaceDescribedByOrientedDoubleCover : Prop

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

/-- Assumed Section 17.1 unoriented-worldsheet parity package. -/
theorem unoriented_worldsheet_parity_package
    (data : UnorientedWorldsheetParityData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringTypeIUnorientedWorldsheetParityProjection
      (UnorientedWorldsheetParityPackage data)) :
    UnorientedWorldsheetParityPackage data := by
  exact h_phys.proof

/-- Bosonic crosscap-state and Klein-bottle modular-crossing data. -/
structure CrosscapStateBosonicData where
  alphaPrime : StringSlope
  crosscapBoundaryIdentificationImposed : Prop
  oscillatorGluingConditionsSolved : Prop
  explicitCrosscapStateExponentialForm : SourceClaim
  kleinBottleCrossChannelRelation : SourceClaim
  crosscapNormalizationMagnitudeDetermined : Prop
  mobiusComparisonFixesSignChoice : Prop
  crosscapSourcesMasslessTadpoleWithoutBraneCancellation : Prop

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

/-- Assumed Section 17.2 crosscap-state package. -/
theorem crosscap_state_bosonic_package
    (data : CrosscapStateBosonicData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringTypeICrosscapStateAndKleinBottleDuality
      (CrosscapStateBosonicPackage data)) :
    CrosscapStateBosonicPackage data := by
  exact h_phys.proof

/-- Type-I open/closed `Omega`-projection data from type-IIB parent theory. -/
structure TypeIClosedOpenProjectionData where
  startedFromTypeIIBWithParityInvariantGso : Prop
  omegaActionOnMatterGhostSuperghostSpecified : Prop
  omegaSquaredMatchesFParityInClosedSector : Prop
  rrProjectionRetainsOnlyTwoFormPotential : Prop
  openStripOmegaActionAndDoublingTrick : SourceClaim
  chanPatonOmegaActionUsesCMatrixConstraint : Prop
  openMasslessGaugeBosonsFormSoOrSpAlgebra : Prop
  typeIConsistencySelectsSo32Candidate : Prop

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

/-- Assumed Section 17.3 type-I open/closed projection package. -/
theorem type_i_closed_open_projection_package
    (data : TypeIClosedOpenProjectionData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringTypeIClosedOpenOmegaProjectionSpectrum
      (TypeIClosedOpenProjectionPackage data)) :
    TypeIClosedOpenProjectionPackage data := by
  exact h_phys.proof

/-- Type-I tadpole-cancellation data with crosscap and D9 boundary states. -/
structure TypeITadpoleCancellationData where
  d9BraneCount : Nat
  crosscapStateBuiltInNsnsAndRrSectors : Prop
  kleinBottleCrossChannelNormalizationsComputed : Prop
  mobiusComparisonWithD9BoundaryStatePerformed : Prop
  nsnsTadpoleCancellationVerified : Prop
  rrTadpoleCancellationVerified : Prop
  soTypeChanPatonSelectionRequired : Prop
  orientifoldInterpretedAsClosedStringSource : Prop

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

/-- Assumed Section 17.4 type-I tadpole-cancellation package. -/
theorem type_i_tadpole_cancellation_package
    (data : TypeITadpoleCancellationData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringTypeITadpoleCancellationSO32
      (TypeITadpoleCancellationPackage data)) :
    TypeITadpoleCancellationPackage data := by
  exact h_phys.proof

/-- Type-I amplitude normalization data on oriented+unoriented open+closed supermoduli. -/
structure TypeIAmplitudeNormalizationData where
  orientedAndUnorientedWorldsheetClassesIncluded : Prop
  pcoAndSpinStructureFiberBundleIntegration : SourceClaim
  unitarityFixesEulerCharacteristicNormalization : Prop
  omegaInvariantIntermediateStateFactorization : SourceClaim
  openPropagatorNormalizationConstraintApplied : Prop
  omegaInvariantOpenClosedSftExtensionWithCrosscapsAvailable : Prop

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

/-- Assumed Section 17.5 type-I amplitude normalization package. -/
theorem type_i_amplitude_normalization_package
    (data : TypeIAmplitudeNormalizationData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringTypeIAmplitudeNormalizationUnorientedOpenClosed
      (TypeIAmplitudeNormalizationPackage data)) :
    TypeIAmplitudeNormalizationPackage data := by
  exact h_phys.proof

/-- Type-I one-loop vacuum-topology and cancellation data. -/
structure TypeIVacuumAmplitudeData where
  torusKleinBottleCylinderMobiusTopologiesIncluded : Prop
  closedOneLoopOmegaInvariantInterpretation : SourceClaim
  openOneLoopOmegaInvariantInterpretation : SourceClaim
  uvDivergenceAsMasslessClosedExchangeIdentified : Prop
  tadpoleCancellationRemovesMasslessExchangeDivergences : Prop
  supersymmetryImpliesTotalVacuumAmplitudeVanishing : Prop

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

/-- Assumed Section 17.5.1 type-I vacuum amplitude package. -/
theorem type_i_vacuum_amplitude_package
    (data : TypeIVacuumAmplitudeData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringTypeIVacuumAmplitudeTopologyAndCancellation
      (TypeIVacuumAmplitudePackage data)) :
    TypeIVacuumAmplitudePackage data := by
  exact h_phys.proof

/-- Type-I spacetime effective-action data with gauge/gravity couplings. -/
structure TypeIEffectiveActionData (FieldConfig : Type*) where
  stringCoupling : DimensionlessCoupling
  alphaPrime : StringSlope
  gravitationalCoupling : CouplingScale
  yangMillsCouplingSq : CouplingScale
  effectiveActionFunctional : QFT.PathIntegral.ComplexActionFunctional FieldConfig
  sphereAndDiscDilatonWeightsIncluded : Prop
  gravityAndGaugeCouplingsMatchedToThreePointAmplitudes : Prop
  rrChernSimonsCouplingsToGaugeFieldsIncluded : Prop
  greenSchwarzAnomalyCouplingsPresent : Prop
  actionInterpretedAsFunctionalNotScalarObservable : Prop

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

/-- Assumed Section 17.5.2 type-I effective-action package. -/
theorem type_i_effective_action_package
    {FieldConfig : Type*}
    (data : TypeIEffectiveActionData FieldConfig)
    (h_phys : PhysicsAssumption
      AssumptionId.stringTypeIEffectiveActionGaugeGravityCouplings
      (TypeIEffectiveActionPackage data)) :
    TypeIEffectiveActionPackage data := by
  exact h_phys.proof

/-- Type-I BPS D1/D5 brane-spectrum and Chan-Paton-projection data. -/
structure TypeIBpsD1D5Data where
  d1AndD5AllowedByOmegaConsistencyCondition : Prop
  d1ChanPatonProjectionUsesSymmetricMatrix : Prop
  d5ChanPatonProjectionUsesAntisymmetricMatrix : Prop
  d1MasslessWorldvolumeModesAndChiralRamondSpectrumIdentified : Prop
  d1d9SectorHasChiralMasslessFermionsInSo32Vector : Prop
  d5d5SectorCarriesSpGaugeMultipletData : Prop
  d5d9SectorCarriesSixDimensionalHypermultipletData : Prop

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

/-- Assumed Section 17.6.1 type-I BPS D1/D5 package. -/
theorem type_i_bps_d1_d5_package
    (data : TypeIBpsD1D5Data)
    (h_phys : PhysicsAssumption
      AssumptionId.stringTypeIBpsD1D5BraneSpectrum
      (TypeIBpsD1D5Package data)) :
    TypeIBpsD1D5Package data := by
  exact h_phys.proof

/-- Type-I non-BPS D0-brane projection/stability data. -/
structure TypeINonBpsD0Data where
  constructedFromTypeIibNonBpsBoundaryCondition : Prop
  omegaProjectionRemovesOpenStringTachyon : Prop
  bosonicCollectiveCoordinateModesRetained : Prop
  ramondGoldstinoModesPartiallyRetained : Prop
  d0d9MasslessFermionCount : Nat
  residualZTwoGaugeSymmetryRetained : Prop
  classicallyStableAfterProjection : Prop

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

/-- Assumed Section 17.6.2 type-I non-BPS D0 package. -/
theorem type_i_non_bps_d0_package
    (data : TypeINonBpsD0Data)
    (h_phys : PhysicsAssumption
      AssumptionId.stringTypeINonBpsD0StabilityAndFermions
      (TypeINonBpsD0Package data)) :
    TypeINonBpsD0Package data := by
  exact h_phys.proof

/-- Orientifold-plane crosscap/charge dictionary data. -/
structure OrientifoldPlaneData where
  p : Nat
  omegaTimesInvolutionQuotientDefined : Prop
  typeIIBEvenPAndTypeIIAOddPCompatibility : SourceClaim
  opCrosscapStatesDefinedInNsnsAndRrSectors : Prop
  opNormalizationFixedByKleinBottleAndMobiusMatching : Prop
  opPlusMinusFamiliesFromSoSpChoiceIdentified : Prop
  opTensionAndRrChargeRelativeToDpDetermined : Prop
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

/-- Assumed Section 17.7 orientifold-plane package. -/
theorem orientifold_plane_package
    (data : OrientifoldPlaneData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringOrientifoldPlaneCrosscapChargeDictionary
      (OrientifoldPlanePackage data)) :
    OrientifoldPlanePackage data := by
  exact h_phys.proof

end PhysicsLogic.StringTheory
