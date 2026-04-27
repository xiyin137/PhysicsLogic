import PhysicsLogic.StringTheory.SourceClaims
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.StringTheory

set_option autoImplicit false


/-- Open+closed perturbative bosonic-string data in the presence of D-brane boundaries. -/
structure OpenClosedBosonicPerturbationData where
  alphaPrime : StringSlope
  openStringNormalizationKo : ScalingDimension
  representativeAmplitude : ComplexAmplitude
  representativeReducedAmplitude : ComplexAmplitude
  moduliIntegralAmplitudeFunctionalComplex : SourceClaim
  openClosedAmplitudeHasGenusBoundaryExpansion : SourceClaim
  moduliDimensionRuleApplied : SourceClaim
  boundaryOrientationConventionFixed : SourceClaim
  bpzStripConjugationDefined : SourceClaim
  openPlumbingFixtureMap : SourceClaim
  openChannelFactorizationPoleMatching : SourceClaim
  momentumDeltaFactorSeparated : SourceClaim
/-- Section 13.1 package:
open+closed amplitudes as moduli-space integrals with boundary orientation,
open-channel factorization, and normalization recursion constraints. -/
def OpenClosedBosonicPerturbationPackage
    (data : OpenClosedBosonicPerturbationData) : Prop :=
  data.alphaPrime > 0 /\
  data.openStringNormalizationKo = -(1 / data.alphaPrime) /\
  data.moduliIntegralAmplitudeFunctionalComplex /\
  data.openClosedAmplitudeHasGenusBoundaryExpansion /\
  data.moduliDimensionRuleApplied /\
  data.boundaryOrientationConventionFixed /\
  data.bpzStripConjugationDefined /\
  data.openPlumbingFixtureMap /\
  data.openChannelFactorizationPoleMatching /\
  data.momentumDeltaFactorSeparated

/-- Source-claim discharge definition for Section 13.1 open+closed perturbation package. -/
def open_closed_bosonic_perturbation_package_via_source_claim
    (data : OpenClosedBosonicPerturbationData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsBosonicOpenClosedPerturbation
      (OpenClosedBosonicPerturbationPackage data)) :
    OpenClosedBosonicPerturbationPackage data :=
  h_source.discharge

/-- Disc-level open-string tachyon amplitude data on a D-brane. -/
structure DiscOpenTachyonAmplitudeData where
  alphaPrime : StringSlope
  openCoupling : DimensionlessCoupling
  reducedThreeTachyonAmplitude : ScalingDimension
  discGhostMatterNormalizationFixed : SourceClaim
  tachyonCubicEffectiveInteractionMatchesThreePoint : SourceClaim
  fourTachyonVenezianoChannelDecomposition : SourceClaim
  tachyonCondensationInterpretationRetained : SourceClaim
/-- Section 13.2 disc-amplitude package:
3-point tachyon coupling and 4-point Veneziano channel structure on the disc. -/
def DiscOpenTachyonAmplitudePackage (data : DiscOpenTachyonAmplitudeData) : Prop :=
  data.alphaPrime > 0 /\
  data.reducedThreeTachyonAmplitude = -(2 * data.openCoupling / data.alphaPrime) /\
  data.discGhostMatterNormalizationFixed /\
  data.tachyonCubicEffectiveInteractionMatchesThreePoint /\
  data.fourTachyonVenezianoChannelDecomposition /\
  data.tachyonCondensationInterpretationRetained

/-- Source-claim discharge definition for Section 13.2 disc tachyon-amplitude package. -/
def disc_open_tachyon_amplitude_package_via_source_claim
    (data : DiscOpenTachyonAmplitudeData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsBosonicDiscTachyonAmplitudes
      (DiscOpenTachyonAmplitudePackage data)) :
    DiscOpenTachyonAmplitudePackage data :=
  h_source.discharge

/-- Chan-Paton and gauge-structure data from disc amplitudes. -/
structure DiscChanPatonGaugeData where
  stackSize : Nat
  chanPatonFactorization : SourceClaim
  threeTachyonAmplitudeHasTraceOrdering : SourceClaim
  gaugeBosonTwoTachyonAmplitudeCommutatorStructure : SourceClaim
  nonAbelianCovariantDerivativeInEffectiveAction : SourceClaim
  adjointTachyonRepresentation : SourceClaim

/-- Section 13.2 Chan-Paton package:
disc amplitudes on coincident D-branes produce nonabelian trace/commutator
structures and adjoint tachyon couplings. -/
def DiscChanPatonGaugePackage (data : DiscChanPatonGaugeData) : Prop :=
  data.stackSize > 0 /\
  data.chanPatonFactorization /\
  data.threeTachyonAmplitudeHasTraceOrdering /\
  data.gaugeBosonTwoTachyonAmplitudeCommutatorStructure /\
  data.nonAbelianCovariantDerivativeInEffectiveAction /\
  data.adjointTachyonRepresentation

/-- Source-claim discharge definition for Section 13.2 Chan-Paton/gauge package. -/
def disc_chan_paton_gauge_package_via_source_claim
    (data : DiscChanPatonGaugeData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsBosonicDiscChanPatonGaugeStructure
      (DiscChanPatonGaugePackage data)) :
    DiscChanPatonGaugePackage data :=
  h_source.discharge

/-- Cylinder-amplitude data for bosonic D-brane dynamics. -/
structure CylinderBosonicDbraneAmplitudeData where
  cylinderOpenTraceRepresentation : SourceClaim
  cylinderClosedBoundaryStateRepresentation : SourceClaim
  openClosedChannelModularCrossing : SourceClaim
  twoBoundaryInteractionPotentialInterpretation : SourceClaim
  tachyonExchangeIrDivergenceIdentified : SourceClaim
  masslessClosedExchangeTermExtracted : SourceClaim
  masslessClosedExchangeMultiplicity : Nat

/-- Section 13.3 package:
cylinder amplitudes in open and closed channels with modular duality and
massless-exchange extraction. -/
def CylinderBosonicDbraneAmplitudePackage
    (data : CylinderBosonicDbraneAmplitudeData) : Prop :=
  data.cylinderOpenTraceRepresentation /\
  data.cylinderClosedBoundaryStateRepresentation /\
  data.openClosedChannelModularCrossing /\
  data.twoBoundaryInteractionPotentialInterpretation /\
  data.tachyonExchangeIrDivergenceIdentified /\
  data.masslessClosedExchangeTermExtracted /\
  data.masslessClosedExchangeMultiplicity = 24

/-- Source-claim discharge definition for Section 13.3 cylinder-amplitude package. -/
def cylinder_bosonic_dbrane_amplitude_package_via_source_claim
    (data : CylinderBosonicDbraneAmplitudeData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsBosonicCylinderOpenClosedDuality
      (CylinderBosonicDbraneAmplitudePackage data)) :
    CylinderBosonicDbraneAmplitudePackage data :=
  h_source.discharge

/-- Nambu-Goto and tension-matching data for bosonic D-branes. -/
structure DbraneNambuGotoTensionData where
  alphaPrime : StringSlope
  openCoupling : DimensionlessCoupling
  braneTension : TensionScale
  worldvolumeReparameterizationGaugeRedundancy : SourceClaim
  inducedMetricFromEmbeddingFields : SourceClaim
  staticGaugeExpansionToQuarticDerivativeOrder : SourceClaim
  masslessNgBosonsMatchedToOpenStringModes : SourceClaim
  tensionMatchedFromLowEnergyDiscAmplitude : SourceClaim
/-- Section 13.4 package:
Nambu-Goto worldvolume dynamics and low-energy matching of D-brane tension to
open-string coupling data. -/
def DbraneNambuGotoTensionPackage
    (data : DbraneNambuGotoTensionData) : Prop :=
  data.alphaPrime > 0 /\
  data.openCoupling ≠ 0 /\
  data.braneTension =
    1 / (2 * (Real.pi ^ (2 : Nat)) * data.alphaPrime * data.openCoupling ^ (2 : Nat)) /\
  data.worldvolumeReparameterizationGaugeRedundancy /\
  data.inducedMetricFromEmbeddingFields /\
  data.staticGaugeExpansionToQuarticDerivativeOrder /\
  data.masslessNgBosonsMatchedToOpenStringModes /\
  data.tensionMatchedFromLowEnergyDiscAmplitude

/-- Source-claim discharge definition for Section 13.4 Nambu-Goto/tension package. -/
def dbrane_nambu_goto_tension_package_via_source_claim
    (data : DbraneNambuGotoTensionData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsBosonicNambuGotoTensionMatching
      (DbraneNambuGotoTensionPackage data)) :
    DbraneNambuGotoTensionPackage data :=
  h_source.discharge

/-- Dilaton and T-duality data for bosonic D-brane effective actions. -/
structure DbraneDilatonTDualityData where
  alphaPrime : StringSlope
  compactRadius : LengthScale
  dualRadius : LengthScale
  stringCoupling : DimensionlessCoupling
  dualStringCoupling : DimensionlessCoupling
  dilatonExponentialPrefactorInAction : SourceClaim
  leftRightReflectionInDualCoordinate : SourceClaim
  tensionDimensionalReductionRelation : SourceClaim
  energyDensityMatchUnderTDuality : SourceClaim
/-- Section 13.4.1 package:
dilaton prefactor and T-duality relations for radius/coupling and tension
consistency across Dp <-> D(p-1) descriptions. -/
def DbraneDilatonTDualityPackage (data : DbraneDilatonTDualityData) : Prop :=
  data.alphaPrime > 0 /\
  data.compactRadius > 0 /\
  data.dualRadius = data.alphaPrime / data.compactRadius /\
  data.dualStringCoupling = Real.sqrt data.alphaPrime / data.compactRadius * data.stringCoupling /\
  data.dilatonExponentialPrefactorInAction /\
  data.leftRightReflectionInDualCoordinate /\
  data.tensionDimensionalReductionRelation /\
  data.energyDensityMatchUnderTDuality

/-- Source-claim discharge definition for Section 13.4.1 dilaton/T-duality package. -/
def dbrane_dilaton_t_duality_package_via_source_claim
    (data : DbraneDilatonTDualityData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsBosonicDilatonTDualityRelations
      (DbraneDilatonTDualityPackage data)) :
    DbraneDilatonTDualityPackage data :=
  h_source.discharge

/-- Gauge-field and Born-Infeld data for bosonic D-branes. -/
structure DbraneBornInfeldGaugeData where
  worldsheetBoundaryCouplingIncludesBandA : SourceClaim
  bFieldGaugeVariationCompensatedByWorldvolumeGaugeShift : SourceClaim
  gaugeInvariantCombinationBplusTwoPiAlphaPrimeF : SourceClaim
  tDualityDerivationOfFieldStrengthDependence : SourceClaim
  bornInfeldSqrtDetStructureForSlowlyVaryingFields : SourceClaim
  dbiActionIncludesDilatonAndPullbackBField : SourceClaim
/-- Section 13.4.2 package:
gauge invariance and T-duality determine the DBI dependence on
`G + B + 2 pi alpha' F` (up to derivative corrections). -/
def DbraneBornInfeldGaugePackage (data : DbraneBornInfeldGaugeData) : Prop :=
  data.worldsheetBoundaryCouplingIncludesBandA /\
  data.bFieldGaugeVariationCompensatedByWorldvolumeGaugeShift /\
  data.gaugeInvariantCombinationBplusTwoPiAlphaPrimeF /\
  data.tDualityDerivationOfFieldStrengthDependence /\
  data.bornInfeldSqrtDetStructureForSlowlyVaryingFields /\
  data.dbiActionIncludesDilatonAndPullbackBField

/-- Source-claim discharge definition for Section 13.4.2 Born-Infeld/gauge package. -/
def dbrane_born_infeld_gauge_package_via_source_claim
    (data : DbraneBornInfeldGaugeData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsBosonicBornInfeldGaugeInvariance
      (DbraneBornInfeldGaugePackage data)) :
    DbraneBornInfeldGaugePackage data :=
  h_source.discharge

/-- Graviton/dilaton-exchange data for separated parallel bosonic D-branes. -/
structure DbraneGravitonDilatonExchangeData where
  alphaPrime : StringSlope
  kappa : CouplingScale
  braneTension : TensionScale
  einsteinFrameRescaling : SourceClaim
  linearizedBraneCouplingsExtracted : SourceClaim
  deDonderGaugeFixing : SourceClaim
  gravitonAndDilatonPropagators : SourceClaim
  masslessExchangeMatchesCylinderConstantTerm : SourceClaim
  kappaTensionNormalizationConsistencyChecked : SourceClaim
/-- Section 13.5 package:
effective-theory graviton/dilaton exchange between D-branes matches the
massless term in the cylinder-channel expansion and reproduces tension/coupling
consistency relations. -/
def DbraneGravitonDilatonExchangePackage
    (data : DbraneGravitonDilatonExchangeData) : Prop :=
  data.alphaPrime > 0 /\
  data.kappa ≠ 0 /\
  data.braneTension > 0 /\
  data.einsteinFrameRescaling /\
  data.linearizedBraneCouplingsExtracted /\
  data.deDonderGaugeFixing /\
  data.gravitonAndDilatonPropagators /\
  data.masslessExchangeMatchesCylinderConstantTerm /\
  data.kappaTensionNormalizationConsistencyChecked

/-- Source-claim discharge definition for Section 13.5 graviton/dilaton exchange package. -/
def dbrane_graviton_dilaton_exchange_package_via_source_claim
    (data : DbraneGravitonDilatonExchangeData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsBosonicGravitonDilatonExchange
      (DbraneGravitonDilatonExchangePackage data)) :
    DbraneGravitonDilatonExchangePackage data :=
  h_source.discharge

/-- `c=1` ZZ-brane and rolling-tachyon data. -/
structure COneZzRollingTachyonData where
  alphaPrime : StringSlope
  stringCoupling : DimensionlessCoupling
  zzBraneMass : InvariantMass
  zzBoundaryStateFromCylinderCrossing : SourceClaim
  zzOpenSpectrumContainsTachyon : SourceClaim
  zzMassMatchesMqmFermionThreshold : SourceClaim
  rollingTachyonBoundaryDeformationExactlyMarginal : SourceClaim
  rollingTachyonEnergyExpansionControlled : SourceClaim
/-- Section 13.6.1 package:
ZZ-brane boundary-state normalization, open-string tachyon instability, and
rolling-tachyon marginal deformation with MQM interpretation. -/
def COneZzRollingTachyonPackage (data : COneZzRollingTachyonData) : Prop :=
  data.alphaPrime > 0 /\
  data.stringCoupling > 0 /\
  data.zzBraneMass =
    1 / (4 * Real.pi * Real.sqrt data.alphaPrime * data.stringCoupling) /\
  data.zzBoundaryStateFromCylinderCrossing /\
  data.zzOpenSpectrumContainsTachyon /\
  data.zzMassMatchesMqmFermionThreshold /\
  data.rollingTachyonBoundaryDeformationExactlyMarginal /\
  data.rollingTachyonEnergyExpansionControlled

/-- Source-claim discharge definition for Section 13.6.1 ZZ/rolling-tachyon package. -/
def cone_zz_rolling_tachyon_package_via_source_claim
    (data : COneZzRollingTachyonData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsBosonicCOneZzRollingTachyon
      (COneZzRollingTachyonPackage data)) :
    COneZzRollingTachyonPackage data :=
  h_source.discharge

/-- `c=1` FZZT-brane and long-string data. -/
structure COneFzztLongStringData where
  alphaPrime : StringSlope
  sParameter : Real
  zzFzztOpenStringEnergy : Energy
  fzztBoundaryWavefunctionFromCylinderCrossing : SourceClaim
  fzztUnitaryRangeConstraint : SourceClaim
  fzztStableRangeWithoutRelevantBoundaryDeformation : SourceClaim
  longStringDoubleScalingLimit : SourceClaim
  longStringRenormalizedEnergyFinite : SourceClaim
  adjointMqmDualityForLongStringScattering : SourceClaim
/-- Section 13.6.2 package:
FZZT boundary data, stability range, ZZ-FZZT stretched-string energy relation,
and long-string dual MQM interpretation. -/
def COneFzztLongStringPackage (data : COneFzztLongStringData) : Prop :=
  data.alphaPrime > 0 /\
  data.sParameter >= 0 /\
  data.zzFzztOpenStringEnergy = data.sParameter / Real.sqrt data.alphaPrime /\
  data.fzztBoundaryWavefunctionFromCylinderCrossing /\
  data.fzztUnitaryRangeConstraint /\
  data.fzztStableRangeWithoutRelevantBoundaryDeformation /\
  data.longStringDoubleScalingLimit /\
  data.longStringRenormalizedEnergyFinite /\
  data.adjointMqmDualityForLongStringScattering

/-- Source-claim discharge definition for Section 13.6.2 FZZT/long-string package. -/
def cone_fzzt_long_string_package_via_source_claim
    (data : COneFzztLongStringData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneDynamicsBosonicCOneFzztLongStrings
      (COneFzztLongStringPackage data)) :
    COneFzztLongStringPackage data :=
  h_source.discharge

end PhysicsLogic.StringTheory
