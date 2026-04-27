import PhysicsLogic.StringTheory.SourceClaims
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false


/-- Non-perturbative transseries data for closed-string amplitudes with D-instanton sectors. -/
structure DInstantonTransseriesData where
  stringCoupling : DimensionlessCoupling
  instantonSectorScale : ActionScale
  perturbativeAmplitudeSectorIncluded : SourceClaim
  dInstantonAmplitudeSectorIncluded : SourceClaim
  higherNonperturbativeSectorIncluded : SourceClaim
  moduliSpaceIntegralOverBoundaryConditionsIncluded : SourceClaim
  disconnectedWorldsheetExponentiationRule : SourceClaim
  openStringBoundaryDivergencesRequireNonperturbativePrescription : SourceClaim
  effectiveActionHandledAsFunctional : SourceClaim
  effectiveActionFunctionalAllowsComplexValues : SourceClaim
/-- Section 16.1 package:
non-perturbative D-instanton transseries, moduli-space integration, and
disconnected-worldsheet exponentiation structure. -/
def DInstantonTransseriesPackage (data : DInstantonTransseriesData) : Prop :=
  data.stringCoupling > 0 /\
  data.instantonSectorScale > 0 /\
  data.perturbativeAmplitudeSectorIncluded /\
  data.dInstantonAmplitudeSectorIncluded /\
  data.higherNonperturbativeSectorIncluded /\
  data.moduliSpaceIntegralOverBoundaryConditionsIncluded /\
  data.disconnectedWorldsheetExponentiationRule /\
  data.openStringBoundaryDivergencesRequireNonperturbativePrescription /\
  data.effectiveActionHandledAsFunctional /\
  data.effectiveActionFunctionalAllowsComplexValues

/-- Source-claim discharge definition for Section 16.1 D-instanton transseries/moduli package. -/
def d_instanton_transseries_package_via_source_claim
    (data : DInstantonTransseriesData)
    (h_source : StringSourceClaim
      AssumptionId.stringDinstantonTransseriesAndModuliIntegral
      (DInstantonTransseriesPackage data)) :
    DInstantonTransseriesPackage data :=
  h_source.discharge

/-- Data for the ZZ-instanton sector in `c=1` string theory and its MQM dual match. -/
structure COneZzInstantonData where
  InstantonConfiguration : Type
  selectedConfiguration : InstantonConfiguration
  stringCoupling : DimensionlessCoupling
  alphaPrime : StringSlope
  matrixModelMu : MassScale
  zzInstantonActionFunctional : QFT.PathIntegral.ComplexActionFunctional InstantonConfiguration
  zzActionFromBraneMassRelation : SourceClaim
  matrixModelBounceDictionary : SourceClaim
  leadingOneToNAmplitudeFromDiscOnePointFunctions : SourceClaim
  normalizationMatchedToParticleHoleDualAmplitude : SourceClaim
  nonperturbativeUnitarityDeficitInterpretedAsClosedToNonclosedTransition : SourceClaim
/-- Section 16.2 package:
`c=1` ZZ-instanton action/normalization and dual matrix-model interpretation. -/
def COneZzInstantonPackage (data : COneZzInstantonData) : Prop :=
  data.stringCoupling > 0 /\
  data.alphaPrime > 0 /\
  data.matrixModelMu > 0 /\
  data.zzInstantonActionFunctional.eval data.selectedConfiguration =
    ((1 / (2 * data.stringCoupling) : ℝ) : ℂ) /\
  data.zzActionFromBraneMassRelation /\
  data.matrixModelBounceDictionary /\
  data.leadingOneToNAmplitudeFromDiscOnePointFunctions /\
  data.normalizationMatchedToParticleHoleDualAmplitude /\
  data.nonperturbativeUnitarityDeficitInterpretedAsClosedToNonclosedTransition

/-- Source-claim discharge definition for Section 16.2 `c=1` ZZ-instanton package. -/
def c_one_zz_instanton_package_via_source_claim
    (data : COneZzInstantonData)
    (h_source : StringSourceClaim
      AssumptionId.stringDinstantonCOneZzContributionAndNormalization
      (COneZzInstantonPackage data)) :
    COneZzInstantonPackage data :=
  h_source.discharge

/-- Type-IIB D(-1)-instanton data in axio-dilaton variables. -/
structure TypeIIBDMinusOneInstantonData where
  InstantonConfiguration : Type
  selectedConfiguration : InstantonConfiguration
  tau1 : Real
  tau2 : Real
  axioDilatonField : InstantonConfiguration → ComplexDimensionless
  dMinusOneActionFunctional : QFT.PathIntegral.ComplexActionFunctional InstantonConfiguration
  antiDMinusOneActionFunctional : QFT.PathIntegral.ComplexActionFunctional InstantonConfiguration
  antiInstantonActionUsesConjugateAxioDilaton : SourceClaim
  nmInstantonAction : SourceClaim
  axionShiftBrokenToIntegerSubgroup : SourceClaim
  leadingOneZeroSupermoduliIntegral : SourceClaim
  fourGravitonR4CouplingGetsInstantonCorrections : SourceClaim
/-- Section 16.3 package:
type-IIB D(-1)-instanton/anti-instanton action dictionary and
axio-dilaton-dependent non-perturbative amplitude structure. -/
def TypeIIBDMinusOneInstantonPackage
    (data : TypeIIBDMinusOneInstantonData) : Prop :=
  data.tau2 > 0 /\
  data.axioDilatonField data.selectedConfiguration =
    data.tau1 + data.tau2 * Complex.I /\
  data.dMinusOneActionFunctional.eval data.selectedConfiguration =
    -2 * Real.pi * Complex.I *
      data.axioDilatonField data.selectedConfiguration /\
  data.antiDMinusOneActionFunctional.eval data.selectedConfiguration =
    -2 * Real.pi * Complex.I *
      star (data.axioDilatonField data.selectedConfiguration) /\
  data.antiInstantonActionUsesConjugateAxioDilaton /\
  data.nmInstantonAction /\
  data.axionShiftBrokenToIntegerSubgroup /\
  data.leadingOneZeroSupermoduliIntegral /\
  data.fourGravitonR4CouplingGetsInstantonCorrections

/-- Source-claim discharge definition for Section 16.3 type-IIB D(-1)-instanton package. -/
def type_iib_d_minus_one_instanton_package_via_source_claim
    (data : TypeIIBDMinusOneInstantonData)
    (h_source : StringSourceClaim
      AssumptionId.stringDinstantonTypeIIBAxioDilatonExpansion
      (TypeIIBDMinusOneInstantonPackage data)) :
    TypeIIBDMinusOneInstantonPackage data :=
  h_source.discharge

/-- Open+closed SFT data for D-instanton zero-mode and gauge-volume treatment. -/
structure DInstantonOpenClosedSftZeroModeData (ClosedField OpenField : Type*) where
  coupledBvActionFunctional :
    QFT.PathIntegral.ComplexActionFunctional (ClosedField × OpenField)
  closedEffectiveActionFunctional : QFT.PathIntegral.ComplexActionFunctional ClosedField
  lagrangianSubmanifoldInOpenFieldSpaceChosen : SourceClaim
  openCollectiveModesReparametrizeInstantonModuli : SourceClaim
  openFieldSpaceBackgroundIndependenceMap : SourceClaim
  relaxedSiegelGaugeForZeroWeightModes : SourceClaim
  faddeevPopovGhostIntegralReplacedByGaugeOrbitVolumeFactor : SourceClaim
  wickRotationForWrongSignZeroModesIncluded : SourceClaim
  openTachyonContourChosenByLefschetzOrEquivalentPrescription : SourceClaim
/-- Section 16.4 package:
D-instanton open+closed SFT formulation with zero-mode gauge-fixing repair and
non-Gaussian collective-mode treatment. -/
def DInstantonOpenClosedSftZeroModePackage
    {ClosedField OpenField : Type*}
    (data : DInstantonOpenClosedSftZeroModeData ClosedField OpenField) : Prop :=
  data.lagrangianSubmanifoldInOpenFieldSpaceChosen /\
  data.openCollectiveModesReparametrizeInstantonModuli /\
  data.openFieldSpaceBackgroundIndependenceMap /\
  data.relaxedSiegelGaugeForZeroWeightModes /\
  data.faddeevPopovGhostIntegralReplacedByGaugeOrbitVolumeFactor /\
  data.wickRotationForWrongSignZeroModesIncluded /\
  data.openTachyonContourChosenByLefschetzOrEquivalentPrescription

/-- Source-claim discharge definition for Section 16.4 open+closed SFT zero-mode package for D-instantons. -/
def d_instanton_open_closed_sft_zero_mode_package_via_source_claim
    {ClosedField OpenField : Type*}
    (data : DInstantonOpenClosedSftZeroModeData ClosedField OpenField)
    (h_source : StringSourceClaim
      AssumptionId.stringDinstantonOpenClosedSftZeroModeGaugeFixing
      (DInstantonOpenClosedSftZeroModePackage data)) :
    DInstantonOpenClosedSftZeroModePackage data :=
  h_source.discharge

/-- Normalization-extraction data for single D-instanton amplitudes in bosonic and type-IIB settings. -/
structure DInstantonNormalizationData where
  tau2 : Real
  alphaPrime : StringSlope
  singleInstantonNormalizationScale : Dimless
  bosonicZzNormalizationMatchesDualMatrixModel : SourceClaim
  typeIibZeroModeMeasureFromOpenSftDetermined : SourceClaim
  uOneGaugeAngleNormalizationFixedFromSpectatorBraneCoupling : SourceClaim
  leadingRFourInstantonCoefficientRecovered : SourceClaim
/-- Section 16.5 package:
normalization of D-instanton amplitudes from open-string zero-mode measures and
gauge-volume factors. -/
def DInstantonNormalizationPackage (data : DInstantonNormalizationData) : Prop :=
  data.tau2 > 0 /\
  data.alphaPrime > 0 /\
  data.singleInstantonNormalizationScale > 0 /\
  data.bosonicZzNormalizationMatchesDualMatrixModel /\
  data.typeIibZeroModeMeasureFromOpenSftDetermined /\
  data.uOneGaugeAngleNormalizationFixedFromSpectatorBraneCoupling /\
  data.leadingRFourInstantonCoefficientRecovered

/-- Source-claim discharge definition for Section 16.5 D-instanton normalization package. -/
def d_instanton_normalization_package_via_source_claim
    (data : DInstantonNormalizationData)
    (h_source : StringSourceClaim
      AssumptionId.stringDinstantonNormalizationFromZeroModeMeasure
      (DInstantonNormalizationPackage data)) :
    DInstantonNormalizationPackage data :=
  h_source.discharge

/-- Data for `(k,0)` multi-D-instanton sectors and IKKT matrix-integral reduction. -/
structure MultipleDInstantonIkktData where
  instantonNumber : Nat
  tau2 : Real
  ikktMatrixIntegralValue : Real
  multiInstantonNormalizationScale : Dimless
  chanPatonKToFourFactorIncluded : SourceClaim
  zeroModeMeasurePromotedToUKMatrices : SourceClaim
  matrixModelActionFromTenDimensionalSymReduction : SourceClaim
  ikktLocalizationDivisorSumFormula : SourceClaim
  leadingRFourCoefficientScalesWithSqrtKTimesZk : SourceClaim
/-- Section 16.6 package:
multiple D-instantons with `U(k)` zero modes and IKKT matrix-integral
normalization of the leading four-supergraviton correction. -/
def MultipleDInstantonIkktPackage (data : MultipleDInstantonIkktData) : Prop :=
  data.instantonNumber > 0 /\
  data.tau2 > 0 /\
  data.ikktMatrixIntegralValue > 0 /\
  data.multiInstantonNormalizationScale > 0 /\
  data.chanPatonKToFourFactorIncluded /\
  data.zeroModeMeasurePromotedToUKMatrices /\
  data.matrixModelActionFromTenDimensionalSymReduction /\
  data.ikktLocalizationDivisorSumFormula /\
  data.leadingRFourCoefficientScalesWithSqrtKTimesZk

/-- Source-claim discharge definition for Section 16.6 multiple D-instanton IKKT package. -/
def multiple_d_instanton_ikkt_package_via_source_claim
    (data : MultipleDInstantonIkktData)
    (h_source : StringSourceClaim
      AssumptionId.stringDinstantonMultipleIkktIntegralScaling
      (MultipleDInstantonIkktPackage data)) :
    MultipleDInstantonIkktPackage data :=
  h_source.discharge

end PhysicsLogic.StringTheory
