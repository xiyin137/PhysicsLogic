import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PhysicsLogic.Framework.ForwardAmplitudePositivity
import PhysicsLogic.Framework.RGEndpointMonotonicity

/-!
# Formal Logic of the Komargodski-Schwimmer 2011 a-Theorem

This module parses the logical structure of the original arXiv v1 paper.
Effective-action calculations, analyticity, dispersion relations, and optical
theorem positivity remain explicit hypotheses with exact logical outputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KomargodskiSchwimmer2011

open PhysicsLogic.Framework

universe u v

inductive FixedPoint where
  | ultraviolet
  | infrared
deriving DecidableEq, Repr

inductive AnomalyKind where
  | eulerA
  | weylC
deriving DecidableEq, Repr

inductive FlowOrigin where
  | moduliSpace
  | relevantDeformation
  | freeMassiveScalar
deriving DecidableEq, Repr

/-- The two constructions contrasted in the paper's Cardy discussion. -/
inductive ScaleQuantityMethod where
  | localEffectiveAction
  | globalSphereTraceIntegral
deriving DecidableEq, Repr

inductive Description where
  | originalMatterFlow
  | compensatedMatterTheory
  | dilatonSpectator
  | ultravioletCFTWithDilaton
  | infraredCFTWithDilaton
deriving DecidableEq, Repr

/-- Sources of the normalized four-dilaton `s^2` coefficient. -/
inductive FourDerivativeSource where
  | invariantTerms
  | eulerAnomaly
  | weylAnomaly
  | schemeContactTerm
deriving DecidableEq, Repr

/-- Typed token for the general-flow dilaton positivity derivation. -/
inductive KomargodskiSchwimmerForwardAmplitudePositivityDerivation where
  | compensatorAnomalyMatchingDilatonDispersionAndOpticalTheorem
deriving DecidableEq, Repr

/-- Typed token for the full four-dimensional RG endpoint derivation. -/
inductive KomargodskiSchwimmerRGEndpointDerivation where
  | compensatorDilatonDispersionAndRunningTail
deriving DecidableEq, Repr

/--
Numerical and functional data displayed in Appendix B for the compensated free
massive scalar. The structure stores no claim that the loop calculation is
correct.
-/
structure FreeScalarOneLoopData where
  mass : Real
  compensatedMassSquared : Real → Real
  fluctuationSource : Real → Real
  twoSourceP4IntegralCoefficient : Real
  jBoxSquaredCoefficient : Real
  fourDerivativeEffectiveCoefficient : Real
  branchCutThreshold : Real

noncomputable def freeScalarEulerAnomaly : Real :=
  1 / (5760 * Real.pi ^ 2)

noncomputable def freeScalarFourDerivativeCoefficient : Real :=
  1 / (2880 * Real.pi ^ 2)

theorem free_scalar_euler_anomaly_positive :
    0 < freeScalarEulerAnomaly := by
  unfold freeScalarEulerAnomaly
  positivity

theorem free_scalar_four_derivative_coefficient_matches_anomaly :
    freeScalarFourDerivativeCoefficient =
      2 * freeScalarEulerAnomaly := by
  unfold freeScalarFourDerivativeCoefficient freeScalarEulerAnomaly
  field_simp [Real.pi_ne_zero]
  ring

/-- Source sections 2-3: a nontrivial Weyl rescaling preserves the
compensated metric while only the Euler anomaly survives on shell. -/
structure WeylCompensatorAnomalyReadout where
  weylScaleFactorValue : Real
  originalMetricScaleValue : Real
  transformedMetricScaleValue : Real
  originalDilatonValue : Real
  transformedDilatonValue : Real
  originalCompensatorValue : Real
  transformedCompensatorValue : Real
  ultravioletEulerAnomalyValue : Real
  infraredEulerAnomalyValue : Real
  ultravioletWeylAnomalyValue : Real
  infraredWeylAnomalyValue : Real
  invariantOnShellContributionValue : Real
  eulerContributionValue : Real
  weylContributionValue : Real
  schemeContactContributionValue : Real
  decayConstantValue : Real
  mandelstamSValue : Real
  mandelstamTValue : Real
  mandelstamUValue : Real
  fourDilatonAmplitudeValue : Real
  forwardAmplitudeValue : Real

namespace WeylCompensatorAnomalyReadout

def RetainsPrintedWeylCompensationAndEulerForwardAmplitude
    (readout : WeylCompensatorAnomalyReadout) : Prop :=
  0 < readout.weylScaleFactorValue /\
    0 < readout.originalMetricScaleValue /\
      readout.transformedMetricScaleValue =
          readout.weylScaleFactorValue ^ 2 *
            readout.originalMetricScaleValue /\
        readout.transformedDilatonValue =
            readout.originalDilatonValue +
              Real.log readout.weylScaleFactorValue /\
          readout.originalCompensatorValue =
              Real.exp (-readout.originalDilatonValue) /\
            readout.transformedCompensatorValue =
                Real.exp (-readout.transformedDilatonValue) /\
              readout.transformedCompensatorValue ^ 2 *
                  readout.transformedMetricScaleValue =
                readout.originalCompensatorValue ^ 2 *
                  readout.originalMetricScaleValue /\
                readout.invariantOnShellContributionValue = 0 /\
                  readout.eulerContributionValue =
                      readout.ultravioletEulerAnomalyValue -
                        readout.infraredEulerAnomalyValue /\
                    readout.weylContributionValue = 0 /\
                      readout.schemeContactContributionValue = 0 /\
                        0 < readout.decayConstantValue /\
                          readout.mandelstamSValue + readout.mandelstamTValue +
                              readout.mandelstamUValue = 0 /\
                            readout.fourDilatonAmplitudeValue =
                                readout.eulerContributionValue *
                                  (readout.mandelstamSValue ^ 2 +
                                    readout.mandelstamTValue ^ 2 +
                                    readout.mandelstamUValue ^ 2) /
                                      readout.decayConstantValue ^ 4 /\
                              readout.forwardAmplitudeValue =
                                2 * readout.eulerContributionValue *
                                  readout.mandelstamSValue ^ 2 /
                                    readout.decayConstantValue ^ 4

noncomputable def physicalEulerAnomalyDilatonScattering :
    WeylCompensatorAnomalyReadout where
  weylScaleFactorValue := 2
  originalMetricScaleValue := 1
  transformedMetricScaleValue := 4
  originalDilatonValue := 0
  transformedDilatonValue := Real.log 2
  originalCompensatorValue := 1
  transformedCompensatorValue := 1 / 2
  ultravioletEulerAnomalyValue := 3
  infraredEulerAnomalyValue := 1
  ultravioletWeylAnomalyValue := 5
  infraredWeylAnomalyValue := 7
  invariantOnShellContributionValue := 0
  eulerContributionValue := 2
  weylContributionValue := 0
  schemeContactContributionValue := 0
  decayConstantValue := 2
  mandelstamSValue := 1
  mandelstamTValue := 0
  mandelstamUValue := -1
  fourDilatonAmplitudeValue := 1 / 4
  forwardAmplitudeValue := 1 / 4

theorem original_weyl_compensation_selects_only_the_euler_anomaly :
    (physicalEulerAnomalyDilatonScattering
      |>.RetainsPrintedWeylCompensationAndEulerForwardAmplitude) /\
      physicalEulerAnomalyDilatonScattering.ultravioletWeylAnomalyValue ≠
        physicalEulerAnomalyDilatonScattering.infraredWeylAnomalyValue := by
  have exponentialLog : Real.exp (Real.log (2 : Real)) = 2 :=
    Real.exp_log (by norm_num)
  norm_num [RetainsPrintedWeylCompensationAndEulerForwardAmplitude,
    physicalEulerAnomalyDilatonScattering, Real.exp_neg, exponentialLog]
  change (2 : Real) = 2
  rfl

end WeylCompensatorAnomalyReadout

/-- Source section 4: recovering the explicitly deformed matter flow requires
unit compensator expectation, a weak spectator hierarchy, and an independently
tuned physical vacuum energy. -/
structure CompensatorSpectatorHierarchyReadout where
  selectedRelevantMassValue : Real
  compensatorVacuumExpectationValue : Real
  compensatedMassAtVacuumValue : Real
  dilatonDecayConstantValue : Real
  selectedMomentumSquaredValue : Real
  ultravioletCutoffSquaredValue : Real
  bareVacuumEnergyValue : Real
  inducedVacuumEnergyValue : Real
  tunedPhysicalVacuumEnergyValue : Real
  uncompensatedOperatorialAnomalyValue : Real
  compensatedOperatorialAnomalyValue : Real

namespace CompensatorSpectatorHierarchyReadout

def RetainsPrintedCompensatorRecoveryHierarchyAndVacuumTuning
    (readout : CompensatorSpectatorHierarchyReadout) : Prop :=
  0 < readout.selectedRelevantMassValue /\
    readout.compensatorVacuumExpectationValue = 1 /\
      readout.compensatedMassAtVacuumValue =
          readout.selectedRelevantMassValue *
            readout.compensatorVacuumExpectationValue /\
        readout.selectedRelevantMassValue ^ 2 <
            readout.selectedMomentumSquaredValue /\
          readout.selectedMomentumSquaredValue <
              readout.ultravioletCutoffSquaredValue /\
            10 * readout.selectedRelevantMassValue <
                readout.dilatonDecayConstantValue /\
              readout.tunedPhysicalVacuumEnergyValue =
                  readout.bareVacuumEnergyValue +
                    readout.inducedVacuumEnergyValue /\
                readout.tunedPhysicalVacuumEnergyValue = 0 /\
                  readout.uncompensatedOperatorialAnomalyValue ≠ 0 /\
                    readout.compensatedOperatorialAnomalyValue = 0

noncomputable def physicalWeakSpectatorCompensatorHierarchy :
    CompensatorSpectatorHierarchyReadout where
  selectedRelevantMassValue := 1
  compensatorVacuumExpectationValue := 1
  compensatedMassAtVacuumValue := 1
  dilatonDecayConstantValue := 100
  selectedMomentumSquaredValue := 100
  ultravioletCutoffSquaredValue := 10000
  bareVacuumEnergyValue := -3
  inducedVacuumEnergyValue := 3
  tunedPhysicalVacuumEnergyValue := 0
  uncompensatedOperatorialAnomalyValue := 1
  compensatedOperatorialAnomalyValue := 0

theorem original_compensator_has_independent_spectator_and_vacuum_hierarchies :
    physicalWeakSpectatorCompensatorHierarchy
      |>.RetainsPrintedCompensatorRecoveryHierarchyAndVacuumTuning := by
  norm_num [RetainsPrintedCompensatorRecoveryHierarchyAndVacuumTuning,
    physicalWeakSpectatorCompensatorHierarchy]

end CompensatorSpectatorHierarchyReadout

/-- Source equations (3.5)-(3.6) and (4.8): analyticity, optical conversion,
a nonzero physical channel, and the exact `f^4/pi` dispersion prefactor are
separate requirements. -/
structure DilatonSpectralDispersionReadout where
  ultravioletEulerAnomalyValue : Real
  infraredEulerAnomalyValue : Real
  decayConstantValue : Real
  selectedPositiveEnergyValue : Real
  selectedCrossSectionValue : Real
  selectedImaginaryAmplitudeValue : Real
  weightedImaginaryIntegrandValue : Real
  weightedCrossSectionIntegrandValue : Real
  positiveWeightedCrossSectionIntegralValue : Real
  forwardPositiveEnergyAmplitudeValue : Real
  forwardNegativeEnergyAmplitudeValue : Real
  analyticPhysicalSheetValue : Bool
  highEnergyContourClosesValue : Bool
  dispersionIntegralConvergesValue : Bool

namespace DilatonSpectralDispersionReadout

def RetainsPrintedOpticalTheoremAndStrictDispersionSumRule
    (readout : DilatonSpectralDispersionReadout) : Prop :=
  0 < readout.decayConstantValue /\
    0 < readout.selectedPositiveEnergyValue /\
      0 < readout.selectedCrossSectionValue /\
        readout.selectedImaginaryAmplitudeValue =
            readout.selectedPositiveEnergyValue *
              readout.selectedCrossSectionValue /\
          readout.weightedImaginaryIntegrandValue =
              readout.selectedImaginaryAmplitudeValue /
                readout.selectedPositiveEnergyValue ^ 3 /\
            readout.weightedCrossSectionIntegrandValue =
                readout.selectedCrossSectionValue /
                  readout.selectedPositiveEnergyValue ^ 2 /\
              readout.weightedImaginaryIntegrandValue =
                  readout.weightedCrossSectionIntegrandValue /\
                0 < readout.positiveWeightedCrossSectionIntegralValue /\
                  readout.forwardNegativeEnergyAmplitudeValue =
                      readout.forwardPositiveEnergyAmplitudeValue /\
                    readout.analyticPhysicalSheetValue = true /\
                      readout.highEnergyContourClosesValue = true /\
                        readout.dispersionIntegralConvergesValue = true /\
                          readout.ultravioletEulerAnomalyValue -
                              readout.infraredEulerAnomalyValue =
                            readout.decayConstantValue ^ 4 / Real.pi *
                              readout.positiveWeightedCrossSectionIntegralValue

noncomputable def physicalStrictPositiveDilatonDispersion :
    DilatonSpectralDispersionReadout where
  ultravioletEulerAnomalyValue := 3
  infraredEulerAnomalyValue := 1
  decayConstantValue := 2
  selectedPositiveEnergyValue := 2
  selectedCrossSectionValue := 1
  selectedImaginaryAmplitudeValue := 2
  weightedImaginaryIntegrandValue := 1 / 4
  weightedCrossSectionIntegrandValue := 1 / 4
  positiveWeightedCrossSectionIntegralValue := Real.pi / 8
  forwardPositiveEnergyAmplitudeValue := 1
  forwardNegativeEnergyAmplitudeValue := 1
  analyticPhysicalSheetValue := true
  highEnergyContourClosesValue := true
  dispersionIntegralConvergesValue := true

theorem original_positive_dilaton_channel_realizes_optical_and_dispersion_equations :
    physicalStrictPositiveDilatonDispersion
      |>.RetainsPrintedOpticalTheoremAndStrictDispersionSumRule := by
  have positivePi : 0 < Real.pi := Real.pi_pos
  have nonzeroPi : Real.pi ≠ 0 := Real.pi_ne_zero
  norm_num [RetainsPrintedOpticalTheoremAndStrictDispersionSumRule,
    physicalStrictPositiveDilatonDispersion, positivePi]
  field_simp [nonzeroPi]
  norm_num
  constructor
  · exact positivePi
  · change (8 : Real) * 2 = 16
    norm_num

end DilatonSpectralDispersionReadout

/-- Source equation (3.7): nested nonnegative spectral tails produce a
monotone local running anomaly without identifying it with Cardy's global
sphere-trace quantity away from the fixed points. -/
structure DilatonRunningTailReadout where
  ultravioletAnomalyValue : Real
  intermediateAnomalyValue : Real
  infraredAnomalyValue : Real
  decayConstantValue : Real
  ultravioletTailIntegralValue : Real
  intermediateTailIntegralValue : Real
  infraredTailIntegralValue : Real
  fullWeightedCrossSectionIntegralValue : Real
  intermediateCardySphereValue : Real
  gradientFlowEstablishedValue : Bool

namespace DilatonRunningTailReadout

def RetainsPrintedNestedRunningTailsAndOpenInterpretations
    (readout : DilatonRunningTailReadout) : Prop :=
  0 < readout.decayConstantValue /\
    readout.ultravioletTailIntegralValue = 0 /\
      readout.infraredTailIntegralValue =
          readout.fullWeightedCrossSectionIntegralValue /\
        readout.ultravioletTailIntegralValue <
            readout.intermediateTailIntegralValue /\
          readout.intermediateTailIntegralValue <
              readout.infraredTailIntegralValue /\
            readout.intermediateAnomalyValue =
                readout.ultravioletAnomalyValue -
                  readout.decayConstantValue ^ 4 / Real.pi *
                    readout.intermediateTailIntegralValue /\
              readout.infraredAnomalyValue =
                  readout.ultravioletAnomalyValue -
                    readout.decayConstantValue ^ 4 / Real.pi *
                      readout.infraredTailIntegralValue /\
                readout.intermediateAnomalyValue ≠
                    readout.intermediateCardySphereValue /\
                  readout.gradientFlowEstablishedValue = false

noncomputable def physicalNestedDilatonRunningTails :
    DilatonRunningTailReadout where
  ultravioletAnomalyValue := 3
  intermediateAnomalyValue := 2
  infraredAnomalyValue := 1
  decayConstantValue := 2
  ultravioletTailIntegralValue := 0
  intermediateTailIntegralValue := Real.pi / 16
  infraredTailIntegralValue := Real.pi / 8
  fullWeightedCrossSectionIntegralValue := Real.pi / 8
  intermediateCardySphereValue := 7
  gradientFlowEstablishedValue := false

theorem original_nested_spectral_tails_give_a_strictly_decreasing_running_anomaly :
    (physicalNestedDilatonRunningTails
      |>.RetainsPrintedNestedRunningTailsAndOpenInterpretations) /\
      physicalNestedDilatonRunningTails.infraredAnomalyValue <
        physicalNestedDilatonRunningTails.intermediateAnomalyValue /\
          physicalNestedDilatonRunningTails.intermediateAnomalyValue <
            physicalNestedDilatonRunningTails.ultravioletAnomalyValue := by
  have positivePi : 0 < Real.pi := Real.pi_pos
  have nonzeroPi : Real.pi ≠ 0 := Real.pi_ne_zero
  norm_num [RetainsPrintedNestedRunningTailsAndOpenInterpretations,
    physicalNestedDilatonRunningTails, positivePi]
  constructor
  · nlinarith
  · field_simp [nonzeroPi]
    norm_num
    change (2 : Real) = 2
    rfl

end DilatonRunningTailReadout

/--
Paper-local data for one RG flow and its spectator-dilaton description.
Relation-valued fields describe physical constructions and regimes; no field
contains a proof of the a-theorem conclusion.
-/
structure RGFlowFramework (Scale : Type u) (Mass : Type v) where
  origin : FlowOrigin
  anomaly : FixedPoint → AnomalyKind → Real
  decayConstant : Real

  normalizedForwardCoefficient : Real
  forwardS2Coefficient : Real
  contribution : FourDerivativeSource → Real
  forwardAmplitude : Complex → Complex
  forwardAmplitudeRemainder : Complex → Complex
  fourthOrderAtOrigin : (Complex → Complex) → Prop
  imaginaryForwardAmplitude : Real → Real
  totalCrossSection : Real → Real
  positiveEnergyIntegral : (Real → Real) → Real

  ultravioletScale : Scale
  infraredScale : Scale
  selectedIntermediateScale : Scale
  runningA : Scale → Real
  runningAConstruction : ScaleQuantityMethod
  cardySphereTraceQuantity : Scale → Real
  cardySphereTraceConstruction : ScaleQuantityMethod
  positiveEnergyTailIntegral : Scale → (Real → Real) → Real
  scaleAbove : Scale → Scale → Prop

  unitaryEvolutionBetween : FixedPoint → FixedPoint → Prop
  nontrivialEvolutionBetween : FixedPoint → FixedPoint → Prop
  analyticOnPhysicalSheet : (Complex → Complex) → Prop
  highEnergyContourClosesFor : (Complex → Complex) → Prop
  dispersionIntegralConvergesFor : (Real → Real) → Prop
  massValue : Mass → Real
  compensatorVEV : Real
  compensatedMassValue : Mass → Real → Real
  matterDynamicsRecoveredBetween : Description → Description → Prop
  operatorialAnomalyAbsent : Description → Prop
  weaklyCoupled : Description → Description → Prop
  effectiveDescriptionAt : FixedPoint → Description → Prop
  conformalSymmetryIsSpontaneouslyBrokenIn : Description → Prop
  containsMasslessNambuGoldstoneDilaton : Description → Prop
  totalAnomalyMatched : AnomalyKind → Prop
  physicalCosmologicalConstant : Real
  weylCompensatorAnomalyReadout : WeylCompensatorAnomalyReadout
  compensatorSpectatorHierarchyReadout :
    CompensatorSpectatorHierarchyReadout
  dilatonSpectralDispersionReadout : DilatonSpectralDispersionReadout
  dilatonRunningTailReadout : DilatonRunningTailReadout

  gradientFlowQuestionOpenFor : FlowOrigin → Prop
  cardyIntermediateScaleQuestionOpenFor :
    FlowOrigin → Scale → Prop → Prop
  correlatorOnlyProofQuestionOpenFor : FlowOrigin → Prop
  oddDimensionalAnalogueQuestionOpenIn : Nat → Prop

namespace FreeScalarOneLoopData

def PositiveMass (data : FreeScalarOneLoopData) : Prop :=
  0 < data.mass

/-- The Appendix B replacement `M² ↦ M² Ω²`. -/
def HasCompensatedMassCoupling
    (data : FreeScalarOneLoopData) : Prop :=
  ∀ omega,
    data.compensatedMassSquared omega =
      data.mass ^ 2 * omega ^ 2

/-- With `Ω = 1-φ`, the scalar couples through `J = 1/2 φ²-φ`. -/
def HasPaperFluctuationSource
    (data : FreeScalarOneLoopData) : Prop :=
  ∀ fluctuation,
    data.fluctuationSource fluctuation =
      (1 / 2 : Real) * fluctuation ^ 2 - fluctuation

/--
Exact displayed outputs of the deferred one-loop momentum expansion in
Appendix B, including eqs. (B.6)-(B.8).
-/
def HasPaperOneLoopCoefficients
    (data : FreeScalarOneLoopData) : Prop :=
  data.twoSourceP4IntegralCoefficient = Real.pi ^ 2 / 60 ∧
    data.jBoxSquaredCoefficient =
      Real.pi ^ 2 / (60 * (2 * Real.pi) ^ 4) ∧
    data.fourDerivativeEffectiveCoefficient =
      freeScalarFourDerivativeCoefficient

/-- The scalar-pair branch cut begins at `s = 4 M²`. -/
def HasPairProductionThreshold
    (data : FreeScalarOneLoopData) : Prop :=
  data.branchCutThreshold = 4 * data.mass ^ 2

noncomputable def physicalCompensatedMassiveScalarLoop :
    FreeScalarOneLoopData where
  mass := 1
  compensatedMassSquared := fun omega => omega ^ 2
  fluctuationSource := fun fluctuation =>
    (1 / 2 : Real) * fluctuation ^ 2 - fluctuation
  twoSourceP4IntegralCoefficient := Real.pi ^ 2 / 60
  jBoxSquaredCoefficient := Real.pi ^ 2 / (60 * (2 * Real.pi) ^ 4)
  fourDerivativeEffectiveCoefficient :=
    freeScalarFourDerivativeCoefficient
  branchCutThreshold := 4

theorem original_compensated_scalar_realizes_all_appendix_b_loop_equations :
    physicalCompensatedMassiveScalarLoop.PositiveMass /\
      physicalCompensatedMassiveScalarLoop.HasCompensatedMassCoupling /\
        physicalCompensatedMassiveScalarLoop.HasPaperFluctuationSource /\
          physicalCompensatedMassiveScalarLoop.HasPaperOneLoopCoefficients /\
            physicalCompensatedMassiveScalarLoop.HasPairProductionThreshold := by
  norm_num [PositiveMass, HasCompensatedMassCoupling,
    HasPaperFluctuationSource, HasPaperOneLoopCoefficients,
    HasPairProductionThreshold, physicalCompensatedMassiveScalarLoop]

end FreeScalarOneLoopData

namespace RGFlowFramework

variable {Scale : Type u} {Mass : Type v}

def AUV (flow : RGFlowFramework Scale Mass) : Real :=
  flow.anomaly .ultraviolet .eulerA

def AIR (flow : RGFlowFramework Scale Mass) : Real :=
  flow.anomaly .infrared .eulerA

def AnomalyDifference (flow : RGFlowFramework Scale Mass) : Real :=
  flow.AUV - flow.AIR

def SelectedPrintedWeylCompensationAndEulerAmplitudeAt
    (flow : RGFlowFramework Scale Mass) : Prop :=
  let readout := flow.weylCompensatorAnomalyReadout
  readout.RetainsPrintedWeylCompensationAndEulerForwardAmplitude /\
    readout.ultravioletEulerAnomalyValue = flow.AUV /\
      readout.infraredEulerAnomalyValue = flow.AIR /\
        readout.ultravioletWeylAnomalyValue =
            flow.anomaly .ultraviolet .weylC /\
          readout.infraredWeylAnomalyValue =
              flow.anomaly .infrared .weylC /\
            readout.eulerContributionValue =
                flow.contribution .eulerAnomaly /\
              readout.weylContributionValue =
                  flow.contribution .weylAnomaly /\
                readout.schemeContactContributionValue =
                    flow.contribution .schemeContactTerm /\
                  readout.decayConstantValue = flow.decayConstant

def SelectedPrintedCompensatorSpectatorHierarchyAt
    (flow : RGFlowFramework Scale Mass) : Prop :=
  let readout := flow.compensatorSpectatorHierarchyReadout
  readout.RetainsPrintedCompensatorRecoveryHierarchyAndVacuumTuning /\
    readout.compensatorVacuumExpectationValue = flow.compensatorVEV /\
      readout.dilatonDecayConstantValue = flow.decayConstant /\
        readout.tunedPhysicalVacuumEnergyValue =
          flow.physicalCosmologicalConstant

def SelectedPrintedStrictDilatonDispersionAt
    (flow : RGFlowFramework Scale Mass) : Prop :=
  let readout := flow.dilatonSpectralDispersionReadout
  readout.RetainsPrintedOpticalTheoremAndStrictDispersionSumRule /\
    readout.ultravioletEulerAnomalyValue = flow.AUV /\
      readout.infraredEulerAnomalyValue = flow.AIR /\
        readout.decayConstantValue = flow.decayConstant /\
          readout.selectedCrossSectionValue =
              flow.totalCrossSection readout.selectedPositiveEnergyValue /\
            readout.selectedImaginaryAmplitudeValue =
                flow.imaginaryForwardAmplitude
                  readout.selectedPositiveEnergyValue /\
              readout.positiveWeightedCrossSectionIntegralValue =
                flow.positiveEnergyIntegral
                  (fun energy => flow.totalCrossSection energy / energy ^ 2)

def SelectedPrintedNestedDilatonRunningTailsAt
    (flow : RGFlowFramework Scale Mass) : Prop :=
  let readout := flow.dilatonRunningTailReadout
  readout.RetainsPrintedNestedRunningTailsAndOpenInterpretations /\
    readout.ultravioletAnomalyValue = flow.AUV /\
      readout.intermediateAnomalyValue =
          flow.runningA flow.selectedIntermediateScale /\
        readout.infraredAnomalyValue = flow.AIR /\
          readout.decayConstantValue = flow.decayConstant /\
            readout.ultravioletTailIntegralValue =
                flow.positiveEnergyTailIntegral flow.ultravioletScale
                  (fun energy => flow.totalCrossSection energy / energy ^ 2) /\
              readout.intermediateTailIntegralValue =
                  flow.positiveEnergyTailIntegral
                    flow.selectedIntermediateScale
                    (fun energy => flow.totalCrossSection energy / energy ^ 2) /\
                readout.infraredTailIntegralValue =
                    flow.positiveEnergyTailIntegral flow.infraredScale
                      (fun energy =>
                        flow.totalCrossSection energy / energy ^ 2) /\
                  readout.intermediateCardySphereValue =
                    flow.cardySphereTraceQuantity
                      flow.selectedIntermediateScale

def IsUnitary (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.unitaryEvolutionBetween .ultraviolet .infrared

def IsNontrivial (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.nontrivialEvolutionBetween .ultraviolet .infrared

def ForwardAmplitudeImaginaryPartMatches
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ energy : Real,
    (flow.forwardAmplitude (energy : Complex)).im =
      flow.imaginaryForwardAmplitude energy

def ForwardAmplitudeIsCrossingSymmetric
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ energy : Complex,
    flow.forwardAmplitude (-energy) =
      flow.forwardAmplitude energy

def HasDispersiveAssumptions
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.analyticOnPhysicalSheet flow.forwardAmplitude ∧
    flow.ForwardAmplitudeIsCrossingSymmetric ∧
      flow.ForwardAmplitudeImaginaryPartMatches ∧
        flow.highEnergyContourClosesFor flow.forwardAmplitude ∧
          flow.dispersionIntegralConvergesFor
            flow.imaginaryForwardAmplitude ∧
              flow.SelectedPrintedStrictDilatonDispersionAt

def IsWeakSpectatorLimit
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.weaklyCoupled .dilatonSpectator .originalMatterFlow ∧
    flow.SelectedPrintedCompensatorSpectatorHierarchyAt

def BrokenConformalSymmetryDilatonSetup
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.conformalSymmetryIsSpontaneouslyBrokenIn
      .ultravioletCFTWithDilaton ∧
    flow.containsMasslessNambuGoldstoneDilaton
      .ultravioletCFTWithDilaton

theorem broken_conformal_setup_exposes_physical_content
    (flow : RGFlowFramework Scale Mass)
    (setup : flow.BrokenConformalSymmetryDilatonSetup) :
    flow.conformalSymmetryIsSpontaneouslyBrokenIn
        .ultravioletCFTWithDilaton ∧
      flow.containsMasslessNambuGoldstoneDilaton
        .ultravioletCFTWithDilaton :=
  setup

def PhysicalCosmologicalConstantIsTunedAway
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.physicalCosmologicalConstant = 0

theorem dispersive_assumptions_expose_physical_inputs
    (flow : RGFlowFramework Scale Mass)
    (assumptions : flow.HasDispersiveAssumptions) :
    flow.analyticOnPhysicalSheet flow.forwardAmplitude ∧
      (∀ energy,
        flow.forwardAmplitude (-energy) =
          flow.forwardAmplitude energy) ∧
      (∀ energy : Real,
        (flow.forwardAmplitude energy).im =
          flow.imaginaryForwardAmplitude energy) ∧
      flow.highEnergyContourClosesFor flow.forwardAmplitude ∧
      flow.dispersionIntegralConvergesFor
        flow.imaginaryForwardAmplitude := by
  rcases assumptions with
    ⟨analytic, crossing, imaginaryPart, closure, convergence, _source⟩
  exact ⟨analytic, crossing, imaginaryPart, closure, convergence⟩

theorem dispersive_route_retains_optical_channel_and_exact_sum_rule_prefactor
    (flow : RGFlowFramework Scale Mass)
    (assumptions : flow.HasDispersiveAssumptions) :
    flow.SelectedPrintedStrictDilatonDispersionAt := by
  rcases assumptions with ⟨_, _, _, _, _, source⟩
  exact source

noncomputable def ImaginaryDispersionIntegrand
    (flow : RGFlowFramework Scale Mass) (energy : Real) : Real :=
  flow.imaginaryForwardAmplitude energy / energy ^ 3

noncomputable def CrossSectionDispersionIntegrand
    (flow : RGFlowFramework Scale Mass) (energy : Real) : Real :=
  flow.totalCrossSection energy / energy ^ 2

noncomputable def WeightedImaginaryIntegralValue
    (flow : RGFlowFramework Scale Mass) : Real :=
  flow.positiveEnergyIntegral flow.ImaginaryDispersionIntegrand

noncomputable def WeightedCrossSectionIntegralValue
    (flow : RGFlowFramework Scale Mass) : Real :=
  flow.positiveEnergyIntegral flow.CrossSectionDispersionIntegrand

noncomputable def TailCrossSectionIntegralValue
    (flow : RGFlowFramework Scale Mass) (scale : Scale) : Real :=
  flow.positiveEnergyTailIntegral
    scale flow.CrossSectionDispersionIntegrand

def PositiveDecayConstant
    (flow : RGFlowFramework Scale Mass) : Prop :=
  0 < flow.decayConstant

/-- The section 4 replacement of every relevant scale by `M_i Omega`. -/
def MassesUseCompensatorReplacement
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ mass omega,
    flow.compensatedMassValue mass omega =
      flow.massValue mass * omega

/-- The conformal compensator is expanded around `<Omega> = 1`. -/
def CompensatorHasUnitVEV
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.compensatorVEV = 1

def CompensatedMassesRecoverOriginalAtVEV
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ mass,
    flow.compensatedMassValue mass flow.compensatorVEV =
      flow.massValue mass

theorem compensated_mass_values_recover_original_at_unit_vev
    (flow : RGFlowFramework Scale Mass)
    (replacement : flow.MassesUseCompensatorReplacement)
    (unitVEV : flow.CompensatorHasUnitVEV) :
    flow.CompensatedMassesRecoverOriginalAtVEV := by
  intro mass
  rw [replacement mass flow.compensatorVEV, unitVEV]
  ring

noncomputable def DispersivePrefactor
    (flow : RGFlowFramework Scale Mass) : Real :=
  flow.decayConstant ^ 4 / Real.pi

/-- On-shell invariant four-derivative terms do not affect the `s^2` amplitude. -/
def InvariantTermsAreOnShellTrivial
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.contribution .invariantTerms = 0

/-- Total `a`-anomaly matching fixes the Euler-anomaly contribution. -/
def EulerAnomalyMatchingFixesContribution
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.totalAnomalyMatched .eulerA ∧
    flow.contribution .eulerAnomaly = flow.AnomalyDifference ∧
      flow.SelectedPrintedWeylCompensationAndEulerAmplitudeAt

/-- The `c`-anomaly has no flat-space four-dilaton `s^2` contribution. -/
def WeylAnomalyDropsOut
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.contribution .weylAnomaly = 0

/-- The scheme-dependent `b'` contact term does not affect this S-matrix. -/
def SchemeContactTermDropsOut
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.contribution .schemeContactTerm = 0

/-- The normalized forward coefficient is the sum of all four sources. -/
def ForwardCoefficientDecomposition
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.normalizedForwardCoefficient =
    flow.contribution .invariantTerms +
      flow.contribution .eulerAnomaly +
        flow.contribution .weylAnomaly +
          flow.contribution .schemeContactTerm

/--
The physical forward amplitude is
`A(s) = forwardS2Coefficient * s^2 + O(s^4)`. This equation records the
normalization relating that coefficient to the effective-action coefficient.
-/
def ForwardAmplitudeNormalization
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.decayConstant ^ 4 * flow.forwardS2Coefficient =
    2 * flow.normalizedForwardCoefficient

/-!
The order-four remainder is kept as an explicit paper-local predicate rather
than proved analytically. The displayed equality ties the coefficient used in
the anomaly argument to the actual complex amplitude entering the contour.
-/
def ForwardAmplitudeHasPaperLowEnergyExpansion
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.fourthOrderAtOrigin flow.forwardAmplitudeRemainder ∧
    ∀ energy : Complex,
      flow.forwardAmplitude energy =
        (flow.forwardS2Coefficient : Complex) * energy ^ 2 +
          flow.forwardAmplitudeRemainder energy

def ForwardAmplitudeData
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.ForwardAmplitudeHasPaperLowEnergyExpansion ∧
    flow.ForwardAmplitudeNormalization

/-- Exact outputs of the low-energy dilaton theorem, including eq. (3.4). -/
def DilatonLowEnergyTheorem
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.ForwardAmplitudeHasPaperLowEnergyExpansion ∧
    flow.normalizedForwardCoefficient = flow.AnomalyDifference ∧
      flow.decayConstant ^ 4 * flow.forwardS2Coefficient =
        2 * flow.AnomalyDifference ∧
          flow.SelectedPrintedWeylCompensationAndEulerAmplitudeAt

/--
The section 2 conclusion retains the broken-conformal setup that licenses the
dilaton effective-action argument. The unscoped theorem remains available for
later algebraic reuse, but the paper route certifies this stronger endpoint.
-/
def ScopedDilatonLowEnergyTheorem
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.BrokenConformalSymmetryDilatonSetup ∧
    flow.DilatonLowEnergyTheorem

def DilatonLowEnergyData
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.InvariantTermsAreOnShellTrivial ∧
    flow.EulerAnomalyMatchingFixesContribution ∧
      flow.WeylAnomalyDropsOut ∧
        flow.SchemeContactTermDropsOut ∧
          flow.ForwardCoefficientDecomposition ∧
            flow.ForwardAmplitudeData

theorem low_energy_theorem_from_anomaly_data
    (flow : RGFlowFramework Scale Mass)
    (data : flow.DilatonLowEnergyData) :
    flow.DilatonLowEnergyTheorem := by
  rcases data with
    ⟨invariant, ⟨_, euler, source⟩, weyl, contact,
      decomposition, expansion, normalization⟩
  unfold InvariantTermsAreOnShellTrivial at invariant
  unfold WeylAnomalyDropsOut at weyl
  unfold SchemeContactTermDropsOut at contact
  unfold ForwardCoefficientDecomposition at decomposition
  have normalized :
      flow.normalizedForwardCoefficient = flow.AnomalyDifference := by
    linarith
  exact ⟨expansion, normalized, by
    unfold ForwardAmplitudeNormalization at normalization
    linarith, source⟩

theorem low_energy_theorem_from_components
    (flow : RGFlowFramework Scale Mass)
    (invariant : flow.InvariantTermsAreOnShellTrivial)
    (euler : flow.EulerAnomalyMatchingFixesContribution)
    (weyl : flow.WeylAnomalyDropsOut)
    (contact : flow.SchemeContactTermDropsOut)
    (decomposition : flow.ForwardCoefficientDecomposition)
    (amplitudeData : flow.ForwardAmplitudeData) :
    flow.DilatonLowEnergyTheorem :=
  flow.low_energy_theorem_from_anomaly_data
    ⟨invariant, euler, weyl, contact, decomposition, amplitudeData⟩

theorem broken_setup_and_components_yield_scoped_low_energy_theorem
    (flow : RGFlowFramework Scale Mass)
    (setup : flow.BrokenConformalSymmetryDilatonSetup)
    (invariant : flow.InvariantTermsAreOnShellTrivial)
    (euler : flow.EulerAnomalyMatchingFixesContribution)
    (weyl : flow.WeylAnomalyDropsOut)
    (contact : flow.SchemeContactTermDropsOut)
    (decomposition : flow.ForwardCoefficientDecomposition)
    (amplitudeData : flow.ForwardAmplitudeData) :
    flow.ScopedDilatonLowEnergyTheorem :=
  ⟨setup,
    flow.low_energy_theorem_from_components invariant euler weyl contact
      decomposition amplitudeData⟩

theorem low_energy_theorem_exposes_actual_forward_amplitude
    (flow : RGFlowFramework Scale Mass)
    (lowEnergy : flow.DilatonLowEnergyTheorem) :
    flow.ForwardAmplitudeHasPaperLowEnergyExpansion :=
  lowEnergy.1

theorem low_energy_route_retains_weyl_compensation_and_euler_only_scattering
    (flow : RGFlowFramework Scale Mass)
    (lowEnergy : flow.DilatonLowEnergyTheorem) :
    flow.SelectedPrintedWeylCompensationAndEulerAmplitudeAt :=
  lowEnergy.2.2.2

/-- The optical theorem relation `Im A(s) = s σ(s)` for physical `s > 0`. -/
def OpticalTheorem
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ energy,
    0 < energy →
      flow.imaginaryForwardAmplitude energy =
        energy * flow.totalCrossSection energy

theorem optical_theorem_identifies_dispersion_integrands
    (flow : RGFlowFramework Scale Mass)
    (optical : flow.OpticalTheorem)
    (energy : Real)
    (positiveEnergy : 0 < energy) :
    flow.ImaginaryDispersionIntegrand energy =
      flow.CrossSectionDispersionIntegrand energy := by
  unfold ImaginaryDispersionIntegrand CrossSectionDispersionIntegrand
  rw [optical energy positiveEnergy]
  field_simp [ne_of_gt positiveEnergy]

/-- Pointwise nonnegativity of the total dilaton cross section. -/
def CrossSectionNonnegative
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ energy,
    0 < energy →
      0 ≤ flow.totalCrossSection energy

/-- A nontrivial flow has at least one nonzero dilaton scattering channel. -/
def NonzeroDilatonScattering
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∃ lower upper,
    0 < lower ∧ lower < upper ∧
      ∀ energy,
        lower < energy →
          energy < upper →
            0 < flow.totalCrossSection energy

def NontrivialPositiveCrossSection
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.CrossSectionNonnegative ∧ flow.NonzeroDilatonScattering

/-- Imported optical-theorem output of unitarity. -/
def UnitarityCrossSectionPrinciple
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.IsUnitary →
    flow.OpticalTheorem ∧ flow.CrossSectionNonnegative

/-- Imported statement that a nontrivial unitary flow scatters dilatons. -/
def NontrivialScatteringPrinciple
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.IsUnitary →
    flow.IsNontrivial →
      flow.NonzeroDilatonScattering

/--
The imported unitarity and nontrivial-scattering principles used to obtain
the optical theorem and a genuinely positive cross section. Keeping this as
one proposition-valued source contract prevents a route certificate from
silently supplying those physical inputs.
-/
def CrossSectionDerivationInputs
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.UnitarityCrossSectionPrinciple ∧
    flow.NontrivialScatteringPrinciple

theorem cross_section_data_from_unitarity_and_nontriviality
    (flow : RGFlowFramework Scale Mass)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (unitarityPrinciple : flow.UnitarityCrossSectionPrinciple)
    (scatteringPrinciple : flow.NontrivialScatteringPrinciple) :
    flow.OpticalTheorem ∧ flow.NontrivialPositiveCrossSection := by
  rcases unitarityPrinciple unitary with ⟨optical, nonnegative⟩
  exact
    ⟨optical,
      ⟨nonnegative, scatteringPrinciple unitary nontrivial⟩⟩

theorem cross_section_data_from_derivation_inputs
    (flow : RGFlowFramework Scale Mass)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (inputs : flow.CrossSectionDerivationInputs) :
    flow.OpticalTheorem ∧ flow.NontrivialPositiveCrossSection :=
  flow.cross_section_data_from_unitarity_and_nontriviality
    unitary nontrivial inputs.1 inputs.2

/-- The contour computation before using the optical theorem. -/
def ContourDispersionCalculation
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.DilatonLowEnergyTheorem →
      flow.HasDispersiveAssumptions →
      flow.AnomalyDifference =
        flow.DispersivePrefactor * flow.WeightedImaginaryIntegralValue

/-- Imported conversion of the weighted discontinuity integral using `Im A=sσ`. -/
def OpticalTheoremIntegralConversion
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.OpticalTheorem →
    flow.WeightedImaginaryIntegralValue =
      flow.WeightedCrossSectionIntegralValue

/-- Imported positivity output for the weighted integral of `σ(s)/s^2`. -/
def PositiveCrossSectionIntegralCalculation
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.NontrivialPositiveCrossSection →
    0 < flow.WeightedCrossSectionIntegralValue

/--
The analytic contour and optical-integral conversion imported by the paper's
dispersive step. Analyticity, crossing, and convergence remain a separate
physical claim about the selected amplitude.
-/
def DispersiveCalculationInputs
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.ContourDispersionCalculation ∧
    flow.OpticalTheoremIntegralConversion

/-- The paper's exact cross-section sum rule, eqs. (3.6) and (4.8). -/
def DispersionSumRule
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.AnomalyDifference =
    flow.DispersivePrefactor * flow.WeightedCrossSectionIntegralValue

/-- The weighted cross-section integral is strictly positive. -/
def PositiveDispersiveIntegral
    (flow : RGFlowFramework Scale Mass) : Prop :=
  0 < flow.WeightedCrossSectionIntegralValue

theorem cross_section_sum_rule_from_contour_and_optical_theorem
    (flow : RGFlowFramework Scale Mass)
    (lowEnergy : flow.DilatonLowEnergyTheorem)
    (assumptions : flow.HasDispersiveAssumptions)
    (optical : flow.OpticalTheorem)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion) :
    flow.DispersionSumRule := by
  unfold DispersionSumRule
  rw [contour lowEnergy assumptions, conversion optical]

theorem positive_dispersive_integral_from_cross_section
    (flow : RGFlowFramework Scale Mass)
    (crossSection : flow.NontrivialPositiveCrossSection)
    (calculation : flow.PositiveCrossSectionIntegralCalculation) :
    flow.PositiveDispersiveIntegral :=
  calculation crossSection

def ATheoremConclusion
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.AIR < flow.AUV

theorem a_theorem_from_positive_sum_rule
    (flow : RGFlowFramework Scale Mass)
    (sumRule : flow.DispersionSumRule)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (positive : flow.PositiveDispersiveIntegral) :
    flow.ATheoremConclusion := by
  have prefactorPositive : 0 < flow.DispersivePrefactor := by
    unfold DispersivePrefactor PositiveDecayConstant at *
    exact div_pos (pow_pos positiveDecayConstant 4) Real.pi_pos
  unfold DispersionSumRule AnomalyDifference AUV AIR at sumRule
  unfold PositiveDispersiveIntegral at positive
  unfold ATheoremConclusion AUV AIR
  nlinarith

theorem a_theorem_from_dilaton_dispersion
    (flow : RGFlowFramework Scale Mass)
    (lowEnergy : flow.DilatonLowEnergyTheorem)
    (dispersiveAssumptions : flow.HasDispersiveAssumptions)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (unitarityPrinciple : flow.UnitarityCrossSectionPrinciple)
    (scatteringPrinciple : flow.NontrivialScatteringPrinciple)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion)
    (integralPositivity : flow.PositiveCrossSectionIntegralCalculation) :
    flow.ATheoremConclusion := by
  rcases flow.cross_section_data_from_unitarity_and_nontriviality
      unitary nontrivial unitarityPrinciple scatteringPrinciple with
    ⟨optical, crossSection⟩
  have sumRule :=
    flow.cross_section_sum_rule_from_contour_and_optical_theorem
      lowEnergy dispersiveAssumptions optical contour conversion
  have positive :=
    flow.positive_dispersive_integral_from_cross_section
      crossSection integralPositivity
  exact flow.a_theorem_from_positive_sum_rule
    sumRule positiveDecayConstant positive

/-- The running function has the fixed-point anomaly values as endpoints. -/
def RunningAInterpolates
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.runningA flow.ultravioletScale = flow.AUV ∧
    flow.runningA flow.infraredScale = flow.AIR

/-- Along decreasing energy, the running `a` does not increase. -/
def RunningADecreases
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ high low,
    flow.scaleAbove high low →
      flow.runningA low ≤ flow.runningA high

def MonotoneAFunction
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.RunningAInterpolates ∧ flow.RunningADecreases ∧
    flow.SelectedPrintedNestedDilatonRunningTailsAt

/-- Equation (3.7)/(4.9) defining the running quantity from a tail integral. -/
def RunningAFromCrossSectionTail
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ scale,
    flow.runningA scale =
      flow.AUV -
        flow.DispersivePrefactor *
          flow.TailCrossSectionIntegralValue scale

/-- Exact endpoint values of the tail integral. -/
def CrossSectionTailEndpoints
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.TailCrossSectionIntegralValue flow.ultravioletScale = 0 ∧
    flow.TailCrossSectionIntegralValue flow.infraredScale =
      flow.WeightedCrossSectionIntegralValue ∧
        flow.SelectedPrintedNestedDilatonRunningTailsAt

/-- Lower RG scales include a larger nonnegative part of the spectral tail. -/
def CrossSectionTailNesting
    (flow : RGFlowFramework Scale Mass) : Prop :=
  ∀ high low,
    flow.scaleAbove high low →
      flow.TailCrossSectionIntegralValue high ≤
        flow.TailCrossSectionIntegralValue low

def CrossSectionTailEndpointCalculation
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.DispersionSumRule →
    flow.RunningAFromCrossSectionTail →
      flow.CrossSectionTailEndpoints

def CrossSectionTailNestingCalculation
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.NontrivialPositiveCrossSection →
    flow.RunningAFromCrossSectionTail →
      flow.CrossSectionTailNesting

/-- Imported endpoint and nesting calculations for the spectral tail. -/
def RunningTailCalculationInputs
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.CrossSectionTailEndpointCalculation ∧
    flow.CrossSectionTailNestingCalculation

def DispersiveRunningFunctionData
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.RunningAFromCrossSectionTail ∧
    flow.CrossSectionTailEndpoints ∧
      flow.CrossSectionTailNesting

theorem monotone_interpolating_function_from_dispersion
    (flow : RGFlowFramework Scale Mass)
    (sumRule : flow.DispersionSumRule)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (runningData : flow.DispersiveRunningFunctionData) :
    flow.MonotoneAFunction := by
  rcases runningData with ⟨formula, endpoints, nesting⟩
  have prefactorPositive : 0 < flow.DispersivePrefactor := by
    unfold DispersivePrefactor PositiveDecayConstant at *
    exact div_pos (pow_pos positiveDecayConstant 4) Real.pi_pos
  refine ⟨⟨?_, ?_⟩, ?_, endpoints.2.2⟩
  · rw [formula flow.ultravioletScale, endpoints.1]
    simp
  · rw [formula flow.infraredScale, endpoints.2.1]
    unfold DispersionSumRule AnomalyDifference at sumRule
    linarith
  · intro high low above
    rw [formula high, formula low]
    have nested := nesting high low above
    nlinarith

theorem monotone_running_route_retains_source_spectral_tail_values
    (flow : RGFlowFramework Scale Mass)
    (monotone : flow.MonotoneAFunction) :
    flow.SelectedPrintedNestedDilatonRunningTailsAt :=
  monotone.2.2

/-- Section 3 setup: conformal symmetry is broken on a moduli-space vacuum. -/
def ModuliSpaceFlowSetup
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.origin = .moduliSpace ∧
    flow.BrokenConformalSymmetryDilatonSetup ∧
      flow.effectiveDescriptionAt
        .ultraviolet .ultravioletCFTWithDilaton ∧
      flow.effectiveDescriptionAt
        .infrared .infraredCFTWithDilaton ∧
      flow.totalAnomalyMatched .eulerA

/-- The two section 3 endpoints retain their selected moduli-space flow. -/
def ModuliSpaceATheoremConclusion
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.ModuliSpaceFlowSetup ∧ flow.ATheoremConclusion

def ModuliSpaceMonotoneAFunction
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.ModuliSpaceFlowSetup ∧ flow.MonotoneAFunction

theorem moduli_setup_and_positive_sum_rule_yield_scoped_a_theorem
    (flow : RGFlowFramework Scale Mass)
    (setup : flow.ModuliSpaceFlowSetup)
    (sumRule : flow.DispersionSumRule)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (positive : flow.PositiveDispersiveIntegral) :
    flow.ModuliSpaceATheoremConclusion :=
  ⟨setup,
    flow.a_theorem_from_positive_sum_rule
      sumRule positiveDecayConstant positive⟩

theorem moduli_setup_and_running_data_yield_scoped_monotone_function
    (flow : RGFlowFramework Scale Mass)
    (setup : flow.ModuliSpaceFlowSetup)
    (sumRule : flow.DispersionSumRule)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (runningData : flow.DispersiveRunningFunctionData) :
    flow.ModuliSpaceMonotoneAFunction :=
  ⟨setup,
    flow.monotone_interpolating_function_from_dispersion
      sumRule positiveDecayConstant runningData⟩

/-- Anomaly matching on the moduli space supplies the section 2 data. -/
def ModuliAnomalyMatchingPrinciple
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.ModuliSpaceFlowSetup →
    flow.DilatonLowEnergyData

theorem moduli_space_flow_obeys_a_theorem
    (flow : RGFlowFramework Scale Mass)
    (setup : flow.ModuliSpaceFlowSetup)
    (matching : flow.ModuliAnomalyMatchingPrinciple)
    (dispersiveAssumptions : flow.HasDispersiveAssumptions)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (unitarityPrinciple : flow.UnitarityCrossSectionPrinciple)
    (scatteringPrinciple : flow.NontrivialScatteringPrinciple)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion)
    (integralPositivity : flow.PositiveCrossSectionIntegralCalculation) :
    flow.ATheoremConclusion := by
  have lowEnergy :=
    flow.low_energy_theorem_from_anomaly_data (matching setup)
  exact flow.a_theorem_from_dilaton_dispersion
    lowEnergy dispersiveAssumptions positiveDecayConstant unitary
      nontrivial unitarityPrinciple scatteringPrinciple contour
        conversion integralPositivity

/--
Section 4 compensator construction for an explicitly broken massive flow.
-/
def GeneralCompensatorConstruction
    (flow : RGFlowFramework Scale Mass) : Prop :=
    flow.origin = .relevantDeformation ∧
    flow.MassesUseCompensatorReplacement ∧
    flow.CompensatorHasUnitVEV ∧
    flow.matterDynamicsRecoveredBetween
      .compensatedMatterTheory .originalMatterFlow ∧
    flow.operatorialAnomalyAbsent .compensatedMatterTheory ∧
    flow.IsWeakSpectatorLimit ∧
    flow.effectiveDescriptionAt
      .ultraviolet .ultravioletCFTWithDilaton ∧
    flow.effectiveDescriptionAt
      .infrared .infraredCFTWithDilaton ∧
    flow.PhysicalCosmologicalConstantIsTunedAway

/--
Raw source premises for author TeX v1 sections 3-4. The compensator
construction, anomaly matching into the low-energy dilaton amplitude,
dispersive assumptions, optical theorem, nontrivial cross section, contour
sum rule, integral conversion, and positivity calculation remain separate;
no `a`-theorem or shared positivity endpoint is stored.
-/
def KomargodskiSchwimmerForwardAmplitudePositivityDerivationObtains
    (flow : RGFlowFramework Scale Mass) :
    KomargodskiSchwimmerForwardAmplitudePositivityDerivation -> Prop
  | .compensatorAnomalyMatchingDilatonDispersionAndOpticalTheorem =>
      flow.GeneralCompensatorConstruction ∧
        flow.DilatonLowEnergyData ∧
          flow.HasDispersiveAssumptions ∧
            flow.PositiveDecayConstant ∧
              flow.OpticalTheorem ∧
                flow.NontrivialPositiveCrossSection ∧
                  flow.ContourDispersionCalculation ∧
                    flow.OpticalTheoremIntegralConversion ∧
                      flow.PositiveCrossSectionIntegralCalculation

theorem moduli_and_general_flow_setups_have_distinct_origins
    (moduliFlow generalFlow : RGFlowFramework Scale Mass)
    (moduliSetup : moduliFlow.ModuliSpaceFlowSetup)
    (generalSetup : generalFlow.GeneralCompensatorConstruction) :
    moduliFlow.origin = .moduliSpace ∧
      generalFlow.origin = .relevantDeformation ∧
      moduliFlow.origin ≠ generalFlow.origin := by
  refine ⟨moduliSetup.1, generalSetup.1, ?_⟩
  rw [moduliSetup.1, generalSetup.1]
  decide

theorem general_compensator_construction_exposes_controlled_recovery
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction) :
    flow.matterDynamicsRecoveredBetween
        .compensatedMatterTheory .originalMatterFlow ∧
      flow.weaklyCoupled .dilatonSpectator .originalMatterFlow ∧
      flow.physicalCosmologicalConstant = 0 := by
  rcases construction with
    ⟨_origin, _replacement, _unitVEV, recovered,
      _anomalyAbsent, weak, _ultraviolet, _infrared, vacuumEnergy⟩
  exact ⟨recovered, weak.1, vacuumEnergy⟩

theorem compensator_route_retains_spectator_hierarchy_and_vacuum_tuning
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction) :
    flow.SelectedPrintedCompensatorSpectatorHierarchyAt := by
  rcases construction with ⟨_, _, _, _, _, weak, _, _, _⟩
  exact weak.2

/--
The compensator construction and total anomaly matching reproduce the same
low-energy coefficient data as in the moduli-space route.
-/
def CompensatorAnomalyMatchingPrinciple
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.GeneralCompensatorConstruction →
    flow.totalAnomalyMatched .eulerA →
      flow.DilatonLowEnergyData

def GeneralFlowConclusion
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.ATheoremConclusion ∧ flow.MonotoneAFunction

/--
Raw source premises for the endpoint-monotonicity route. The token retains
the compensated-flow construction, anomaly matching, dispersive/optical
calculations, strict positivity, running-tail data, and selected scale order
without storing a shared endpoint or structural explanation.
-/
def KomargodskiSchwimmerRGEndpointDerivationObtains
    (flow : RGFlowFramework Scale Mass) :
    KomargodskiSchwimmerRGEndpointDerivation -> Prop
  | .compensatorDilatonDispersionAndRunningTail =>
      flow.GeneralCompensatorConstruction ∧
        flow.totalAnomalyMatched .eulerA ∧
          flow.CompensatorAnomalyMatchingPrinciple ∧
            flow.HasDispersiveAssumptions ∧
              flow.PositiveDecayConstant ∧
                flow.IsUnitary ∧
                  flow.IsNontrivial ∧
                    flow.UnitarityCrossSectionPrinciple ∧
                      flow.NontrivialScatteringPrinciple ∧
                        flow.ContourDispersionCalculation ∧
                          flow.OpticalTheoremIntegralConversion ∧
                            flow.PositiveCrossSectionIntegralCalculation ∧
                              flow.DispersiveRunningFunctionData ∧
                                flow.scaleAbove
                                  flow.ultravioletScale flow.infraredScale

theorem general_unitary_rg_flow_obeys_a_theorem
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction)
    (totalMatching : flow.totalAnomalyMatched .eulerA)
    (matching : flow.CompensatorAnomalyMatchingPrinciple)
    (dispersiveAssumptions : flow.HasDispersiveAssumptions)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (unitarityPrinciple : flow.UnitarityCrossSectionPrinciple)
    (scatteringPrinciple : flow.NontrivialScatteringPrinciple)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion)
    (integralPositivity : flow.PositiveCrossSectionIntegralCalculation)
    (runningData : flow.DispersiveRunningFunctionData) :
    flow.GeneralFlowConclusion := by
  have lowEnergyData := matching construction totalMatching
  have lowEnergy :=
    flow.low_energy_theorem_from_anomaly_data lowEnergyData
  rcases flow.cross_section_data_from_unitarity_and_nontriviality
      unitary nontrivial unitarityPrinciple scatteringPrinciple with
    ⟨optical, crossSection⟩
  have sumRule :=
    flow.cross_section_sum_rule_from_contour_and_optical_theorem
      lowEnergy dispersiveAssumptions optical contour conversion
  constructor
  · exact flow.a_theorem_from_dilaton_dispersion
      lowEnergy dispersiveAssumptions positiveDecayConstant unitary
        nontrivial unitarityPrinciple scatteringPrinciple contour
          conversion integralPositivity
  · exact flow.monotone_interpolating_function_from_dispersion
      sumRule positiveDecayConstant runningData

/--
The narrow forward-amplitude positivity semantics independently reused by
Adams et al. 2006. The selected coefficient is the Euler-anomaly difference,
and the selected spectral data is the total dilaton cross section.
-/
def toForwardAmplitudePositivityContext
    (flow : RGFlowFramework Scale Mass) :
    ForwardAmplitudePositivityContext
      Unit (Complex → Complex) Real (Real → Real) Unit where
  selectedChannel := ()
  selectedAmplitude := flow.forwardAmplitude
  selectedCoefficient := flow.AnomalyDifference
  selectedSpectralData := flow.totalCrossSection
  selectedRegime := ()
  validity := { validAt := fun _channel _regime => True }
  selectedForwardElasticChannelAt := fun _channel _regime => True
  amplitudeDescribesChannelAt := fun amplitude _channel _regime =>
    amplitude = flow.forwardAmplitude
  lowEnergyCoefficientOfAt := fun coefficient amplitude _channel _regime =>
    amplitude = flow.forwardAmplitude ∧
      coefficient = flow.AnomalyDifference ∧
        flow.DilatonLowEnergyTheorem
  infraredBehaviorControlledAt := fun amplitude _channel _regime =>
    amplitude = flow.forwardAmplitude ∧
      flow.dispersionIntegralConvergesFor
        flow.imaginaryForwardAmplitude
  analyticContinuationOffPhysicalCutsAt :=
    fun amplitude _channel _regime =>
      amplitude = flow.forwardAmplitude ∧
        flow.analyticOnPhysicalSheet flow.forwardAmplitude
  crossingControlsOppositeCutsAt := fun amplitude _channel _regime =>
    amplitude = flow.forwardAmplitude ∧
      flow.ForwardAmplitudeIsCrossingSymmetric
  highEnergyBoundClosesContourAt := fun amplitude _channel _regime =>
    amplitude = flow.forwardAmplitude ∧
      flow.highEnergyContourClosesFor flow.forwardAmplitude
  dispersionRelationRelatesAt :=
    fun amplitude coefficient spectralData _channel _regime =>
      amplitude = flow.forwardAmplitude ∧
        coefficient = flow.AnomalyDifference ∧
          spectralData = flow.totalCrossSection ∧
            flow.DispersionSumRule
  opticalTheoremRelatesAt :=
    fun amplitude spectralData _channel _regime =>
      amplitude = flow.forwardAmplitude ∧
        spectralData = flow.totalCrossSection ∧ flow.OpticalTheorem
  spectralWeightNonnegativeAt := fun spectralData _channel _regime =>
    spectralData = flow.totalCrossSection ∧ flow.CrossSectionNonnegative
  spectralWeightNonzeroAt := fun spectralData _channel _regime =>
    spectralData = flow.totalCrossSection ∧ flow.NonzeroDilatonScattering
  weightedDispersiveIntegralPositiveAt :=
    fun spectralData _channel _regime =>
      spectralData = flow.totalCrossSection ∧
        flow.PositiveDispersiveIntegral
  selectedCoefficientPositiveAt := fun coefficient _channel _regime =>
    0 < coefficient

def forwardAmplitudePositivityModel
    (flow : RGFlowFramework Scale Mass) :
    ForwardAmplitudePositivityModel
      Unit (Complex → Complex) Real (Real → Real) Unit :=
  flow.toForwardAmplitudePositivityContext.selectedModel

theorem forward_amplitude_positivity_model_retains_paper_semantics
    (flow : RGFlowFramework Scale Mass) :
    flow.toForwardAmplitudePositivityContext
      |>.SelectedForwardAmplitudePositivitySemanticsAt
        flow.forwardAmplitudePositivityModel :=
  rfl

inductive DilatonPositivityTheory where
  | compensatedUnitaryRGFlow
deriving DecidableEq, Repr

inductive DilatonPositivityWorld where
  | selectedDilatonScatteringSector
deriving DecidableEq, Repr

/--
The shared positivity model is used by the compensated unitary RG-flow
description and represents the selected nontrivial dilaton-scattering sector.
The complete a-theorem route remains paper-local.
-/
def toForwardAmplitudePositivityInterpretation
    (flow : RGFlowFramework Scale Mass) :
    ForwardAmplitudePositivityInterpretation
      DilatonPositivityTheory DilatonPositivityWorld
        Unit (Complex → Complex) Real (Real → Real) Unit where
  theoryUsesForwardAmplitudeModel := fun theory model =>
    theory = .compensatedUnitaryRGFlow ∧
      model = flow.forwardAmplitudePositivityModel ∧
        flow.GeneralCompensatorConstruction ∧
          flow.IsUnitary ∧ flow.IsNontrivial
  forwardAmplitudeModelRepresentsWorld := fun model world =>
    model = flow.forwardAmplitudePositivityModel ∧
      world = .selectedDilatonScatteringSector ∧
        flow.IsUnitary ∧ flow.IsNontrivial
  theoryClaim := fun _ model claim =>
    flow.toForwardAmplitudePositivityContext.claimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    flow.toForwardAmplitudePositivityContext.claimHoldsAt model claim

theorem dilaton_positivity_establishes_theory_model_grounding
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (lowEnergy : flow.DilatonLowEnergyTheorem) :
    flow.toForwardAmplitudePositivityContext
      |>.TheoryModelGroundingAt
        flow.toForwardAmplitudePositivityInterpretation
          .compensatedUnitaryRGFlow .selectedDilatonScatteringSector
            () flow.forwardAmplitude flow.AnomalyDifference
              flow.totalCrossSection () := by
  apply
    flow.toForwardAmplitudePositivityContext
      |>.theory_model_inputs_establish_grounding
        flow.toForwardAmplitudePositivityInterpretation
  · exact
      ⟨flow.forward_amplitude_positivity_model_retains_paper_semantics,
        trivial, trivial, rfl, rfl, rfl, lowEnergy⟩
  · exact ⟨rfl, rfl, construction, unitary, nontrivial⟩
  · exact ⟨rfl, rfl, unitary, nontrivial⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem dilaton_low_energy_theorem_realizes_shared_forward_setup
    (flow : RGFlowFramework Scale Mass)
    (lowEnergy : flow.DilatonLowEnergyTheorem) :
    flow.toForwardAmplitudePositivityContext.SelectedForwardChannelSetupAt
      () flow.forwardAmplitude flow.AnomalyDifference () := by
  exact ⟨trivial, trivial, rfl, rfl, rfl, lowEnergy⟩

/--
The shared forward setup retains the paper-local low-energy dilaton theorem
inside its coefficient-assignment fact. Replaying that theorem keeps the
dispersion sum rule dependent on the setup supplied by the shared route.
-/
theorem shared_forward_setup_replays_dilaton_low_energy
    (flow : RGFlowFramework Scale Mass)
    (sharedSetup :
      flow.toForwardAmplitudePositivityContext.SelectedForwardChannelSetupAt
        () flow.forwardAmplitude flow.AnomalyDifference ()) :
    flow.DilatonLowEnergyTheorem := by
  rcases sharedSetup with
    ⟨_valid, _channel, _amplitude, _assignedAmplitude,
      _assignedCoefficient, lowEnergy⟩
  exact lowEnergy

theorem anomaly_difference_positive_from_sum_rule
    (flow : RGFlowFramework Scale Mass)
    (sumRule : flow.DispersionSumRule)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (positiveIntegral : flow.PositiveDispersiveIntegral) :
    0 < flow.AnomalyDifference := by
  have prefactorPositive : 0 < flow.DispersivePrefactor := by
    unfold DispersivePrefactor PositiveDecayConstant at *
    exact div_pos (pow_pos positiveDecayConstant 4) Real.pi_pos
  unfold DispersionSumRule at sumRule
  unfold PositiveDispersiveIntegral at positiveIntegral
  nlinarith

theorem dilaton_dispersion_realizes_shared_nonvacuous_forward_amplitude_positivity
    (flow : RGFlowFramework Scale Mass)
    (lowEnergy : flow.DilatonLowEnergyTheorem)
    (dispersiveAssumptions : flow.HasDispersiveAssumptions)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (optical : flow.OpticalTheorem)
    (crossSection : flow.NontrivialPositiveCrossSection)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion)
    (integralPositivity : flow.PositiveCrossSectionIntegralCalculation) :
    flow.forwardAmplitudePositivityModel
      |>.NonvacuousForwardAmplitudePositivityAt := by
  have positiveIntegral :=
    flow.positive_dispersive_integral_from_cross_section
      crossSection integralPositivity
  have retainedDispersiveAssumptions := dispersiveAssumptions
  rcases dispersiveAssumptions with
    ⟨analytic, crossing, _imaginaryPart, bounded, converges, _source⟩
  have sumRule :=
    flow.cross_section_sum_rule_from_contour_and_optical_theorem
      lowEnergy retainedDispersiveAssumptions optical contour conversion
  have coefficientPositive :=
    flow.anomaly_difference_positive_from_sum_rule
      sumRule positiveDecayConstant positiveIntegral
  exact
    ⟨trivial, trivial, rfl, ⟨rfl, rfl, lowEnergy⟩,
      ⟨rfl, converges⟩, ⟨rfl, analytic⟩, ⟨rfl, crossing⟩,
      ⟨rfl, bounded⟩, ⟨rfl, rfl, rfl, sumRule⟩,
      ⟨rfl, rfl, optical⟩, ⟨rfl, crossSection.1⟩,
      ⟨rfl, crossSection.2⟩, ⟨rfl, positiveIntegral⟩,
      coefficientPositive⟩

theorem dilaton_dispersion_realizes_shared_forward_positivity_route
    (flow : RGFlowFramework Scale Mass)
    (lowEnergy : flow.DilatonLowEnergyTheorem)
    (dispersiveAssumptions : flow.HasDispersiveAssumptions)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (optical : flow.OpticalTheorem)
    (crossSection : flow.NontrivialPositiveCrossSection)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion)
    (integralPositivity : flow.PositiveCrossSectionIntegralCalculation) :
    flow.toForwardAmplitudePositivityContext
      |>.ForwardAmplitudePositivityRouteApplicableAt
        () flow.forwardAmplitude flow.AnomalyDifference
          flow.totalCrossSection () := by
  have positiveIntegral :=
    flow.positive_dispersive_integral_from_cross_section
      crossSection integralPositivity
  have retainedDispersiveAssumptions := dispersiveAssumptions
  rcases dispersiveAssumptions with
    ⟨analytic, crossing, _imaginaryPart, bounded, converges, _source⟩
  have sumRule :=
    flow.cross_section_sum_rule_from_contour_and_optical_theorem
      lowEnergy retainedDispersiveAssumptions optical contour conversion
  exact
    ⟨flow.forward_amplitude_positivity_model_retains_paper_semantics,
      flow.dilaton_low_energy_theorem_realizes_shared_forward_setup lowEnergy,
      fun _ =>
        ⟨⟨rfl, converges⟩, ⟨rfl, analytic⟩, ⟨rfl, crossing⟩,
          ⟨rfl, bounded⟩, ⟨rfl, rfl, rfl, sumRule⟩⟩,
      fun _ =>
        ⟨⟨rfl, rfl, optical⟩, ⟨rfl, crossSection.1⟩,
          ⟨rfl, crossSection.2⟩, ⟨rfl, positiveIntegral⟩⟩,
      fun dispersionRelation positiveIntegralRelation =>
        flow.anomaly_difference_positive_from_sum_rule
          dispersionRelation.2.2.2 positiveDecayConstant
            positiveIntegralRelation.2⟩

theorem dilaton_dispersion_establishes_shared_forward_amplitude_positivity
    (flow : RGFlowFramework Scale Mass)
    (lowEnergy : flow.DilatonLowEnergyTheorem)
    (dispersiveAssumptions : flow.HasDispersiveAssumptions)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (optical : flow.OpticalTheorem)
    (crossSection : flow.NontrivialPositiveCrossSection)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion)
    (integralPositivity : flow.PositiveCrossSectionIntegralCalculation) :
    flow.toForwardAmplitudePositivityContext
      |>.EstablishedForwardAmplitudePositivityAt
        () flow.forwardAmplitude flow.AnomalyDifference
          flow.totalCrossSection () :=
  ⟨flow.forward_amplitude_positivity_model_retains_paper_semantics,
    flow.dilaton_dispersion_realizes_shared_nonvacuous_forward_amplitude_positivity
          lowEnergy dispersiveAssumptions positiveDecayConstant optical
      crossSection contour conversion integralPositivity⟩

/--
The compensated dilaton route structurally explains positivity of the
selected anomaly difference only after the complete analytic, crossing,
contour, optical-theorem, nontrivial-cross-section, weighted-integral, and sum-
rule route is supplied. The endpoint does not itself assert the full
`a`-theorem or identify this coefficient with the Adams et al. coefficient.
-/
theorem
    dilaton_dispersion_realizes_structural_forward_coefficient_positivity
    (flow : RGFlowFramework Scale Mass)
    (lowEnergy : flow.DilatonLowEnergyTheorem)
    (dispersiveAssumptions : flow.HasDispersiveAssumptions)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (optical : flow.OpticalTheorem)
    (crossSection : flow.NontrivialPositiveCrossSection)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion)
    (integralPositivity : flow.PositiveCrossSectionIntegralCalculation) :
    flow.toForwardAmplitudePositivityContext
      |>.DirectStructuralForwardCoefficientPositivityAt
        flow.forwardAmplitudePositivityModel :=
  flow.toForwardAmplitudePositivityContext
    |>.applicable_route_realizes_structural_forward_coefficient_positivity
      flow.forward_amplitude_positivity_model_retains_paper_semantics
      (flow.dilaton_dispersion_realizes_shared_forward_positivity_route
        lowEnergy dispersiveAssumptions positiveDecayConstant optical
          crossSection contour conversion integralPositivity)

/--
The compensated general-flow derivation realizes source-sensitive positivity.
The raw effective-action/anomaly data first produce the low-energy dilaton
amplitude; the theorem then uses the applicable contour/optical route rather
than an `a`-theorem or terminal shared positivity result.
-/
theorem
    compensator_dilaton_inputs_realize_source_structural_forward_coefficient_positivity
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction)
    (lowEnergyData : flow.DilatonLowEnergyData)
    (dispersiveAssumptions : flow.HasDispersiveAssumptions)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (optical : flow.OpticalTheorem)
    (crossSection : flow.NontrivialPositiveCrossSection)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion)
    (integralPositivity : flow.PositiveCrossSectionIntegralCalculation) :
    flow.toForwardAmplitudePositivityContext
      |>.SourceStructuralForwardCoefficientPositivityAt
        flow.forwardAmplitudePositivityModel
        .compensatorAnomalyMatchingDilatonDispersionAndOpticalTheorem
        flow.KomargodskiSchwimmerForwardAmplitudePositivityDerivationObtains := by
  have lowEnergy :=
    flow.low_energy_theorem_from_anomaly_data lowEnergyData
  have sourceRealized :
      flow.KomargodskiSchwimmerForwardAmplitudePositivityDerivationObtains
        .compensatorAnomalyMatchingDilatonDispersionAndOpticalTheorem :=
    ⟨construction, lowEnergyData, dispersiveAssumptions,
      positiveDecayConstant, optical, crossSection, contour, conversion,
        integralPositivity⟩
  exact
    flow.toForwardAmplitudePositivityContext
      |>.source_derivation_and_applicable_route_realize_source_structural_forward_coefficient_positivity
        .compensatorAnomalyMatchingDilatonDispersionAndOpticalTheorem
        flow.KomargodskiSchwimmerForwardAmplitudePositivityDerivationObtains
        sourceRealized
        flow.forward_amplitude_positivity_model_retains_paper_semantics
        (flow.dilaton_dispersion_realizes_shared_forward_positivity_route
          lowEnergy dispersiveAssumptions positiveDecayConstant optical
            crossSection contour conversion integralPositivity)

/--
Original author TeX v1 lines 863-873: the compensated general-flow dilaton
amplitude, positive total cross section, weighted dispersion sum rule, and
strict anomaly-difference result exhibit one direct shared
forward-amplitude positivity model.
-/
theorem dilaton_dispersion_exhibits_nonvacuous_shared_forward_amplitude_positivity
    (flow : RGFlowFramework Scale Mass)
    (lowEnergy : flow.DilatonLowEnergyTheorem)
    (dispersiveAssumptions : flow.HasDispersiveAssumptions)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (optical : flow.OpticalTheorem)
    (crossSection : flow.NontrivialPositiveCrossSection)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion)
    (integralPositivity : flow.PositiveCrossSectionIntegralCalculation) :
    flow.forwardAmplitudePositivityModel
      |>.NonvacuousForwardAmplitudePositivityAt :=
  flow.dilaton_dispersion_realizes_shared_nonvacuous_forward_amplitude_positivity
    lowEnergy dispersiveAssumptions positiveDecayConstant optical
      crossSection contour conversion integralPositivity

theorem dilaton_dispersion_establishes_grounded_forward_amplitude_positivity
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (lowEnergy : flow.DilatonLowEnergyTheorem)
    (dispersiveAssumptions : flow.HasDispersiveAssumptions)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (optical : flow.OpticalTheorem)
    (crossSection : flow.NontrivialPositiveCrossSection)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion)
    (integralPositivity : flow.PositiveCrossSectionIntegralCalculation) :
    flow.toForwardAmplitudePositivityContext
      |>.TheoryModelGroundedForwardAmplitudePositivityAt
        flow.toForwardAmplitudePositivityInterpretation
          .compensatedUnitaryRGFlow .selectedDilatonScatteringSector
            () flow.forwardAmplitude flow.AnomalyDifference
              flow.totalCrossSection () :=
  flow.toForwardAmplitudePositivityContext
    |>.established_positivity_and_grounding_establish_grounded_positivity
      flow.toForwardAmplitudePositivityInterpretation
        (flow.dilaton_dispersion_establishes_shared_forward_amplitude_positivity
          lowEnergy dispersiveAssumptions positiveDecayConstant optical
            crossSection contour conversion integralPositivity)
        (flow.dilaton_positivity_establishes_theory_model_grounding
          construction unitary nontrivial lowEnergy)

theorem grounded_dilaton_positivity_transfers_every_shared_claim
    (flow : RGFlowFramework Scale Mass)
    (grounded :
      flow.toForwardAmplitudePositivityContext
        |>.TheoryModelGroundedForwardAmplitudePositivityAt
          flow.toForwardAmplitudePositivityInterpretation
            .compensatedUnitaryRGFlow .selectedDilatonScatteringSector
              () flow.forwardAmplitude flow.AnomalyDifference
                flow.totalCrossSection ()) :
    ∀ claim : ForwardAmplitudePositivityClaim,
      (flow.toForwardAmplitudePositivityContext.toTheoryModelContext
        flow.toForwardAmplitudePositivityInterpretation
        |>.theoryEntails
          (ForwardAmplitudePositivityContext.theoryAt
            DilatonPositivityTheory.compensatedUnitaryRGFlow
              flow.forwardAmplitudePositivityModel)
          claim ()) ∧
        (flow.toForwardAmplitudePositivityContext.toTheoryModelContext
          flow.toForwardAmplitudePositivityInterpretation
          |>.trueIn
            (ForwardAmplitudePositivityContext.worldAt
              DilatonPositivityWorld.selectedDilatonScatteringSector
                flow.forwardAmplitudePositivityModel)
            claim ()) :=
  flow.toForwardAmplitudePositivityContext
    |>.grounded_positivity_transfers_all_claims_to_theory_and_world
      flow.toForwardAmplitudePositivityInterpretation grounded

def toSharedContext
    (flow : RGFlowFramework Scale Mass) :
    RGEndpointMonotonicityContext
      Description (RGFlowFramework Scale Mass) FixedPoint Scale
        AnomalyKind Real Unit where
  selectedDescription := .originalMatterFlow
  selectedFlow := flow
  selectedUltravioletFixedPoint := .ultraviolet
  selectedInfraredFixedPoint := .infrared
  selectedUltravioletScale := flow.ultravioletScale
  selectedInfraredScale := flow.infraredScale
  selectedQuantity := .eulerA
  selectedUltravioletValue := flow.AUV
  selectedInfraredValue := flow.AIR
  selectedRegime := ()
  validity :=
    { validAt := fun description _ =>
        description = .originalMatterFlow }
  admissibleFlowAt := fun description candidate _ =>
    description = .originalMatterFlow ∧
      candidate = flow ∧ candidate.GeneralCompensatorConstruction
  fixedPointAt := fun candidate fixedPoint scale _ =>
    candidate = flow ∧
      match fixedPoint with
      | .ultraviolet =>
          scale = candidate.ultravioletScale ∧
            candidate.effectiveDescriptionAt
              .ultraviolet .ultravioletCFTWithDilaton
      | .infrared =>
          scale = candidate.infraredScale ∧
            candidate.effectiveDescriptionAt
              .infrared .infraredCFTWithDilaton
  flowsFromToAt := fun candidate ultravioletPoint infraredPoint _ =>
    candidate = flow ∧ ultravioletPoint = .ultraviolet ∧
      infraredPoint = .infrared ∧ candidate.IsUnitary
  nontrivialFlowAt := fun candidate _ =>
    candidate = flow ∧ candidate.IsNontrivial
  scaleAboveAt := fun high low _ => flow.scaleAbove high low
  runningQuantityValueAt := fun candidate quantity scale value _ =>
    candidate = flow ∧ quantity = .eulerA ∧
      candidate.runningA scale = value
  fixedPointQuantityValueAt := fun candidate quantity fixedPoint value _ =>
    candidate = flow ∧ quantity = .eulerA ∧
      candidate.anomaly fixedPoint quantity = value
  noGreaterThan := (· ≤ ·)
  strictlyLessThan := (· < ·)

def sharedModel
    (flow : RGFlowFramework Scale Mass) :
    RGEndpointMonotonicityModel
      Description (RGFlowFramework Scale Mass) FixedPoint Scale
        AnomalyKind Real Unit :=
  flow.toSharedContext.selectedModel

theorem shared_rg_endpoint_model_retains_exact_paper_semantics
    (flow : RGFlowFramework Scale Mass) :
    flow.toSharedContext
      |>.SelectedRGEndpointMonotonicitySemanticsAt flow.sharedModel :=
  rfl

inductive ATheoremTheory where
  | compensatedUnitaryMatterFlow
deriving DecidableEq, Repr

inductive ATheoremWorld where
  | selectedNontrivialMatterFlow
deriving DecidableEq, Repr

def toRGEndpointMonotonicityInterpretation
    (flow : RGFlowFramework Scale Mass) :
    RGEndpointMonotonicityInterpretation
      ATheoremTheory ATheoremWorld
        Description (RGFlowFramework Scale Mass) FixedPoint Scale
          AnomalyKind Real Unit where
  theoryUsesRGModel := fun theory model =>
    theory = .compensatedUnitaryMatterFlow ∧
      model = flow.sharedModel ∧
        flow.GeneralCompensatorConstruction ∧
          flow.IsUnitary
  rgModelRepresentsWorld := fun model world =>
    world = .selectedNontrivialMatterFlow ∧
      model = flow.sharedModel ∧
        flow.IsUnitary ∧
          flow.IsNontrivial
  theoryClaim := fun _ model claim =>
    flow.toSharedContext
      |>.RGEndpointMonotonicityClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    flow.toSharedContext
      |>.RGEndpointMonotonicityClaimHoldsAt model claim

theorem general_flow_setup_realizes_shared_setup
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (scaleOrder :
      flow.scaleAbove flow.ultravioletScale flow.infraredScale) :
    flow.toSharedContext.SelectedFlowSetupAt flow.sharedModel := by
  rcases construction with
    ⟨origin, replacement, unitVEV, recovered, anomalyAbsent, weak,
      ultravioletDescription, infraredDescription, vacuumEnergy⟩
  have rebuilt :
      flow.GeneralCompensatorConstruction :=
    ⟨origin, replacement, unitVEV, recovered, anomalyAbsent, weak,
      ultravioletDescription, infraredDescription, vacuumEnergy⟩
  exact
    ⟨rfl, ⟨rfl, rfl, rebuilt⟩,
      ⟨rfl, rfl, ultravioletDescription⟩,
      ⟨rfl, rfl, infraredDescription⟩,
      ⟨rfl, rfl, rfl, unitary⟩,
      ⟨rfl, nontrivial⟩, scaleOrder⟩

theorem monotone_a_function_realizes_shared_endpoint_bridge
    (flow : RGFlowFramework Scale Mass)
    (monotone : flow.MonotoneAFunction) :
    flow.toSharedContext.EndpointIdentificationAt flow.sharedModel := by
  intro _sharedSetup
  exact
    ⟨⟨rfl, rfl, monotone.1.1⟩,
      ⟨rfl, rfl, monotone.1.2⟩,
      ⟨rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl⟩⟩

theorem general_flow_conclusion_realizes_shared_monotonicity_calculation
    (flow : RGFlowFramework Scale Mass)
    (conclusion : flow.GeneralFlowConclusion) :
    flow.toSharedContext.RunningMonotonicityCalculationAt
      flow.sharedModel := by
  intro _setup
  constructor
  · intro high low highValue lowValue above highAt lowAt
    rcases highAt with ⟨_, _, highValueEq⟩
    rcases lowAt with ⟨_, _, lowValueEq⟩
    rw [← highValueEq, ← lowValueEq]
    exact conclusion.2.2.1 high low above
  · exact ⟨conclusion.1, ne_of_lt conclusion.1⟩

/--
The compensated-flow setup and paper-local conclusion construct the shared
raw endpoint route before an established endpoint is packaged.
-/
theorem general_flow_conclusion_makes_shared_rg_endpoint_route_applicable
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (scaleOrder :
      flow.scaleAbove flow.ultravioletScale flow.infraredScale)
    (conclusion : flow.GeneralFlowConclusion) :
    flow.toSharedContext.RGEndpointMonotonicityRouteApplicableAt
      flow.sharedModel := by
  have setup :=
    flow.general_flow_setup_realizes_shared_setup
      construction unitary nontrivial scaleOrder
  have endpoint :=
    flow.monotone_a_function_realizes_shared_endpoint_bridge
      conclusion.2
  have calculation :=
    flow.general_flow_conclusion_realizes_shared_monotonicity_calculation
      conclusion
  exact
    ⟨flow.shared_rg_endpoint_model_retains_exact_paper_semantics,
      setup, endpoint, calculation⟩

theorem general_flow_conclusion_establishes_shared_rg_endpoint_monotonicity
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (scaleOrder :
      flow.scaleAbove flow.ultravioletScale flow.infraredScale)
    (conclusion : flow.GeneralFlowConclusion) :
    flow.toSharedContext.EstablishedRGEndpointMonotonicityAt
      flow.sharedModel := by
  exact
    flow.toSharedContext
      |>.applicable_route_establishes_endpoint_monotonicity
        (flow
          |>.general_flow_conclusion_makes_shared_rg_endpoint_route_applicable
            construction unitary nontrivial scaleOrder conclusion)

theorem
    general_flow_conclusion_exhibits_nonvacuous_shared_rg_endpoint_monotonicity
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (scaleOrder :
      flow.scaleAbove flow.ultravioletScale flow.infraredScale)
    (conclusion : flow.GeneralFlowConclusion) :
    flow.sharedModel.NonvacuousRGEndpointMonotonicityAt :=
  flow.toSharedContext
    |>.established_endpoint_monotonicity_exhibits_nonvacuous_endpoint_monotonicity
      (flow.general_flow_conclusion_establishes_shared_rg_endpoint_monotonicity
        construction unitary nontrivial scaleOrder conclusion)

/--
The selected compensated nontrivial flow realizes the complete shared setup.
-/
theorem general_flow_setup_realizes_shared_selected_rg_endpoint_setup
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (scaleOrder :
      flow.scaleAbove flow.ultravioletScale flow.infraredScale) :
    flow.toSharedContext.SelectedRGEndpointSetupAt flow.sharedModel :=
  ⟨flow.shared_rg_endpoint_model_retains_exact_paper_semantics,
    flow.general_flow_setup_realizes_shared_setup
      construction unitary nontrivial scaleOrder⟩

theorem general_flow_setup_establishes_theory_model_grounding
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (scaleOrder :
      flow.scaleAbove flow.ultravioletScale flow.infraredScale) :
    flow.toSharedContext
      |>.TheoryModelGroundingAt
        flow.toRGEndpointMonotonicityInterpretation
          .compensatedUnitaryMatterFlow .selectedNontrivialMatterFlow
            flow.sharedModel := by
  apply
    flow.toSharedContext.theory_model_inputs_establish_grounding
      flow.toRGEndpointMonotonicityInterpretation
  · exact
      flow
        |>.general_flow_setup_realizes_shared_selected_rg_endpoint_setup
          construction unitary nontrivial scaleOrder
  · exact ⟨rfl, rfl, construction, unitary⟩
  · exact ⟨rfl, rfl, unitary, nontrivial⟩
  · intro claim modelConclusion
    exact modelConclusion
  · intro claim modelConclusion
    exact modelConclusion

theorem general_flow_conclusion_establishes_grounded_shared_rg_endpoint_monotonicity
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (scaleOrder :
      flow.scaleAbove flow.ultravioletScale flow.infraredScale)
    (conclusion : flow.GeneralFlowConclusion) :
    flow.toSharedContext
      |>.TheoryModelGroundedRGEndpointMonotonicityAt
        flow.toRGEndpointMonotonicityInterpretation
          .compensatedUnitaryMatterFlow .selectedNontrivialMatterFlow
            flow.sharedModel := by
  exact
    flow.toSharedContext
      |>.established_result_and_grounding_establish_grounded_result
        flow.toRGEndpointMonotonicityInterpretation
        .compensatedUnitaryMatterFlow .selectedNontrivialMatterFlow
        flow.sharedModel
        (flow.general_flow_conclusion_establishes_shared_rg_endpoint_monotonicity
          construction unitary nontrivial scaleOrder conclusion)
        (flow.general_flow_setup_establishes_theory_model_grounding
          construction unitary nontrivial scaleOrder)

theorem grounded_general_flow_transfers_every_shared_claim
    (flow : RGFlowFramework Scale Mass)
    (grounded :
      flow.toSharedContext
        |>.TheoryModelGroundedRGEndpointMonotonicityAt
          flow.toRGEndpointMonotonicityInterpretation
            .compensatedUnitaryMatterFlow .selectedNontrivialMatterFlow
              flow.sharedModel) :
    ∀ claim : RGEndpointMonotonicityClaim,
      (flow.toSharedContext
        |>.toTheoryModelContext flow.toRGEndpointMonotonicityInterpretation
        |>.theoryEntails
          (RGEndpointMonotonicityContext.rgTheoryAt
            ATheoremTheory.compensatedUnitaryMatterFlow flow.sharedModel)
          claim ()) ∧
        (flow.toSharedContext
          |>.toTheoryModelContext flow.toRGEndpointMonotonicityInterpretation
          |>.trueIn
            (RGEndpointMonotonicityContext.rgWorldAt
              ATheoremWorld.selectedNontrivialMatterFlow flow.sharedModel)
            claim ()) :=
  flow.toSharedContext
    |>.grounded_endpoint_monotonicity_transfers_all_claims
      flow.toRGEndpointMonotonicityInterpretation grounded

/--
The full source-ordered four-dimensional route constructs the shared raw
endpoint route before an established endpoint is packaged.
-/
theorem general_unitary_rg_flow_makes_shared_rg_endpoint_route_applicable
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction)
    (totalMatching : flow.totalAnomalyMatched .eulerA)
    (matching : flow.CompensatorAnomalyMatchingPrinciple)
    (dispersiveAssumptions : flow.HasDispersiveAssumptions)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (unitarityPrinciple : flow.UnitarityCrossSectionPrinciple)
    (scatteringPrinciple : flow.NontrivialScatteringPrinciple)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion)
    (integralPositivity : flow.PositiveCrossSectionIntegralCalculation)
    (runningData : flow.DispersiveRunningFunctionData)
    (scaleOrder :
      flow.scaleAbove flow.ultravioletScale flow.infraredScale) :
    flow.toSharedContext.RGEndpointMonotonicityRouteApplicableAt
      flow.sharedModel := by
  have conclusion :=
    flow.general_unitary_rg_flow_obeys_a_theorem
      construction totalMatching matching dispersiveAssumptions
        positiveDecayConstant unitary nontrivial unitarityPrinciple
          scatteringPrinciple contour conversion integralPositivity
            runningData
  exact
    flow
      |>.general_flow_conclusion_makes_shared_rg_endpoint_route_applicable
        construction unitary nontrivial scaleOrder conclusion

theorem general_unitary_rg_flow_establishes_shared_rg_endpoint_monotonicity
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction)
    (totalMatching : flow.totalAnomalyMatched .eulerA)
    (matching : flow.CompensatorAnomalyMatchingPrinciple)
    (dispersiveAssumptions : flow.HasDispersiveAssumptions)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (unitarityPrinciple : flow.UnitarityCrossSectionPrinciple)
    (scatteringPrinciple : flow.NontrivialScatteringPrinciple)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion)
    (integralPositivity : flow.PositiveCrossSectionIntegralCalculation)
    (runningData : flow.DispersiveRunningFunctionData)
    (scaleOrder :
      flow.scaleAbove flow.ultravioletScale flow.infraredScale) :
    flow.toSharedContext.EstablishedRGEndpointMonotonicityAt
      flow.sharedModel := by
  exact
    flow.toSharedContext
      |>.applicable_route_establishes_endpoint_monotonicity
        (flow
          |>.general_unitary_rg_flow_makes_shared_rg_endpoint_route_applicable
            construction totalMatching matching dispersiveAssumptions
              positiveDecayConstant unitary nontrivial unitarityPrinciple
                scatteringPrinciple contour conversion integralPositivity
                  runningData scaleOrder)

/--
The full raw four-dimensional route structurally explains the selected strict
endpoint decrease without consuming an established shared endpoint.
-/
theorem
    general_unitary_rg_flow_realizes_structural_rg_endpoint_monotonicity_explanation
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction)
    (totalMatching : flow.totalAnomalyMatched .eulerA)
    (matching : flow.CompensatorAnomalyMatchingPrinciple)
    (dispersiveAssumptions : flow.HasDispersiveAssumptions)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (unitarityPrinciple : flow.UnitarityCrossSectionPrinciple)
    (scatteringPrinciple : flow.NontrivialScatteringPrinciple)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion)
    (integralPositivity : flow.PositiveCrossSectionIntegralCalculation)
    (runningData : flow.DispersiveRunningFunctionData)
    (scaleOrder :
      flow.scaleAbove flow.ultravioletScale flow.infraredScale) :
    flow.toSharedContext
      |>.DirectStructuralRGEndpointMonotonicityExplanationAt
        flow.sharedModel :=
  flow.toSharedContext
    |>.applicable_route_realizes_structural_rg_endpoint_monotonicity_explanation
      (flow
        |>.general_unitary_rg_flow_makes_shared_rg_endpoint_route_applicable
          construction totalMatching matching dispersiveAssumptions
            positiveDecayConstant unitary nontrivial unitarityPrinciple
              scatteringPrinciple contour conversion integralPositivity
                runningData scaleOrder)

/--
The typed Komargodski-Schwimmer source reconstructs the raw shared route
rather than storing a completed endpoint or ordinary explanation.
-/
theorem
    komargodski_schwimmer_rg_source_derivation_makes_shared_route_applicable
    (flow : RGFlowFramework Scale Mass)
    (source :
      flow.KomargodskiSchwimmerRGEndpointDerivationObtains
        .compensatorDilatonDispersionAndRunningTail) :
    flow.toSharedContext.RGEndpointMonotonicityRouteApplicableAt
      flow.sharedModel := by
  rcases source with
    ⟨construction, totalMatching, matching, dispersiveAssumptions,
      positiveDecayConstant, unitary, nontrivial, unitarityPrinciple,
      scatteringPrinciple, contour, conversion, integralPositivity,
      runningData, scaleOrder⟩
  exact
    flow
      |>.general_unitary_rg_flow_makes_shared_rg_endpoint_route_applicable
        construction totalMatching matching dispersiveAssumptions
          positiveDecayConstant unitary nontrivial unitarityPrinciple
            scatteringPrinciple contour conversion integralPositivity
              runningData scaleOrder

/--
The typed four-dimensional derivation realizes the stronger source-sensitive
structural explanation without identifying it with Zamolodchikov's
stress-tensor route.
-/
theorem
    general_unitary_rg_flow_source_inputs_realize_source_structural_rg_endpoint_monotonicity_explanation
    (flow : RGFlowFramework Scale Mass)
    (source :
      flow.KomargodskiSchwimmerRGEndpointDerivationObtains
        .compensatorDilatonDispersionAndRunningTail) :
    flow.toSharedContext
      |>.DirectSourceStructuralRGEndpointMonotonicityExplanationAt
        flow.sharedModel .compensatorDilatonDispersionAndRunningTail
        flow.KomargodskiSchwimmerRGEndpointDerivationObtains := by
  apply
    flow.toSharedContext
      |>.source_derivation_and_applicable_route_realize_source_structural_rg_endpoint_monotonicity_explanation
        flow.sharedModel .compensatorDilatonDispersionAndRunningTail
        flow.KomargodskiSchwimmerRGEndpointDerivationObtains
  · exact source
  · exact
      flow
        |>.komargodski_schwimmer_rg_source_derivation_makes_shared_route_applicable
          source

theorem
    general_unitary_rg_flow_exhibits_nonvacuous_shared_rg_endpoint_monotonicity
    (flow : RGFlowFramework Scale Mass)
    (construction : flow.GeneralCompensatorConstruction)
    (totalMatching : flow.totalAnomalyMatched .eulerA)
    (matching : flow.CompensatorAnomalyMatchingPrinciple)
    (dispersiveAssumptions : flow.HasDispersiveAssumptions)
    (positiveDecayConstant : flow.PositiveDecayConstant)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (unitarityPrinciple : flow.UnitarityCrossSectionPrinciple)
    (scatteringPrinciple : flow.NontrivialScatteringPrinciple)
    (contour : flow.ContourDispersionCalculation)
    (conversion : flow.OpticalTheoremIntegralConversion)
    (integralPositivity : flow.PositiveCrossSectionIntegralCalculation)
    (runningData : flow.DispersiveRunningFunctionData)
    (scaleOrder :
      flow.scaleAbove flow.ultravioletScale flow.infraredScale) :
    flow.sharedModel.NonvacuousRGEndpointMonotonicityAt :=
  flow.toSharedContext
    |>.established_endpoint_monotonicity_exhibits_nonvacuous_endpoint_monotonicity
      (flow.general_unitary_rg_flow_establishes_shared_rg_endpoint_monotonicity
        construction totalMatching matching dispersiveAssumptions
          positiveDecayConstant unitary nontrivial unitarityPrinciple
            scatteringPrinciple contour conversion integralPositivity
              runningData scaleOrder)

theorem grounded_general_flow_transfers_shared_conclusion
    (flow : RGFlowFramework Scale Mass)
    {Theory : Type u}
    {World : Type u}
    (interpretation :
      RGEndpointMonotonicityInterpretation
        Theory World Description (RGFlowFramework Scale Mass)
          FixedPoint Scale AnomalyKind Real Unit)
    (theory : Theory)
    (world : World)
    (construction : flow.GeneralCompensatorConstruction)
    (unitary : flow.IsUnitary)
    (nontrivial : flow.IsNontrivial)
    (scaleOrder :
      flow.scaleAbove flow.ultravioletScale flow.infraredScale)
    (conclusion : flow.GeneralFlowConclusion)
    (grounding :
      flow.toSharedContext.TheoryModelGroundingAt
        interpretation theory world flow.sharedModel) :
    flow.toSharedContext
      |>.TheoryModelGroundedRGEndpointMonotonicityAt
        interpretation theory world flow.sharedModel := by
  exact
    ⟨flow.general_flow_conclusion_establishes_shared_rg_endpoint_monotonicity
        construction unitary nontrivial scaleOrder conclusion,
      grounding⟩

/-- The free scalar flows from one massless UV scalar to the empty IR theory. -/
def FreeScalarEndpointAnomalies
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.origin = .freeMassiveScalar ∧
    flow.AUV = freeScalarEulerAnomaly ∧
    flow.AIR = 0

/--
The final Appendix B effective action is read as the normalized Euler-anomaly
difference of the matter flow.
-/
def FreeScalarAnomalyReadOff
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData) : Prop :=
  data.fourDerivativeEffectiveCoefficient =
    2 * flow.AnomalyDifference

/--
Appendix B's explicit one-loop check. The loop integration is an imported
calculation, but its compensated coupling, source, coefficients, endpoint
anomalies, and pair threshold are all represented exactly.
-/
def FreeScalarCompensatedSetup
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData) : Prop :=
  data.PositiveMass ∧
    flow.IsWeakSpectatorLimit ∧
    data.HasCompensatedMassCoupling ∧
    data.HasPaperFluctuationSource

def FreeScalarOneLoopCalculation
    (_flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData) : Prop :=
  data.HasPaperOneLoopCoefficients

def FreeScalarDispersionThreshold
    (_flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData) : Prop :=
  data.HasPairProductionThreshold

def FreeScalarAnomalyCheck
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData) : Prop :=
  flow.FreeScalarEndpointAnomalies ∧
    flow.FreeScalarAnomalyReadOff data

/-- The Appendix B endpoint retains the compensated scalar setup. -/
def FreeScalarATheoremConclusion
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData) : Prop :=
  flow.FreeScalarCompensatedSetup data ∧
    flow.FreeScalarOneLoopCalculation data ∧
      flow.FreeScalarAnomalyCheck data ∧
        flow.ATheoremConclusion

def FreeMassiveScalarCalculation
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData) : Prop :=
  flow.FreeScalarCompensatedSetup data ∧
    flow.FreeScalarOneLoopCalculation data ∧
    flow.FreeScalarDispersionThreshold data ∧
    flow.FreeScalarEndpointAnomalies

theorem free_scalar_endpoint_difference_is_paper_value
    (flow : RGFlowFramework Scale Mass)
    (endpoints : flow.FreeScalarEndpointAnomalies) :
    flow.AnomalyDifference = freeScalarEulerAnomaly := by
  rcases endpoints with ⟨_, ultraviolet, infrared⟩
  unfold AnomalyDifference
  rw [ultraviolet, infrared]
  ring

theorem free_scalar_loop_coefficient_matches_endpoint_anomaly_difference
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData)
    (coefficients : flow.FreeScalarOneLoopCalculation data)
    (endpoints : flow.FreeScalarEndpointAnomalies) :
    flow.FreeScalarAnomalyReadOff data := by
  unfold FreeScalarOneLoopCalculation at coefficients
  unfold FreeScalarAnomalyReadOff
  rw [coefficients.2.2,
    flow.free_scalar_endpoint_difference_is_paper_value endpoints]
  exact free_scalar_four_derivative_coefficient_matches_anomaly

theorem free_scalar_anomaly_check_from_one_loop
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData)
    (coefficients : flow.FreeScalarOneLoopCalculation data)
    (endpoints : flow.FreeScalarEndpointAnomalies) :
    flow.FreeScalarAnomalyCheck data :=
  ⟨endpoints,
    flow.free_scalar_loop_coefficient_matches_endpoint_anomaly_difference
      data coefficients endpoints⟩

theorem free_scalar_anomaly_check_obeys_a_theorem
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData)
    (coefficients : flow.FreeScalarOneLoopCalculation data)
    (anomalyCheck : flow.FreeScalarAnomalyCheck data) :
    flow.ATheoremConclusion := by
  have coefficientValue := coefficients.2.2
  have coefficientMatches := anomalyCheck.2
  have anomalyPositive := free_scalar_euler_anomaly_positive
  unfold FreeScalarAnomalyReadOff at coefficientMatches
  rw [coefficientValue,
    free_scalar_four_derivative_coefficient_matches_anomaly] at coefficientMatches
  unfold AnomalyDifference ATheoremConclusion AUV AIR at *
  linarith

theorem free_scalar_setup_and_anomaly_check_yield_scoped_a_theorem
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData)
    (setup : flow.FreeScalarCompensatedSetup data)
    (coefficients : flow.FreeScalarOneLoopCalculation data)
    (anomalyCheck : flow.FreeScalarAnomalyCheck data) :
    flow.FreeScalarATheoremConclusion data :=
  ⟨setup, coefficients, anomalyCheck,
    flow.free_scalar_anomaly_check_obeys_a_theorem
      data coefficients anomalyCheck⟩

theorem appendix_b_conclusion_retains_the_actual_one_loop_coefficients
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData)
    (conclusion : flow.FreeScalarATheoremConclusion data) :
    data.HasPaperOneLoopCoefficients :=
  conclusion.2.1

theorem free_massive_scalar_check_obeys_a_theorem
    (flow : RGFlowFramework Scale Mass)
    (data : FreeScalarOneLoopData)
    (calculation : flow.FreeMassiveScalarCalculation data) :
    flow.ATheoremConclusion := by
  rcases calculation with
    ⟨_, coefficients, _, endpoints⟩
  have anomalyCheck :=
    flow.free_scalar_anomaly_check_from_one_loop
      data coefficients endpoints
  exact flow.free_scalar_anomaly_check_obeys_a_theorem
    data coefficients anomalyCheck

def GradientFlowQuestionRemainsOpen
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.gradientFlowQuestionOpenFor flow.origin

/-- The selected `μ` is genuinely between the UV and IR endpoints. -/
def SelectedIntermediateScaleWindow
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.scaleAbove flow.ultravioletScale flow.selectedIntermediateScale ∧
    flow.scaleAbove flow.selectedIntermediateScale flow.infraredScale

/-- The paper's running `a(μ)` comes from its local effective-action route. -/
def RunningAUsesLocalEffectiveAction
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.runningAConstruction = .localEffectiveAction

/-- Cardy's candidate is the global trace integral over the four-sphere. -/
def CardySphereTraceUsesGlobalIntegral
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.cardySphereTraceConstruction = .globalSphereTraceIntegral

/-- Both quantities have the same UV and IR fixed-point values. -/
def CardySphereTraceAgreesAtFixedPoints
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.cardySphereTraceQuantity flow.ultravioletScale =
      flow.runningA flow.ultravioletScale ∧
    flow.cardySphereTraceQuantity flow.infraredScale =
      flow.runningA flow.infraredScale

/-- The precise intermediate-scale identification left unresolved in §5. -/
def CardyIntermediateScaleIdentificationAt
    (flow : RGFlowFramework Scale Mass) (scale : Scale) : Prop :=
  flow.runningA scale = flow.cardySphereTraceQuantity scale

def CardyIntermediateScaleRelationRemainsOpen
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.SelectedIntermediateScaleWindow ∧
    flow.RunningAUsesLocalEffectiveAction ∧
      flow.CardySphereTraceUsesGlobalIntegral ∧
        flow.CardySphereTraceAgreesAtFixedPoints ∧
          flow.cardyIntermediateScaleQuestionOpenFor
            flow.origin flow.selectedIntermediateScale
              (flow.CardyIntermediateScaleIdentificationAt
                flow.selectedIntermediateScale)

/--
The open-question marker retains the local/global distinction, endpoint
agreement, and the exact equality being asked about; it is not an opaque
paper-label proposition.
-/
theorem cardy_intermediate_scale_question_retains_typed_comparison
    (flow : RGFlowFramework Scale Mass)
    (openQuestion : flow.CardyIntermediateScaleRelationRemainsOpen) :
    flow.SelectedIntermediateScaleWindow ∧
      flow.RunningAUsesLocalEffectiveAction ∧
        flow.CardySphereTraceUsesGlobalIntegral ∧
          flow.CardySphereTraceAgreesAtFixedPoints ∧
            flow.cardyIntermediateScaleQuestionOpenFor
              flow.origin flow.selectedIntermediateScale
                (flow.runningA flow.selectedIntermediateScale =
                  flow.cardySphereTraceQuantity
                    flow.selectedIntermediateScale) := by
  simpa [CardyIntermediateScaleRelationRemainsOpen,
    CardyIntermediateScaleIdentificationAt] using openQuestion

def CorrelatorOnlyProofRemainsOpen
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.correlatorOnlyProofQuestionOpenFor flow.origin

def OddDimensionalAnalogueRemainsOpen
    (flow : RGFlowFramework Scale Mass) : Prop :=
  flow.oddDimensionalAnalogueQuestionOpenIn 3

end RGFlowFramework

namespace CardyIntermediateScaleData

/-- A finite scale line used to test the endpoint/intermediate distinction. -/
inductive ScalePoint where
  | ultraviolet
  | intermediate
  | infrared
deriving DecidableEq, Repr

def localRunningA : ScalePoint → Real
  | .ultraviolet => 2
  | .intermediate => 1
  | .infrared => 0

def globalSphereTraceQuantity : ScalePoint → Real
  | .ultraviolet => 2
  | .intermediate => 7
  | .infrared => 0

/--
Coincidence at both fixed points does not identify the local and global
quantities at an intermediate scale.
-/
theorem endpoint_agreement_does_not_supply_intermediate_cardy_identification :
    globalSphereTraceQuantity .ultraviolet = localRunningA .ultraviolet ∧
      globalSphereTraceQuantity .infrared = localRunningA .infrared ∧
        localRunningA .intermediate ≠
          globalSphereTraceQuantity .intermediate := by
  norm_num [globalSphereTraceQuantity, localRunningA]

end CardyIntermediateScaleData


namespace ATheoremCountermodels

structure ReducedDilatonDispersionReadout where
  ultravioletEulerAnomalyValue : Real
  infraredEulerAnomalyValue : Real
  positiveCrossSectionIntegralValue : Real
  imaginaryForwardAmplitudeValue : Real

def ReducedDilatonDispersionReadout.HasPositiveCrossSectionIntegral
    (readout : ReducedDilatonDispersionReadout) : Prop :=
  0 < readout.positiveCrossSectionIntegralValue

def ReducedDilatonDispersionReadout.HasAnomalyDispersionSumRule
    (readout : ReducedDilatonDispersionReadout) : Prop :=
  readout.ultravioletEulerAnomalyValue -
      readout.infraredEulerAnomalyValue =
    readout.positiveCrossSectionIntegralValue

def ReducedDilatonDispersionReadout.HasOpticalTheoremIdentification
    (readout : ReducedDilatonDispersionReadout) : Prop :=
  readout.imaginaryForwardAmplitudeValue =
    readout.positiveCrossSectionIntegralValue

noncomputable def positiveCrossSectionWithoutAnomalySumRule :
    ReducedDilatonDispersionReadout where
  ultravioletEulerAnomalyValue := 1
  infraredEulerAnomalyValue := 2
  positiveCrossSectionIntegralValue := 1
  imaginaryForwardAmplitudeValue := 0

theorem positive_cross_section_does_not_supply_the_anomaly_dispersion_sum_rule :
    positiveCrossSectionWithoutAnomalySumRule.HasPositiveCrossSectionIntegral ∧
      ¬positiveCrossSectionWithoutAnomalySumRule.HasAnomalyDispersionSumRule := by
  norm_num [
    ReducedDilatonDispersionReadout.HasPositiveCrossSectionIntegral,
    ReducedDilatonDispersionReadout.HasAnomalyDispersionSumRule,
    positiveCrossSectionWithoutAnomalySumRule]

theorem positive_cross_section_does_not_supply_the_optical_theorem_identity :
    positiveCrossSectionWithoutAnomalySumRule.HasPositiveCrossSectionIntegral ∧
      ¬positiveCrossSectionWithoutAnomalySumRule.HasOpticalTheoremIdentification := by
  norm_num [
    ReducedDilatonDispersionReadout.HasPositiveCrossSectionIntegral,
    ReducedDilatonDispersionReadout.HasOpticalTheoremIdentification,
    positiveCrossSectionWithoutAnomalySumRule]

structure ReducedRunningAnomalyReadout where
  ultravioletValue : Real
  intermediateValue : Real
  infraredValue : Real

def ReducedRunningAnomalyReadout.HasStrictEndpointDecrease
    (readout : ReducedRunningAnomalyReadout) : Prop :=
  readout.infraredValue < readout.ultravioletValue

def ReducedRunningAnomalyReadout.HasMonotoneRunningFunction
    (readout : ReducedRunningAnomalyReadout) : Prop :=
  readout.intermediateValue ≤ readout.ultravioletValue ∧
    readout.infraredValue ≤ readout.intermediateValue

noncomputable def orderedEndpointsWithNonmonotoneIntermediateScale :
    ReducedRunningAnomalyReadout where
  ultravioletValue := 3
  intermediateValue := 4
  infraredValue := 1

theorem endpoint_anomaly_ordering_does_not_construct_a_monotone_running_function :
    orderedEndpointsWithNonmonotoneIntermediateScale.HasStrictEndpointDecrease ∧
      ¬orderedEndpointsWithNonmonotoneIntermediateScale.HasMonotoneRunningFunction := by
  norm_num [
    ReducedRunningAnomalyReadout.HasStrictEndpointDecrease,
    ReducedRunningAnomalyReadout.HasMonotoneRunningFunction,
    orderedEndpointsWithNonmonotoneIntermediateScale]

def HasNontrivialWeylMetricRescaling
    (readout : WeylCompensatorAnomalyReadout) : Prop :=
  readout.weylScaleFactorValue ≠ 1 /\
    readout.transformedMetricScaleValue =
      readout.weylScaleFactorValue ^ 2 * readout.originalMetricScaleValue

def HasWeylInvariantCompensatedMetric
    (readout : WeylCompensatorAnomalyReadout) : Prop :=
  readout.transformedCompensatorValue ^ 2 *
      readout.transformedMetricScaleValue =
    readout.originalCompensatorValue ^ 2 *
      readout.originalMetricScaleValue

def HasMatchedEulerAnomalyContribution
    (readout : WeylCompensatorAnomalyReadout) : Prop :=
  readout.eulerContributionValue =
    readout.ultravioletEulerAnomalyValue -
      readout.infraredEulerAnomalyValue

def HasOnShellTrivialInvariantContribution
    (readout : WeylCompensatorAnomalyReadout) : Prop :=
  readout.invariantOnShellContributionValue = 0

def HasZeroFlatSpaceWeylContribution
    (readout : WeylCompensatorAnomalyReadout) : Prop :=
  readout.weylContributionValue = 0

def HasZeroSchemeContactContribution
    (readout : WeylCompensatorAnomalyReadout) : Prop :=
  readout.schemeContactContributionValue = 0

def HasChangingWeylAnomaly
    (readout : WeylCompensatorAnomalyReadout) : Prop :=
  readout.ultravioletWeylAnomalyValue ≠
    readout.infraredWeylAnomalyValue

def HasPrintedForwardAmplitudeNormalization
    (readout : WeylCompensatorAnomalyReadout) : Prop :=
  readout.forwardAmplitudeValue =
    2 * readout.eulerContributionValue * readout.mandelstamSValue ^ 2 /
      readout.decayConstantValue ^ 4

noncomputable def metricRescalingWithIncorrectCompensator :
    WeylCompensatorAnomalyReadout :=
  { WeylCompensatorAnomalyReadout.physicalEulerAnomalyDilatonScattering with
    transformedCompensatorValue := 1 }

noncomputable def eulerMatchingWithNontrivialInvariantTerm :
    WeylCompensatorAnomalyReadout :=
  { WeylCompensatorAnomalyReadout.physicalEulerAnomalyDilatonScattering with
    invariantOnShellContributionValue := 1 }

noncomputable def eulerMatchingWithNonzeroSchemeContact :
    WeylCompensatorAnomalyReadout :=
  { WeylCompensatorAnomalyReadout.physicalEulerAnomalyDilatonScattering with
    schemeContactContributionValue := 1 }

noncomputable def eulerMatchingWithIncorrectForwardNormalization :
    WeylCompensatorAnomalyReadout :=
  { WeylCompensatorAnomalyReadout.physicalEulerAnomalyDilatonScattering with
    forwardAmplitudeValue := 1 / 2 }

theorem nontrivial_weyl_rescaling_does_not_supply_compensated_metric_invariance :
    HasNontrivialWeylMetricRescaling metricRescalingWithIncorrectCompensator /\
      ¬HasWeylInvariantCompensatedMetric
        metricRescalingWithIncorrectCompensator := by
  norm_num [HasNontrivialWeylMetricRescaling,
    HasWeylInvariantCompensatedMetric,
    metricRescalingWithIncorrectCompensator,
    WeylCompensatorAnomalyReadout.physicalEulerAnomalyDilatonScattering]

theorem euler_anomaly_matching_does_not_eliminate_invariant_terms_on_shell :
    HasMatchedEulerAnomalyContribution
        eulerMatchingWithNontrivialInvariantTerm /\
      ¬HasOnShellTrivialInvariantContribution
        eulerMatchingWithNontrivialInvariantTerm := by
  norm_num [HasMatchedEulerAnomalyContribution,
    HasOnShellTrivialInvariantContribution,
    eulerMatchingWithNontrivialInvariantTerm,
    WeylCompensatorAnomalyReadout.physicalEulerAnomalyDilatonScattering]
  change (2 : Real) = 2
  rfl

theorem a_changing_weyl_anomaly_does_not_contribute_to_flat_dilaton_scattering :
    HasChangingWeylAnomaly
        WeylCompensatorAnomalyReadout.physicalEulerAnomalyDilatonScattering /\
      ¬(WeylCompensatorAnomalyReadout.physicalEulerAnomalyDilatonScattering.weylContributionValue ≠
        0) := by
  norm_num [HasChangingWeylAnomaly,
    WeylCompensatorAnomalyReadout.physicalEulerAnomalyDilatonScattering]

theorem euler_anomaly_matching_does_not_remove_scheme_contact_terms :
    HasMatchedEulerAnomalyContribution
        eulerMatchingWithNonzeroSchemeContact /\
      ¬HasZeroSchemeContactContribution
        eulerMatchingWithNonzeroSchemeContact := by
  norm_num [HasMatchedEulerAnomalyContribution,
    HasZeroSchemeContactContribution, eulerMatchingWithNonzeroSchemeContact,
    WeylCompensatorAnomalyReadout.physicalEulerAnomalyDilatonScattering]
  change (2 : Real) = 2
  rfl

theorem euler_anomaly_matching_does_not_fix_forward_amplitude_normalization :
    HasMatchedEulerAnomalyContribution
        eulerMatchingWithIncorrectForwardNormalization /\
      ¬HasPrintedForwardAmplitudeNormalization
        eulerMatchingWithIncorrectForwardNormalization := by
  norm_num [HasMatchedEulerAnomalyContribution,
    HasPrintedForwardAmplitudeNormalization,
    eulerMatchingWithIncorrectForwardNormalization,
    WeylCompensatorAnomalyReadout.physicalEulerAnomalyDilatonScattering]
  change (2 : Real) = 2
  rfl

def HasUnitCompensatorVacuumExpectation
    (readout : CompensatorSpectatorHierarchyReadout) : Prop :=
  readout.compensatorVacuumExpectationValue = 1

def HasWeakSpectatorScaleHierarchy
    (readout : CompensatorSpectatorHierarchyReadout) : Prop :=
  10 * readout.selectedRelevantMassValue <
    readout.dilatonDecayConstantValue

def HasControlledMomentumWindow
    (readout : CompensatorSpectatorHierarchyReadout) : Prop :=
  readout.selectedRelevantMassValue ^ 2 <
      readout.selectedMomentumSquaredValue /\
    readout.selectedMomentumSquaredValue <
      readout.ultravioletCutoffSquaredValue

def HasTunedPhysicalVacuumEnergy
    (readout : CompensatorSpectatorHierarchyReadout) : Prop :=
  readout.tunedPhysicalVacuumEnergyValue = 0

def HasRemovedOperatorialWeylAnomaly
    (readout : CompensatorSpectatorHierarchyReadout) : Prop :=
  readout.compensatedOperatorialAnomalyValue = 0

noncomputable def unitCompensatorWithoutWeakSpectator :
    CompensatorSpectatorHierarchyReadout :=
  { CompensatorSpectatorHierarchyReadout.physicalWeakSpectatorCompensatorHierarchy with
    dilatonDecayConstantValue := 1 }

noncomputable def weakSpectatorWithUntunedVacuum :
    CompensatorSpectatorHierarchyReadout :=
  { CompensatorSpectatorHierarchyReadout.physicalWeakSpectatorCompensatorHierarchy with
    tunedPhysicalVacuumEnergyValue := 1 }

noncomputable def unitCompensatorWithOperatorialAnomaly :
    CompensatorSpectatorHierarchyReadout :=
  { CompensatorSpectatorHierarchyReadout.physicalWeakSpectatorCompensatorHierarchy with
    compensatedOperatorialAnomalyValue := 1 }

noncomputable def weakSpectatorOutsideMomentumWindow :
    CompensatorSpectatorHierarchyReadout :=
  { CompensatorSpectatorHierarchyReadout.physicalWeakSpectatorCompensatorHierarchy with
    selectedMomentumSquaredValue := 1 / 2 }

theorem a_unit_compensator_vev_does_not_supply_a_weak_spectator_hierarchy :
    HasUnitCompensatorVacuumExpectation unitCompensatorWithoutWeakSpectator /\
      ¬HasWeakSpectatorScaleHierarchy
        unitCompensatorWithoutWeakSpectator := by
  norm_num [HasUnitCompensatorVacuumExpectation,
    HasWeakSpectatorScaleHierarchy, unitCompensatorWithoutWeakSpectator,
    CompensatorSpectatorHierarchyReadout.physicalWeakSpectatorCompensatorHierarchy]

theorem a_weak_spectator_does_not_tune_the_physical_vacuum_energy :
    HasWeakSpectatorScaleHierarchy weakSpectatorWithUntunedVacuum /\
      ¬HasTunedPhysicalVacuumEnergy weakSpectatorWithUntunedVacuum := by
  norm_num [HasWeakSpectatorScaleHierarchy, HasTunedPhysicalVacuumEnergy,
    weakSpectatorWithUntunedVacuum,
    CompensatorSpectatorHierarchyReadout.physicalWeakSpectatorCompensatorHierarchy]

theorem a_unit_compensator_vev_does_not_remove_operatorial_weyl_anomalies :
    HasUnitCompensatorVacuumExpectation unitCompensatorWithOperatorialAnomaly /\
      ¬HasRemovedOperatorialWeylAnomaly
        unitCompensatorWithOperatorialAnomaly := by
  norm_num [HasUnitCompensatorVacuumExpectation,
    HasRemovedOperatorialWeylAnomaly,
    unitCompensatorWithOperatorialAnomaly,
    CompensatorSpectatorHierarchyReadout.physicalWeakSpectatorCompensatorHierarchy]

theorem a_weak_spectator_hierarchy_does_not_supply_the_momentum_window :
    HasWeakSpectatorScaleHierarchy weakSpectatorOutsideMomentumWindow /\
      ¬HasControlledMomentumWindow weakSpectatorOutsideMomentumWindow := by
  norm_num [HasWeakSpectatorScaleHierarchy, HasControlledMomentumWindow,
    weakSpectatorOutsideMomentumWindow,
    CompensatorSpectatorHierarchyReadout.physicalWeakSpectatorCompensatorHierarchy]

def HasNonnegativeSelectedCrossSection
    (readout : DilatonSpectralDispersionReadout) : Prop :=
  0 ≤ readout.selectedCrossSectionValue

def HasStrictPositiveSelectedCrossSection
    (readout : DilatonSpectralDispersionReadout) : Prop :=
  0 < readout.selectedCrossSectionValue

def HasSelectedOpticalTheoremIdentity
    (readout : DilatonSpectralDispersionReadout) : Prop :=
  readout.selectedImaginaryAmplitudeValue =
    readout.selectedPositiveEnergyValue * readout.selectedCrossSectionValue

def HasEqualWeightedDispersionIntegrands
    (readout : DilatonSpectralDispersionReadout) : Prop :=
  readout.weightedImaginaryIntegrandValue =
    readout.weightedCrossSectionIntegrandValue

def HasCrossingSymmetricSelectedAmplitude
    (readout : DilatonSpectralDispersionReadout) : Prop :=
  readout.forwardNegativeEnergyAmplitudeValue =
    readout.forwardPositiveEnergyAmplitudeValue

def HasAnalyticPhysicalSheet
    (readout : DilatonSpectralDispersionReadout) : Prop :=
  readout.analyticPhysicalSheetValue = true

def HasClosedHighEnergyContour
    (readout : DilatonSpectralDispersionReadout) : Prop :=
  readout.highEnergyContourClosesValue = true

def HasConvergentDispersionIntegral
    (readout : DilatonSpectralDispersionReadout) : Prop :=
  readout.dispersionIntegralConvergesValue = true

def HasExactAnomalyDispersionPrefactor
    (readout : DilatonSpectralDispersionReadout) : Prop :=
  readout.ultravioletEulerAnomalyValue -
      readout.infraredEulerAnomalyValue =
    readout.decayConstantValue ^ 4 / Real.pi *
      readout.positiveWeightedCrossSectionIntegralValue

noncomputable def nonnegativeZeroScatteringChannel :
    DilatonSpectralDispersionReadout :=
  { DilatonSpectralDispersionReadout.physicalStrictPositiveDilatonDispersion with
    selectedCrossSectionValue := 0
    selectedImaginaryAmplitudeValue := 0
    weightedImaginaryIntegrandValue := 0
    weightedCrossSectionIntegrandValue := 0
    positiveWeightedCrossSectionIntegralValue := 0 }

noncomputable def crossingSymmetryWithoutAnalyticity :
    DilatonSpectralDispersionReadout :=
  { DilatonSpectralDispersionReadout.physicalStrictPositiveDilatonDispersion with
    analyticPhysicalSheetValue := false }

noncomputable def analyticAmplitudeWithoutContourClosure :
    DilatonSpectralDispersionReadout :=
  { DilatonSpectralDispersionReadout.physicalStrictPositiveDilatonDispersion with
    highEnergyContourClosesValue := false }

noncomputable def closedContourWithDivergentIntegral :
    DilatonSpectralDispersionReadout :=
  { DilatonSpectralDispersionReadout.physicalStrictPositiveDilatonDispersion with
    dispersionIntegralConvergesValue := false }

noncomputable def opticalChannelWithWrongIntegratedSumRule :
    DilatonSpectralDispersionReadout :=
  { DilatonSpectralDispersionReadout.physicalStrictPositiveDilatonDispersion with
    positiveWeightedCrossSectionIntegralValue := Real.pi / 16 }

theorem nonnegative_cross_section_does_not_supply_a_nontrivial_scattering_channel :
    HasNonnegativeSelectedCrossSection nonnegativeZeroScatteringChannel /\
      ¬HasStrictPositiveSelectedCrossSection
        nonnegativeZeroScatteringChannel := by
  norm_num [HasNonnegativeSelectedCrossSection,
    HasStrictPositiveSelectedCrossSection,
    nonnegativeZeroScatteringChannel]

theorem matching_weighted_integrands_do_not_supply_a_positive_channel :
    HasEqualWeightedDispersionIntegrands nonnegativeZeroScatteringChannel /\
      ¬HasStrictPositiveSelectedCrossSection
        nonnegativeZeroScatteringChannel := by
  norm_num [HasEqualWeightedDispersionIntegrands,
    HasStrictPositiveSelectedCrossSection,
    nonnegativeZeroScatteringChannel]

theorem crossing_symmetry_does_not_supply_physical_sheet_analyticity :
    HasCrossingSymmetricSelectedAmplitude crossingSymmetryWithoutAnalyticity /\
      ¬HasAnalyticPhysicalSheet crossingSymmetryWithoutAnalyticity := by
  norm_num [HasCrossingSymmetricSelectedAmplitude,
    HasAnalyticPhysicalSheet, crossingSymmetryWithoutAnalyticity,
    DilatonSpectralDispersionReadout.physicalStrictPositiveDilatonDispersion]

theorem physical_sheet_analyticity_does_not_close_the_high_energy_contour :
    HasAnalyticPhysicalSheet analyticAmplitudeWithoutContourClosure /\
      ¬HasClosedHighEnergyContour
        analyticAmplitudeWithoutContourClosure := by
  norm_num [HasAnalyticPhysicalSheet, HasClosedHighEnergyContour,
    analyticAmplitudeWithoutContourClosure,
    DilatonSpectralDispersionReadout.physicalStrictPositiveDilatonDispersion]

theorem contour_closure_does_not_supply_dispersion_integral_convergence :
    HasClosedHighEnergyContour closedContourWithDivergentIntegral /\
      ¬HasConvergentDispersionIntegral
        closedContourWithDivergentIntegral := by
  norm_num [HasClosedHighEnergyContour, HasConvergentDispersionIntegral,
    closedContourWithDivergentIntegral,
    DilatonSpectralDispersionReadout.physicalStrictPositiveDilatonDispersion]

theorem a_pointwise_optical_identity_does_not_fix_the_integrated_anomaly_sum_rule :
    HasSelectedOpticalTheoremIdentity opticalChannelWithWrongIntegratedSumRule /\
      ¬HasExactAnomalyDispersionPrefactor
        opticalChannelWithWrongIntegratedSumRule := by
  constructor
  · norm_num [HasSelectedOpticalTheoremIdentity,
      opticalChannelWithWrongIntegratedSumRule,
      DilatonSpectralDispersionReadout.physicalStrictPositiveDilatonDispersion]
  · intro wrongSumRule
    have nonzeroPi : Real.pi ≠ 0 := Real.pi_ne_zero
    norm_num [HasExactAnomalyDispersionPrefactor,
      opticalChannelWithWrongIntegratedSumRule,
      DilatonSpectralDispersionReadout.physicalStrictPositiveDilatonDispersion]
      at wrongSumRule
    field_simp [nonzeroPi] at wrongSumRule
    change (2 : Real) = 1 at wrongSumRule
    norm_num at wrongSumRule

def HasCorrectRunningTailEndpoints
    (readout : DilatonRunningTailReadout) : Prop :=
  readout.ultravioletTailIntegralValue = 0 /\
    readout.infraredTailIntegralValue =
      readout.fullWeightedCrossSectionIntegralValue

def HasNestedRunningSpectralTails
    (readout : DilatonRunningTailReadout) : Prop :=
  readout.ultravioletTailIntegralValue <
      readout.intermediateTailIntegralValue /\
    readout.intermediateTailIntegralValue <
      readout.infraredTailIntegralValue

def HasPrintedIntermediateRunningAnomaly
    (readout : DilatonRunningTailReadout) : Prop :=
  readout.intermediateAnomalyValue =
    readout.ultravioletAnomalyValue -
      readout.decayConstantValue ^ 4 / Real.pi *
        readout.intermediateTailIntegralValue

def HasIntermediateCardyIdentification
    (readout : DilatonRunningTailReadout) : Prop :=
  readout.intermediateAnomalyValue = readout.intermediateCardySphereValue

def HasEstablishedGradientFlow
    (readout : DilatonRunningTailReadout) : Prop :=
  readout.gradientFlowEstablishedValue = true

noncomputable def correctRunningEndpointsWithUnnestedTail :
    DilatonRunningTailReadout :=
  { DilatonRunningTailReadout.physicalNestedDilatonRunningTails with
    intermediateTailIntegralValue := Real.pi / 4 }

noncomputable def nestedTailsWithWrongIntermediateAnomaly :
    DilatonRunningTailReadout :=
  { DilatonRunningTailReadout.physicalNestedDilatonRunningTails with
    intermediateAnomalyValue := 7 }

theorem correct_running_tail_endpoints_do_not_supply_spectral_nesting :
    HasCorrectRunningTailEndpoints correctRunningEndpointsWithUnnestedTail /\
      ¬HasNestedRunningSpectralTails
        correctRunningEndpointsWithUnnestedTail := by
  constructor
  · norm_num [HasCorrectRunningTailEndpoints,
      correctRunningEndpointsWithUnnestedTail,
      DilatonRunningTailReadout.physicalNestedDilatonRunningTails]
  · intro nested
    have decreasing := nested.2
    change Real.pi / 4 < Real.pi / 8 at decreasing
    nlinarith [Real.pi_pos]

theorem nested_spectral_tails_do_not_determine_an_unrelated_running_function :
    HasNestedRunningSpectralTails nestedTailsWithWrongIntermediateAnomaly /\
      ¬HasPrintedIntermediateRunningAnomaly
        nestedTailsWithWrongIntermediateAnomaly := by
  constructor
  · norm_num [HasNestedRunningSpectralTails,
      nestedTailsWithWrongIntermediateAnomaly,
      DilatonRunningTailReadout.physicalNestedDilatonRunningTails,
      Real.pi_pos]
    nlinarith [Real.pi_pos]
  · intro wrongAnomaly
    norm_num [HasPrintedIntermediateRunningAnomaly,
      nestedTailsWithWrongIntermediateAnomaly,
      DilatonRunningTailReadout.physicalNestedDilatonRunningTails]
      at wrongAnomaly
    change (7 : Real) = 2 at wrongAnomaly
    norm_num at wrongAnomaly

theorem a_monotone_running_anomaly_does_not_identify_cardys_intermediate_quantity :
    (DilatonRunningTailReadout.physicalNestedDilatonRunningTails
      |>.RetainsPrintedNestedRunningTailsAndOpenInterpretations) /\
      ¬HasIntermediateCardyIdentification
        DilatonRunningTailReadout.physicalNestedDilatonRunningTails := by
  refine ⟨DilatonRunningTailReadout.original_nested_spectral_tails_give_a_strictly_decreasing_running_anomaly.1,
    ?_⟩
  norm_num [HasIntermediateCardyIdentification,
    DilatonRunningTailReadout.physicalNestedDilatonRunningTails]

theorem a_monotone_running_anomaly_does_not_prove_gradient_flow :
    (DilatonRunningTailReadout.physicalNestedDilatonRunningTails
      |>.RetainsPrintedNestedRunningTailsAndOpenInterpretations) /\
      ¬HasEstablishedGradientFlow
        DilatonRunningTailReadout.physicalNestedDilatonRunningTails := by
  refine ⟨DilatonRunningTailReadout.original_nested_spectral_tails_give_a_strictly_decreasing_running_anomaly.1,
    ?_⟩
  norm_num [HasEstablishedGradientFlow,
    DilatonRunningTailReadout.physicalNestedDilatonRunningTails]

def HasRecoveredScalarMassAtUnitCompensator
    (data : FreeScalarOneLoopData) : Prop :=
  data.compensatedMassSquared 1 = data.mass ^ 2

def HasPrintedFirstLoopIntegralCoefficient
    (data : FreeScalarOneLoopData) : Prop :=
  data.twoSourceP4IntegralCoefficient = Real.pi ^ 2 / 60

def HasPrintedSourceLaplacianCoefficient
    (data : FreeScalarOneLoopData) : Prop :=
  data.jBoxSquaredCoefficient =
    Real.pi ^ 2 / (60 * (2 * Real.pi) ^ 4)

noncomputable def unitVacuumMassRecoveryWithoutCompensatorCoupling :
    FreeScalarOneLoopData :=
  { FreeScalarOneLoopData.physicalCompensatedMassiveScalarLoop with
    compensatedMassSquared := fun _ => 1 }

noncomputable def compensatedScalarWithWrongFluctuationSource :
    FreeScalarOneLoopData :=
  { FreeScalarOneLoopData.physicalCompensatedMassiveScalarLoop with
    fluctuationSource := fun fluctuation => -fluctuation }

noncomputable def compensatedScalarWithWrongFirstLoopCoefficient :
    FreeScalarOneLoopData :=
  { FreeScalarOneLoopData.physicalCompensatedMassiveScalarLoop with
    twoSourceP4IntegralCoefficient := 0 }

noncomputable def compensatedScalarWithWrongLaplacianCoefficient :
    FreeScalarOneLoopData :=
  { FreeScalarOneLoopData.physicalCompensatedMassiveScalarLoop with
    jBoxSquaredCoefficient := 0 }

noncomputable def exactScalarLoopWithWrongPairThreshold :
    FreeScalarOneLoopData :=
  { FreeScalarOneLoopData.physicalCompensatedMassiveScalarLoop with
    branchCutThreshold := 1 }

theorem unit_vacuum_mass_recovery_does_not_supply_the_full_compensator_coupling :
    HasRecoveredScalarMassAtUnitCompensator
        unitVacuumMassRecoveryWithoutCompensatorCoupling /\
      ¬unitVacuumMassRecoveryWithoutCompensatorCoupling.HasCompensatedMassCoupling := by
  constructor
  · norm_num [HasRecoveredScalarMassAtUnitCompensator,
      unitVacuumMassRecoveryWithoutCompensatorCoupling,
      FreeScalarOneLoopData.physicalCompensatedMassiveScalarLoop]
  · intro coupling
    have atTwo := coupling (2 : Real)
    norm_num [unitVacuumMassRecoveryWithoutCompensatorCoupling,
      FreeScalarOneLoopData.physicalCompensatedMassiveScalarLoop] at atTwo

theorem compensated_mass_coupling_does_not_supply_the_quadratic_fluctuation_source :
    compensatedScalarWithWrongFluctuationSource.HasCompensatedMassCoupling /\
      ¬compensatedScalarWithWrongFluctuationSource.HasPaperFluctuationSource := by
  constructor
  · simpa [compensatedScalarWithWrongFluctuationSource] using
      FreeScalarOneLoopData.original_compensated_scalar_realizes_all_appendix_b_loop_equations.2.1
  · intro source
    have atTwo := source (2 : Real)
    norm_num [compensatedScalarWithWrongFluctuationSource,
      FreeScalarOneLoopData.physicalCompensatedMassiveScalarLoop] at atTwo
    change (-2 : Real) = 0 at atTwo
    norm_num at atTwo

theorem compensated_scalar_source_does_not_calculate_the_first_loop_integral :
    compensatedScalarWithWrongFirstLoopCoefficient.HasPaperFluctuationSource /\
      ¬HasPrintedFirstLoopIntegralCoefficient
        compensatedScalarWithWrongFirstLoopCoefficient := by
  constructor
  · simpa [compensatedScalarWithWrongFirstLoopCoefficient] using
      FreeScalarOneLoopData.original_compensated_scalar_realizes_all_appendix_b_loop_equations.2.2.1
  · intro coefficient
    change (0 : Real) = Real.pi ^ 2 / 60 at coefficient
    have positive : 0 < Real.pi ^ 2 / 60 := by positivity
    linarith

theorem the_first_loop_integral_does_not_fix_the_source_laplacian_normalization :
    HasPrintedFirstLoopIntegralCoefficient
        compensatedScalarWithWrongLaplacianCoefficient /\
      ¬HasPrintedSourceLaplacianCoefficient
        compensatedScalarWithWrongLaplacianCoefficient := by
  constructor
  · rfl
  · intro coefficient
    change (0 : Real) = Real.pi ^ 2 / (60 * (2 * Real.pi) ^ 4)
      at coefficient
    have positive : 0 < Real.pi ^ 2 / (60 * (2 * Real.pi) ^ 4) := by
      positivity
    linarith

theorem exact_appendix_b_loop_coefficients_do_not_supply_the_pair_threshold :
    exactScalarLoopWithWrongPairThreshold.HasPaperOneLoopCoefficients /\
      ¬exactScalarLoopWithWrongPairThreshold.HasPairProductionThreshold := by
  constructor
  · simpa [exactScalarLoopWithWrongPairThreshold] using
      FreeScalarOneLoopData.original_compensated_scalar_realizes_all_appendix_b_loop_equations.2.2.2.1
  · norm_num [FreeScalarOneLoopData.HasPairProductionThreshold,
      exactScalarLoopWithWrongPairThreshold,
      FreeScalarOneLoopData.physicalCompensatedMassiveScalarLoop]

end ATheoremCountermodels

end PhysicsLogic.Papers.KomargodskiSchwimmer2011
