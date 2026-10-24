import PhysicsLogic.Papers.Choptuik1993.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Choptuik 1993

All source claims and routes retain threshold shooting, numerical power-law
mass fits, horizon normalization, finite-precision echoing, separately
checked cross-family evidence, the conjectural scaling interpretation,
and the distinction between vanishing threshold mass and a proven naked
singularity.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Choptuik1993

open PhysicsLogic.Logic

namespace Fidelity

open Countermodels
open MassScalingFormulaReadout.Countermodels
open ThresholdMassCurve.Countermodels

def massConjectureStatusDependencySteps : List StepId :=
  [.retainMassScalingConjectureStatus, .stateThresholdSetup,
    .fitBlackHoleMassScaling, .stateMassScalingConjectureAssessment]

def criticalScalingDependencySteps : List StepId :=
  [.inferCriticalScaling, .stateThresholdSetup, .calculateThresholdOutcomes,
    .fitBlackHoleMassScaling, .retainMassScalingConjectureStatus,
    .stateMassScalingConjectureAssessment, .stateVanishingMassBridge]

def massFormulaDependencySteps : List StepId :=
  [.retainMassScalingFormulaPackage, .stateThresholdSetup, .fitBlackHoleMassScaling]

def echoEvidenceDependencySteps : List StepId :=
  [.inferQualifiedEchoingEvidence, .stateEchoingSetup,
    .compareRescaledProfiles]

def universalityEvidenceDependencySteps : List StepId :=
  [.inferQualifiedUniversalityEvidence, .stateUniversalitySetup,
    .compareFamilies]

def onsetInterpretationDependencySteps : List StepId :=
  [.interpretInfinitesimalOnset, .inferCriticalScaling, .stateThresholdSetup,
    .calculateThresholdOutcomes, .fitBlackHoleMassScaling,
    .retainMassScalingConjectureStatus, .stateMassScalingConjectureAssessment,
    .stateVanishingMassBridge, .inferQualifiedEchoingEvidence,
    .stateEchoingSetup, .compareRescaledProfiles, .stateOnsetBridge]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .inferCriticalScaling, .stateThresholdSetup,
    .calculateThresholdOutcomes, .fitBlackHoleMassScaling,
    .retainMassScalingConjectureStatus, .stateMassScalingConjectureAssessment,
    .stateVanishingMassBridge, .inferQualifiedEchoingEvidence,
    .stateEchoingSetup, .compareRescaledProfiles, .stateUniversalitySetup,
    .inferQualifiedUniversalityEvidence, .compareFamilies,
    .interpretInfinitesimalOnset, .stateOnsetBridge]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .thresholdSetup, expectedSteps := [.stateThresholdSetup] },
   { claim := .outcomeCalculation, expectedSteps := [.calculateThresholdOutcomes] },
   { claim := .massCalculation, expectedSteps := [.fitBlackHoleMassScaling] },
   { claim := .massAssessment, expectedSteps := [.stateMassScalingConjectureAssessment] },
   { claim := .massConjectureStatus, expectedSteps := massConjectureStatusDependencySteps },
   { claim := .limitBridge, expectedSteps := [.stateVanishingMassBridge] },
   { claim := .criticalScaling, expectedSteps := criticalScalingDependencySteps },
   { claim := .massFormula, expectedSteps := massFormulaDependencySteps },
   { claim := .echoSetup, expectedSteps := [.stateEchoingSetup] },
   { claim := .echoCalculation, expectedSteps := [.compareRescaledProfiles] },
   { claim := .echoEvidence, expectedSteps := echoEvidenceDependencySteps },
   { claim := .universalitySetup, expectedSteps := [.stateUniversalitySetup] },
   { claim := .universalityCalculation, expectedSteps := [.compareFamilies] },
   { claim := .universalityEvidence, expectedSteps := universalityEvidenceDependencySteps },
   { claim := .onsetBridge, expectedSteps := [.stateOnsetBridge] },
   { claim := .onsetInterpretation, expectedSteps := onsetInterpretationDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .thresholdSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .outcomeCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .massCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .massAssessment,
     expectedStatuses := [.conjecture] },
   { claim := .massConjectureStatus,
     expectedStatuses := [.conjecture, .physicalPrinciple,
                           .controlledApproximation] },
   { claim := .limitBridge,
     expectedStatuses := [.conjecture] },
   { claim := .criticalScaling,
     expectedStatuses := [.conjecture, .physicalPrinciple,
                           .controlledApproximation] },
   { claim := .massFormula,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple] },
   { claim := .echoSetup,
     expectedStatuses := [.definition] },
   { claim := .echoCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .echoEvidence,
     expectedStatuses := [.conjecture, .definition, .controlledApproximation] },
   { claim := .universalitySetup,
     expectedStatuses := [.definition] },
   { claim := .universalityCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .universalityEvidence,
     expectedStatuses := [.conjecture, .definition, .controlledApproximation] },
   { claim := .onsetBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .onsetInterpretation,
     expectedStatuses := [.interpretiveInference, .conjecture,
                           .physicalPrinciple, .controlledApproximation,
                           .definition] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .conjecture, .physicalPrinciple,
                           .controlledApproximation, .interpretiveInference,
                           .definition] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .thresholdScaling,
     expectedRoutes := [] },
   { route := .echoingEvidence,
     expectedRoutes := [] },
   { route := .universalityEvidence,
     expectedRoutes := [] },
   { route := .infinitesimalOnset,
     expectedRoutes := [.thresholdScaling, .echoingEvidence] },
   { route := .completeAssessment,
     expectedRoutes := [.thresholdScaling, .echoingEvidence,
                         .universalityEvidence, .infinitesimalOnset] }]

inductive BoundaryId where
  | namedPowerLawNotPrintedEquationTwelve
  | normalizedHorizonAndScalingNotPrintedMassFormula
  | numericalEchoingNotMathematicalEchoing
  | numericalMassFitNotMathematicalMassLaw
  | singleFamilyFitNotCrossFamilyAgreement
  | singleFamilyFitNotUniversalExponent
  | vanishingThresholdMassNotNakedSingularity
  | finiteContinuousExactFitNotThresholdLimit
  | uniformAbsoluteToleranceNotThresholdLimit
  | zeroExponentFitNotThresholdLimit
  | gapDependentCoefficientNotCommonFamilyCoefficient
  | fixedThresholdAccuracyNotExactLimit
  | zeroMassLimitNotPositiveMassObjects
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedPowerLawNotPrintedEquationTwelve =>
      PaperFidelity.Separates
        (NamedPowerLawFitOutputAt wrongNamedMassScalingFormulaReadout)
        wrongNamedMassScalingFormulaReadout.SourceFormulaAt
  | .normalizedHorizonAndScalingNotPrintedMassFormula =>
      PaperFidelity.Separates
        (physicallyNormalizedHorizonReadout.SourceFormulaAt ∧
          physicallyNormalizedHorizonReadout.PrintedHorizonMassDiscrepancyAt)
        physicallyNormalizedHorizonReadout.HorizonMassFormulaAt
  | .numericalEchoingNotMathematicalEchoing =>
      PaperFidelity.Separates
        (HasSelectedNumericalEchoEvidence selectedScalarCriticalEvidence)
        (HasMathematicalDiscreteEchoing selectedScalarCriticalEvidence)
  | .numericalMassFitNotMathematicalMassLaw =>
      PaperFidelity.Separates
        (HasSelectedNumericalMassScaling selectedScalarCriticalEvidence)
        (HasMathematicalMassScalingLaw selectedScalarCriticalEvidence)
  | .singleFamilyFitNotCrossFamilyAgreement =>
      PaperFidelity.Separates
        (HasSelectedNumericalMassScaling selectedScalarCriticalEvidence)
        (HasCrossFamilyExponentAgreement selectedScalarCriticalEvidence)
  | .singleFamilyFitNotUniversalExponent =>
      PaperFidelity.Separates
        (HasSelectedNumericalMassScaling selectedScalarCriticalEvidence)
        (HasUniversalCriticalExponent selectedScalarCriticalEvidence)
  | .vanishingThresholdMassNotNakedSingularity =>
      PaperFidelity.Separates
        (HasVanishingThresholdMass selectedScalarCriticalEvidence)
        (HasEstablishedNakedSingularity selectedScalarCriticalEvidence)
  | .finiteContinuousExactFitNotThresholdLimit =>
      PaperFidelity.Separates
        (twoPositiveSampleGaps.card = 2 ∧
          (finiteSampleCurve twoPositiveSampleGaps).AbsoluteFitOn
            (twoPositiveSampleGaps : Set Real) (fun _ => 0) ∧
          (∀ gap : Real, 0 < gap →
            0 < (finiteSampleCurve twoPositiveSampleGaps).massAtGap gap) ∧
          Continuous (finiteSampleCurve twoPositiveSampleGaps).massAtGap)
        (finiteSampleCurve twoPositiveSampleGaps).VanishesAtThreshold
  | .uniformAbsoluteToleranceNotThresholdLimit =>
      PaperFidelity.Separates
        ((fixedToleranceCurve (1 / 1000)).AbsoluteFitOn (Set.Ioi 0) (fun _ => 1 / 1000) ∧
          (fixedToleranceCurve (1 / 1000)).HasPositiveMassFloor)
        (fixedToleranceCurve (1 / 1000)).VanishesAtThreshold
  | .zeroExponentFitNotThresholdLimit =>
      PaperFidelity.Separates
        (zeroExponentCurve.ControlledRelativeFit ∧ zeroExponentCurve.HasPositiveMassFloor)
        zeroExponentCurve.VanishesAtThreshold
  | .gapDependentCoefficientNotCommonFamilyCoefficient =>
      PaperFidelity.Separates
        (∀ gap : Real, 0 < gap →
          varyingCoefficientCurve.massAtGap gap =
            (|gap| ^ varyingCoefficientCurve.exponent)⁻¹ *
              |gap| ^ varyingCoefficientCurve.exponent)
        varyingCoefficientCurve.ControlledRelativeFit
  | .fixedThresholdAccuracyNotExactLimit =>
      PaperFidelity.Separates
        ((offsetThresholdCurve 0).VanishesAtThreshold ∧
          |(1 / 2000 : Real) - 0| < 1 / 1000 ∧
          (∀ gap : Real, (offsetThresholdCurve (1 / 2000)).massAtGap gap =
            (offsetThresholdCurve 0).massAtGap (gap + 1 / 2000)))
        (offsetThresholdCurve (1 / 2000)).VanishesAtThreshold
  | .zeroMassLimitNotPositiveMassObjects =>
      PaperFidelity.Separates
        (zeroMassCurve.ControlledRelativeFit ∧ zeroMassCurve.VanishesAtThreshold)
        zeroMassCurve.ArbitrarilySmallPositiveMass

set_option maxRecDepth 450000 in
set_option maxHeartbeats 250000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedPowerLawNotPrintedEquationTwelve =>
      exact named_power_law_fit_does_not_supply_equation_twelve_formula
  | normalizedHorizonAndScalingNotPrintedMassFormula =>
      have witness :=
        physically_normalized_horizon_realizes_source_formula_and_print_discrepancy
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | numericalEchoingNotMathematicalEchoing =>
      exact numerical_echoing_evidence_does_not_become_mathematical_proof
  | numericalMassFitNotMathematicalMassLaw =>
      exact numerical_mass_scaling_evidence_does_not_become_mathematical_proof
  | singleFamilyFitNotCrossFamilyAgreement =>
      have witness := one_family_power_law_does_not_establish_universality
      exact ⟨witness.1, witness.2.1⟩
  | singleFamilyFitNotUniversalExponent =>
      have witness := one_family_power_law_does_not_establish_universality
      exact ⟨witness.1, witness.2.2⟩
  | vanishingThresholdMassNotNakedSingularity =>
      exact vanishing_black_hole_mass_does_not_prove_a_naked_singularity
  | finiteContinuousExactFitNotThresholdLimit =>
      exact a_nonempty_exact_continuous_mass_fit_does_not_control_the_threshold
  | uniformAbsoluteToleranceNotThresholdLimit =>
      have witness := fixed_absolute_tolerance_does_not_force_zero_threshold_mass
        (1 / 1000) (by norm_num)
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | zeroExponentFitNotThresholdLimit =>
      have witness := zero_exponent_exact_fit_does_not_force_zero_threshold_mass
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | gapDependentCoefficientNotCommonFamilyCoefficient =>
      exact gap_dependent_coefficient_does_not_supply_a_family_constant_fit
  | fixedThresholdAccuracyNotExactLimit =>
      exact a_controlled_threshold_offset_changes_the_limit_of_the_same_mass_curve
  | zeroMassLimitNotPositiveMassObjects =>
      have witness := a_zero_mass_limit_does_not_supply_positive_mass_objects
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩

theorem fidelity_certificate
    {T : ChoptuikTypes}
    (context : SemanticContext T)
    (threshold : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thresholdScaling)
    (echo : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .echoingEvidence)
    (universality : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .universalityEvidence)
    (onset : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infinitesimalOnset)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | thresholdScaling => exact threshold
  | echoingEvidence => exact echo
  | universalityEvidence => exact universality
  | infinitesimalOnset => exact onset
  | completeAssessment => exact complete

end Fidelity

end PhysicsLogic.Papers.Choptuik1993
