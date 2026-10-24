import PhysicsLogic.Papers.Bohr1935.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Bohr1935

The fixed-diaphragm, recoil-controlled, EPR-contextual, time-energy, classical-apparatus, and scoped-completeness routes retain actual arrangement values and remote nondisturbance rather than assumption-only counterexamples.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bohr1935

open PhysicsLogic.Logic

namespace Fidelity

open ComplementarityFramework.Countermodels
open EPRAlternativeRemotePredictionReadout.Countermodels
open EPRDoubleSlitPreparationReadout.Countermodels
open SlitDiffractionFormulaReadout.Countermodels

def fixedResultDependencySteps : List StepId :=
  [.deriveFixedResult, .stateFixedSetup, .supplyFixedCalculation]

def recoilResultDependencySteps : List StepId :=
  [.deriveRecoilResult, .stateRecoilSetup, .supplyRecoilCalculation]

def complementarityResultDependencySteps : List StepId :=
  [.deriveComplementarity, .deriveFixedResult, .stateFixedSetup, .supplyFixedCalculation,
   .deriveRecoilResult, .stateRecoilSetup, .supplyRecoilCalculation,
   .supplyComplementarityAssessment]

def eprArrangementResultDependencySteps : List StepId :=
  [.deriveEPRArrangement, .stateEPRSetup, .supplyEPRCalculation]

def eprReplyDependencySteps : List StepId :=
  [.deriveEPRReply, .deriveComplementarity, .deriveFixedResult, .stateFixedSetup,
   .supplyFixedCalculation, .deriveRecoilResult, .stateRecoilSetup, .supplyRecoilCalculation,
   .supplyComplementarityAssessment, .deriveEPRArrangement, .stateEPRSetup,
   .supplyEPRCalculation, .supplyEPRAssessment]

def timeResultDependencySteps : List StepId :=
  [.deriveTimeResult, .stateTimeSetup, .supplyTimeCalculation]

def classicalResultDependencySteps : List StepId :=
  [.deriveClassicalResult, .deriveTimeResult, .stateTimeSetup, .supplyTimeCalculation,
   .stateClassicalSetup, .supplyClassicalAssessment]

def deferredTreatmentDependencySteps : List StepId :=
  [.retainDeferredTreatment, .deriveClassicalResult, .deriveTimeResult, .stateTimeSetup,
   .supplyTimeCalculation, .stateClassicalSetup, .supplyClassicalAssessment]

def contextualCompletenessDependencySteps : List StepId :=
  [.realizeContextualCompleteness, .supplyRepresentationCalculation, .deriveClassicalResult,
   .deriveTimeResult, .stateTimeSetup, .supplyTimeCalculation, .stateClassicalSetup,
   .supplyClassicalAssessment]

def scopedCompletenessDependencySteps : List StepId :=
  [.deriveScopedCompleteness, .deriveClassicalResult, .deriveTimeResult, .stateTimeSetup,
   .supplyTimeCalculation, .stateClassicalSetup, .supplyClassicalAssessment, .deriveEPRReply,
   .deriveComplementarity, .deriveFixedResult, .stateFixedSetup, .supplyFixedCalculation,
   .deriveRecoilResult, .stateRecoilSetup, .supplyRecoilCalculation,
   .supplyComplementarityAssessment, .deriveEPRArrangement, .stateEPRSetup,
   .supplyEPRCalculation, .supplyEPRAssessment, .realizeContextualCompleteness,
   .supplyRepresentationCalculation, .stateUsesAllPredictions, .supplyCompletenessAssessment]

def completeResultDependencySteps : List StepId :=
  [.assembleCompletePaper, .deriveFixedResult, .stateFixedSetup, .supplyFixedCalculation,
   .deriveRecoilResult, .stateRecoilSetup, .supplyRecoilCalculation, .deriveComplementarity,
   .supplyComplementarityAssessment, .deriveEPRReply, .deriveEPRArrangement, .stateEPRSetup,
   .supplyEPRCalculation, .supplyEPRAssessment, .deriveTimeResult, .stateTimeSetup,
   .supplyTimeCalculation, .deriveClassicalResult, .stateClassicalSetup,
   .supplyClassicalAssessment, .deriveScopedCompleteness, .realizeContextualCompleteness,
   .supplyRepresentationCalculation, .stateUsesAllPredictions, .supplyCompletenessAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .fixedSetup, expectedSteps := [.stateFixedSetup] },
   { claim := .fixedCalculation, expectedSteps := [.supplyFixedCalculation] },
   { claim := .fixedResult, expectedSteps := fixedResultDependencySteps },
   { claim := .recoilSetup, expectedSteps := [.stateRecoilSetup] },
   { claim := .recoilCalculation, expectedSteps := [.supplyRecoilCalculation] },
   { claim := .recoilResult, expectedSteps := recoilResultDependencySteps },
   { claim := .complementarityAssessment, expectedSteps := [.supplyComplementarityAssessment] },
   { claim := .complementarityResult, expectedSteps := complementarityResultDependencySteps },
   { claim := .eprSetup, expectedSteps := [.stateEPRSetup] },
   { claim := .eprCalculation, expectedSteps := [.supplyEPRCalculation] },
   { claim := .eprArrangementResult, expectedSteps := eprArrangementResultDependencySteps },
   { claim := .eprAssessment, expectedSteps := [.supplyEPRAssessment] },
   { claim := .eprReply, expectedSteps := eprReplyDependencySteps },
   { claim := .timeSetup, expectedSteps := [.stateTimeSetup] },
   { claim := .timeCalculation, expectedSteps := [.supplyTimeCalculation] },
   { claim := .timeResult, expectedSteps := timeResultDependencySteps },
   { claim := .classicalSetup, expectedSteps := [.stateClassicalSetup] },
   { claim := .classicalAssessment, expectedSteps := [.supplyClassicalAssessment] },
   { claim := .classicalResult, expectedSteps := classicalResultDependencySteps },
   { claim := .deferredTreatment, expectedSteps := deferredTreatmentDependencySteps },
   { claim := .representationCalculation, expectedSteps := [.supplyRepresentationCalculation] },
   { claim := .contextualCompleteness, expectedSteps := contextualCompletenessDependencySteps },
   { claim := .usesAllPredictions, expectedSteps := [.stateUsesAllPredictions] },
   { claim := .completenessAssessment, expectedSteps := [.supplyCompletenessAssessment] },
   { claim := .scopedCompleteness, expectedSteps := scopedCompletenessDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .fixedSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .fixedCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .fixedResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .recoilSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .recoilCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .recoilResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .complementarityAssessment,
     expectedStatuses := [.interpretiveInference] },
   { claim := .complementarityResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .eprSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .eprCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .eprArrangementResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .eprAssessment,
     expectedStatuses := [.interpretiveInference] },
   { claim := .eprReply,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .timeSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .timeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .timeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .classicalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .classicalAssessment,
     expectedStatuses := [.interpretiveInference] },
   { claim := .classicalResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .deferredTreatment,
     expectedStatuses := [.openObligation, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .representationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .contextualCompleteness,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .usesAllPredictions,
     expectedStatuses := [.interpretiveInference] },
   { claim := .completenessAssessment,
     expectedStatuses := [.authorExpectation] },
   { claim := .scopedCompleteness,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference, .authorExpectation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .fixedDiaphragm, expectedRoutes := [] },
   { route := .recoilControlled, expectedRoutes := [] },
   { route := .slitComplementarity, expectedRoutes := [.fixedDiaphragm, .recoilControlled] },
   { route := .eprReply, expectedRoutes := [.slitComplementarity] },
   { route := .timeEnergy, expectedRoutes := [] },
   { route := .classicalDescription, expectedRoutes := [.timeEnergy] },
   { route := .scopedCompleteness, expectedRoutes := [.eprReply, .classicalDescription] },
   { route := .completePaper, expectedRoutes := [.fixedDiaphragm, .recoilControlled, .slitComplementarity, .eprReply, .timeEnergy, .classicalDescription, .scopedCompleteness] }]

inductive BoundaryId where
  | fixedDiaphragmNotRecoilMeasurement
  | changedPredictionConditionsNotRemoteDisturbance
  | validSlitFormulaNotWrongLocalMomentumExchange
  | qualitativePlanckProductNotExactCoefficient
  | knownCorrelationsNotMeasuredDiaphragmBalance
  | doubleSlitPreparationNotDeterminedConjugates
  | localSlitStateChangeNotRemoteMechanicalDisturbance
  | validAlternativePredictionNotWrongRemotePosition
  | correctPositionPredictionNotWrongMomentumPrediction
  | alternativePredictionsNotJointMeasurement
  | alternativePredictionsNotCommonReality
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .fixedDiaphragmNotRecoilMeasurement =>
      PaperFidelity.Separates
        (fixedDiaphragmWithoutRecoilMeasurement.HasFixedPositionArrangement)
        (fixedDiaphragmWithoutRecoilMeasurement.HasRecoilControlledArrangement)
  | .changedPredictionConditionsNotRemoteDisturbance =>
      PaperFidelity.Separates
        (changedPredictionConditionsWithoutRemoteImpulse.HasChangedPredictionConditions)
        (changedPredictionConditionsWithoutRemoteImpulse.HasRemoteMechanicalDisturbance)
  | .validSlitFormulaNotWrongLocalMomentumExchange =>
      PaperFidelity.Separates
        physicalSlitDiffractionFormulaReadout.SourceFormulaAt
        wrongLocalMomentumExchangeReadout.SourceFormulaAt
  | .qualitativePlanckProductNotExactCoefficient =>
      PaperFidelity.Separates
        lowerOrderUnityProductReadout.SourceFormulaAt
        (lowerOrderUnityProductReadout.transverseMomentumUncertaintyValue *
            lowerOrderUnityProductReadout.positionUncertaintyValue =
          lowerOrderUnityProductReadout.planckActionValue)
  | .knownCorrelationsNotMeasuredDiaphragmBalance =>
      PaperFidelity.Separates
        (wrongMeasuredDiaphragmMomentumReadout.FixedPositionDifferenceFormulaAt ∧
          wrongMeasuredDiaphragmMomentumReadout.KnownOutgoingMomentumSumFormulaAt)
        wrongMeasuredDiaphragmMomentumReadout.SourceFormulaAt
  | .doubleSlitPreparationNotDeterminedConjugates =>
      PaperFidelity.Separates
        physicalEPRDoubleSlitPreparationReadout.SourceFormulaAt
        (physicalEPRDoubleSlitPreparationReadout.positionSumDetermined = true ∨
          physicalEPRDoubleSlitPreparationReadout.momentumDifferenceDetermined =
            true)
  | .localSlitStateChangeNotRemoteMechanicalDisturbance =>
      PaperFidelity.Separates
        localSlitStateChangeWithoutRemoteImpulse.HasLocalSlitStateChange
        localSlitStateChangeWithoutRemoteImpulse.HasRemoteMechanicalDisturbance
  | .validAlternativePredictionNotWrongRemotePosition =>
      PaperFidelity.Separates
        (physicalAlternativeRemotePredictionReadout.SourceFormulaAt
          physicalEPRDoubleSlitPreparationReadout)
        (wrongRemotePositionPredictionReadout.SourceFormulaAt
          physicalEPRDoubleSlitPreparationReadout)
  | .correctPositionPredictionNotWrongMomentumPrediction =>
      PaperFidelity.Separates
        (wrongRemoteMomentumPredictionReadout.PositionPredictionFormulaAt
          physicalEPRDoubleSlitPreparationReadout)
        (wrongRemoteMomentumPredictionReadout.SourceFormulaAt
          physicalEPRDoubleSlitPreparationReadout)
  | .alternativePredictionsNotJointMeasurement =>
      PaperFidelity.Separates
        (sourceValuedAlternativesWithoutJointMeasurementOrCommonReality
          |>.HasBothAlternativePredictions)
        (sourceValuedAlternativesWithoutJointMeasurementOrCommonReality
          |>.HasJointlyPerformedProcedures)
  | .alternativePredictionsNotCommonReality =>
      PaperFidelity.Separates
        (sourceValuedAlternativesWithoutJointMeasurementOrCommonReality
          |>.HasBothAlternativePredictions)
        (sourceValuedAlternativesWithoutJointMeasurementOrCommonReality
          |>.HasArrangementIndependentReality)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1700000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | fixedDiaphragmNotRecoilMeasurement =>
      exact fixed_position_arrangement_does_not_supply_recoil_route
  | changedPredictionConditionsNotRemoteDisturbance =>
      exact contextual_influence_does_not_assert_remote_mechanical_disturbance
  | validSlitFormulaNotWrongLocalMomentumExchange =>
      exact
        ⟨physical_slit_values_realize_original_qualitative_planck_product,
          slit_width_wavelength_de_broglie_exchange_and_planck_product_mutations_are_rejected
            |>.2.2.2.1⟩
  | qualitativePlanckProductNotExactCoefficient =>
      have coefficient :=
        qualitative_planck_product_does_not_impose_an_exact_coefficient
      exact ⟨coefficient.1, coefficient.2.1⟩
  | knownCorrelationsNotMeasuredDiaphragmBalance =>
      have unbalanced :=
        fixed_correlation_values_do_not_supply_measured_diaphragm_momentum_balance
      exact ⟨⟨unbalanced.1, unbalanced.2.1⟩, unbalanced.2.2⟩
  | doubleSlitPreparationNotDeterminedConjugates =>
      refine
        ⟨physical_double_slit_preparation_realizes_position_difference_and_momentum_sum,
          ?_⟩
      norm_num [physicalEPRDoubleSlitPreparationReadout]
  | localSlitStateChangeNotRemoteMechanicalDisturbance =>
      exact local_slit_state_change_does_not_imply_remote_mechanical_disturbance
  | validAlternativePredictionNotWrongRemotePosition =>
      exact
        ⟨physical_alternative_predictions_realize_distinct_position_and_momentum_values,
          alternative_remote_position_and_momentum_value_mutations_are_rejected.1⟩
  | correctPositionPredictionNotWrongMomentumPrediction =>
      exact correct_position_prediction_does_not_supply_the_momentum_prediction
  | alternativePredictionsNotJointMeasurement =>
      have alternatives :=
        source_valued_alternative_predictions_do_not_imply_joint_measurement_or_common_reality
      exact ⟨alternatives.1, alternatives.2.1⟩
  | alternativePredictionsNotCommonReality =>
      have alternatives :=
        source_valued_alternative_predictions_do_not_imply_joint_measurement_or_common_reality
      exact ⟨alternatives.1, alternatives.2.2⟩

theorem fidelity_certificate
    {T : Bohr1935Types}
    (context : SemanticContext T)
    (fixedDiaphragm : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fixedDiaphragm)
    (recoilControlled : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .recoilControlled)
    (slitComplementarity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .slitComplementarity)
    (eprReply : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .eprReply)
    (timeEnergy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .timeEnergy)
    (classicalDescription : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .classicalDescription)
    (scopedCompleteness : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopedCompleteness)
    (completePaper : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | fixedDiaphragm => exact fixedDiaphragm
  | recoilControlled => exact recoilControlled
  | slitComplementarity => exact slitComplementarity
  | eprReply => exact eprReply
  | timeEnergy => exact timeEnergy
  | classicalDescription => exact classicalDescription
  | scopedCompleteness => exact scopedCompleteness
  | completePaper => exact completePaper

end Fidelity

end PhysicsLogic.Papers.Bohr1935
