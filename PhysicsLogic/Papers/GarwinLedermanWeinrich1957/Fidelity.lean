import PhysicsLogic.Papers.GarwinLedermanWeinrich1957.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Garwin-Lederman-Weinrich 1957

All original source claims retain stopped-muon exposure, calibrated
precession, the separate stopped-pion null control, performed parity
falsification, the additional charge-conjugation theorem, fitted angular
asymmetry, finite magnetic-moment precision, detector rotation, competing
neutrino models, material dependence, and explicit evidence grounding.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GarwinLedermanWeinrich1957

open PhysicsLogic.Logic

namespace Fidelity

open GarwinExperimentFramework.Countermodels

def proposalResultDependencySteps : List StepId :=
  [.deriveProposalResult, .stateProposalSetup, .supplyProposalCalculation]

def apparatusResultDependencySteps : List StepId :=
  [.deriveApparatusResult, .stateApparatusSetup, .supplyDelayedCalculation]

def precessionResultDependencySteps : List StepId :=
  [.derivePrecessionResult, .deriveApparatusResult, .stateApparatusSetup,
    .supplyDelayedCalculation, .statePrecessionSetup,
    .supplyPrecessionCalculation, .supplyPolarizationInterpretation]

def controlResultDependencySteps : List StepId :=
  [.deriveControlResult, .deriveApparatusResult, .stateApparatusSetup,
    .supplyDelayedCalculation, .stateControlSetup, .supplyControlCalculation,
    .supplyControlInterpretation, .retainControlScope]

def causalInfluenceResultDependencySteps : List StepId :=
  [.derivePerformedCausalInfluence, .deriveApparatusResult,
    .stateApparatusSetup, .supplyDelayedCalculation, .derivePrecessionResult,
    .statePrecessionSetup, .supplyPrecessionCalculation,
    .supplyPolarizationInterpretation, .deriveControlResult,
    .stateControlSetup, .supplyControlCalculation,
    .supplyControlInterpretation, .retainControlScope]

def parityResultDependencySteps : List StepId :=
  [.deriveParityResult, .derivePrecessionResult, .deriveApparatusResult,
    .stateApparatusSetup, .supplyDelayedCalculation, .statePrecessionSetup,
    .supplyPrecessionCalculation, .supplyPolarizationInterpretation,
    .deriveControlResult, .stateControlSetup, .supplyControlCalculation,
    .supplyControlInterpretation, .retainControlScope, .stateParitySetup,
    .supplyParityPrediction, .supplyParityInterpretation]

def chargeResultDependencySteps : List StepId :=
  [.deriveChargeResult, .deriveParityResult, .derivePrecessionResult,
    .deriveApparatusResult, .stateApparatusSetup, .supplyDelayedCalculation,
    .statePrecessionSetup, .supplyPrecessionCalculation,
    .supplyPolarizationInterpretation, .deriveControlResult,
    .stateControlSetup, .supplyControlCalculation,
    .supplyControlInterpretation, .retainControlScope, .stateParitySetup,
    .supplyParityPrediction, .supplyParityInterpretation,
    .stateImportedChargeTheorem, .retainDiscreteScope]

def fitResultDependencySteps : List StepId :=
  [.deriveFitResult, .derivePrecessionResult, .deriveApparatusResult,
    .stateApparatusSetup, .supplyDelayedCalculation, .statePrecessionSetup,
    .supplyPrecessionCalculation, .supplyPolarizationInterpretation,
    .stateFitSetup, .supplyFitCalculation, .retainFitScope]

def momentResultDependencySteps : List StepId :=
  [.deriveMomentResult, .derivePrecessionResult, .deriveApparatusResult,
    .stateApparatusSetup, .supplyDelayedCalculation, .statePrecessionSetup,
    .supplyPrecessionCalculation, .supplyPolarizationInterpretation,
    .stateMomentSetup, .supplyFieldMomentCalculation,
    .supplyTransitMomentCalculation, .retainMomentScope]

def rotationResultDependencySteps : List StepId :=
  [.deriveRotationResult, .deriveMomentResult, .derivePrecessionResult,
    .deriveApparatusResult, .stateApparatusSetup, .supplyDelayedCalculation,
    .statePrecessionSetup, .supplyPrecessionCalculation,
    .supplyPolarizationInterpretation, .stateMomentSetup,
    .supplyFieldMomentCalculation, .supplyTransitMomentCalculation,
    .retainMomentScope, .stateRotationSetup, .supplyRotationCalculation,
    .assessSpin]

def modelResultDependencySteps : List StepId :=
  [.deriveModelResult, .deriveFitResult, .derivePrecessionResult,
    .deriveApparatusResult, .stateApparatusSetup, .supplyDelayedCalculation,
    .statePrecessionSetup, .supplyPrecessionCalculation,
    .supplyPolarizationInterpretation, .stateFitSetup, .supplyFitCalculation,
    .retainFitScope, .stateModelSetup, .supplyModelCalculation,
    .assessProofNote]

def extensionResultDependencySteps : List StepId :=
  [.deriveExtensionResult, .deriveApparatusResult, .stateApparatusSetup,
    .supplyDelayedCalculation, .stateExtensionSetup,
    .supplyExtensionCalculation, .retainExtensionScope]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveProposalResult, .stateProposalSetup,
    .supplyProposalCalculation, .deriveApparatusResult, .stateApparatusSetup,
    .supplyDelayedCalculation, .derivePrecessionResult, .statePrecessionSetup,
    .supplyPrecessionCalculation, .supplyPolarizationInterpretation,
    .deriveControlResult, .stateControlSetup, .supplyControlCalculation,
    .supplyControlInterpretation, .retainControlScope,
    .derivePerformedCausalInfluence, .deriveParityResult, .stateParitySetup,
    .supplyParityPrediction, .supplyParityInterpretation, .deriveChargeResult,
    .stateImportedChargeTheorem, .retainDiscreteScope, .deriveFitResult,
    .stateFitSetup, .supplyFitCalculation, .retainFitScope,
    .deriveMomentResult, .stateMomentSetup, .supplyFieldMomentCalculation,
    .supplyTransitMomentCalculation, .retainMomentScope, .deriveRotationResult,
    .stateRotationSetup, .supplyRotationCalculation, .assessSpin,
    .deriveModelResult, .stateModelSetup, .supplyModelCalculation,
    .assessProofNote, .deriveExtensionResult, .stateExtensionSetup,
    .supplyExtensionCalculation, .retainExtensionScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .proposalSetup, expectedSteps := [.stateProposalSetup] },
   { claim := .proposalCalculation, expectedSteps := [.supplyProposalCalculation] },
   { claim := .proposalResult, expectedSteps := proposalResultDependencySteps },
   { claim := .apparatusSetup, expectedSteps := [.stateApparatusSetup] },
   { claim := .delayedCalculation, expectedSteps := [.supplyDelayedCalculation] },
   { claim := .apparatusResult, expectedSteps := apparatusResultDependencySteps },
   { claim := .precessionSetup, expectedSteps := [.statePrecessionSetup] },
   { claim := .precessionCalculation, expectedSteps := [.supplyPrecessionCalculation] },
   { claim := .polarizationInterpretation, expectedSteps := [.supplyPolarizationInterpretation] },
   { claim := .precessionResult, expectedSteps := precessionResultDependencySteps },
   { claim := .controlSetup, expectedSteps := [.stateControlSetup] },
   { claim := .controlCalculation, expectedSteps := [.supplyControlCalculation] },
   { claim := .controlInterpretation, expectedSteps := [.supplyControlInterpretation] },
   { claim := .controlScope, expectedSteps := [.retainControlScope] },
   { claim := .controlResult, expectedSteps := controlResultDependencySteps },
   { claim := .causalInfluenceResult, expectedSteps := causalInfluenceResultDependencySteps },
   { claim := .paritySetup, expectedSteps := [.stateParitySetup] },
   { claim := .parityPrediction, expectedSteps := [.supplyParityPrediction] },
   { claim := .parityInterpretation, expectedSteps := [.supplyParityInterpretation] },
   { claim := .parityResult, expectedSteps := parityResultDependencySteps },
   { claim := .importedChargeTheorem, expectedSteps := [.stateImportedChargeTheorem] },
   { claim := .discreteScope, expectedSteps := [.retainDiscreteScope] },
   { claim := .chargeResult, expectedSteps := chargeResultDependencySteps },
   { claim := .fitSetup, expectedSteps := [.stateFitSetup] },
   { claim := .fitCalculation, expectedSteps := [.supplyFitCalculation] },
   { claim := .fitScope, expectedSteps := [.retainFitScope] },
   { claim := .fitResult, expectedSteps := fitResultDependencySteps },
   { claim := .momentSetup, expectedSteps := [.stateMomentSetup] },
   { claim := .fieldMomentCalculation, expectedSteps := [.supplyFieldMomentCalculation] },
   { claim := .transitMomentCalculation, expectedSteps := [.supplyTransitMomentCalculation] },
   { claim := .momentScope, expectedSteps := [.retainMomentScope] },
   { claim := .momentResult, expectedSteps := momentResultDependencySteps },
   { claim := .rotationSetup, expectedSteps := [.stateRotationSetup] },
   { claim := .rotationCalculation, expectedSteps := [.supplyRotationCalculation] },
   { claim := .spinAssessment, expectedSteps := [.assessSpin] },
   { claim := .rotationResult, expectedSteps := rotationResultDependencySteps },
   { claim := .modelSetup, expectedSteps := [.stateModelSetup] },
   { claim := .modelCalculation, expectedSteps := [.supplyModelCalculation] },
   { claim := .proofNoteAssessment, expectedSteps := [.assessProofNote] },
   { claim := .modelResult, expectedSteps := modelResultDependencySteps },
   { claim := .extensionSetup, expectedSteps := [.stateExtensionSetup] },
   { claim := .extensionCalculation, expectedSteps := [.supplyExtensionCalculation] },
   { claim := .extensionScope, expectedSteps := [.retainExtensionScope] },
   { claim := .extensionResult, expectedSteps := extensionResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .proposalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .proposalCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .proposalResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .apparatusSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .delayedCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .apparatusResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .precessionSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .precessionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .polarizationInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .precessionResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation,
                           .interpretiveInference] },
   { claim := .controlSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .controlCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .controlInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .controlScope,
     expectedStatuses := [.openObligation] },
   { claim := .controlResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation,
                           .interpretiveInference, .openObligation] },
   { claim := .causalInfluenceResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation,
                           .interpretiveInference, .openObligation] },
   { claim := .paritySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .parityPrediction,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .parityInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .parityResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation,
                           .interpretiveInference, .openObligation] },
   { claim := .importedChargeTheorem,
     expectedStatuses := [.importedResult] },
   { claim := .discreteScope,
     expectedStatuses := [.openObligation] },
   { claim := .chargeResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation,
                           .interpretiveInference, .openObligation,
                           .importedResult] },
   { claim := .fitSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .fitCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .fitScope,
     expectedStatuses := [.openObligation] },
   { claim := .fitResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation,
                           .interpretiveInference, .controlledApproximation,
                           .openObligation] },
   { claim := .momentSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .fieldMomentCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .transitMomentCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .momentScope,
     expectedStatuses := [.openObligation] },
   { claim := .momentResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation,
                           .interpretiveInference, .controlledApproximation,
                           .openObligation] },
   { claim := .rotationSetup,
     expectedStatuses := [.paperDerivation] },
   { claim := .rotationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .spinAssessment,
     expectedStatuses := [.authorExpectation] },
   { claim := .rotationResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation,
                           .interpretiveInference, .controlledApproximation,
                           .openObligation, .authorExpectation] },
   { claim := .modelSetup,
     expectedStatuses := [.authorExpectation] },
   { claim := .modelCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .proofNoteAssessment,
     expectedStatuses := [.controlledApproximation] },
   { claim := .modelResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation,
                           .interpretiveInference, .controlledApproximation,
                           .openObligation, .authorExpectation] },
   { claim := .extensionSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .extensionCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .extensionScope,
     expectedStatuses := [.openObligation] },
   { claim := .extensionResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation,
                           .controlledApproximation, .openObligation] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation,
                           .interpretiveInference, .openObligation,
                           .importedResult, .controlledApproximation,
                           .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .decayProposal,
     expectedRoutes := [] },
   { route := .stoppedMuonApparatus,
     expectedRoutes := [] },
   { route := .precessionScan,
     expectedRoutes := [.stoppedMuonApparatus] },
   { route := .stoppedPionControl,
     expectedRoutes := [.stoppedMuonApparatus] },
   { route := .performedPrecessionInfluence,
     expectedRoutes := [.precessionScan, .stoppedPionControl] },
   { route := .parityViolation,
     expectedRoutes := [.precessionScan, .stoppedPionControl] },
   { route := .chargeConjugation,
     expectedRoutes := [.parityViolation] },
   { route := .angularFit,
     expectedRoutes := [.precessionScan] },
   { route := .magneticMoment,
     expectedRoutes := [.precessionScan] },
   { route := .detectorRotation,
     expectedRoutes := [.magneticMoment] },
   { route := .neutrinoModelComparison,
     expectedRoutes := [.angularFit] },
   { route := .negativeMuonAndMaterials,
     expectedRoutes := [.stoppedMuonApparatus] },
   { route := .completeAssessment,
     expectedRoutes := [.decayProposal, .stoppedMuonApparatus, .precessionScan,
                         .stoppedPionControl, .performedPrecessionInfluence,
                         .parityViolation, .chargeConjugation, .angularFit,
                         .magneticMoment, .detectorRotation,
                         .neutrinoModelComparison, .negativeMuonAndMaterials] }]

inductive BoundaryId where
  | nullRatioBandNotExactSymmetry
  | proposedWeakTestNotPerformedObservation
  | currentDependentCountNotPolarizationBridge
  | nullPionControlNotExclusionOfEveryArtifact
  | parityViolationNotChargeConjugationViolation
  | parityViolationNotTimeReversalViolation
  | parityAndChargeViolationNotTimeReversalViolation
  | coefficientLowerBoundNotUniqueIntrinsicCoefficient
  | namedAngularMeasurementNotPrintedCosineFormula
  | finiteAccuracyMagneticMomentNotExactEquality
  | detectorRotationNotSpinAssignment
  | roughRatioAgreementNotUniqueModelConfirmation
  | selectedMaterialsNotTargetIndependentAsymmetry
  | proposedPrecisionExperimentNotPerformedExperiment
  | modelAsymmetryNotTheoryEvidenceGrounding
  | modelAsymmetryNotObservedExperimentalAsymmetry
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .nullRatioBandNotExactSymmetry =>
      PaperFidelity.Separates
        ((PhysicsLogic.Framework.RateRecordInference.records ⟨0, 28 / 1000⟩).RecordFiberAt ()
            (1, 989 / 1000) ⟨1, 1, 0, -11 / 1000⟩ ∧
          (PhysicsLogic.Framework.RateRecordInference.records ⟨0, 28 / 1000⟩).RecordFiberAt ()
            (1, 989 / 1000) ⟨1, 101 / 100, 0, -21 / 1000⟩)
        (∃ value, (PhysicsLogic.Framework.RateRecordInference.records ⟨0, 28 / 1000⟩).RecordDeterminesValueAt ()
          (1, 989 / 1000) value)
  | .proposedWeakTestNotPerformedObservation =>
      PaperFidelity.Separates
        (WeakSymmetryTestWasProposed proposalWithoutExposure)
        (WeakSymmetryTestWasObserved proposalWithoutExposure)
  | .currentDependentCountNotPolarizationBridge =>
      PaperFidelity.Separates
        (CurrentDependentCountObserved currentDependentButUncalibrated)
        (PrecessionBridgeEstablishesPolarization
          currentDependentButUncalibrated)
  | .nullPionControlNotExclusionOfEveryArtifact =>
      PaperFidelity.Separates
        (StoppedPionControlIsNull nullStoppedPionWithDetectorDrift)
        (EveryArtifactIsExcluded nullStoppedPionWithDetectorDrift)
  | .parityViolationNotChargeConjugationViolation =>
      PaperFidelity.Separates
        (ParityViolationObserved parityOnlyReadout)
        (ChargeConjugationViolationObserved parityOnlyReadout)
  | .parityViolationNotTimeReversalViolation =>
      PaperFidelity.Separates
        (ParityViolationObserved parityOnlyReadout)
        (TimeReversalViolationObserved parityOnlyReadout)
  | .parityAndChargeViolationNotTimeReversalViolation =>
      PaperFidelity.Separates
        (ParityViolationObserved parityAndChargeReadout ∧
          ChargeConjugationViolationObserved parityAndChargeReadout)
        (TimeReversalViolationObserved parityAndChargeReadout)
  | .coefficientLowerBoundNotUniqueIntrinsicCoefficient =>
      PaperFidelity.Separates
        (SameObservedLowerBound twoPolarizationCompatibleCoefficients)
        (IntrinsicCoefficientIsDetermined twoPolarizationCompatibleCoefficients)
  | .namedAngularMeasurementNotPrintedCosineFormula =>
      PaperFidelity.Separates
        (NontrivialAngularMeasurement wrongCosineDistributionReadout)
        (PrintedAngularDistributionFormula wrongCosineDistributionReadout)
  | .finiteAccuracyMagneticMomentNotExactEquality =>
      PaperFidelity.Separates (finiteAccuracyG (21 / 10))
        ((21 / 10 : Real) = 2)
  | .detectorRotationNotSpinAssignment =>
      PaperFidelity.Separates
        (RotationPeriodAndMomentSignAgree rotationWithoutSpinAssignment)
        (ExactSpinOneHalfAssignment rotationWithoutSpinAssignment)
  | .roughRatioAgreementNotUniqueModelConfirmation =>
      PaperFidelity.Separates
        (RoughRatioAgreement twoModelsWithinRoughTolerance)
        (UniqueModelConfirmation twoModelsWithinRoughTolerance)
  | .selectedMaterialsNotTargetIndependentAsymmetry =>
      PaperFidelity.Separates
        (SeveralMaterialResultsAgree selectedTargetsWithWeakerEmulsion)
        (TargetIndependentAsymmetry selectedTargetsWithWeakerEmulsion)
  | .proposedPrecisionExperimentNotPerformedExperiment =>
      PaperFidelity.Separates
        (PrecisionExperimentWasProposed precisionPlanWithoutRun)
        (PrecisionExperimentWasPerformed precisionPlanWithoutRun)
  | .modelAsymmetryNotTheoryEvidenceGrounding =>
      PaperFidelity.Separates
        (ModelPredictsAsymmetry technicalConclusionWithoutGrounding)
        (TheoryTransfersModelPrediction technicalConclusionWithoutGrounding)
  | .modelAsymmetryNotObservedExperimentalAsymmetry =>
      PaperFidelity.Separates
        (ModelPredictsAsymmetry technicalConclusionWithoutGrounding)
        (ExperimentalAsymmetryIsTrue technicalConclusionWithoutGrounding)

set_option maxRecDepth 750000 in
set_option maxHeartbeats 500000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | nullRatioBandNotExactSymmetry =>
      have witness := GarwinExperimentFramework.the_reported_null_ratio_band_contains_equal_and_unequal_mean_rates
      exact ⟨⟨witness.1, witness.2.1⟩,
        GarwinExperimentFramework.the_reported_null_ratio_band_does_not_identify_exact_symmetry⟩
  | proposedWeakTestNotPerformedObservation =>
      exact a_weak_symmetry_proposal_does_not_supply_an_observation
  | currentDependentCountNotPolarizationBridge =>
      exact a_current_dependent_count_without_the_precession_bridge_does_not_establish_polarization
  | nullPionControlNotExclusionOfEveryArtifact =>
      exact one_null_control_does_not_exclude_every_artifact
  | parityViolationNotChargeConjugationViolation =>
      have witness :=
        parity_failure_alone_decides_neither_charge_conjugation_nor_time_reversal
      exact ⟨witness.1, witness.2.1⟩
  | parityViolationNotTimeReversalViolation =>
      have witness :=
        parity_failure_alone_decides_neither_charge_conjugation_nor_time_reversal
      exact ⟨witness.1, witness.2.2⟩
  | parityAndChargeViolationNotTimeReversalViolation =>
      have witness :=
        parity_and_charge_conjugation_failure_do_not_supply_a_time_reversal_conclusion
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | coefficientLowerBoundNotUniqueIntrinsicCoefficient =>
      exact a_coefficient_lower_bound_does_not_determine_the_intrinsic_coefficient
  | namedAngularMeasurementNotPrintedCosineFormula =>
      exact a_named_angular_distribution_does_not_supply_the_printed_cosine_formula
  | finiteAccuracyMagneticMomentNotExactEquality =>
      exact finite_accuracy_g_two_does_not_supply_exact_equality
  | detectorRotationNotSpinAssignment =>
      exact detector_rotation_does_not_by_itself_establish_particle_spin
  | roughRatioAgreementNotUniqueModelConfirmation =>
      exact rough_ratio_agreement_does_not_uniquely_confirm_the_model
  | selectedMaterialsNotTargetIndependentAsymmetry =>
      exact several_material_results_do_not_establish_target_independence
  | proposedPrecisionExperimentNotPerformedExperiment =>
      exact a_proposed_precision_experiment_is_not_a_performed_experiment
  | modelAsymmetryNotTheoryEvidenceGrounding =>
      have witness := a_model_level_conclusion_does_not_transfer_without_grounding
      exact ⟨witness.1, witness.2.1⟩
  | modelAsymmetryNotObservedExperimentalAsymmetry =>
      have witness := a_model_level_conclusion_does_not_transfer_without_grounding
      exact ⟨witness.1, witness.2.2⟩

theorem fidelity_certificate
    {T : Garwin1957Types}
    (context : SemanticContext T)
    (proposal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .decayProposal)
    (apparatus : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stoppedMuonApparatus)
    (precession : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .precessionScan)
    (control : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stoppedPionControl)
    (influence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .performedPrecessionInfluence)
    (parity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parityViolation)
    (charge : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .chargeConjugation)
    (angular : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .angularFit)
    (moment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magneticMoment)
    (rotation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .detectorRotation)
    (model : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .neutrinoModelComparison)
    (materials : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .negativeMuonAndMaterials)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | decayProposal => exact proposal
  | stoppedMuonApparatus => exact apparatus
  | precessionScan => exact precession
  | stoppedPionControl => exact control
  | performedPrecessionInfluence => exact influence
  | parityViolation => exact parity
  | chargeConjugation => exact charge
  | angularFit => exact angular
  | magneticMoment => exact moment
  | detectorRotation => exact rotation
  | neutrinoModelComparison => exact model
  | negativeMuonAndMaterials => exact materials
  | completeAssessment => exact complete

end Fidelity

end PhysicsLogic.Papers.GarwinLedermanWeinrich1957
