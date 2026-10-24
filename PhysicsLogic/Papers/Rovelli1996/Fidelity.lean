import PhysicsLogic.Papers.Rovelli1996.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Rovelli1996

All original source claims preserve observer-relative measurement correlations, a physical nonconscious observer, third-person unitary branch descriptions, the difference between knowing a correlation and knowing its outcome, two information postulates, and the unresolved derivation of the full formalism.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Rovelli1996

open PhysicsLogic.Logic

namespace Fidelity

open RelationalFramework.Countermodels

def measurementResultDependencySteps : List StepId :=
  [.deriveMeasurementResult, .stateMeasurementSetup, .supplyMeasurementCalculation,
   .stateMeasurementInterpretation]

def relativeResultDependencySteps : List StepId :=
  [.deriveRelativeResult, .stateRelativeSetup, .supplyRelativeCalculation]

def informationResultDependencySteps : List StepId :=
  [.deriveInformationResult, .stateInformationSetup, .supplyInformationCalculation]

def comparisonResultDependencySteps : List StepId :=
  [.deriveComparisonResult, .stateComparisonSetup, .supplyComparisonCalculation]

def reconstructionResultDependencySteps : List StepId :=
  [.deriveReconstructionResult, .stateReconstructionSetup, .stateReconstructionSuperposition,
   .stateReconstructionSupplements, .supplyReconstructionCalculation]

def commitmentResultDependencySteps : List StepId :=
  [.deriveCommitmentResult, .stateCommitmentSetup]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .measurementSetup, expectedSteps := [.stateMeasurementSetup] },
   { claim := .measurementCalculation, expectedSteps := [.supplyMeasurementCalculation] },
   { claim := .measurementInterpretation, expectedSteps := [.stateMeasurementInterpretation] },
   { claim := .measurementResult, expectedSteps := measurementResultDependencySteps },
   { claim := .relativeSetup, expectedSteps := [.stateRelativeSetup] },
   { claim := .relativeCalculation, expectedSteps := [.supplyRelativeCalculation] },
   { claim := .relativeResult, expectedSteps := relativeResultDependencySteps },
   { claim := .informationSetup, expectedSteps := [.stateInformationSetup] },
   { claim := .informationCalculation, expectedSteps := [.supplyInformationCalculation] },
   { claim := .informationResult, expectedSteps := informationResultDependencySteps },
   { claim := .comparisonSetup, expectedSteps := [.stateComparisonSetup] },
   { claim := .comparisonCalculation, expectedSteps := [.supplyComparisonCalculation] },
   { claim := .comparisonResult, expectedSteps := comparisonResultDependencySteps },
   { claim := .reconstructionSetup, expectedSteps := [.stateReconstructionSetup] },
   { claim := .reconstructionSuperposition, expectedSteps := [.stateReconstructionSuperposition] },
   { claim := .reconstructionSupplements, expectedSteps := [.stateReconstructionSupplements] },
   { claim := .reconstructionCalculation, expectedSteps := [.supplyReconstructionCalculation] },
   { claim := .reconstructionResult, expectedSteps := reconstructionResultDependencySteps },
   { claim := .commitmentSetup, expectedSteps := [.stateCommitmentSetup] },
   { claim := .commitmentResult, expectedSteps := commitmentResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .measurementSetup,
     expectedStatuses := [.paperDerivation] },
   { claim := .measurementCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .measurementInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .measurementResult,
     expectedStatuses := [.paperDerivation, .importedResult, .interpretiveInference] },
   { claim := .relativeSetup,
     expectedStatuses := [.paperDerivation] },
   { claim := .relativeCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .relativeResult,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .informationSetup,
     expectedStatuses := [.paperDerivation] },
   { claim := .informationCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .informationResult,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .comparisonSetup,
     expectedStatuses := [.paperDerivation] },
   { claim := .comparisonCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .comparisonResult,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .reconstructionSetup,
     expectedStatuses := [.paperDerivation] },
   { claim := .reconstructionSuperposition,
     expectedStatuses := [.paperDerivation] },
   { claim := .reconstructionSupplements,
     expectedStatuses := [.paperDerivation] },
   { claim := .reconstructionCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .reconstructionResult,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .commitmentSetup,
     expectedStatuses := [.interpretiveInference] },
   { claim := .commitmentResult,
     expectedStatuses := [.interpretiveInference] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .thirdPersonMeasurement, expectedRoutes := [] },
   { route := .relativeDescriptions, expectedRoutes := [] },
   { route := .correlationInformation, expectedRoutes := [] },
   { route := .observerComparison, expectedRoutes := [] },
   { route := .qualifiedReconstruction, expectedRoutes := [] },
   { route := .relationalCommitment, expectedRoutes := [] }]

inductive BoundaryId where
  | linearRelativeCorrelationNotAbsoluteOutcome
  | knownMeasurementNotFirstOutcomeKnowledge
  | knownMeasurementNotSecondOutcomeKnowledge
  | informationPostulatesNotSuperposition
  | informationPostulatesNotFormalismReconstruction
  | physicalObserverNotConsciousObserver
  | pointerRecordNotPublicOutcomeAccess
  | actualComparisonNotSingleOutcomeState
  | certainCorrelationNotNecessaryOutcomeIgnorance
  | imperfectCorrelationNotImpossibleMeasurement
  | conditionedOutcomeNotUnconditionedCoherentRay
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .linearRelativeCorrelationNotAbsoluteOutcome =>
      PaperFidelity.Separates
        (correlatedAlternativesWithoutAbsoluteOutcome.EstablishedLinearRelativeStateMeasurementAt correlatedAlternativesWithoutAbsoluteOutcomeModel)
        (correlatedAlternativesWithoutAbsoluteOutcomeModel.globallySelectsSingleOutcome true false)
  | .knownMeasurementNotFirstOutcomeKnowledge =>
      PaperFidelity.Separates
        matchedCorrelationWithoutOutcomeKnowledge.HasCertainMeasurementCorrelation
        matchedCorrelationWithoutOutcomeKnowledge.KnowsFirstOutcome
  | .knownMeasurementNotSecondOutcomeKnowledge =>
      PaperFidelity.Separates
        matchedCorrelationWithoutOutcomeKnowledge.HasCertainMeasurementCorrelation
        matchedCorrelationWithoutOutcomeKnowledge.KnowsSecondOutcome
  | .informationPostulatesNotSuperposition =>
      PaperFidelity.Separates
        (boundedInformationAndNewQuestionsWithoutSuperposition.HasLimitedRelevantInformation ∧ boundedInformationAndNewQuestionsWithoutSuperposition.HasUnlimitedNewQuestions)
        boundedInformationAndNewQuestionsWithoutSuperposition.HasSuperpositionPostulate
  | .informationPostulatesNotFormalismReconstruction =>
      PaperFidelity.Separates
        (boundedInformationAndNewQuestionsWithoutSuperposition.HasLimitedRelevantInformation ∧ boundedInformationAndNewQuestionsWithoutSuperposition.HasUnlimitedNewQuestions)
        boundedInformationAndNewQuestionsWithoutSuperposition.HasFormalismReconstruction
  | .physicalObserverNotConsciousObserver =>
      PaperFidelity.Separates
        recordingApparatusObserver.HasPhysicalObserverRole
        recordingApparatusObserver.IsConsciousObserver

  | .pointerRecordNotPublicOutcomeAccess =>
      PaperFidelity.Separates
        (matchedCorrelationWithoutOutcomeKnowledge.process.toCorrelationAccessContext.RecordDeterminesValueAt
          false (Sum.inr false) false)
        (∃ value, matchedCorrelationWithoutOutcomeKnowledge.process.toCorrelationAccessContext.RecordDeterminesValueAt
          true (Sum.inl true) value)
  | .actualComparisonNotSingleOutcomeState =>
      PaperFidelity.Separates
        matchedCorrelationWithoutOutcomeKnowledge.process.NonvacuousRecordComparisonAt
        (∃ outcome, matchedCorrelationWithoutOutcomeKnowledge.process.HasCertainComparedOutcome outcome)
  | .certainCorrelationNotNecessaryOutcomeIgnorance =>
      PaperFidelity.Separates
        eigenstateCorrelationWithKnownOutcome.HasCertainMeasurementCorrelation
        (¬eigenstateCorrelationWithKnownOutcome.KnowsFirstOutcome)
  | .imperfectCorrelationNotImpossibleMeasurement =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.CoherentRecordMeasurement.squaredNorm imperfectCorrelationState = 1 ∧
          imperfectCorrelationYesWeight < 1)
        (imperfectCorrelationYesWeight = 0)

  | .conditionedOutcomeNotUnconditionedCoherentRay =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.CoherentRecordMeasurement.HasCertainOutcome
          selectedFirstOutcomeComponent false)
        (SameNonzeroRay selectedFirstOutcomeComponent
          matchedCorrelationWithoutOutcomeKnowledge.process.measuredState)

set_option maxRecDepth 1400000 in
set_option maxHeartbeats 1100000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | linearRelativeCorrelationNotAbsoluteOutcome =>
      exact linear_correlation_does_not_supply_an_absolute_outcome
  | knownMeasurementNotFirstOutcomeKnowledge =>
      have witness := knowing_that_measurement_occurred_does_not_reveal_which_outcome
      exact ⟨witness.1, witness.2.1⟩
  | knownMeasurementNotSecondOutcomeKnowledge =>
      have witness := knowing_that_measurement_occurred_does_not_reveal_which_outcome
      exact ⟨witness.1, witness.2.2⟩
  | informationPostulatesNotSuperposition =>
      have witness := two_information_postulates_alone_do_not_supply_reconstruction
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.1⟩
  | informationPostulatesNotFormalismReconstruction =>
      have witness := two_information_postulates_alone_do_not_supply_reconstruction
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.2⟩
  | physicalObserverNotConsciousObserver =>
      exact a_physical_observer_need_not_be_conscious
  | pointerRecordNotPublicOutcomeAccess =>
      exact a_correlated_pointer_record_is_not_a_public_outcome_record
  | actualComparisonNotSingleOutcomeState =>
      exact actual_comparison_records_agree_without_a_single_outcome_state
  | certainCorrelationNotNecessaryOutcomeIgnorance =>
      exact ⟨known_correlation_does_not_always_mean_an_unknown_outcome.1,
        fun unknown => unknown known_correlation_does_not_always_mean_an_unknown_outcome.2⟩
  | imperfectCorrelationNotImpossibleMeasurement =>
      exact imperfect_correlation_is_not_impossible_measurement
  | conditionedOutcomeNotUnconditionedCoherentRay =>
      exact a_conditioned_outcome_is_not_the_unconditioned_coherent_description

theorem fidelity_certificate
    {T : RovelliTypes}
    (context : SemanticContext T)
    (thirdPersonMeasurement : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thirdPersonMeasurement)
    (relativeDescriptions : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativeDescriptions)
    (correlationInformation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .correlationInformation)
    (observerComparison : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observerComparison)
    (qualifiedReconstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedReconstruction)
    (relationalCommitment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relationalCommitment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | thirdPersonMeasurement => exact thirdPersonMeasurement
  | relativeDescriptions => exact relativeDescriptions
  | correlationInformation => exact correlationInformation
  | observerComparison => exact observerComparison
  | qualifiedReconstruction => exact qualifiedReconstruction
  | relationalCommitment => exact relationalCommitment

end Fidelity

end PhysicsLogic.Papers.Rovelli1996
