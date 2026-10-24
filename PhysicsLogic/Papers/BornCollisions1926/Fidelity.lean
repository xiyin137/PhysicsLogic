import PhysicsLogic.Papers.BornCollisions1926.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Born's 1926 Collision Paper

The independently reviewed ledgers retain the discrete-to-continuum
construction, directional and elastic scattering, separately calculated
inelastic channels, practical rather than ontic indeterminism, limited
experimental support, and the open radiation program. Concrete countermodels
separate printed collision formulas, amplitude representation, weight
calculation, probability interpretation, conservation constraints,
experimental tests, and unfinished radiation dynamics.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BornCollisions1926

open PhysicsLogic.Logic

namespace Fidelity

def periodicFrequencyDependencySteps : List StepId :=
  [.derivePeriodicResult, .statePeriodicSetup, .supplyPeriodicCalculation]

def directionalScatteringDependencySteps : List StepId :=
  [.deriveDirectionalResult, .deriveContinuumResult, .derivePeriodicResult,
    .statePeriodicSetup, .supplyPeriodicCalculation, .stateContinuumSetup,
    .supplyContinuumCalculation, .stateDirectionalSetup,
    .supplyDirectionalCalculation, .deriveDirectionalFormula]

def elasticScatteringDependencySteps : List StepId :=
  [.deriveElasticResult, .deriveDirectionalResult, .deriveContinuumResult,
    .derivePeriodicResult, .statePeriodicSetup, .supplyPeriodicCalculation,
    .stateContinuumSetup, .supplyContinuumCalculation,
    .stateDirectionalSetup, .supplyDirectionalCalculation,
    .deriveDirectionalFormula, .stateElasticSetup,
    .supplyElasticCalculation]

def inelasticScatteringDependencySteps : List StepId :=
  [.deriveInelasticResult, .deriveElasticResult, .deriveDirectionalResult,
    .deriveContinuumResult, .derivePeriodicResult, .statePeriodicSetup,
    .supplyPeriodicCalculation, .stateContinuumSetup,
    .supplyContinuumCalculation, .stateDirectionalSetup,
    .supplyDirectionalCalculation, .deriveDirectionalFormula,
    .stateElasticSetup, .supplyElasticCalculation, .stateInelasticSetup,
    .supplyInelasticCalculation, .deriveInelasticFormula]

def practicalInterpretationDependencySteps : List StepId :=
  [.deriveInterpretationResult, .deriveInelasticResult,
    .deriveElasticResult, .deriveDirectionalResult, .deriveContinuumResult,
    .derivePeriodicResult, .statePeriodicSetup, .supplyPeriodicCalculation,
    .stateContinuumSetup, .supplyContinuumCalculation,
    .stateDirectionalSetup, .supplyDirectionalCalculation,
    .deriveDirectionalFormula, .stateElasticSetup,
    .supplyElasticCalculation, .stateInelasticSetup,
    .supplyInelasticCalculation, .deriveInelasticFormula,
    .stateConservationRestrictedChannelScope, .stateInterpretationSetup,
    .supplyInterpretationAssessment]

def openRadiationDependencySteps : List StepId :=
  [.deriveRadiationResult, .stateRadiationSetup, .stateRadiationOpen]

def completeCollisionPaperDependencySteps : List StepId :=
  [.assembleCompletePaper, .stateInterpretationTestScope,
    .derivePeriodicResult, .statePeriodicSetup, .supplyPeriodicCalculation,
    .deriveContinuumResult, .stateContinuumSetup,
    .supplyContinuumCalculation, .deriveOneDimensionalResult,
    .stateOneDimensionalSetup, .supplyAsymptoticCalculation,
    .supplyFluxCalculation, .deriveDirectionalResult,
    .stateDirectionalSetup, .supplyDirectionalCalculation,
    .deriveDirectionalFormula, .deriveElasticResult,
    .stateElasticSetup, .supplyElasticCalculation, .deriveInelasticResult,
    .stateInelasticSetup, .supplyInelasticCalculation,
    .deriveInelasticFormula, .deriveThresholdResult,
    .stateThresholdSetup, .stateBelowFirstThreshold,
    .stateAboveFirstThreshold, .supplyThresholdCalculation,
    .deriveDipoleResult, .stateDipoleSetup, .supplyDipoleCalculation,
    .deriveEvidenceResult, .stateEvidenceSetup, .supplyEvidenceAssessment,
    .deriveInterpretationResult, .stateConservationRestrictedChannelScope,
    .stateInterpretationSetup, .supplyInterpretationAssessment,
    .deriveRadiationResult, .stateRadiationSetup, .stateRadiationOpen]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .periodicResult,
     expectedSteps := periodicFrequencyDependencySteps },
   { claim := .directionalResult,
     expectedSteps := directionalScatteringDependencySteps },
   { claim := .elasticResult,
     expectedSteps := elasticScatteringDependencySteps },
   { claim := .inelasticResult,
     expectedSteps := inelasticScatteringDependencySteps },
   { claim := .interpretationResult,
     expectedSteps := practicalInterpretationDependencySteps },
   { claim := .radiationResult,
     expectedSteps := openRadiationDependencySteps },
   { claim := .completePaperResult,
     expectedSteps := completeCollisionPaperDependencySteps },
   { claim := .continuumResult,
     expectedSteps :=
       [.deriveContinuumResult, .derivePeriodicResult, .statePeriodicSetup,
        .supplyPeriodicCalculation, .stateContinuumSetup, .supplyContinuumCalculation] },
   { claim := .thresholdResult,
     expectedSteps :=
       [.deriveThresholdResult, .deriveInelasticResult, .deriveElasticResult,
        .deriveDirectionalResult, .deriveContinuumResult, .derivePeriodicResult,
        .statePeriodicSetup, .supplyPeriodicCalculation, .stateContinuumSetup,
        .supplyContinuumCalculation, .stateDirectionalSetup, .supplyDirectionalCalculation,
        .deriveDirectionalFormula, .stateElasticSetup, .supplyElasticCalculation,
        .stateInelasticSetup, .supplyInelasticCalculation, .deriveInelasticFormula,
        .stateThresholdSetup, .stateBelowFirstThreshold, .stateAboveFirstThreshold,
        .supplyThresholdCalculation] },
   { claim := .oneDimensionalResult,
     expectedSteps :=
       [.deriveOneDimensionalResult, .deriveContinuumResult, .derivePeriodicResult,
        .statePeriodicSetup, .supplyPeriodicCalculation, .stateContinuumSetup,
        .supplyContinuumCalculation, .stateOneDimensionalSetup,
        .supplyAsymptoticCalculation, .supplyFluxCalculation] },
   { claim := .evidenceResult,
     expectedSteps :=
       [.deriveEvidenceResult, .deriveDirectionalResult, .deriveContinuumResult,
        .derivePeriodicResult, .statePeriodicSetup, .supplyPeriodicCalculation,
        .stateContinuumSetup, .supplyContinuumCalculation, .stateDirectionalSetup,
        .supplyDirectionalCalculation, .deriveDirectionalFormula, .stateEvidenceSetup,
        .supplyEvidenceAssessment] },
   { claim := .dipoleResult,
     expectedSteps :=
       [.deriveDipoleResult, .deriveInelasticResult, .deriveElasticResult,
        .deriveDirectionalResult, .deriveContinuumResult, .derivePeriodicResult,
        .statePeriodicSetup, .supplyPeriodicCalculation, .stateContinuumSetup,
        .supplyContinuumCalculation, .stateDirectionalSetup, .supplyDirectionalCalculation,
        .deriveDirectionalFormula, .stateElasticSetup, .supplyElasticCalculation,
        .stateInelasticSetup, .supplyInelasticCalculation, .deriveInelasticFormula,
        .stateDipoleSetup, .supplyDipoleCalculation] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .periodicResult,
     expectedStatuses :=
       [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .directionalResult,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation, .definition,
         .deferredCalculation] },
   { claim := .elasticResult,
     expectedStatuses :=
       [.paperDerivation, .interpretiveInference, .definition,
         .deferredCalculation, .controlledApproximation] },
   { claim := .inelasticResult,
     expectedStatuses :=
       [.paperDerivation, .interpretiveInference, .definition,
         .deferredCalculation, .controlledApproximation,
         .physicalPrinciple] },
   { claim := .interpretationResult,
     expectedStatuses :=
       [.paperDerivation, .interpretiveInference, .definition,
         .deferredCalculation, .controlledApproximation,
         .physicalPrinciple] },
   { claim := .radiationResult,
     expectedStatuses :=
       [.logicalRule, .authorExpectation, .openObligation] },
   { claim := .completePaperResult,
     expectedStatuses :=
       [.logicalRule, .openObligation, .paperDerivation, .definition,
         .deferredCalculation, .controlledApproximation,
         .interpretiveInference, .physicalPrinciple,
         .authorExpectation] },
   { claim := .continuumResult,
     expectedStatuses :=
       [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .thresholdResult,
     expectedStatuses :=
       [.paperDerivation, .interpretiveInference, .definition, .deferredCalculation,
        .controlledApproximation, .physicalPrinciple] },
   { claim := .oneDimensionalResult,
     expectedStatuses :=
       [.paperDerivation, .definition, .deferredCalculation, .controlledApproximation] },
   { claim := .evidenceResult,
     expectedStatuses :=
       [.paperDerivation, .interpretiveInference, .definition, .deferredCalculation] },
   { claim := .dipoleResult,
     expectedStatuses :=
       [.paperDerivation, .interpretiveInference, .definition, .deferredCalculation,
        .controlledApproximation, .physicalPrinciple] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .interpretationTestScope, expectedRoutes := [] },
   { route := .periodicFrequencies, expectedRoutes := [] },
   { route := .continuumFrequencies,
     expectedRoutes := [.periodicFrequencies] },
   { route := .oneDimensionalFlux,
     expectedRoutes := [.continuumFrequencies] },
   { route := .directionalScattering,
     expectedRoutes := [.continuumFrequencies] },
   { route := .elasticScattering,
     expectedRoutes := [.directionalScattering] },
   { route := .inelasticTransition,
     expectedRoutes := [.elasticScattering] },
   { route := .thresholdStructure,
     expectedRoutes := [.inelasticTransition] },
   { route := .dipoleAssessment,
     expectedRoutes := [.inelasticTransition] },
   { route := .qualifiedEvidence,
     expectedRoutes := [.directionalScattering] },
   { route := .practicalIndeterminism,
     expectedRoutes := [.inelasticTransition] },
   { route := .openRadiationExtension, expectedRoutes := [] },
   { route := .completePaper,
     expectedRoutes :=
       [.interpretationTestScope, .periodicFrequencies,
         .continuumFrequencies, .oneDimensionalFlux,
         .directionalScattering, .elasticScattering, .inelasticTransition,
         .thresholdStructure, .dipoleAssessment, .qualifiedEvidence,
         .practicalIndeterminism, .openRadiationExtension] }]

inductive BoundaryId where
  | namedElasticWeightNotPrintedEquationEleven
  | namedDirectionalWeightNotPrintedEquationNineteen
  | namedInelasticTransitionNotPrintedEquationsNineAndTen
  | representedAmplitudeNotCalculatedWeight
  | calculatedWeightNotProbabilityInterpretation
  | energyBalanceNotChannelAmplitude
  | conservationRestrictionNotIndividualPath
  | belowThresholdElasticityNotHigherChannelOpening
  | interferenceEvidenceNotQuantitativeFormulaTest
  | stationaryAgreementNotNonstationaryDecisiveTest
  | radiationAnalogyNotCouplingLaw
  | radiationInitialDataNotCompletedPredictions
  | predictiveBranchingNotOnticBranching
deriving DecidableEq, Repr

open Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedElasticWeightNotPrintedEquationEleven =>
      PaperFidelity.Separates
        (hasNamedElasticWeightCalculation wrongEquationElevenModel)
        (retainsEquationEleven wrongEquationElevenModel)
  | .namedDirectionalWeightNotPrintedEquationNineteen =>
      PaperFidelity.Separates
        (hasNamedDirectionalWeightCalculation wrongEquationNineteenModel)
        (retainsEquationNineteen wrongEquationNineteenModel)
  | .namedInelasticTransitionNotPrintedEquationsNineAndTen =>
      PaperFidelity.Separates
        (hasNamedInelasticTransitionCalculation wrongEquationsNineAndTenModel)
        (retainsEquationsNineAndTen wrongEquationsNineAndTenModel)
  | .representedAmplitudeNotCalculatedWeight =>
      PaperFidelity.Separates
        (amplitudeRepresentsState representedWithoutWeight)
        (weightCalculatedFromAmplitude representedWithoutWeight)
  | .calculatedWeightNotProbabilityInterpretation =>
      PaperFidelity.Separates
        (weightCalculatedFromAmplitude calculatedButUninterpreted)
        (weightRepresentsOutcomeProbability calculatedButUninterpreted)
  | .energyBalanceNotChannelAmplitude =>
      PaperFidelity.Separates
        (energyBalanced balancedChannelWithoutAmplitude)
        (channelAmplitudeCalculated balancedChannelWithoutAmplitude)
  | .conservationRestrictionNotIndividualPath =>
      PaperFidelity.Separates
        (energyMomentumAllowsPath firstConservationPath ∧
          energyMomentumAllowsPath secondConservationPath ∧
            firstConservationPath ≠ secondConservationPath)
        (energyMomentumSelectsPath firstConservationPath)
  | .belowThresholdElasticityNotHigherChannelOpening =>
      PaperFidelity.Separates
        (belowThresholdElasticOnly elasticBelowWithoutRaisedOpening)
        (aboveThresholdInelasticOpen elasticBelowWithoutRaisedOpening)
  | .interferenceEvidenceNotQuantitativeFormulaTest =>
      PaperFidelity.Separates
        (interferenceObserved interferenceWithoutFormulaTest)
        (exactFormulaTested interferenceWithoutFormulaTest)
  | .stationaryAgreementNotNonstationaryDecisiveTest =>
      PaperFidelity.Separates
        (partialStationaryTest stationarySuccessWithoutNonstationaryTest)
        (decisiveNonstationaryTest stationarySuccessWithoutNonstationaryTest)
  | .radiationAnalogyNotCouplingLaw =>
      PaperFidelity.Separates
        (radiationAnalogyExpected openRadiationExtension)
        (radiationCouplingKnown openRadiationExtension)
  | .radiationInitialDataNotCompletedPredictions =>
      PaperFidelity.Separates
        (radiationInitialValueStructure openRadiationExtension)
        (radiationPredictionProgramComplete openRadiationExtension)
  | .predictiveBranchingNotOnticBranching =>
      PaperFidelity.Separates
        (PhysicsLogic.Philosophy.Probability.ProbabilisticDescription.PredictivelyBranchesAt
          PhysicsLogic.Philosophy.Probability.Countermodels.unsoundBranchingDescription
            .overinclusive .selected)
        (PhysicsLogic.Philosophy.Probability.PossibilityContext.OnticallyBranchesAt
          PhysicsLogic.Philosophy.Probability.Countermodels.deterministicPossibility
            .selected)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 6000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedElasticWeightNotPrintedEquationEleven =>
      exact elastic_weight_label_does_not_supply_equation_eleven
  | namedDirectionalWeightNotPrintedEquationNineteen =>
      exact directional_weight_label_does_not_supply_equation_nineteen
  | namedInelasticTransitionNotPrintedEquationsNineAndTen =>
      exact inelastic_transition_label_does_not_supply_equations_nine_and_ten
  | representedAmplitudeNotCalculatedWeight =>
      exact represented_amplitude_does_not_supply_weight_calculation
  | calculatedWeightNotProbabilityInterpretation =>
      obtain ⟨_represented, weight, notProbability⟩ :=
        calculated_weight_does_not_supply_probability_interpretation
      exact ⟨weight, notProbability⟩
  | energyBalanceNotChannelAmplitude =>
      exact energy_balance_does_not_calculate_channel_amplitude
  | conservationRestrictionNotIndividualPath =>
      obtain ⟨first, second, distinct, notSelected, _notSecond⟩ :=
        conservation_restriction_does_not_select_an_individual_path
      exact ⟨⟨first, second, distinct⟩, notSelected⟩
  | belowThresholdElasticityNotHigherChannelOpening =>
      exact below_threshold_elasticity_does_not_supply_higher_channel_opening
  | interferenceEvidenceNotQuantitativeFormulaTest =>
      exact qualitative_interference_evidence_does_not_test_exact_formula
  | stationaryAgreementNotNonstationaryDecisiveTest =>
      exact aperiodic_stationary_success_does_not_supply_nonstationary_decisive_test
  | radiationAnalogyNotCouplingLaw =>
      exact expected_radiation_analogy_does_not_supply_coupling_law
  | radiationInitialDataNotCompletedPredictions =>
      exact initial_value_structure_does_not_complete_radiation_predictions
  | predictiveBranchingNotOnticBranching =>
      exact predictive_branching_does_not_by_itself_imply_ontic_branching

theorem fidelity_certificate
    {T : BornTypes}
    (context : SemanticContext T)
    (testScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .interpretationTestScope)
    (periodic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .periodicFrequencies)
    (continuum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .continuumFrequencies)
    (flux : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneDimensionalFlux)
    (directional : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .directionalScattering)
    (elastic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .elasticScattering)
    (inelastic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .inelasticTransition)
    (threshold : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thresholdStructure)
    (dipole : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dipoleAssessment)
    (evidence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedEvidence)
    (interpretation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .practicalIndeterminism)
    (radiation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .openRadiationExtension)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | interpretationTestScope => exact testScope
  | periodicFrequencies => exact periodic
  | continuumFrequencies => exact continuum
  | oneDimensionalFlux => exact flux
  | directionalScattering => exact directional
  | elasticScattering => exact elastic
  | inelasticTransition => exact inelastic
  | thresholdStructure => exact threshold
  | dipoleAssessment => exact dipole
  | qualifiedEvidence => exact evidence
  | practicalIndeterminism => exact interpretation
  | openRadiationExtension => exact radiation
  | completePaper => exact complete

end Fidelity

end PhysicsLogic.Papers.BornCollisions1926
