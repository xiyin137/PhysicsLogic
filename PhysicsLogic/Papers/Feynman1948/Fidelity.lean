import PhysicsLogic.Papers.Feynman1948.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Feynman's 1948 Path-Integral Paper

The reviewed argument keeps measured versus unmeasured alternatives, action
phase and path-composition postulates, the controlled short-time Schrodinger
calculation, finite-small versus strict classical limits, nonlocal actions,
oscillator elimination, two-history statistical mechanics, merely formal
spin/relativistic extensions, and explicitly unresolved physical scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Feynman1948

open PhysicsLogic.Logic

namespace Fidelity

def measuredCoherentRuleDistinctionDependencySteps : List StepId :=
  [.stateRuleDistinction]

def alternativeSuperpositionDependencySteps : List StepId :=
  [.deriveAlternativeResult, .stateAlternativeSetup,
    .supplyCoherentCalculation, .supplyMeasuredCalculation,
    .stateRuleDistinction]

def actionPhasePathAmplitudeDependencySteps : List StepId :=
  [.derivePathResult, .deriveAlternativeResult, .stateAlternativeSetup,
    .supplyCoherentCalculation, .supplyMeasuredCalculation,
    .stateRuleDistinction, .statePathSetup, .supplyPathSuperposition,
    .stateActionPhasePostulate, .supplyPathInterpretation,
    .supplyCombinedPathAmplitude]

def printedShortTimeSchrodingerFormulaDependencySteps : List StepId :=
  [.retainSchrodingerSourceFormula, .deriveWaveResult,
    .derivePathResult, .deriveAlternativeResult,
    .stateAlternativeSetup, .supplyCoherentCalculation,
    .supplyMeasuredCalculation, .stateRuleDistinction,
    .statePathSetup, .supplyPathSuperposition,
    .stateActionPhasePostulate, .supplyPathInterpretation,
    .supplyCombinedPathAmplitude, .stateWaveSetup,
    .supplyWaveCalculation, .supplyWaveBridge,
    .stateSchrodingerSetup, .supplyShortTimeCalculation,
    .supplySchrodingerDerivation]

def controlledSchrodingerEquivalenceDependencySteps : List StepId :=
  [.deriveSchrodingerResult, .deriveWaveResult, .derivePathResult,
    .deriveAlternativeResult, .stateAlternativeSetup,
    .supplyCoherentCalculation, .supplyMeasuredCalculation,
    .stateRuleDistinction, .statePathSetup, .supplyPathSuperposition,
    .stateActionPhasePostulate, .supplyPathInterpretation,
    .supplyCombinedPathAmplitude, .stateWaveSetup,
    .supplyWaveCalculation, .supplyWaveBridge,
    .stateSchrodingerSetup, .supplyShortTimeCalculation,
    .supplySchrodingerDerivation]

def finiteSmallStationaryPhaseDependencySteps : List StepId :=
  [.deriveFiniteSmallClassicalResult, .derivePathResult,
    .deriveAlternativeResult, .stateAlternativeSetup,
    .supplyCoherentCalculation, .supplyMeasuredCalculation,
    .stateRuleDistinction, .statePathSetup, .supplyPathSuperposition,
    .stateActionPhasePostulate, .supplyPathInterpretation,
    .supplyCombinedPathAmplitude, .stateFiniteSmallClassicalSetup,
    .supplyFiniteSmallClassicalCalculation,
    .supplyFiniteSmallClassicalBridge]

def strictStationaryPhaseClassicalLimitDependencySteps : List StepId :=
  [.deriveClassicalResult, .derivePathResult,
    .deriveAlternativeResult, .stateAlternativeSetup,
    .supplyCoherentCalculation, .supplyMeasuredCalculation,
    .stateRuleDistinction, .statePathSetup, .supplyPathSuperposition,
    .stateActionPhasePostulate, .supplyPathInterpretation,
    .supplyCombinedPathAmplitude, .stateClassicalSetup,
    .supplyClassicalCalculation, .supplyClassicalBridge]

def bridgedFiniteClassicalRecoveryDependencySteps : List StepId :=
  [.deriveEffectiveClassicalResult, .deriveFiniteSmallClassicalResult,
    .derivePathResult, .deriveAlternativeResult,
    .stateAlternativeSetup, .supplyCoherentCalculation,
    .supplyMeasuredCalculation, .stateRuleDistinction,
    .statePathSetup, .supplyPathSuperposition,
    .stateActionPhasePostulate, .supplyPathInterpretation,
    .supplyCombinedPathAmplitude, .stateFiniteSmallClassicalSetup,
    .supplyFiniteSmallClassicalCalculation,
    .supplyFiniteSmallClassicalBridge,
    .supplyClassicalExactnessBridge]

def transitionActionVariationDependencySteps : List StepId :=
  [.deriveTransitionResult, .derivePathResult,
    .deriveAlternativeResult, .stateAlternativeSetup,
    .supplyCoherentCalculation, .supplyMeasuredCalculation,
    .stateRuleDistinction, .statePathSetup, .supplyPathSuperposition,
    .stateActionPhasePostulate, .supplyPathInterpretation,
    .supplyCombinedPathAmplitude, .stateTransitionSetup,
    .supplyTransitionCalculation, .supplyDisplacementCalculation]

def nonlocalActionGeneralizationDependencySteps : List StepId :=
  [.deriveNonlocalResult, .derivePathResult,
    .deriveAlternativeResult, .stateAlternativeSetup,
    .supplyCoherentCalculation, .supplyMeasuredCalculation,
    .stateRuleDistinction, .statePathSetup, .supplyPathSuperposition,
    .stateActionPhasePostulate, .supplyPathInterpretation,
    .supplyCombinedPathAmplitude, .stateNonlocalSetup,
    .supplyNonlocalAssessment]

def gaussianOscillatorEliminationDependencySteps : List StepId :=
  [.deriveOscillatorResult, .deriveNonlocalResult, .derivePathResult,
    .deriveAlternativeResult, .stateAlternativeSetup,
    .supplyCoherentCalculation, .supplyMeasuredCalculation,
    .stateRuleDistinction, .statePathSetup, .supplyPathSuperposition,
    .stateActionPhasePostulate, .supplyPathInterpretation,
    .supplyCombinedPathAmplitude, .stateNonlocalSetup,
    .supplyNonlocalAssessment, .stateOscillatorSetup,
    .supplyOscillatorCalculation, .supplyElectromagneticExtension]

def twoHistoryStatisticalDensityMatrixDependencySteps : List StepId :=
  [.deriveStatisticalDensityMatrix, .deriveTransitionResult,
    .derivePathResult, .deriveAlternativeResult,
    .stateAlternativeSetup, .supplyCoherentCalculation,
    .supplyMeasuredCalculation, .stateRuleDistinction,
    .statePathSetup, .supplyPathSuperposition,
    .stateActionPhasePostulate, .supplyPathInterpretation,
    .supplyCombinedPathAmplitude, .stateTransitionSetup,
    .supplyTransitionCalculation, .supplyDisplacementCalculation,
    .stateStatisticalSetup, .supplyStatisticalDensityMatrixCalculation]

def inclusiveStatisticalMechanicsDependencySteps : List StepId :=
  [.deriveStatisticalMechanicsResult, .deriveOscillatorResult,
    .deriveNonlocalResult, .derivePathResult,
    .deriveAlternativeResult, .stateAlternativeSetup,
    .supplyCoherentCalculation, .supplyMeasuredCalculation,
    .stateRuleDistinction, .statePathSetup, .supplyPathSuperposition,
    .stateActionPhasePostulate, .supplyPathInterpretation,
    .supplyCombinedPathAmplitude, .stateNonlocalSetup,
    .supplyNonlocalAssessment, .stateOscillatorSetup,
    .supplyOscillatorCalculation, .supplyElectromagneticExtension,
    .deriveStatisticalDensityMatrix, .deriveTransitionResult,
    .stateTransitionSetup, .supplyTransitionCalculation,
    .supplyDisplacementCalculation, .stateStatisticalSetup,
    .supplyStatisticalDensityMatrixCalculation,
    .supplyUnspecifiedFinalStateCalculation]

def formalSpinAndRelativisticExtensionsDependencySteps : List StepId :=
  [.deriveFormalEquationExtensions, .derivePathResult,
    .deriveAlternativeResult, .stateAlternativeSetup,
    .supplyCoherentCalculation, .supplyMeasuredCalculation,
    .stateRuleDistinction, .statePathSetup, .supplyPathSuperposition,
    .stateActionPhasePostulate, .supplyPathInterpretation,
    .supplyCombinedPathAmplitude, .stateFormalEquationSetup,
    .supplySpinFormalExtensionCalculation,
    .supplyRelativisticFormalExtensionCalculation]

def qualifiedMeasurementAndPredictionScopeDependencySteps : List StepId :=
  [.deriveScopeResult, .stateScopeSetup, .supplyScopeAssessment]

def completeScopedPathIntegralPaperDependencySteps : List StepId :=
  [.combineCompleteResult, .deriveAlternativeResult,
    .stateAlternativeSetup, .supplyCoherentCalculation,
    .supplyMeasuredCalculation, .stateRuleDistinction,
    .derivePathResult, .statePathSetup, .supplyPathSuperposition,
    .stateActionPhasePostulate, .supplyPathInterpretation,
    .supplyCombinedPathAmplitude, .deriveWaveResult, .stateWaveSetup,
    .supplyWaveCalculation, .supplyWaveBridge,
    .deriveSchrodingerResult, .stateSchrodingerSetup,
    .supplyShortTimeCalculation, .supplySchrodingerDerivation,
    .deriveFiniteSmallClassicalResult, .stateFiniteSmallClassicalSetup,
    .supplyFiniteSmallClassicalCalculation,
    .supplyFiniteSmallClassicalBridge, .deriveClassicalResult,
    .stateClassicalSetup, .supplyClassicalCalculation,
    .supplyClassicalBridge, .deriveEffectiveClassicalResult,
    .supplyClassicalExactnessBridge, .deriveTransitionResult,
    .stateTransitionSetup, .supplyTransitionCalculation,
    .supplyDisplacementCalculation, .deriveNonlocalResult,
    .stateNonlocalSetup, .supplyNonlocalAssessment,
    .deriveOscillatorResult, .stateOscillatorSetup,
    .supplyOscillatorCalculation, .supplyElectromagneticExtension,
    .deriveStatisticalMechanicsResult,
    .deriveStatisticalDensityMatrix, .stateStatisticalSetup,
    .supplyStatisticalDensityMatrixCalculation,
    .supplyUnspecifiedFinalStateCalculation,
    .deriveFormalEquationExtensions, .stateFormalEquationSetup,
    .supplySpinFormalExtensionCalculation,
    .supplyRelativisticFormalExtensionCalculation,
    .deriveScopeResult, .stateScopeSetup, .supplyScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .ruleDistinction,
     expectedSteps := measuredCoherentRuleDistinctionDependencySteps },
   { claim := .alternativeResult,
     expectedSteps := alternativeSuperpositionDependencySteps },
   { claim := .pathResult,
     expectedSteps := actionPhasePathAmplitudeDependencySteps },
   { claim := .schrodingerSourceFormula,
     expectedSteps := printedShortTimeSchrodingerFormulaDependencySteps },
   { claim := .schrodingerResult,
     expectedSteps := controlledSchrodingerEquivalenceDependencySteps },
   { claim := .finiteSmallClassicalResult,
     expectedSteps := finiteSmallStationaryPhaseDependencySteps },
   { claim := .classicalResult,
     expectedSteps := strictStationaryPhaseClassicalLimitDependencySteps },
   { claim := .effectiveClassicalResult,
     expectedSteps := bridgedFiniteClassicalRecoveryDependencySteps },
   { claim := .transitionResult,
     expectedSteps := transitionActionVariationDependencySteps },
   { claim := .nonlocalResult,
     expectedSteps := nonlocalActionGeneralizationDependencySteps },
   { claim := .oscillatorResult,
     expectedSteps := gaussianOscillatorEliminationDependencySteps },
   { claim := .statisticalDensityMatrix,
     expectedSteps := twoHistoryStatisticalDensityMatrixDependencySteps },
   { claim := .statisticalResult,
     expectedSteps := inclusiveStatisticalMechanicsDependencySteps },
   { claim := .formalEquationResult,
     expectedSteps := formalSpinAndRelativisticExtensionsDependencySteps },
   { claim := .scopeResult,
     expectedSteps := qualifiedMeasurementAndPredictionScopeDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeScopedPathIntegralPaperDependencySteps },
   { claim := .waveResult,
     expectedSteps :=
       [.deriveWaveResult, .derivePathResult, .deriveAlternativeResult,
        .stateAlternativeSetup, .supplyCoherentCalculation, .supplyMeasuredCalculation,
        .stateRuleDistinction, .statePathSetup, .supplyPathSuperposition,
        .stateActionPhasePostulate, .supplyPathInterpretation, .supplyCombinedPathAmplitude,
        .stateWaveSetup, .supplyWaveCalculation, .supplyWaveBridge] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .ruleDistinction,
     expectedStatuses := [.paperDerivation] },
   { claim := .alternativeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .pathResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation, .interpretiveInference] },
   { claim := .schrodingerSourceFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation, .interpretiveInference, .definition,
       .controlledApproximation] },
   { claim := .schrodingerResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation, .interpretiveInference, .definition,
       .controlledApproximation] },
   { claim := .finiteSmallClassicalResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple, .deferredCalculation,
       .interpretiveInference] },
   { claim := .classicalResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation, .interpretiveInference,
       .controlledApproximation] },
   { claim := .effectiveClassicalResult,
     expectedStatuses := [.interpretiveInference,
       .controlledApproximation, .paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .transitionResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation, .interpretiveInference, .definition] },
   { claim := .nonlocalResult,
     expectedStatuses := [.authorExpectation, .paperDerivation,
       .physicalPrinciple, .deferredCalculation,
       .interpretiveInference] },
   { claim := .oscillatorResult,
     expectedStatuses := [.paperDerivation, .authorExpectation,
       .physicalPrinciple, .deferredCalculation,
       .interpretiveInference] },
   { claim := .statisticalDensityMatrix,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation, .interpretiveInference, .definition] },
   { claim := .statisticalResult,
     expectedStatuses := [.paperDerivation, .authorExpectation,
       .physicalPrinciple, .deferredCalculation,
       .interpretiveInference, .definition] },
   { claim := .formalEquationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation, .interpretiveInference] },
   { claim := .scopeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .openObligation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation, .interpretiveInference, .definition,
       .controlledApproximation, .authorExpectation,
       .openObligation] },
   { claim := .waveResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .interpretiveInference,
        .definition] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .alternativeSuperposition, expectedRoutes := [] },
   { route := .pathAmplitudePostulates,
     expectedRoutes := [.alternativeSuperposition] },
   { route := .waveFunctionFactorization,
     expectedRoutes := [.pathAmplitudePostulates] },
   { route := .schrodingerEquivalence,
     expectedRoutes := [.waveFunctionFactorization] },
   { route := .finiteSmallClassicalApproximation,
     expectedRoutes := [.pathAmplitudePostulates] },
   { route := .classicalLimit,
     expectedRoutes := [.pathAmplitudePostulates] },
   { route := .transitionElementDynamics,
     expectedRoutes := [.pathAmplitudePostulates] },
   { route := .nonlocalActionGeneralization,
     expectedRoutes := [.pathAmplitudePostulates] },
   { route := .oscillatorElimination,
     expectedRoutes := [.nonlocalActionGeneralization] },
   { route := .statisticalMechanics,
     expectedRoutes := [.transitionElementDynamics,
       .oscillatorElimination] },
   { route := .formalEquationExtensions,
     expectedRoutes := [.pathAmplitudePostulates] },
   { route := .scopeAssessment, expectedRoutes := [] },
   { route := .completeAssessment,
     expectedRoutes := [.alternativeSuperposition,
       .pathAmplitudePostulates, .waveFunctionFactorization,
       .schrodingerEquivalence, .finiteSmallClassicalApproximation,
       .classicalLimit, .transitionElementDynamics,
       .nonlocalActionGeneralization, .oscillatorElimination,
       .statisticalMechanics, .formalEquationExtensions,
       .scopeAssessment] }]

inductive BoundaryId where
  | namedSchrodingerOutputNotPrintedShortTimeFormulas
  | measuredAlternativesNotCoherentAmplitudeSum
  | localActionPhaseNotPathComposition
  | namedPathPostulatesNotPrintedSegmentFormulas
  | segmentedFormulasNotCombinedPathAmplitude
  | actionPhaseNotControlledShortTimeWaveEquation
  | stationaryActionNotQuantumPathCancellation
  | finiteSmallPlanckApproximationNotStrictZeroLimit
  | operatorConsequencesNotIntegrationByParts
  | nonlocalTransitionAmplitudeNotIntermediateWavefunction
  | eliminatedOscillatorNotGaussianCalculation
  | squaredTransitionNotTwoHistoryDensityMatrix
  | fixedOscillatorStateNotInclusiveFinalStateSum
  | spinInteractionReplacementNotPauliEquation
  | fourCoordinatePathNotSquaredDiracOperator
  | formalRelativisticEquationNotPhysicalInterpretation
  | formalExtensionsNotMeasurementPredictionScope
  | completedTechnicalRouteNotTheoryWorldGrounding
  | theoryWorldGroundingNotCompletedTechnicalRoute
deriving DecidableEq, Repr

open ShortTimeSchrodingerFormulaReadout.Countermodels
open Framework.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedSchrodingerOutputNotPrintedShortTimeFormulas =>
      PaperFidelity.Separates
        (NamedSchrodingerOutputAt wrongNamedSchrodinger)
        (wrongNamedSchrodinger.SourceFormulaAt)
  | .measuredAlternativesNotCoherentAmplitudeSum =>
      PaperFidelity.Separates
        (HasMeasuredProbabilitySumAt measuredEqualAlternatives)
        (HasCoherentAmplitudeSumAt measuredEqualAlternatives)
  | .localActionPhaseNotPathComposition =>
      PaperFidelity.Separates
        (feynmanPhaseWithoutCompositionReadout.HasLocalActionPhaseAt)
        (feynmanPhaseWithoutCompositionReadout.HasIntermediateCompositionAt)
  | .namedPathPostulatesNotPrintedSegmentFormulas =>
      PaperFidelity.Separates
        (namedPathPostulates wrongNamedPathPostulates)
        (displayedPathPostulateFormulae wrongNamedPathPostulates)
  | .segmentedFormulasNotCombinedPathAmplitude =>
      PaperFidelity.Separates
        (retainsEquationsNineThroughEleven missingCombinedPathFormula)
        (retainsCombinedEquationTwelve missingCombinedPathFormula)
  | .actionPhaseNotControlledShortTimeWaveEquation =>
      PaperFidelity.Separates
        (HasPhaseContributionAt phaseWithoutShortTimeControl)
        (HasControlledShortTimeSchrodingerLimitAt
          phaseWithoutShortTimeControl)
  | .stationaryActionNotQuantumPathCancellation =>
      PaperFidelity.Separates
        (HasClassicalStationaryActionAt stationaryPathWithoutCancellation)
        (HasQuantumPathCancellationAt stationaryPathWithoutCancellation)
  | .finiteSmallPlanckApproximationNotStrictZeroLimit =>
      PaperFidelity.Separates
        (feynmanFiniteSmallActionPhaseReadout.HasFiniteSmallStationaryPhaseAt)
        (feynmanFiniteSmallActionPhaseReadout.HasZeroParameterStationaryActionAt)
  | .operatorConsequencesNotIntegrationByParts =>
      PaperFidelity.Separates
        (HasOperatorConsequencesAt operatorConsequencesWithBoundaryTerm)
        (HasIntegrationByPartsCalculationAt
          operatorConsequencesWithBoundaryTerm)
  | .nonlocalTransitionAmplitudeNotIntermediateWavefunction =>
      PaperFidelity.Separates
        (HasTransitionAmplitudeAt nonlocalTransitionReadout)
        (HasIntermediateWaveFunctionAt nonlocalTransitionReadout)
  | .eliminatedOscillatorNotGaussianCalculation =>
      PaperFidelity.Separates
        (HasEliminatedOscillatorCoordinatesAt
          eliminatedOscillatorWithoutGaussianValue)
        (HasGaussianIntegrationCalculationAt
          eliminatedOscillatorWithoutGaussianValue)
  | .squaredTransitionNotTwoHistoryDensityMatrix =>
      PaperFidelity.Separates
        (HasSquaredTransitionElementAt squaredTransitionWithoutTwoHistories)
        (HasTwoHistoryActionDifferenceAt squaredTransitionWithoutTwoHistories)
  | .fixedOscillatorStateNotInclusiveFinalStateSum =>
      PaperFidelity.Separates
        (HasEliminatedOscillatorWithFixedStateAt fixedFinalOscillatorReadout)
        (HasInclusiveFinalStateSumAt fixedFinalOscillatorReadout)
  | .spinInteractionReplacementNotPauliEquation =>
      PaperFidelity.Separates
        (HasSpinInteractionReplacementAt spinReplacementWithoutPauliEquation)
        (HasPauliEquationAt spinReplacementWithoutPauliEquation)
  | .fourCoordinatePathNotSquaredDiracOperator =>
      PaperFidelity.Separates
        (HasFourCoordinatePathAt fourCoordinatePathWithoutDiracOperator)
        (HasSquaredDiracOperatorAt fourCoordinatePathWithoutDiracOperator)
  | .formalRelativisticEquationNotPhysicalInterpretation =>
      PaperFidelity.Separates
        (HasFormalEquationsAt formalEquationsWithoutInterpretation)
        (HasCalibratedPhysicalInterpretationAt
          formalEquationsWithoutInterpretation)
  | .formalExtensionsNotMeasurementPredictionScope =>
      PaperFidelity.Separates
        (HasFormalExtensionsAt formalExtensionsWithoutScopeLimits)
        (HasMeasurementAndPredictionLimitsAt formalExtensionsWithoutScopeLimits)
  | .completedTechnicalRouteNotTheoryWorldGrounding =>
      PaperFidelity.Separates
        (HasCompleteTechnicalRouteAt technicalRouteWithoutGrounding)
        (HasTheoryWorldGroundingAt technicalRouteWithoutGrounding)
  | .theoryWorldGroundingNotCompletedTechnicalRoute =>
      PaperFidelity.Separates
        (HasTheoryWorldGroundingAt groundingWithoutTechnicalRoute)
        (HasCompleteTechnicalRouteAt groundingWithoutTechnicalRoute)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 56000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedSchrodingerOutputNotPrintedShortTimeFormulas =>
      exact named_schrodinger_output_does_not_supply_short_time_source_formulas
  | measuredAlternativesNotCoherentAmplitudeSum =>
      exact measured_alternatives_do_not_obey_unmeasured_coherent_sum
  | localActionPhaseNotPathComposition =>
      exact action_phase_postulate_does_not_define_path_measure_or_sum
  | namedPathPostulatesNotPrintedSegmentFormulas =>
      exact named_path_postulates_do_not_supply_equations_nine_through_eleven
  | segmentedFormulasNotCombinedPathAmplitude =>
      exact equations_nine_through_eleven_do_not_supply_combined_equation_twelve
  | actionPhaseNotControlledShortTimeWaveEquation =>
      exact action_phase_without_short_time_control_does_not_derive_wave_equation
  | stationaryActionNotQuantumPathCancellation =>
      exact classical_stationarity_does_not_reconstruct_quantum_path_sum
  | finiteSmallPlanckApproximationNotStrictZeroLimit =>
      obtain ⟨_matches, finite, notZero, _notZeroModel, _notNonvacuous⟩ :=
        finite_small_planck_approximation_does_not_supply_zero_limit_stationarity
      exact ⟨finite, notZero⟩
  | operatorConsequencesNotIntegrationByParts =>
      exact operator_consequences_do_not_reconstruct_integration_by_parts
  | nonlocalTransitionAmplitudeNotIntermediateWavefunction =>
      obtain ⟨transition, _nonlocal, noWavefunction⟩ :=
        nonlocal_transition_amplitude_does_not_supply_wave_function
      exact ⟨transition, noWavefunction⟩
  | eliminatedOscillatorNotGaussianCalculation =>
      exact eliminated_oscillator_coordinates_do_not_supply_gaussian_calculation
  | squaredTransitionNotTwoHistoryDensityMatrix =>
      exact squared_transition_element_does_not_supply_two_history_density_matrix
  | fixedOscillatorStateNotInclusiveFinalStateSum =>
      exact fixed_final_oscillator_state_does_not_supply_statistical_sum
  | spinInteractionReplacementNotPauliEquation =>
      exact spin_interaction_replacement_does_not_supply_pauli_equation
  | fourCoordinatePathNotSquaredDiracOperator =>
      exact four_coordinate_path_does_not_supply_squared_dirac_operator
  | formalRelativisticEquationNotPhysicalInterpretation =>
      exact formal_relativistic_equation_does_not_supply_physical_understanding
  | formalExtensionsNotMeasurementPredictionScope =>
      exact formal_extensions_do_not_supply_measurement_and_prediction_limits
  | completedTechnicalRouteNotTheoryWorldGrounding =>
      exact technical_completion_does_not_supply_theory_world_grounding
  | theoryWorldGroundingNotCompletedTechnicalRoute =>
      exact theory_world_grounding_does_not_reconstruct_technical_route

theorem fidelity_certificate
    {T : FeynmanTypes}
    (context : SemanticContext T)
    (alternatives : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .alternativeSuperposition)
    (paths : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pathAmplitudePostulates)
    (wavefunction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .waveFunctionFactorization)
    (schrodinger : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .schrodingerEquivalence)
    (finiteSmall : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteSmallClassicalApproximation)
    (classical : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .classicalLimit)
    (transitions : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .transitionElementDynamics)
    (nonlocal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonlocalActionGeneralization)
    (oscillator : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oscillatorElimination)
    (statistical : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .statisticalMechanics)
    (extensions : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .formalEquationExtensions)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAssessment)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | alternativeSuperposition => exact alternatives
  | pathAmplitudePostulates => exact paths
  | waveFunctionFactorization => exact wavefunction
  | schrodingerEquivalence => exact schrodinger
  | finiteSmallClassicalApproximation => exact finiteSmall
  | classicalLimit => exact classical
  | transitionElementDynamics => exact transitions
  | nonlocalActionGeneralization => exact nonlocal
  | oscillatorElimination => exact oscillator
  | statisticalMechanics => exact statistical
  | formalEquationExtensions => exact extensions
  | scopeAssessment => exact scope
  | completeAssessment => exact complete

end Fidelity

end PhysicsLogic.Papers.Feynman1948
