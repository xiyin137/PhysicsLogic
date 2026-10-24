import PhysicsLogic.Papers.AbrahamsAndersonLicciardelloRamakrishnan1979.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for AbrahamsAndersonLicciardelloRamakrishnan1979

Finite-sample Thouless conductance, block-composition hypotheses, asymptotic beta limits, continuity versus monotonicity, scoped two-dimensional localization, crossovers, critical exponents, mean-free-path corrections, and theory-world grounding remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AbrahamsAndersonLicciardelloRamakrishnan1979

open PhysicsLogic.Logic

namespace Fidelity

open ScalingFlowFormulaReadout.Countermodels
open AsymptoticFormulaReadout.Countermodels
open CrossoverFormulaReadout.Countermodels
open Framework.Countermodels

def thoulessNumberFormulaDependencySteps : List StepId :=
  [.retainEquationThreeFormula, .selectFiniteHypercube, .calculateBoundarySensitivity]

def conductanceIdentificationDependencySteps : List StepId :=
  [.deriveConductanceIdentification, .selectFiniteHypercube, .calculateBoundarySensitivity]

def scalingSetupDependencySteps : List StepId :=
  [.assembleScalingSetup, .deriveConductanceIdentification, .selectFiniteHypercube,
   .calculateBoundarySensitivity, .stateScalingLocalSetup]

def scalingFlowFormulaDependencySteps : List StepId :=
  [.retainEquationsFourAndFiveFormula, .assembleScalingSetup,
   .deriveConductanceIdentification, .selectFiniteHypercube,
   .calculateBoundarySensitivity, .stateScalingLocalSetup,
   .stateOneParameterComposition]

def oneParameterFlowDependencySteps : List StepId :=
  [.deriveOneParameterFlow, .assembleScalingSetup, .deriveConductanceIdentification,
   .selectFiniteHypercube, .calculateBoundarySensitivity, .stateScalingLocalSetup,
   .stateOneParameterComposition]

def asymptoticFormulaDependencySteps : List StepId :=
  [.retainEquationsSixThroughNineFormula, .deriveOneParameterFlow,
   .assembleScalingSetup, .deriveConductanceIdentification, .selectFiniteHypercube,
   .calculateBoundarySensitivity, .stateScalingLocalSetup,
   .stateOneParameterComposition, .calculateAsymptotics]

def asymptoticResultDependencySteps : List StepId :=
  [.deriveAsymptoticLimits, .deriveOneParameterFlow, .assembleScalingSetup,
   .deriveConductanceIdentification, .selectFiniteHypercube,
   .calculateBoundarySensitivity, .stateScalingLocalSetup,
   .stateOneParameterComposition, .calculateAsymptotics]

def regularityAssumptionsDependencySteps : List StepId :=
  [.assembleRegularityAssumptions, .deriveAsymptoticLimits, .deriveOneParameterFlow,
   .assembleScalingSetup, .deriveConductanceIdentification, .selectFiniteHypercube,
   .calculateBoundarySensitivity, .stateScalingLocalSetup,
   .stateOneParameterComposition, .calculateAsymptotics,
   .stateRegularityLocalAssumptions]

def topologyResultDependencySteps : List StepId :=
  [.deriveRegularFlowTopology, .assembleRegularityAssumptions,
   .deriveAsymptoticLimits, .deriveOneParameterFlow, .assembleScalingSetup,
   .deriveConductanceIdentification, .selectFiniteHypercube,
   .calculateBoundarySensitivity, .stateScalingLocalSetup,
   .stateOneParameterComposition, .calculateAsymptotics,
   .stateRegularityLocalAssumptions, .calculateFlowTopology]

def threeDimensionalResultDependencySteps : List StepId :=
  [.deriveThreeDimensionalCriticality, .deriveRegularFlowTopology,
   .assembleRegularityAssumptions, .deriveAsymptoticLimits, .deriveOneParameterFlow,
   .assembleScalingSetup, .deriveConductanceIdentification, .selectFiniteHypercube,
   .calculateBoundarySensitivity, .stateScalingLocalSetup,
   .stateOneParameterComposition, .calculateAsymptotics,
   .stateRegularityLocalAssumptions, .calculateFlowTopology,
   .calculateThreeDimensionalCriticality]

def twoDimensionalResultDependencySteps : List StepId :=
  [.deriveTwoDimensionalNoMetal, .deriveRegularFlowTopology,
   .assembleRegularityAssumptions, .deriveAsymptoticLimits, .deriveOneParameterFlow,
   .assembleScalingSetup, .deriveConductanceIdentification, .selectFiniteHypercube,
   .calculateBoundarySensitivity, .stateScalingLocalSetup,
   .stateOneParameterComposition, .calculateAsymptotics,
   .stateRegularityLocalAssumptions, .calculateFlowTopology,
   .calculateTwoDimensionalFlow, .stateTwoDimensionalContinuation]

def crossoverFormulaDependencySteps : List StepId :=
  [.retainEquationsFifteenAndSixteenFormula, .deriveTwoDimensionalNoMetal,
   .deriveRegularFlowTopology, .assembleRegularityAssumptions,
   .deriveAsymptoticLimits, .deriveOneParameterFlow, .assembleScalingSetup,
   .deriveConductanceIdentification, .selectFiniteHypercube,
   .calculateBoundarySensitivity, .stateScalingLocalSetup,
   .stateOneParameterComposition, .calculateAsymptotics,
   .stateRegularityLocalAssumptions, .calculateFlowTopology,
   .calculateTwoDimensionalFlow, .stateTwoDimensionalContinuation, .calculateCrossover]

def crossoverResultDependencySteps : List StepId :=
  [.deriveCrossover, .deriveTwoDimensionalNoMetal, .deriveRegularFlowTopology,
   .assembleRegularityAssumptions, .deriveAsymptoticLimits, .deriveOneParameterFlow,
   .assembleScalingSetup, .deriveConductanceIdentification, .selectFiniteHypercube,
   .calculateBoundarySensitivity, .stateScalingLocalSetup,
   .stateOneParameterComposition, .calculateAsymptotics,
   .stateRegularityLocalAssumptions, .calculateFlowTopology,
   .calculateTwoDimensionalFlow, .stateTwoDimensionalContinuation, .calculateCrossover]

def scopeSetupDependencySteps : List StepId :=
  [.assembleScopeSetup, .deriveConductanceIdentification, .selectFiniteHypercube,
   .calculateBoundarySensitivity, .deriveOneParameterFlow, .assembleScalingSetup,
   .stateScalingLocalSetup, .stateOneParameterComposition,
   .deriveTwoDimensionalNoMetal, .deriveRegularFlowTopology,
   .assembleRegularityAssumptions, .deriveAsymptoticLimits, .calculateAsymptotics,
   .stateRegularityLocalAssumptions, .calculateFlowTopology,
   .calculateTwoDimensionalFlow, .stateTwoDimensionalContinuation, .deriveCrossover, .calculateCrossover]

def scopeResultDependencySteps : List StepId :=
  [.deriveQualifiedScope, .assembleScopeSetup, .deriveConductanceIdentification,
   .selectFiniteHypercube, .calculateBoundarySensitivity, .deriveOneParameterFlow,
   .assembleScalingSetup, .stateScalingLocalSetup, .stateOneParameterComposition,
   .deriveTwoDimensionalNoMetal, .deriveRegularFlowTopology,
   .assembleRegularityAssumptions, .deriveAsymptoticLimits, .calculateAsymptotics,
   .stateRegularityLocalAssumptions, .calculateFlowTopology,
   .calculateTwoDimensionalFlow, .stateTwoDimensionalContinuation, .deriveCrossover, .calculateCrossover,
   .supplyScopeAssessment]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveConductanceIdentification, .selectFiniteHypercube,
   .calculateBoundarySensitivity, .deriveOneParameterFlow, .assembleScalingSetup,
   .stateScalingLocalSetup, .stateOneParameterComposition, .deriveAsymptoticLimits,
   .calculateAsymptotics, .deriveRegularFlowTopology, .assembleRegularityAssumptions,
   .stateRegularityLocalAssumptions, .calculateFlowTopology,
   .deriveThreeDimensionalCriticality, .calculateThreeDimensionalCriticality,
   .deriveTwoDimensionalNoMetal, .calculateTwoDimensionalFlow, .stateTwoDimensionalContinuation, .deriveCrossover,
   .calculateCrossover, .deriveQualifiedScope, .assembleScopeSetup,
   .supplyScopeAssessment, .selectDistinctDimensionalSectors]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .finiteSetup, expectedSteps := [.selectFiniteHypercube] },
   { claim := .boundaryCalculation, expectedSteps := [.calculateBoundarySensitivity] },
   { claim := .thoulessNumberFormula, expectedSteps := thoulessNumberFormulaDependencySteps },
   { claim := .conductanceIdentification, expectedSteps := conductanceIdentificationDependencySteps },
   { claim := .scalingLocalSetup, expectedSteps := [.stateScalingLocalSetup] },
   { claim := .scalingSetup, expectedSteps := scalingSetupDependencySteps },
   { claim := .compositionHypothesis, expectedSteps := [.stateOneParameterComposition] },
   { claim := .scalingFlowFormula, expectedSteps := scalingFlowFormulaDependencySteps },
   { claim := .oneParameterFlow, expectedSteps := oneParameterFlowDependencySteps },
   { claim := .asymptoticCalculation, expectedSteps := [.calculateAsymptotics] },
   { claim := .asymptoticFormula, expectedSteps := asymptoticFormulaDependencySteps },
   { claim := .asymptoticResult, expectedSteps := asymptoticResultDependencySteps },
   { claim := .regularityLocalAssumptions, expectedSteps := [.stateRegularityLocalAssumptions] },
   { claim := .regularityAssumptions, expectedSteps := regularityAssumptionsDependencySteps },
   { claim := .topologyCalculation, expectedSteps := [.calculateFlowTopology] },
   { claim := .topologyResult, expectedSteps := topologyResultDependencySteps },
   { claim := .threeDimensionalCalculation, expectedSteps := [.calculateThreeDimensionalCriticality] },
   { claim := .threeDimensionalResult, expectedSteps := threeDimensionalResultDependencySteps },
   { claim := .twoDimensionalCalculation, expectedSteps := [.calculateTwoDimensionalFlow] },
   { claim := .twoDimensionalContinuation, expectedSteps := [.stateTwoDimensionalContinuation] },
   { claim := .twoDimensionalResult, expectedSteps := twoDimensionalResultDependencySteps },
   { claim := .crossoverCalculation, expectedSteps := [.calculateCrossover] },
   { claim := .crossoverFormula, expectedSteps := crossoverFormulaDependencySteps },
   { claim := .crossoverResult, expectedSteps := crossoverResultDependencySteps },
   { claim := .scopeSetup, expectedSteps := scopeSetupDependencySteps },
   { claim := .scopeCalculation, expectedSteps := [.supplyScopeAssessment] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps },
   { claim := .distinctSectors, expectedSteps := [.selectDistinctDimensionalSectors] },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .finiteSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .boundaryCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .thoulessNumberFormula, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .conductanceIdentification, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .scalingLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .scalingSetup, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple] },
   { claim := .compositionHypothesis, expectedStatuses := [.physicalPrinciple] },
   { claim := .scalingFlowFormula, expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .oneParameterFlow, expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .asymptoticCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .asymptoticFormula, expectedStatuses := [.controlledApproximation, .paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .asymptoticResult, expectedStatuses := [.controlledApproximation, .paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .regularityLocalAssumptions, expectedStatuses := [.physicalPrinciple] },
   { claim := .regularityAssumptions, expectedStatuses := [.logicalRule, .controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .topologyCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .topologyResult, expectedStatuses := [.paperDerivation, .logicalRule, .controlledApproximation, .physicalPrinciple] },
   { claim := .threeDimensionalCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .threeDimensionalResult, expectedStatuses := [.controlledApproximation, .paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .twoDimensionalCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .twoDimensionalContinuation, expectedStatuses := [.physicalPrinciple] },
   { claim := .twoDimensionalResult, expectedStatuses := [.paperDerivation, .logicalRule, .controlledApproximation, .physicalPrinciple] },
   { claim := .crossoverCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .crossoverFormula, expectedStatuses := [.controlledApproximation, .paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .crossoverResult, expectedStatuses := [.controlledApproximation, .paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .scopeSetup, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .scopeCalculation, expectedStatuses := [.openObligation] },
   { claim := .scopeResult, expectedStatuses := [.openObligation, .logicalRule, .paperDerivation, .physicalPrinciple,
     .controlledApproximation] },
   { claim := .distinctSectors, expectedStatuses := [.physicalPrinciple] },
   { claim := .completeResult, expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple, .logicalRule,
     .controlledApproximation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .finiteScaleConductanceIdentification, expectedRoutes := [] },
   { route := .oneParameterFlow, expectedRoutes := [.finiteScaleConductanceIdentification] },
   { route := .localizedAndDiffusiveAsymptotics, expectedRoutes := [.oneParameterFlow] },
   { route := .regularFlowTopology, expectedRoutes := [.localizedAndDiffusiveAsymptotics] },
   { route := .threeDimensionalCriticality, expectedRoutes := [.regularFlowTopology] },
   { route := .twoDimensionalNoTrueMetal, expectedRoutes := [.regularFlowTopology] },
   { route := .logarithmicToExponentialCrossover, expectedRoutes := [.twoDimensionalNoTrueMetal] },
   { route := .qualifiedScope, expectedRoutes := [.finiteScaleConductanceIdentification, .oneParameterFlow,
     .twoDimensionalNoTrueMetal, .logarithmicToExponentialCrossover] },
   { route := .completeScopedResult, expectedRoutes := [.finiteScaleConductanceIdentification, .oneParameterFlow,
     .localizedAndDiffusiveAsymptotics, .regularFlowTopology,
     .threeDimensionalCriticality, .twoDimensionalNoTrueMetal,
     .logarithmicToExponentialCrossover, .qualifiedScope] }]

inductive BoundaryId where
  | namedScalingFlowNotPrintedEquations
  | blockingNotActualBetaDerivative
  | continuedNegativeFlowNotPersistentMetal
  | finiteDerivativeNotGlobalContinuation
  | namedAsymptoticsNotPrintedEquations
  | namedCrossoverNotPrintedEquations
  | finiteProportionalityNotExactEquivalence
  | blockCompositionNotMicroscopicOneParameterScaling
  | asymptoticLimitsNotContinuity
  | continuityNotMonotonicity
  | negativeFlowNotUnconditionalScope
  | apparentCrossoverNotTrueMobilityEdge
  | absentMetalNotUniversalJump
  | finiteScaleFlowNotIrrelevantMeanFreePath
  | unstableFixedPointNotExactExponent
  | technicalRouteNotTheoryWorldGrounding
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedScalingFlowNotPrintedEquations =>
      PaperFidelity.Separates
        (NamedScalingFlowOutputAt wrongNamedScalingFlowOutput)
        (wrongNamedScalingFlowOutput.EquationsThreeThroughFiveAt)
  | .blockingNotActualBetaDerivative =>
      PaperFidelity.Separates
        (frozenConductanceReadout.EquationThreeThoulessNumberAt ∧ frozenConductanceReadout.EquationFourBlockCompositionAt)
        frozenConductanceReadout.EquationFiveBetaDefinitionAt
  | .continuedNegativeFlowNotPersistentMetal =>
      PaperFidelity.Separates
        (exponentialLocalizedReadout.EquationsThreeThroughFiveAt ∧
          Filter.Tendsto exponentialLocalizedReadout.scaleTrajectory.observable Filter.atTop (nhds 0))
        exponentialLocalizedReadout.scaleTrajectory.PersistentPositiveResponse
  | .finiteDerivativeNotGlobalContinuation =>
      PaperFidelity.Separates
        (finiteLogTrajectory.NonvacuousBetaAt inverseConductanceBeta 0 ∧
          finiteLogTrajectory.HasBetaOn inverseConductanceBeta (Set.Ico 0 1) ∧
          (∀ value, 0 < value -> inverseConductanceBeta value < 0) ∧
          MonotoneOn inverseConductanceBeta (Set.Ioi 0))
        (finiteLogTrajectory.HasBetaOn inverseConductanceBeta (Set.Ici 0))
  | .namedAsymptoticsNotPrintedEquations =>
      PaperFidelity.Separates
        (NamedAsymptoticOutputAt wrongNamedAsymptoticOutput (fun _ => 0))
        (wrongNamedAsymptoticOutput.EquationsSixThroughNineAt (fun _ => 0))
  | .namedCrossoverNotPrintedEquations =>
      PaperFidelity.Separates
        (NamedCrossoverOutputAt wrongNamedCrossoverOutput)
        (wrongNamedCrossoverOutput.EquationsFifteenAndSixteenAt)
  | .finiteProportionalityNotExactEquivalence =>
      PaperFidelity.Separates
        (proportionalConductanceWithoutExactEquivalence.HasFiniteScaleProportionality)
        (proportionalConductanceWithoutExactEquivalence.HasExactConductanceEquivalence)
  | .blockCompositionNotMicroscopicOneParameterScaling =>
      PaperFidelity.Separates
        (composedBlocksWithTwoMicroscopicParameters.HasSelectedBlockComposition)
        (composedBlocksWithTwoMicroscopicParameters.HasMicroscopicOneParameterScaling)
  | .asymptoticLimitsNotContinuity =>
      PaperFidelity.Separates
        (correctBetaAsymptoticsWithDiscontinuousJoin.HasLocalizedAndDiffusiveAsymptotics)
        (correctBetaAsymptoticsWithDiscontinuousJoin.HasContinuousBetaJoin)
  | .continuityNotMonotonicity =>
      PaperFidelity.Separates
        (continuousJoinedBetaWithNonmonotoneSamples.HasContinuousBetaJoin)
        (continuousJoinedBetaWithNonmonotoneSamples.HasMonotoneBetaSamples)
  | .negativeFlowNotUnconditionalScope =>
      PaperFidelity.Separates
        (negativeScopedFlowWithUnresolvedWeakDisorder.HasScopedNegativeTwoDimensionalFlow)
        (negativeScopedFlowWithUnresolvedWeakDisorder.HasUnconditionalLocalizationScope)
  | .apparentCrossoverNotTrueMobilityEdge =>
      PaperFidelity.Separates
        (apparentMobilityEdgeWithFiniteCrossoverWidth.HasApparentSharpExperimentalCrossover)
        (apparentMobilityEdgeWithFiniteCrossoverWidth.HasTrueZeroWidthMobilityEdge)
  | .absentMetalNotUniversalJump =>
      PaperFidelity.Separates
        (absentMetalWithoutUniversalConductivityJump.HasNoTrueMetallicConductivity)
        (absentMetalWithoutUniversalConductivityJump.HasPositiveUniversalConductivityJump)
  | .finiteScaleFlowNotIrrelevantMeanFreePath =>
      PaperFidelity.Separates
        (finiteScaleFlowWithMeanFreePathCorrection.HasControlledFiniteScaleFlow)
        (finiteScaleFlowWithMeanFreePathCorrection.HasIrrelevantMeanFreePath)
  | .unstableFixedPointNotExactExponent =>
      PaperFidelity.Separates
        (unstableCriticalCrossingWithInexactExponent.HasUnstableCriticalBetaCrossing)
        (unstableCriticalCrossingWithInexactExponent.HasExactCriticalExponent)
  | .technicalRouteNotTheoryWorldGrounding =>
      PaperFidelity.Separates
        (completedTechnicalRouteWithoutTheoryWorldGrounding.HasCompletedTechnicalRoute)
        (completedTechnicalRouteWithoutTheoryWorldGrounding.HasTheoryAndWorldGrounding)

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
  | namedScalingFlowNotPrintedEquations =>
      exact named_scaling_flow_output_does_not_supply_equations_three_through_five
  | blockingNotActualBetaDerivative =>
      rcases positive_conductance_and_blocking_do_not_supply_a_fictitious_beta_derivative with ⟨energy, blocks, noDerivative⟩
      exact ⟨⟨energy, blocks⟩, noDerivative⟩
  | continuedNegativeFlowNotPersistentMetal =>
      rcases the_calibrated_source_shaped_flow_has_a_zero_large_scale_limit with ⟨equations, vanishes, noMetal⟩
      exact ⟨⟨equations, vanishes⟩, noMetal⟩
  | finiteDerivativeNotGlobalContinuation =>
      rcases a_finite_positive_branch_does_not_supply_global_continuation with
        ⟨point, interval, negative, monotone, noContinuation⟩
      exact ⟨⟨point, interval, negative, monotone⟩, noContinuation⟩
  | namedAsymptoticsNotPrintedEquations =>
      exact named_asymptotic_output_does_not_supply_equations_six_through_nine
  | namedCrossoverNotPrintedEquations =>
      exact named_crossover_output_does_not_supply_equations_fifteen_and_sixteen
  | finiteProportionalityNotExactEquivalence =>
      exact finite_scale_proportionality_does_not_prove_exact_equivalence
  | blockCompositionNotMicroscopicOneParameterScaling =>
      exact block_composition_does_not_prove_microscopic_one_parameter_scaling
  | asymptoticLimitsNotContinuity =>
      exact asymptotic_limits_do_not_force_continuity
  | continuityNotMonotonicity =>
      exact continuity_does_not_force_monotonicity
  | negativeFlowNotUnconditionalScope =>
      exact negative_two_dimensional_flow_does_not_remove_scaling_scope
  | apparentCrossoverNotTrueMobilityEdge =>
      exact crossover_resemblance_does_not_establish_mobility_edge
  | absentMetalNotUniversalJump =>
      exact no_true_metal_does_not_establish_universal_jump
  | finiteScaleFlowNotIrrelevantMeanFreePath =>
      exact finite_scale_flow_does_not_settle_mean_free_path_relevance
  | unstableFixedPointNotExactExponent =>
      exact unstable_fixed_point_does_not_fix_exact_critical_exponent
  | technicalRouteNotTheoryWorldGrounding =>
      exact technical_completion_does_not_supply_theory_world_grounding

theorem fidelity_certificate
    {T : ScalingTheoryTypes}
    (context : SemanticContext T)
    (finiteScaleConductanceIdentification : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteScaleConductanceIdentification)
    (oneParameterFlow : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneParameterFlow)
    (localizedAndDiffusiveAsymptotics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localizedAndDiffusiveAsymptotics)
    (regularFlowTopology : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regularFlowTopology)
    (threeDimensionalCriticality : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .threeDimensionalCriticality)
    (twoDimensionalNoTrueMetal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twoDimensionalNoTrueMetal)
    (logarithmicToExponentialCrossover : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .logarithmicToExponentialCrossover)
    (qualifiedScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedScope)
    (completeScopedResult : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | finiteScaleConductanceIdentification => exact finiteScaleConductanceIdentification
  | oneParameterFlow => exact oneParameterFlow
  | localizedAndDiffusiveAsymptotics => exact localizedAndDiffusiveAsymptotics
  | regularFlowTopology => exact regularFlowTopology
  | threeDimensionalCriticality => exact threeDimensionalCriticality
  | twoDimensionalNoTrueMetal => exact twoDimensionalNoTrueMetal
  | logarithmicToExponentialCrossover => exact logarithmicToExponentialCrossover
  | qualifiedScope => exact qualifiedScope
  | completeScopedResult => exact completeScopedResult

end Fidelity

end PhysicsLogic.Papers.AbrahamsAndersonLicciardelloRamakrishnan1979
