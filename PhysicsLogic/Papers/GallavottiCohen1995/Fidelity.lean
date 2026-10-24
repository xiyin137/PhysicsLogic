import PhysicsLogic.Papers.GallavottiCohen1995.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for GallavottiCohen1995

The chaotic hypothesis, Anosov/Markov imports, SRB finite-partition formulas, fixed-field reversal, leading fluctuation ratios, bounded finite-time corrections, numerical support, and theory-model grounding remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GallavottiCohen1995

open PhysicsLogic.Logic

namespace Fidelity

open SRBFinitePartitionFormulaReadout.Countermodels
open FiniteFluctuationWeights.Countermodels
open Framework.Countermodels

def dynamicsResultDependencySteps : List StepId :=
  [.establishDynamics, .stateDynamicsSetup, .stateMeanPositivityStatus, .calculateAttractor]

def chaoticResultDependencySteps : List StepId :=
  [.establishChaoticHypothesis, .establishDynamics, .stateDynamicsSetup,
   .stateMeanPositivityStatus, .calculateAttractor, .stateChaoticSetup, .assessChaoticHypothesis]

def srbResultDependencySteps : List StepId :=
  [.establishSrbConstruction, .establishChaoticHypothesis, .establishDynamics,
   .stateDynamicsSetup, .stateMeanPositivityStatus, .calculateAttractor, .stateChaoticSetup,
   .assessChaoticHypothesis, .stateSrbSetup, .calculateMarkovEnsemble]

def leadingRatioFormulaDependencySteps : List StepId :=
  [.retainPrintedLeadingRatioFormula, .establishSrbConstruction, .establishChaoticHypothesis,
   .establishDynamics, .stateDynamicsSetup, .stateMeanPositivityStatus, .calculateAttractor,
   .stateChaoticSetup, .assessChaoticHypothesis, .stateSrbSetup, .calculateMarkovEnsemble,
   .stateFluctuationSetup, .calculateReversalRatio]

def fluctuationResultDependencySteps : List StepId :=
  [.establishFluctuationSymmetry, .establishSrbConstruction, .establishChaoticHypothesis,
   .establishDynamics, .stateDynamicsSetup, .stateMeanPositivityStatus, .calculateAttractor,
   .stateChaoticSetup, .assessChaoticHypothesis, .stateSrbSetup, .calculateMarkovEnsemble,
   .stateFluctuationSetup, .calculateReversalRatio, .stateFiniteAndLongTimeBridge]

def comparisonResultDependencySteps : List StepId :=
  [.establishNumericalComparison, .establishFluctuationSymmetry, .establishSrbConstruction,
   .establishChaoticHypothesis, .establishDynamics, .stateDynamicsSetup,
   .stateMeanPositivityStatus, .calculateAttractor, .stateChaoticSetup,
   .assessChaoticHypothesis, .stateSrbSetup, .calculateMarkovEnsemble, .stateFluctuationSetup,
   .calculateReversalRatio, .stateFiniteAndLongTimeBridge, .stateComparisonSetup,
   .calculateComparison]

def scopeResultDependencySteps : List StepId :=
  [.establishScopeAssessment, .establishChaoticHypothesis, .establishDynamics,
   .stateDynamicsSetup, .stateMeanPositivityStatus, .calculateAttractor, .stateChaoticSetup,
   .assessChaoticHypothesis, .establishFluctuationSymmetry, .establishSrbConstruction,
   .stateSrbSetup, .calculateMarkovEnsemble, .stateFluctuationSetup, .calculateReversalRatio,
   .stateFiniteAndLongTimeBridge, .establishNumericalComparison, .stateComparisonSetup,
   .calculateComparison, .calculateScope]

def completeResultDependencySteps : List StepId :=
  [.combineCompleteResult, .establishDynamics, .stateDynamicsSetup, .stateMeanPositivityStatus,
   .calculateAttractor, .establishChaoticHypothesis, .stateChaoticSetup,
   .assessChaoticHypothesis, .establishSrbConstruction, .stateSrbSetup,
   .calculateMarkovEnsemble, .establishFluctuationSymmetry, .stateFluctuationSetup,
   .calculateReversalRatio, .stateFiniteAndLongTimeBridge, .establishNumericalComparison,
   .stateComparisonSetup, .calculateComparison, .establishScopeAssessment, .calculateScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .dynamicsSetup, expectedSteps := [.stateDynamicsSetup] },
   { claim := .meanPositivityStatus, expectedSteps := [.stateMeanPositivityStatus] },
   { claim := .attractorCalculation, expectedSteps := [.calculateAttractor] },
   { claim := .dynamicsResult, expectedSteps := dynamicsResultDependencySteps },
   { claim := .chaoticSetup, expectedSteps := [.stateChaoticSetup] },
   { claim := .chaoticAssessment, expectedSteps := [.assessChaoticHypothesis] },
   { claim := .chaoticResult, expectedSteps := chaoticResultDependencySteps },
   { claim := .srbSetup, expectedSteps := [.stateSrbSetup] },
   { claim := .markovCalculation, expectedSteps := [.calculateMarkovEnsemble] },
   { claim := .srbResult, expectedSteps := srbResultDependencySteps },
   { claim := .fluctuationSetup, expectedSteps := [.stateFluctuationSetup] },
   { claim := .ratioCalculation, expectedSteps := [.calculateReversalRatio] },
   { claim := .leadingRatioFormula, expectedSteps := leadingRatioFormulaDependencySteps },
   { claim := .finiteLongTimeBridge, expectedSteps := [.stateFiniteAndLongTimeBridge] },
   { claim := .fluctuationResult, expectedSteps := fluctuationResultDependencySteps },
   { claim := .comparisonSetup, expectedSteps := [.stateComparisonSetup] },
   { claim := .comparisonCalculation, expectedSteps := [.calculateComparison] },
   { claim := .comparisonResult, expectedSteps := comparisonResultDependencySteps },
   { claim := .scopeCalculation, expectedSteps := [.calculateScope] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .dynamicsSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .meanPositivityStatus,
     expectedStatuses := [.deferredCalculation] },
   { claim := .attractorCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .dynamicsResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .chaoticSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .chaoticAssessment,
     expectedStatuses := [.conjecture] },
   { claim := .chaoticResult,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .deferredCalculation, .conjecture] },
   { claim := .srbSetup,
     expectedStatuses := [.importedResult] },
   { claim := .markovCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .srbResult,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple, .deferredCalculation, .conjecture, .importedResult] },
   { claim := .fluctuationSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .ratioCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .leadingRatioFormula,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .logicalRule, .physicalPrinciple, .deferredCalculation, .conjecture, .importedResult] },
   { claim := .finiteLongTimeBridge,
     expectedStatuses := [.controlledApproximation] },
   { claim := .fluctuationResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .logicalRule, .physicalPrinciple, .deferredCalculation, .conjecture, .importedResult] },
   { claim := .comparisonSetup,
     expectedStatuses := [.importedResult] },
   { claim := .comparisonCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .comparisonResult,
     expectedStatuses := [.interpretiveInference, .controlledApproximation, .paperDerivation, .logicalRule, .physicalPrinciple, .deferredCalculation, .conjecture, .importedResult] },
   { claim := .scopeCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .scopeResult,
     expectedStatuses := [.authorExpectation, .logicalRule, .paperDerivation, .physicalPrinciple, .deferredCalculation, .conjecture, .controlledApproximation, .importedResult, .interpretiveInference] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .deferredCalculation, .conjecture, .importedResult, .controlledApproximation, .interpretiveInference, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .dissipativeReversibleDynamics, expectedRoutes := [] },
   { route := .chaoticHypothesis, expectedRoutes := [.dissipativeReversibleDynamics] },
   { route := .srbConstruction, expectedRoutes := [.chaoticHypothesis] },
   { route := .fluctuationSymmetry, expectedRoutes := [.srbConstruction] },
   { route := .numericalComparison, expectedRoutes := [.fluctuationSymmetry] },
   { route := .scopeAssessment, expectedRoutes := [.chaoticHypothesis, .fluctuationSymmetry, .numericalComparison] },
   { route := .completeAssessment, expectedRoutes := [.dissipativeReversibleDynamics, .chaoticHypothesis, .srbConstruction, .fluctuationSymmetry, .numericalComparison, .scopeAssessment] }]

inductive BoundaryId where
  | namedSRBConstructionNotEquationsTwoAndThree
  | dissipationAndReversalNotUniformHyperbolicity
  | positiveContractionEvidenceNotInvariantContractionProof
  | importedMarkovPartitionNotFluidHyperbolicity
  | namedLeadingRatioNotPrintedProbabilityRatio
  | reversalPairAndDomainNotPrintedProbabilityRatio
  | leadingRatioNotAdmissibleNegativeBranch
  | leadingLongTimeRatioNotExactFiniteTimeIdentity
  | positiveExponentNotFiniteTimePreference
  | actualAngularCorrectionNotExactFiniteRatio
  | finiteBinNotExactCenter
  | literalNegativeIntervalNotReflectedEvent
  | finiteBinNotPositiveExactCenterProbability
  | fixedResolutionNotReferenceRate
  | leadingRateNotUniformMultiplicativeCorrection
  | pointwiseCorrectionNotUniformFamily
  | numericalAgreementNotChaoticHypothesis
  | technicalCompletionNotTheoryWorldGrounding
  | theoryWorldGroundingNotTechnicalCompletion
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedSRBConstructionNotEquationsTwoAndThree =>
      PaperFidelity.Separates
        (NamedSRBConstructionAt wrongNamedSRBConstruction)
        (wrongNamedSRBConstruction.SourceFormulaAt)
  | .dissipationAndReversalNotUniformHyperbolicity =>
      PaperFidelity.Separates
        (realizesDissipativeReversibleDynamics dissipativeReversibleWithoutHyperbolicity)
        (realizesUniformHyperbolicityData dissipativeReversibleWithoutHyperbolicity)
  | .positiveContractionEvidenceNotInvariantContractionProof =>
      PaperFidelity.Separates
        (supportsPositiveMeanContraction positiveMeanContractionEvidenceWithoutProof)
        (establishesPositiveInvariantContraction positiveMeanContractionEvidenceWithoutProof)
  | .importedMarkovPartitionNotFluidHyperbolicity =>
      PaperFidelity.Separates
        (realizesImportedMarkovPartition importedAnosovMarkovApplication)
        (realizesUniformHyperbolicityData dissipativeReversibleWithoutHyperbolicity)
  | .namedLeadingRatioNotPrintedProbabilityRatio =>
      PaperFidelity.Separates
        (hasNamedLeadingRatioCalculation wrongPrintedLeadingRatioModel)
        (realizesPrintedLeadingProbabilityRatio wrongPrintedLeadingRatioModel)
  | .reversalPairAndDomainNotPrintedProbabilityRatio =>
      PaperFidelity.Separates
        ((realizesTimeReversalTilePair reversalPairWithoutPrintedRatioModel ∧ realizesPrintedLeadingRatioDomain reversalPairWithoutPrintedRatioModel))
        (realizesPrintedLeadingProbabilityRatio reversalPairWithoutPrintedRatioModel)
  | .leadingRatioNotAdmissibleNegativeBranch =>
      PaperFidelity.Separates
        (realizesPrintedLeadingProbabilityRatio formalLeadingRatioWithoutAdmissibleNegative.ratio)
        (realizesDynamicallyAdmissibleNegativeTile formalLeadingRatioWithoutAdmissibleNegative)
  | .leadingLongTimeRatioNotExactFiniteTimeIdentity =>
      PaperFidelity.Separates
        (realizesPrintedLeadingProbabilityRatio boundedCorrectionLeadingRatioModel)
        (realizesExactFiniteTimeRatio boundedCorrectionLeadingRatioModel)
  | .positiveExponentNotFiniteTimePreference =>
      PaperFidelity.Separates
        (measureCorrectionWeights.NonvacuousProbabilityRatioAt 1 (Real.log 2) ∧ 0 < Real.log 2 ∧
          (∑ index, measureCorrectionWeights.srbTileProbabilityValueAt index *
            measureCorrectionWeights.normalizedFluctuationValueAt index) = 1)
        (1 < measureCorrectionWeights.srbModel.ratio measureCorrectionWeights.selectedEvent)
  | .actualAngularCorrectionNotExactFiniteRatio =>
      PaperFidelity.Separates
        (angularCorrectionWeights.NonvacuousProbabilityRatioAt 1 (Real.log 4) ∧
          (∑ index, angularCorrectionWeights.srbTileProbabilityValueAt index *
            angularCorrectionWeights.normalizedFluctuationValueAt index) = 1)
        (angularCorrectionWeights.srbModel.ratio angularCorrectionWeights.selectedEvent = Real.exp (1 * Real.log 4))
  | .finiteBinNotExactCenter =>
      PaperFidelity.Separates
        (finiteBinWeights.FiniteBinPhysicalInputsAt 2 3 (Real.log 2) ∧
          (∑ index, finiteBinWeights.srbTileProbabilityValueAt index *
            finiteBinWeights.normalizedFluctuationValueAt index) = 1 ∧
          finiteBinWeights.srbModel.NonvacuousLogarithmicEstimateAt finiteBinWeights.selectedEvent (2 * Real.log 2)
            (finiteBinWeights.finiteResolutionError 2 2 3 (Real.log 2)))
        (finiteBinWeights.PairingAndSelectionAt 2)
  | .literalNegativeIntervalNotReflectedEvent =>
      PaperFidelity.Separates
        (finiteBinWeights.FiniteBinPhysicalInputsAt 2 3 (Real.log 2) ∧
          (∑ index, finiteBinWeights.srbTileProbabilityValueAt index *
            finiteBinWeights.normalizedFluctuationValueAt index) = 1 ∧
          finiteBinWeights.srbModel.NonvacuousLogarithmicEstimateAt finiteBinWeights.selectedEvent (2 * Real.log 2)
            (finiteBinWeights.finiteResolutionError 2 2 3 (Real.log 2)))
        (finiteBinWeights.srbModel.reverseEvent finiteBinWeights.selectedEvent = finiteBinWeights.printedNegativeInterval 2 1)
  | .finiteBinNotPositiveExactCenterProbability =>
      PaperFidelity.Separates
        (finiteBinWeights.FiniteBinPhysicalInputsAt 2 3 (Real.log 2) ∧
          finiteBinWeights.srbModel.NonvacuousLogarithmicEstimateAt finiteBinWeights.selectedEvent
            ((5 / 2) * Real.log 2) (finiteBinWeights.finiteResolutionError (5 / 2) 2 3 (Real.log 2)))
        (0 < finiteBinWeights.srbModel.probability
          (PhysicsLogic.Framework.WeightedReversalEvents.observationWindow
            finiteBinWeights.normalizedFluctuationValueAt (5 / 2) (5 / 2)))
  | .fixedResolutionNotReferenceRate =>
      PaperFidelity.Separates
        (∀ time : Nat, 0 < time ->
          (fixedResolutionModel time).NonvacuousLogarithmicEstimateAt fixedResolutionWindow (time : Real) (time : Real))
        (Filter.Tendsto (fun time : Nat => Real.log ((fixedResolutionModel time).ratio fixedResolutionWindow) /
          (time : Real)) Filter.atTop (nhds (1 : Real)))
  | .leadingRateNotUniformMultiplicativeCorrection =>
      PaperFidelity.Separates
        ((∀ time : Nat, (sublinearCorrectionModel time).NonvacuousLogarithmicEstimateAt {true}
            ((time : Real) + 1) (Real.log ((time : Real) + 1))) ∧
          Filter.Tendsto (fun time : Nat => Real.log ((sublinearCorrectionModel time).ratio {true}) /
            ((time : Real) + 1)) Filter.atTop (nhds (1 : Real)))
        (∃ lower upper, PhysicsLogic.Framework.WeightedReversalEvents.UniformCorrectionBoundsAt
          (fun time => (sublinearCorrectionModel time).ratio {true}) (fun time => (time : Real) + 1) lower upper)
  | .pointwiseCorrectionNotUniformFamily =>
      PaperFidelity.Separates
        (∀ time : Nat, (timeDependentCorrectionModel time).NonvacuousWeightedAggregationAt {true} ∧
          0 < (timeDependentCorrectionModel time).ratio {true} / Real.exp (time : Real))
        (∃ lower upper, PhysicsLogic.Framework.WeightedReversalEvents.UniformCorrectionBoundsAt
          (fun time => (timeDependentCorrectionModel time).ratio {true}) (fun time => (time : Real)) lower upper)
  | .numericalAgreementNotChaoticHypothesis =>
      PaperFidelity.Separates
        ((realizesNumericalSlopeAgreement numericalAgreementWithUnprovedChaoticHypothesis ∧ realizesDissipativeReversibleDynamics numericalAgreementWithUnprovedChaoticHypothesis.comparedDynamics))
        (realizesUniformHyperbolicityData numericalAgreementWithUnprovedChaoticHypothesis.comparedDynamics)
  | .technicalCompletionNotTheoryWorldGrounding =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.completedContext.EstablishedEntropyProductionFluctuationSymmetryAt PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.completedModel)
        (PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.completedContext.TheoryModelGroundingAt PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.rejectingInterpretation () () PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.completedModel)
  | .theoryWorldGroundingNotTechnicalCompletion =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.groundingWithoutRouteContext.TheoryModelGroundingAt PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.allClaimsDeclaredTrue () () PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.groundingWithoutRouteModel)
        (PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.groundingWithoutRouteContext.FluctuationSymmetryRouteApplicableAt PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.groundingWithoutRouteModel)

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
  | namedSRBConstructionNotEquationsTwoAndThree =>
      have witness := named_srb_construction_does_not_supply_equations_two_and_three
      exact ⟨witness.1, witness.2.2⟩
  | dissipationAndReversalNotUniformHyperbolicity =>
      exact dissipation_and_reversal_do_not_verify_hyperbolicity
  | positiveContractionEvidenceNotInvariantContractionProof =>
      exact numerical_mean_contraction_support_does_not_become_mathematical_proof
  | importedMarkovPartitionNotFluidHyperbolicity =>
      exact imported_markov_partition_theory_does_not_make_fluid_anosov
  | namedLeadingRatioNotPrintedProbabilityRatio =>
      exact named_leading_ratio_does_not_supply_printed_probability_ratio
  | reversalPairAndDomainNotPrintedProbabilityRatio =>
      have witness := time_reversal_pair_does_not_supply_probability_ratio
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | leadingRatioNotAdmissibleNegativeBranch =>
      have witness := leading_ratio_does_not_supply_finite_negative_branch
      exact ⟨witness.1, witness.2.2.2.2⟩
  | leadingLongTimeRatioNotExactFiniteTimeIdentity =>
      have witness := leading_long_time_ratio_does_not_become_exact_finite_time_identity
      exact ⟨witness.1, witness.2.2⟩
  | positiveExponentNotFiniteTimePreference =>
      exact a_positive_leading_exponent_does_not_force_finite_time_preference
  | actualAngularCorrectionNotExactFiniteRatio =>
      have actual := bounded_transverse_geometry_does_not_give_an_exact_finite_time_exponential
      exact ⟨⟨actual.1, both_controls_retain_unit_mean_normalized_production.2⟩, actual.2⟩
  | finiteBinNotExactCenter =>
      have actual := actual_finite_bin_selection_does_not_supply_an_exact_reference_class
      exact ⟨⟨actual.1, finite_bin_control_has_unit_mean_normalized_production,
        finite_bin_control_retains_the_derived_logarithmic_estimate⟩, actual.2⟩
  | literalNegativeIntervalNotReflectedEvent =>
      exact finite_bin_physics_does_not_make_the_literal_negative_interval_a_reflection
  | finiteBinNotPositiveExactCenterProbability =>
      exact an_inhabited_finite_bin_does_not_supply_positive_probability_for_its_center
  | fixedResolutionNotReferenceRate =>
      exact fixed_resolution_does_not_supply_the_reference_logarithmic_rate
  | leadingRateNotUniformMultiplicativeCorrection =>
      exact the_leading_rate_does_not_require_a_uniform_multiplicative_bound
  | pointwiseCorrectionNotUniformFamily =>
      exact pointwise_positive_corrections_do_not_supply_uniform_bounds
  | numericalAgreementNotChaoticHypothesis =>
      have witness := numerical_agreement_does_not_prove_chaotic_hypothesis
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | technicalCompletionNotTheoryWorldGrounding =>
      exact technical_completion_does_not_supply_theory_world_grounding
  | theoryWorldGroundingNotTechnicalCompletion =>
      exact theory_world_grounding_does_not_reconstruct_technical_route

theorem fidelity_certificate
    {T : GallavottiCohenTypes}
    (context : SemanticContext T)
    (dissipativeReversibleDynamics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dissipativeReversibleDynamics)
    (chaoticHypothesis : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .chaoticHypothesis)
    (srbConstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .srbConstruction)
    (fluctuationSymmetry : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fluctuationSymmetry)
    (numericalComparison : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .numericalComparison)
    (scopeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAssessment)
    (completeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | dissipativeReversibleDynamics => exact dissipativeReversibleDynamics
  | chaoticHypothesis => exact chaoticHypothesis
  | srbConstruction => exact srbConstruction
  | fluctuationSymmetry => exact fluctuationSymmetry
  | numericalComparison => exact numericalComparison
  | scopeAssessment => exact scopeAssessment
  | completeAssessment => exact completeAssessment

end Fidelity

end PhysicsLogic.Papers.GallavottiCohen1995
