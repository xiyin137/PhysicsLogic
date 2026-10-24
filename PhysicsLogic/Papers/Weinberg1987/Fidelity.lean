import PhysicsLogic.Papers.Weinberg1987.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Weinberg1987

All original source claims preserve observer conditioning, nonlinear spherical collapse and its printed equations, distinct perturbation and intrinsic-vacuum distributions, maximum-strength and quasar bounds, distribution-dependent expectation, and conditional explanatory failure.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Weinberg1987

open PhysicsLogic.Logic

namespace Fidelity

open AnthropicBoundFramework.Countermodels

def selectedBoundDependencySteps : List StepId :=
  [.deriveSelectedBound, .stateSelectionSetup, .stateConditioning, .stateSystemCriterion]

def nonlinearBoundDependencySteps : List StepId :=
  [.deriveNonlinearBound, .stateCollapseSetup, .supplyNonlinearCalculation]

def anthropicCapDependencySteps : List StepId :=
  [.deriveAnthropicCap, .deriveNonlinearBound, .stateCollapseSetup,
   .supplyNonlinearCalculation, .statePerturbationDistribution, .supplyMaximumCalculation]

def linearMismatchDependencySteps : List StepId :=
  [.deriveLinearMismatch, .deriveNonlinearBound, .stateCollapseSetup,
   .supplyNonlinearCalculation, .supplyLinearCalculation]

def empiricalBoundDependencySteps : List StepId :=
  [.deriveEmpiricalBound, .stateRedshiftSetup, .statePerturbationDistribution,
   .deriveAnthropicCap, .deriveNonlinearBound, .stateCollapseSetup,
   .supplyNonlinearCalculation, .supplyMaximumCalculation, .supplyRedshiftCalculation,
   .supplyNumericalEvaluation]

def distributionSetupDependencySteps : List StepId :=
  [.deriveDistributionSetup, .statePerturbationDistribution, .deriveAnthropicCap,
   .deriveNonlinearBound, .stateCollapseSetup, .supplyNonlinearCalculation,
   .supplyMaximumCalculation, .stateIntrinsicAssumption]

def expectationDependencySteps : List StepId :=
  [.deriveExpectation, .deriveDistributionSetup, .statePerturbationDistribution,
   .deriveAnthropicCap, .deriveNonlinearBound, .stateCollapseSetup,
   .supplyNonlinearCalculation, .supplyMaximumCalculation, .stateIntrinsicAssumption,
   .stateExpectationBridge]

def distributionConclusionDependencySteps : List StepId :=
  [.deriveDistributionConclusion, .deriveExpectation, .deriveDistributionSetup,
   .statePerturbationDistribution, .deriveAnthropicCap, .deriveNonlinearBound,
   .stateCollapseSetup, .supplyNonlinearCalculation, .supplyMaximumCalculation,
   .stateIntrinsicAssumption, .stateExpectationBridge, .supplyBenefitCalculation]

def explanatoryFailureDependencySteps : List StepId :=
  [.deriveExplanatoryFailure, .deriveDistributionConclusion, .deriveExpectation,
   .deriveDistributionSetup, .statePerturbationDistribution, .deriveAnthropicCap,
   .deriveNonlinearBound, .stateCollapseSetup, .supplyNonlinearCalculation,
   .supplyMaximumCalculation, .stateIntrinsicAssumption, .stateExpectationBridge,
   .supplyBenefitCalculation, .stateFailureInputs]

def finalConclusionDependencySteps : List StepId :=
  [.assembleQualifiedConclusion, .deriveSelectedBound, .stateSelectionSetup,
   .stateConditioning, .stateSystemCriterion, .deriveNonlinearBound, .stateCollapseSetup,
   .supplyNonlinearCalculation, .deriveLinearMismatch, .supplyLinearCalculation,
   .deriveEmpiricalBound, .stateRedshiftSetup, .statePerturbationDistribution,
   .deriveAnthropicCap, .supplyMaximumCalculation, .supplyRedshiftCalculation,
   .supplyNumericalEvaluation, .deriveDistributionConclusion, .deriveExpectation,
   .deriveDistributionSetup, .stateIntrinsicAssumption, .stateExpectationBridge,
   .supplyBenefitCalculation, .deriveExplanatoryFailure, .stateFailureInputs, .stateScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .selectionSetup, expectedSteps := [.stateSelectionSetup] },
   { claim := .conditioning, expectedSteps := [.stateConditioning] },
   { claim := .systemCriterion, expectedSteps := [.stateSystemCriterion] },
   { claim := .selectedBound, expectedSteps := selectedBoundDependencySteps },
   { claim := .collapseSetup, expectedSteps := [.stateCollapseSetup] },
   { claim := .nonlinearCalculation, expectedSteps := [.supplyNonlinearCalculation] },
   { claim := .nonlinearBound, expectedSteps := nonlinearBoundDependencySteps },
   { claim := .perturbationDistribution, expectedSteps := [.statePerturbationDistribution] },
   { claim := .maximumCalculation, expectedSteps := [.supplyMaximumCalculation] },
   { claim := .anthropicCap, expectedSteps := anthropicCapDependencySteps },
   { claim := .linearCalculation, expectedSteps := [.supplyLinearCalculation] },
   { claim := .linearMismatch, expectedSteps := linearMismatchDependencySteps },
   { claim := .redshiftSetup, expectedSteps := [.stateRedshiftSetup] },
   { claim := .redshiftCalculation, expectedSteps := [.supplyRedshiftCalculation] },
   { claim := .numericalEvaluation, expectedSteps := [.supplyNumericalEvaluation] },
   { claim := .empiricalBound, expectedSteps := empiricalBoundDependencySteps },
   { claim := .intrinsicAssumption, expectedSteps := [.stateIntrinsicAssumption] },
   { claim := .distributionSetup, expectedSteps := distributionSetupDependencySteps },
   { claim := .expectationBridge, expectedSteps := [.stateExpectationBridge] },
   { claim := .expectation, expectedSteps := expectationDependencySteps },
   { claim := .benefitCalculation, expectedSteps := [.supplyBenefitCalculation] },
   { claim := .distributionConclusion, expectedSteps := distributionConclusionDependencySteps },
   { claim := .failureInputs, expectedSteps := [.stateFailureInputs] },
   { claim := .explanatoryFailure, expectedSteps := explanatoryFailureDependencySteps },
   { claim := .scope, expectedSteps := [.stateScope] },
   { claim := .finalConclusion, expectedSteps := finalConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .selectionSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .conditioning,
     expectedStatuses := [.interpretiveInference] },
   { claim := .systemCriterion,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .selectedBound,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .collapseSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .nonlinearCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .nonlinearBound,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .importedResult] },
   { claim := .perturbationDistribution,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .maximumCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .anthropicCap,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .importedResult, .physicalPrinciple] },
   { claim := .linearCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .linearMismatch,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .importedResult] },
   { claim := .redshiftSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .redshiftCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .numericalEvaluation,
     expectedStatuses := [.paperDerivation] },
   { claim := .empiricalBound,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .importedResult] },
   { claim := .intrinsicAssumption,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .distributionSetup,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation, .controlledApproximation, .importedResult] },
   { claim := .expectationBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .expectation,
     expectedStatuses := [.authorExpectation, .logicalRule, .physicalPrinciple, .paperDerivation, .controlledApproximation, .importedResult, .interpretiveInference] },
   { claim := .benefitCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .distributionConclusion,
     expectedStatuses := [.authorExpectation, .logicalRule, .physicalPrinciple, .paperDerivation, .controlledApproximation, .importedResult, .interpretiveInference] },
   { claim := .failureInputs,
     expectedStatuses := [.interpretiveInference] },
   { claim := .explanatoryFailure,
     expectedStatuses := [.interpretiveInference, .authorExpectation, .logicalRule, .physicalPrinciple, .paperDerivation, .controlledApproximation, .importedResult] },
   { claim := .scope,
     expectedStatuses := [.openObligation] },
   { claim := .finalConclusion,
     expectedStatuses := [.openObligation, .paperDerivation, .physicalPrinciple, .interpretiveInference, .controlledApproximation, .importedResult, .authorExpectation, .logicalRule] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .observerSelection, expectedRoutes := [] },
   { route := .nonlinearSphericalCollapse, expectedRoutes := [] },
   { route := .maximumStrengthAnthropicCap, expectedRoutes := [.nonlinearSphericalCollapse] },
   { route := .linearComparison, expectedRoutes := [.nonlinearSphericalCollapse] },
   { route := .quasarEmpiricalBound, expectedRoutes := [.maximumStrengthAnthropicCap] },
   { route := .intrinsicDistribution, expectedRoutes := [.maximumStrengthAnthropicCap] },
   { route := .explanatoryAssessment, expectedRoutes := [.observerSelection, .nonlinearSphericalCollapse, .linearComparison, .quasarEmpiricalBound, .intrinsicDistribution] }]

inductive BoundaryId where
  | soundAnthropicSelectionNotUniqueParameter
  | emptyConditioningAgreementNotParameterIdentification
  | permissiveAnthropicBoundNotNearBoundExplanation
  | calculatedCapNotFeaturelessIntrinsicDistribution
  | maximumPerturbationNotNonlinearCollapseCap
  | perturbationDistributionNotSatisfiedCollapseCriterion
  | perturbationDistributionNotThresholdedAbundance
  | namedCollapseOutputNotPrintedEquations
  | vacuousNonlinearCalculationNotEstablishedCollapse
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .soundAnthropicSelectionNotUniqueParameter =>
      PaperFidelity.Separates
        TestSelectionBoundSound
        TestSelectionIdentifiesParameter
  | .emptyConditioningAgreementNotParameterIdentification =>
      PaperFidelity.Separates
        EmptyConditionedParameterAgreement
        EmptySelectionIdentifiesParameter
  | .permissiveAnthropicBoundNotNearBoundExplanation =>
      PaperFidelity.Separates
        (SatisfiesAnthropicSelectionBoundAt allowedVacuumEnergyFarBelowCap)
        (IsNearAnthropicBoundAt allowedVacuumEnergyFarBelowCap)
  | .calculatedCapNotFeaturelessIntrinsicDistribution =>
      PaperFidelity.Separates
        (HasCalculatedAnthropicCapAt structuredIntrinsicDistributionBelowCap)
        (IsSmoothFeaturelessBelowCapAt structuredIntrinsicDistributionBelowCap)
  | .maximumPerturbationNotNonlinearCollapseCap =>
      PaperFidelity.Separates
        (0 < countermodelMaximumPerturbationStrength)
        (countermodelAnthropicCap = nonlinearCollapseCoefficient * countermodelMaximumPerturbationStrength)
  | .perturbationDistributionNotSatisfiedCollapseCriterion =>
      PaperFidelity.Separates
        (weinbergDistributionWithoutNonlinearCollapseBoundary.HasPerturbationDistributionAt)
        (weinbergDistributionWithoutNonlinearCollapseBoundary.HasSatisfiedCollapseCriterionAt)
  | .perturbationDistributionNotThresholdedAbundance =>
      PaperFidelity.Separates
        (weinbergDistributionWithoutNonlinearCollapseBoundary.HasPerturbationDistributionAt)
        (weinbergDistributionWithoutNonlinearCollapseBoundary.HasThresholdedAbundanceAt)
  | .namedCollapseOutputNotPrintedEquations =>
      PaperFidelity.Separates
        (HasNamedNonlinearCollapseOutputAt wrongNamedNonlinearSphericalFormulaReadout)
        (wrongNamedNonlinearSphericalFormulaReadout.OriginalEquationsOneThroughSevenFormulaPackageAt)
  | .vacuousNonlinearCalculationNotEstablishedCollapse =>
      PaperFidelity.Separates
        (NonlinearCollapseCalculationAt zeroNonlinearSphericalFormulaReadout)
        (HasEstablishedNonlinearSphericalCollapseAt zeroNonlinearSphericalFormulaReadout)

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
  | soundAnthropicSelectionNotUniqueParameter =>
      have witness := a_sound_selection_bound_need_not_identify_one_parameter
      exact ⟨witness.2.1, witness.2.2⟩
  | emptyConditioningAgreementNotParameterIdentification =>
      have witness := empty_conditioning_agreement_does_not_identify_parameter
      exact ⟨witness.2.1, witness.2.2⟩
  | permissiveAnthropicBoundNotNearBoundExplanation =>
      exact satisfying_a_permissive_bound_does_not_explain_the_selected_value
  | calculatedCapNotFeaturelessIntrinsicDistribution =>
      have witness := an_anthropic_cap_and_planck_scale_do_not_supply_featureless_intrinsic_distribution
      exact ⟨witness.1, witness.2.2⟩
  | maximumPerturbationNotNonlinearCollapseCap =>
      exact maximum_perturbation_distribution_does_not_supply_anthropic_cap_without_nonlinear_threshold
  | perturbationDistributionNotSatisfiedCollapseCriterion =>
      have witness := weinberg_realizes_shared_collapse_distribution_boundary
      exact ⟨witness.1, witness.2.1⟩
  | perturbationDistributionNotThresholdedAbundance =>
      have witness := weinberg_realizes_shared_collapse_distribution_boundary
      exact ⟨witness.1, witness.2.2⟩
  | namedCollapseOutputNotPrintedEquations =>
      exact named_nonlinear_collapse_output_does_not_supply_equations_one_through_seven
  | vacuousNonlinearCalculationNotEstablishedCollapse =>
      exact vacuous_nonlinear_calculation_does_not_establish_spherical_collapse

theorem fidelity_certificate
    {T : CosmologicalConstantTypes}
    (context : SemanticContext T)
    (observerSelection : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observerSelection)
    (nonlinearSphericalCollapse : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonlinearSphericalCollapse)
    (maximumStrengthAnthropicCap : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .maximumStrengthAnthropicCap)
    (linearComparison : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearComparison)
    (quasarEmpiricalBound : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasarEmpiricalBound)
    (intrinsicDistribution : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .intrinsicDistribution)
    (explanatoryAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .explanatoryAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | observerSelection => exact observerSelection
  | nonlinearSphericalCollapse => exact nonlinearSphericalCollapse
  | maximumStrengthAnthropicCap => exact maximumStrengthAnthropicCap
  | linearComparison => exact linearComparison
  | quasarEmpiricalBound => exact quasarEmpiricalBound
  | intrinsicDistribution => exact intrinsicDistribution
  | explanatoryAssessment => exact explanatoryAssessment

end Fidelity

end PhysicsLogic.Papers.Weinberg1987

