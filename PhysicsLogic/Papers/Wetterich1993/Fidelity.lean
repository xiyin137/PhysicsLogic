import PhysicsLogic.Papers.Wetterich1993.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Wetterich's 1993 Effective-Action Flow

The modified Legendre transform, printed exact flow, regulator endpoints,
constant-field projection, approximate truncation, and physical interpretation
are independently reviewed rather than inferred from a generic RG-flow label.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Wetterich1993

open PhysicsLogic.Logic

namespace Fidelity

def exactCalculationDependencySteps : List StepId :=
  [.addCutoffTerm, .defineGeneratingFunctional, .defineAverageField,
    .defineConnectedPropagator, .defineModifiedLegendreTransform,
    .deriveInverseIdentity, .calculateScaleDerivative,
    .supplyExactFlowCalculation]

def exactFlowDependencySteps : List StepId :=
  [.deriveExactFlow] ++ exactCalculationDependencySteps

def exactFormulaDependencySteps : List StepId :=
  [.retainExactFlowFormula] ++ exactCalculationDependencySteps

def endpointInputs : List StepId :=
  [.stateRegulatorPositivity, .imposeInfraredCondition,
    .imposeUltravioletCondition, .retainUltravioletInitialValue,
    .establishShellLocalization, .supplyInfraredEndpointCalculation,
    .supplyUltravioletEndpointCalculation, .supplyInterpolationBridge,
    .supplyCompleteSolutionBridge]

def endpointDependencySteps : List StepId :=
  [.deriveEndpointResult] ++ exactFlowDependencySteps ++ endpointInputs

def potentialInputs : List StepId :=
  [.selectDerivativeAnsatz, .expandAroundConstantField,
    .calculatePotentialHessian, .supplyPotentialProjectionCalculation]

def potentialFlowDependencySteps : List StepId :=
  [.deriveExactPotentialFlow] ++ exactFlowDependencySteps ++ potentialInputs

def approximateFlowDependencySteps : List StepId :=
  [.reduceToApproximateFlow] ++ potentialFlowDependencySteps ++
    [.selectUsefulTruncation, .supplyApproximateReductionCalculation]

def systematicCorrectionDependencySteps : List StepId :=
  [.retainSystematicCorrections] ++ potentialFlowDependencySteps ++
    [.reduceToApproximateFlow, .selectUsefulTruncation,
      .supplyApproximateReductionCalculation,
      .supplySystematicCorrectionBridge]

def truncationInputs : List StepId :=
  [.selectUsefulTruncation, .supplyApproximateReductionCalculation,
    .reduceToApproximateFlow, .stateZeroAnomalousExpectation,
    .retainPriorEvidence, .supplySystematicCorrectionBridge,
    .retainSystematicCorrections, .retainOpenErrorControl]

def truncationDependencySteps : List StepId :=
  [.deriveQualifiedTruncation] ++ potentialFlowDependencySteps ++
    truncationInputs

def groundedScopedDependencySteps : List StepId :=
  [.deriveGroundedScopedConclusion] ++ exactFlowDependencySteps ++
    [.deriveEndpointResult] ++ endpointInputs ++
    [.deriveExactPotentialFlow] ++ potentialInputs ++
    [.deriveQualifiedTruncation] ++ truncationInputs ++
    [.retainSharperZeroModeScope, .retainSofterZeroModeScope,
      .selectNaturalRegulator, .retainCorrespondenceScope,
      .stateModelRealizationBridge, .stateGrounding]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .cutoffTerm, expectedSteps := [.addCutoffTerm] },
   { claim := .generatingFunctional,
     expectedSteps := [.defineGeneratingFunctional] },
   { claim := .averageField, expectedSteps := [.defineAverageField] },
   { claim := .connectedPropagator,
     expectedSteps := [.defineConnectedPropagator] },
   { claim := .legendreTransform,
     expectedSteps := [.defineModifiedLegendreTransform] },
   { claim := .inverseIdentity, expectedSteps := [.deriveInverseIdentity] },
   { claim := .scaleDerivative,
     expectedSteps := [.calculateScaleDerivative] },
   { claim := .exactFlowCalculation,
     expectedSteps := [.supplyExactFlowCalculation] },
   { claim := .exactFlowFormula, expectedSteps := exactFormulaDependencySteps },
   { claim := .exactFlow, expectedSteps := exactFlowDependencySteps },
   { claim := .regulatorPositivity,
     expectedSteps := [.stateRegulatorPositivity] },
   { claim := .infraredCondition, expectedSteps := [.imposeInfraredCondition] },
   { claim := .infraredLimit,
     expectedSteps := [.deriveInfraredLimit] ++ endpointDependencySteps },
   { claim := .ultravioletCondition,
     expectedSteps := [.imposeUltravioletCondition] },
   { claim := .ultravioletLimit,
     expectedSteps := [.deriveUltravioletLimit] ++ endpointDependencySteps },
   { claim := .ultravioletInitial,
     expectedSteps := [.retainUltravioletInitialValue] },
   { claim := .shellSupport, expectedSteps := [.establishShellLocalization] },
   { claim := .infraredEndpointCalculation,
     expectedSteps := [.supplyInfraredEndpointCalculation] },
   { claim := .ultravioletEndpointCalculation,
     expectedSteps := [.supplyUltravioletEndpointCalculation] },
   { claim := .interpolationBridge,
     expectedSteps := [.supplyInterpolationBridge] },
   { claim := .completeSolutionBridge,
     expectedSteps := [.supplyCompleteSolutionBridge] },
   { claim := .endpointResult, expectedSteps := endpointDependencySteps },
   { claim := .interpolation,
     expectedSteps := [.establishInterpolation] ++ endpointDependencySteps },
   { claim := .completeSolution,
     expectedSteps := [.interpretCompleteSolution] ++ endpointDependencySteps },
   { claim := .derivativeAnsatz, expectedSteps := [.selectDerivativeAnsatz] },
   { claim := .constantExpansion,
     expectedSteps := [.expandAroundConstantField] },
   { claim := .hessian, expectedSteps := [.calculatePotentialHessian] },
   { claim := .potentialProjectionCalculation,
     expectedSteps := [.supplyPotentialProjectionCalculation] },
   { claim := .potentialFlow, expectedSteps := potentialFlowDependencySteps },
   { claim := .truncationSetup,
     expectedSteps := [.selectUsefulTruncation] },
   { claim := .approximateReductionCalculation,
     expectedSteps := [.supplyApproximateReductionCalculation] },
   { claim := .approximateFlow,
     expectedSteps := approximateFlowDependencySteps },
   { claim := .anomalousExpectation,
     expectedSteps := [.stateZeroAnomalousExpectation] },
   { claim := .priorEvidence, expectedSteps := [.retainPriorEvidence] },
   { claim := .systematicCorrectionBridge,
     expectedSteps := [.supplySystematicCorrectionBridge] },
   { claim := .corrections,
     expectedSteps := systematicCorrectionDependencySteps },
   { claim := .errorControlScope, expectedSteps := [.retainOpenErrorControl] },
   { claim := .truncationAssessment,
     expectedSteps := truncationDependencySteps },
   { claim := .sharperScope, expectedSteps := [.retainSharperZeroModeScope] },
   { claim := .softerScope, expectedSteps := [.retainSofterZeroModeScope] },
   { claim := .naturalChoice, expectedSteps := [.selectNaturalRegulator] },
   { claim := .correspondenceScope,
     expectedSteps := [.retainCorrespondenceScope] },
   { claim := .realization, expectedSteps := [.stateModelRealizationBridge] },
   { claim := .grounding, expectedSteps := [.stateGrounding] },
   { claim := .scopedConclusion,
     expectedSteps := groundedScopedDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .cutoffTerm, expectedStatuses := [.definition] },
   { claim := .generatingFunctional, expectedStatuses := [.definition] },
   { claim := .averageField, expectedStatuses := [.definition] },
   { claim := .connectedPropagator, expectedStatuses := [.definition] },
   { claim := .legendreTransform, expectedStatuses := [.definition] },
   { claim := .inverseIdentity, expectedStatuses := [.paperDerivation] },
   { claim := .scaleDerivative, expectedStatuses := [.paperDerivation] },
   { claim := .exactFlowCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .exactFlowFormula,
     expectedStatuses := [.paperDerivation, .definition] },
   { claim := .exactFlow,
     expectedStatuses := [.paperDerivation, .definition] },
   { claim := .regulatorPositivity,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .infraredCondition, expectedStatuses := [.physicalPrinciple] },
   { claim := .infraredLimit,
     expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple,
       .interpretiveInference] },
   { claim := .ultravioletCondition,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .ultravioletLimit,
     expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple,
       .interpretiveInference] },
   { claim := .ultravioletInitial,
     expectedStatuses := [.paperDerivation] },
   { claim := .shellSupport, expectedStatuses := [.paperDerivation] },
   { claim := .infraredEndpointCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .ultravioletEndpointCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .interpolationBridge,
     expectedStatuses := [.paperDerivation] },
   { claim := .completeSolutionBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .endpointResult,
     expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple,
       .interpretiveInference] },
   { claim := .interpolation,
     expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple,
       .interpretiveInference] },
   { claim := .completeSolution,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .definition, .physicalPrinciple] },
   { claim := .derivativeAnsatz, expectedStatuses := [.definition] },
   { claim := .constantExpansion,
     expectedStatuses := [.paperDerivation] },
   { claim := .hessian, expectedStatuses := [.paperDerivation] },
   { claim := .potentialProjectionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .potentialFlow,
     expectedStatuses := [.paperDerivation, .definition] },
   { claim := .truncationSetup, expectedStatuses := [.paperDerivation] },
   { claim := .approximateReductionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .approximateFlow,
     expectedStatuses := [.paperDerivation, .definition] },
   { claim := .anomalousExpectation,
     expectedStatuses := [.authorExpectation] },
   { claim := .priorEvidence, expectedStatuses := [.importedResult] },
   { claim := .systematicCorrectionBridge,
     expectedStatuses := [.paperDerivation] },
   { claim := .corrections,
     expectedStatuses := [.paperDerivation, .definition] },
   { claim := .errorControlScope, expectedStatuses := [.openObligation] },
   { claim := .truncationAssessment,
     expectedStatuses := [.paperDerivation, .definition, .authorExpectation,
       .importedResult, .openObligation] },
   { claim := .sharperScope, expectedStatuses := [.paperDerivation] },
   { claim := .softerScope, expectedStatuses := [.paperDerivation] },
   { claim := .naturalChoice, expectedStatuses := [.paperDerivation] },
   { claim := .correspondenceScope,
     expectedStatuses := [.openObligation] },
   { claim := .realization, expectedStatuses := [.physicalPrinciple] },
   { claim := .grounding, expectedStatuses := [.physicalPrinciple] },
   { claim := .scopedConclusion,
     expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple,
       .interpretiveInference, .authorExpectation, .importedResult,
       .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .exactFlow, expectedRoutes := [] },
   { route := .endpointInterpolation, expectedRoutes := [.exactFlow] },
   { route := .exactPotentialFlow, expectedRoutes := [.exactFlow] },
   { route := .qualifiedTruncation,
     expectedRoutes := [.exactPotentialFlow] },
   { route := .groundedScopedConclusion,
     expectedRoutes := [.exactFlow, .endpointInterpolation,
       .exactPotentialFlow, .qualifiedTruncation] }]

open Framework.Countermodels
open Filter Topology ActualRegulatorLimits

noncomputable def endpointsWithoutInterpolation : ReducedWetterichRouteReadout :=
  { usefulWithoutControl with interpolatedInfraredActionValue := 0 }

noncomputable def interpolationWithoutEndpoints : ReducedWetterichRouteReadout :=
  { exactWithoutEndpoints with
      effectiveActionValue := 1
      classicalActionValue := 2
      interpolatedInfraredActionValue := 1
      interpolatedUltravioletActionValue := 2 }

noncomputable def approximateWithoutExactFlow : ReducedWetterichRouteReadout :=
  { usefulWithoutControl with exactFlowDerivativeValue := 0 }

inductive BoundaryId where
  | namedExactFlowNotPrintedEquationTwo
  | connectedTraceWithoutInverseNotExactFlow
  | totalizedKernelInverseNotAdmissibleFlow
  | namedShapeNotOriginalExponentialProfile
  | preferredShapeCommutationNotSharperShapeCommutation
  | sharperShapeNoncommutationNotPreferredShapeNoncommutation
  | totalizedZeroMomentumNotPhysicalLimit
  | softerShapeNotUnqualifiedZeroModeFailure
  | inversePropagatorOrderNotRegulatorOrder
  | exactFlowNotRegulatorEndpoints
  | exactFlowNotEndpointInterpolation
  | regulatorEndpointsNotInterpolation
  | endpointInterpolationNotRegulatorEndpoints
  | approximateEquationNotQuantitativeControl
  | approximateEquationNotExactFunctionalFlow
  | completedTechnicalFlowNotPhysicalGrounding
  | exactFlowNotPhysicalGrounding
  | endpointInterpolationNotPhysicalGrounding
  | approximateEquationNotPhysicalGrounding
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .connectedTraceWithoutInverseNotExactFlow =>
      PaperFidelity.Separates
        ExactFlowFormulaReadout.Countermodels.zeroConnectedControl.ConnectedTraceEvolutionEquationAt
        ExactFlowFormulaReadout.Countermodels.zeroConnectedControl.ExactEvolutionEquationAt
  | .totalizedKernelInverseNotAdmissibleFlow =>
      PaperFidelity.Separates
        ExactFlowFormulaReadout.Countermodels.singularHessianControl.FlowTraceIdentityAt
        ExactFlowFormulaReadout.Countermodels.singularHessianControl.ExactEvolutionEquationAt
  | .namedExactFlowNotPrintedEquationTwo =>
      PaperFidelity.Separates
        (ExactFlowFormulaReadout.Countermodels.NamedExactFlowOutputAt
          ExactFlowFormulaReadout.Countermodels.wrongNamedOutput)
        (ExactFlowFormulaReadout.Countermodels.wrongNamedOutput
          |>.ExactEvolutionEquationAt)
  | .namedShapeNotOriginalExponentialProfile =>
      PaperFidelity.Separates
        (RegulatorShapeFormulaReadout.Countermodels.zeroProfileWithNamedRegulatorShape.shapeBetaValueAt
            .preferred = 1 ∧
          RegulatorShapeFormulaReadout.Countermodels.zeroProfileWithNamedRegulatorShape.shapeAValue =
            1 / 2)
        (RegulatorShapeFormulaReadout.Countermodels.zeroProfileWithNamedRegulatorShape
          |>.FormulaDomainAt)
  | .preferredShapeCommutationNotSharperShapeCommutation =>
      PaperFidelity.Separates
        (RegulatorShapeFormulaReadout.Countermodels.originalRegulatorShapeReadout
          |>.PreferredRegulatorCommutationAt)
        (RegulatorShapeFormulaReadout.Countermodels.originalRegulatorShapeReadout.toOrderedRegulatorLimitContext
          |>.NonvacuousOrderCommutationAt
            .sharper .zeroMomentum .infraredScale () ())
  | .sharperShapeNoncommutationNotPreferredShapeNoncommutation =>
      PaperFidelity.Separates
        (RegulatorShapeFormulaReadout.Countermodels.originalRegulatorShapeReadout
          |>.SharperRegulatorNoncommutationAt)
        (RegulatorShapeFormulaReadout.Countermodels.originalRegulatorShapeReadout.toOrderedRegulatorLimitContext
          |>.NoncommutingEstablishedOrdersAt
            .preferred .zeroMomentum .infraredScale () ())
  | .totalizedZeroMomentumNotPhysicalLimit =>
      PaperFidelity.Separates
        (RegulatorShapeFormulaReadout.sourceInverseAveragePropagatorAt 1 (1 / 2) 1 0 = 0 ∧
          Tendsto (RegulatorShapeFormulaReadout.sourceInverseAveragePropagatorAt 1 (1 / 2) 1) positiveZero (nhds 1))
        (Tendsto (RegulatorShapeFormulaReadout.sourceInverseAveragePropagatorAt 1 (1 / 2) 1) positiveZero (nhds 0))
  | .softerShapeNotUnqualifiedZeroModeFailure =>
      PaperFidelity.Separates
        ((∀ scale momentumSquared, 0 < scale -> 0 < momentumSquared ->
            0 < sourceRegulatorAt (1 / 2) singularWavefunction scale momentumSquared) ∧
          (ActualRegulatorLimits.ultravioletRegulatorFamily (1 / 2) singularWavefunction).HasFirstThenSecondLimitAt ⊤ ∧
            Not (∃ normalization, Tendsto singularWavefunction positiveZero (nhds normalization)))
        ((ActualRegulatorLimits.ultravioletRegulatorFamily (1 / 2) singularWavefunction).HasFirstThenSecondLimitAt 0)
  | .inversePropagatorOrderNotRegulatorOrder =>
      PaperFidelity.Separates
        ((ActualRegulatorLimits.inverseFamily 2).NoncommutingLimitsAt ∧
          (∀ scale momentumSquared, 0 < scale -> 0 < momentumSquared ->
            0 < sourceRegulatorAt 2 id scale momentumSquared))
        ((ActualRegulatorLimits.parametricRegulatorFamily 2 (1 / 2) id).NoncommutingLimitsAt)
  | .exactFlowNotRegulatorEndpoints =>
      PaperFidelity.Separates
        (exactFlowEstablished exactWithoutEndpoints)
        (endpointConditionsEstablished exactWithoutEndpoints)
  | .exactFlowNotEndpointInterpolation =>
      PaperFidelity.Separates
        (exactFlowEstablished exactWithoutEndpoints)
        (interpolationEstablished exactWithoutEndpoints)
  | .regulatorEndpointsNotInterpolation =>
      PaperFidelity.Separates
        (endpointConditionsEstablished endpointsWithoutInterpolation)
        (interpolationEstablished endpointsWithoutInterpolation)
  | .endpointInterpolationNotRegulatorEndpoints =>
      PaperFidelity.Separates
        (interpolationEstablished interpolationWithoutEndpoints)
        (endpointConditionsEstablished interpolationWithoutEndpoints)
  | .approximateEquationNotQuantitativeControl =>
      PaperFidelity.Separates
        (approximateEquationEstablished usefulWithoutControl)
        (controlledApproximationEstablished usefulWithoutControl)
  | .approximateEquationNotExactFunctionalFlow =>
      PaperFidelity.Separates
        (approximateEquationEstablished approximateWithoutExactFlow)
        (exactFlowEstablished approximateWithoutExactFlow)
  | .completedTechnicalFlowNotPhysicalGrounding =>
      PaperFidelity.Separates
        (technicalResultEstablished usefulWithoutControl)
        (physicalGroundingEstablished usefulWithoutControl)
  | .exactFlowNotPhysicalGrounding =>
      PaperFidelity.Separates
        (exactFlowEstablished exactWithoutEndpoints)
        (physicalGroundingEstablished exactWithoutEndpoints)
  | .endpointInterpolationNotPhysicalGrounding =>
      PaperFidelity.Separates
        (interpolationEstablished usefulWithoutControl)
        (physicalGroundingEstablished usefulWithoutControl)
  | .approximateEquationNotPhysicalGrounding =>
      PaperFidelity.Separates
        (approximateEquationEstablished usefulWithoutControl)
        (physicalGroundingEstablished usefulWithoutControl)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 120000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | connectedTraceWithoutInverseNotExactFlow =>
      exact ExactFlowFormulaReadout.Countermodels.a_connected_trace_equality_does_not_supply_the_exact_flow
  | totalizedKernelInverseNotAdmissibleFlow =>
      exact ExactFlowFormulaReadout.Countermodels.a_totalized_inverse_trace_identity_does_not_supply_an_admissible_flow
  | namedExactFlowNotPrintedEquationTwo =>
      exact ExactFlowFormulaReadout.Countermodels.named_exact_flow_output_does_not_supply_equation_two
  | namedShapeNotOriginalExponentialProfile =>
      have witness :=
        RegulatorShapeFormulaReadout.Countermodels.named_regulator_shape_does_not_supply_original_exponential_profile
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | preferredShapeCommutationNotSharperShapeCommutation =>
      exact RegulatorShapeFormulaReadout.Countermodels.preferred_shape_commutation_does_not_transfer_to_sharper_shape
  | sharperShapeNoncommutationNotPreferredShapeNoncommutation =>
      exact RegulatorShapeFormulaReadout.Countermodels.sharper_shape_noncommutation_does_not_transfer_to_preferred_shape
  | totalizedZeroMomentumNotPhysicalLimit =>
      have actual := totalized_zero_momentum_values_do_not_replace_physical_limits
      exact ⟨⟨actual.1, actual.2.1⟩, actual.2.2⟩
  | softerShapeNotUnqualifiedZeroModeFailure =>
      have actual := the_softer_zero_mode_warning_needs_its_finite_wavefunction_qualification
      refine ⟨actual, ?_⟩
      intro zero
      have impossible := (ActualRegulatorLimits.ultravioletRegulatorFamily (1 / 2) singularWavefunction).two_realizations_of_one_order_have_the_same_value
        ⊤ 0 actual.2.1 zero
      simp at impossible
  | inversePropagatorOrderNotRegulatorOrder =>
      have actual := inverse_propagator_noncommutation_does_not_supply_regulator_noncommutation
      exact ⟨⟨actual.1, actual.2.1⟩, actual.2.2⟩
  | exactFlowNotRegulatorEndpoints =>
      exact
        ⟨exact_flow_does_not_supply_endpoint_interpolation.1,
          exact_flow_does_not_supply_endpoint_interpolation.2.1⟩
  | exactFlowNotEndpointInterpolation =>
      exact
        ⟨exact_flow_does_not_supply_endpoint_interpolation.1,
          exact_flow_does_not_supply_endpoint_interpolation.2.2⟩
  | regulatorEndpointsNotInterpolation =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        endpointConditionsEstablished,
        interpolationEstablished, endpointsWithoutInterpolation,
        usefulWithoutControl]
  | endpointInterpolationNotRegulatorEndpoints =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        interpolationEstablished,
        endpointConditionsEstablished, interpolationWithoutEndpoints,
        exactWithoutEndpoints]
  | approximateEquationNotQuantitativeControl =>
      exact approximate_equation_does_not_supply_quantitative_control
  | approximateEquationNotExactFunctionalFlow =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        approximateEquationEstablished,
        exactFlowEstablished, approximateWithoutExactFlow,
        usefulWithoutControl]
  | completedTechnicalFlowNotPhysicalGrounding =>
      exact completed_technical_routes_do_not_supply_grounding
  | exactFlowNotPhysicalGrounding =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        exactFlowEstablished,
        physicalGroundingEstablished, exactWithoutEndpoints]
  | endpointInterpolationNotPhysicalGrounding =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        interpolationEstablished,
        physicalGroundingEstablished, usefulWithoutControl]
  | approximateEquationNotPhysicalGrounding =>
      exact
        ⟨approximate_equation_does_not_supply_quantitative_control.1,
          completed_technical_routes_do_not_supply_grounding.2⟩

theorem fidelity_certificate
    {T : WetterichTypes}
    (context : SemanticContext T)
    (technical : context.framework.CompleteTechnicalResult)
    (realization : context.framework.ModelRealizationBridge)
    (grounding : context.framework.TheoryModelGrounding) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  exact context.route_semantic_realization_is_exhaustive
    technical realization grounding route.id

end Fidelity

end PhysicsLogic.Papers.Wetterich1993
