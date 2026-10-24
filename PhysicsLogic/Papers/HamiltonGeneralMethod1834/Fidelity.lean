import PhysicsLogic.Papers.HamiltonGeneralMethod1834.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Hamilton 1834

Hamilton's varying-action method, signed endpoint derivatives, complete
integral, many-body reductions, and controlled perturbative truncation remain
distinct logical claims rather than interchangeable labels.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HamiltonGeneralMethod1834

open PhysicsLogic.Logic

namespace Fidelity

def varyingActionDependencySteps : List StepId :=
  [.deriveVaryingAction, .stateGeneralSetup,
    .stateStationaryActionComparison, .supplyVaryingActionCalculation]

def recoveryDependencySteps : List StepId :=
  [.deriveCompleteRecovery, .deriveEndpointDerivatives,
    .deriveVaryingAction, .stateGeneralSetup,
    .stateStationaryActionComparison, .supplyVaryingActionCalculation,
    .supplyEndpointDerivativeCalculation, .stateRecoverySetup,
    .supplyCompleteRecoveryCalculation]

def perturbationDependencySteps : List StepId :=
  [.derivePerturbationResult, .deriveVaryingAction, .stateGeneralSetup,
    .stateStationaryActionComparison, .supplyVaryingActionCalculation,
    .deriveMultipleGeometryResult, .deriveTernaryResult,
    .deriveRelativeResult, .stateRelativeSetup,
    .supplyRelativeReductionCalculation, .stateTernarySetup,
    .supplyTernaryCharacteristicCalculation, .stateMultipleGeometrySetup,
    .supplyMultipleGeometryCalculation, .statePerturbationSetup,
    .supplyExactCorrectionCalculation, .retainRelativeCorrectionSourceFormula,
    .supplyFirstOrderPerturbationCalculation]

def completePaperDependencySteps : List StepId :=
  [.assembleCompletePaper, .deriveVaryingAction, .stateGeneralSetup,
    .stateStationaryActionComparison, .supplyVaryingActionCalculation,
    .deriveEndpointDerivatives, .supplyEndpointDerivativeCalculation,
    .deriveCompleteRecovery, .stateRecoverySetup,
    .supplyCompleteRecoveryCalculation, .deriveEquationResult,
    .stateEquationSetup, .supplyCharacteristicEquationCalculation,
    .stateMethodApplicabilityScope, .deriveRelativeResult,
    .stateRelativeSetup, .supplyRelativeReductionCalculation,
    .deriveTernaryResult, .stateTernarySetup,
    .supplyTernaryCharacteristicCalculation,
    .deriveMultipleGeometryResult, .stateMultipleGeometrySetup,
    .supplyMultipleGeometryCalculation, .deriveBinaryResult,
    .stateBinarySetup, .supplyBinaryReductionCalculation,
    .deriveKeplerResult, .stateKeplerSetup,
    .supplyKeplerSpecializationCalculation, .derivePerturbationResult,
    .statePerturbationSetup, .supplyExactCorrectionCalculation,
    .retainRelativeCorrectionSourceFormula,
    .supplyFirstOrderPerturbationCalculation, .derivePrincipalResult,
    .statePrincipalSetup, .supplyPrincipalFunctionCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .varyingActionResult,
     expectedSteps := varyingActionDependencySteps },
   { claim := .recoveryResult,
     expectedSteps := recoveryDependencySteps },
   { claim := .perturbationResult,
     expectedSteps := perturbationDependencySteps },
   { claim := .completePaperResult,
     expectedSteps := completePaperDependencySteps },
   { claim := .relativeResult,
     expectedSteps :=
       [.deriveRelativeResult, .deriveVaryingAction, .stateGeneralSetup,
        .stateStationaryActionComparison, .supplyVaryingActionCalculation,
        .stateRelativeSetup, .supplyRelativeReductionCalculation] },
   { claim := .principalResult,
     expectedSteps :=
       [.derivePrincipalResult, .deriveVaryingAction, .stateGeneralSetup,
        .stateStationaryActionComparison, .supplyVaryingActionCalculation,
        .statePrincipalSetup, .supplyPrincipalFunctionCalculation] },
   { claim := .binaryResult,
     expectedSteps :=
       [.deriveBinaryResult, .deriveRelativeResult, .deriveVaryingAction,
        .stateGeneralSetup, .stateStationaryActionComparison,
        .supplyVaryingActionCalculation, .stateRelativeSetup,
        .supplyRelativeReductionCalculation, .stateBinarySetup,
        .supplyBinaryReductionCalculation] },
   { claim := .equationResult,
     expectedSteps :=
       [.deriveEquationResult, .deriveEndpointDerivatives, .deriveVaryingAction,
        .stateGeneralSetup, .stateStationaryActionComparison,
        .supplyVaryingActionCalculation, .supplyEndpointDerivativeCalculation,
        .stateEquationSetup, .supplyCharacteristicEquationCalculation] },
   { claim := .keplerResult,
     expectedSteps :=
       [.deriveKeplerResult, .deriveBinaryResult, .deriveRelativeResult,
        .deriveVaryingAction, .stateGeneralSetup, .stateStationaryActionComparison,
        .supplyVaryingActionCalculation, .stateRelativeSetup,
        .supplyRelativeReductionCalculation, .stateBinarySetup,
        .supplyBinaryReductionCalculation, .stateKeplerSetup,
        .supplyKeplerSpecializationCalculation] },
   { claim := .multipleGeometryResult,
     expectedSteps :=
       [.deriveMultipleGeometryResult, .deriveTernaryResult, .deriveVaryingAction,
        .stateGeneralSetup, .stateStationaryActionComparison,
        .supplyVaryingActionCalculation, .deriveRelativeResult, .stateRelativeSetup,
        .supplyRelativeReductionCalculation, .stateTernarySetup,
        .supplyTernaryCharacteristicCalculation, .stateMultipleGeometrySetup,
        .supplyMultipleGeometryCalculation] },
   { claim := .ternaryResult,
     expectedSteps :=
       [.deriveTernaryResult, .deriveVaryingAction, .stateGeneralSetup,
        .stateStationaryActionComparison, .supplyVaryingActionCalculation,
        .deriveRelativeResult, .stateRelativeSetup, .supplyRelativeReductionCalculation,
        .stateTernarySetup, .supplyTernaryCharacteristicCalculation] },
   { claim := .endpointDerivativeResult,
     expectedSteps :=
       [.deriveEndpointDerivatives, .deriveVaryingAction, .stateGeneralSetup,
        .stateStationaryActionComparison, .supplyVaryingActionCalculation,
        .supplyEndpointDerivativeCalculation] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .varyingActionResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .recoveryResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation,
         .definition] },
   { claim := .perturbationResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation,
         .definition, .controlledApproximation] },
   { claim := .completePaperResult,
     expectedStatuses :=
       [.logicalRule, .paperDerivation, .physicalPrinciple,
         .deferredCalculation, .definition, .controlledApproximation,
         .openObligation] },
   { claim := .relativeResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .principalResult,
     expectedStatuses :=
       [.openObligation, .paperDerivation, .physicalPrinciple, .deferredCalculation,
        .definition] },
   { claim := .binaryResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .equationResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .keplerResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .multipleGeometryResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .ternaryResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .endpointDerivativeResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .varyingAction, expectedRoutes := [] },
   { route := .endpointDerivatives, expectedRoutes := [.varyingAction] },
   { route := .characteristicRecovery,
     expectedRoutes := [.endpointDerivatives] },
   { route := .characteristicEquations,
     expectedRoutes := [.endpointDerivatives] },
   { route := .methodApplicabilityScope, expectedRoutes := [] },
   { route := .relativeReduction, expectedRoutes := [.varyingAction] },
   { route := .ternaryCharacteristicRecovery,
     expectedRoutes := [.varyingAction, .relativeReduction] },
   { route := .multipleSystemGeometry,
     expectedRoutes := [.ternaryCharacteristicRecovery] },
   { route := .binaryMotion, expectedRoutes := [.relativeReduction] },
   { route := .keplerSpecialization, expectedRoutes := [.binaryMotion] },
   { route := .perturbationScheme,
     expectedRoutes := [.varyingAction, .multipleSystemGeometry] },
   { route := .principalFunction, expectedRoutes := [.varyingAction] },
   { route := .completePaper,
     expectedRoutes :=
       [.varyingAction, .endpointDerivatives, .characteristicRecovery,
         .characteristicEquations, .methodApplicabilityScope,
         .relativeReduction, .ternaryCharacteristicRecovery,
         .multipleSystemGeometry, .binaryMotion, .keplerSpecialization,
         .perturbationScheme, .principalFunction] }]

inductive BoundaryId where
  | stationaryActionNotVaryingAction
  | varyingActionNotMethodApplicability
  | signedDerivativesNotCompleteRecovery
  | finalDerivativeNotInitialDerivative
  | namedCharacteristicEquationsNotPrintedPair
  | characteristicEquationNotCompleteIntegral
  | exactCorrectionNotExactFirstOrderTruncation
  | binaryQuadratureNotGeneralManyBodySolution
deriving DecidableEq, Repr

open HamiltonFramework

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .stationaryActionNotVaryingAction =>
      PaperFidelity.Separates
        (Countermodels.ReducedHamiltonMethodReadout.HasStationaryActionAt
          Countermodels.stationaryActionWithoutVaryingAction)
        (Countermodels.ReducedHamiltonMethodReadout.HasVaryingActionAt
          Countermodels.stationaryActionWithoutVaryingAction)
  | .varyingActionNotMethodApplicability =>
      PaperFidelity.Separates
        (Countermodels.ReducedHamiltonMethodReadout.HasVaryingActionAt
          Countermodels.varyingActionWithoutLivingForce)
        (Countermodels.ReducedHamiltonMethodReadout.HasMethodApplicabilityAt
          Countermodels.varyingActionWithoutLivingForce)
  | .signedDerivativesNotCompleteRecovery =>
      PaperFidelity.Separates
        (Countermodels.ReducedHamiltonMethodReadout.HasSignedEndpointDerivativesAt
          Countermodels.endpointDerivativesWithoutMotionRecovery)
        (Countermodels.ReducedHamiltonMethodReadout.HasCompleteMotionRecoveryAt
          Countermodels.endpointDerivativesWithoutMotionRecovery)
  | .finalDerivativeNotInitialDerivative =>
      PaperFidelity.Separates
        (Countermodels.ReducedHamiltonMethodReadout.HasPositiveFinalDerivativeAt
          Countermodels.finalDerivativeWithoutInitialDerivative)
        (Countermodels.ReducedHamiltonMethodReadout.HasNegativeInitialDerivativeAt
          Countermodels.finalDerivativeWithoutInitialDerivative)
  | .namedCharacteristicEquationsNotPrintedPair =>
      PaperFidelity.Separates
        (Countermodels.hasNamedCharacteristicEquations
          Countermodels.wrongEquationsFAndGModel)
        (Countermodels.retainsEquationsFAndG
          Countermodels.wrongEquationsFAndGModel)
  | .characteristicEquationNotCompleteIntegral =>
      PaperFidelity.Separates
        (Countermodels.ReducedHamiltonMethodReadout.HasCharacteristicEquationAt
          Countermodels.characteristicEquationWithoutCompleteIntegral)
        (Countermodels.ReducedHamiltonMethodReadout.HasCompleteIntegralAt
          Countermodels.characteristicEquationWithoutCompleteIntegral)
  | .exactCorrectionNotExactFirstOrderTruncation =>
      PaperFidelity.Separates
        (RelativeCorrectionFormulaReadout.ExactCorrectionRemainderAt
          RelativeCorrectionFormulaReadout.Countermodels.nonzeroHigherOrderRemainder)
        (RelativeCorrectionFormulaReadout.FirstOrderIsExactAt
          RelativeCorrectionFormulaReadout.Countermodels.nonzeroHigherOrderRemainder)
  | .binaryQuadratureNotGeneralManyBodySolution =>
      PaperFidelity.Separates
        (Countermodels.ReducedHamiltonMethodReadout.HasBinaryQuadratureAt
          Countermodels.completeReducedHamiltonMethodReadout)
        (Countermodels.ReducedHamiltonMethodReadout.HasGeneralManyBodyResultAt
          Countermodels.completeReducedHamiltonMethodReadout)

set_option maxRecDepth 100000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | stationaryActionNotVaryingAction =>
      exact Countermodels.stationary_action_does_not_supply_varying_action
  | varyingActionNotMethodApplicability =>
      obtain ⟨varying, _notConserved, notApplicable⟩ :=
        Countermodels.varying_action_without_living_force_does_not_supply_method_applicability
      exact ⟨varying, notApplicable⟩
  | signedDerivativesNotCompleteRecovery =>
      exact
        Countermodels.signed_endpoint_derivatives_do_not_supply_complete_motion_recovery
  | finalDerivativeNotInitialDerivative =>
      exact
        Countermodels.positive_final_derivative_does_not_supply_negative_initial_derivative
  | namedCharacteristicEquationsNotPrintedPair =>
      exact
        Countermodels.named_characteristic_equations_do_not_supply_equations_F_and_G
  | characteristicEquationNotCompleteIntegral =>
      exact
        Countermodels.satisfying_a_characteristic_equation_does_not_supply_a_complete_integral
  | exactCorrectionNotExactFirstOrderTruncation =>
      exact
        Countermodels.exact_correction_identity_does_not_justify_first_order_truncation
  | binaryQuadratureNotGeneralManyBodySolution =>
      exact
        Countermodels.a_binary_quadrature_does_not_solve_the_general_many_body_problem

theorem fidelity_certificate
    {T : HamiltonTypes}
    (context : SemanticContext T)
    (varying : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .varyingAction)
    (endpoints : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .endpointDerivatives)
    (recovery : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .characteristicRecovery)
    (equations : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .characteristicEquations)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .methodApplicabilityScope)
    (relative : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativeReduction)
    (ternary : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ternaryCharacteristicRecovery)
    (geometry : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .multipleSystemGeometry)
    (binary : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .binaryMotion)
    (kepler : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .keplerSpecialization)
    (perturbation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .perturbationScheme)
    (principal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .principalFunction)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | varyingAction => exact varying
  | endpointDerivatives => exact endpoints
  | characteristicRecovery => exact recovery
  | characteristicEquations => exact equations
  | methodApplicabilityScope => exact scope
  | relativeReduction => exact relative
  | ternaryCharacteristicRecovery => exact ternary
  | multipleSystemGeometry => exact geometry
  | binaryMotion => exact binary
  | keplerSpecialization => exact kepler
  | perturbationScheme => exact perturbation
  | principalFunction => exact principal
  | completePaper => exact complete

end Fidelity

end PhysicsLogic.Papers.HamiltonGeneralMethod1834
