import PhysicsLogic.Papers.JacobiPDEReduction1837.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for JacobiPDEReduction1837

The printed Hamilton-Jacobi equation, arbitrary complete-integral recovery formulas, endpoint-versus-complete families, autonomous and time-dependent scopes, Lambert input, Pfaff reduction, and merely necessary stability conditions remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.JacobiPDEReduction1837

open PhysicsLogic.Logic

namespace Fidelity

open PrincipalEquationFormulaReadout.Countermodels
open CompleteIntegralRecoveryFormulaReadout.Countermodels
open Countermodels

def principalResultDependencySteps : List StepId :=
  [.derivePrincipalResult, .statePrincipalSetup, .calculatePrincipalVariation]

def completeIntegralSetupDependencySteps : List StepId :=
  [.deriveCompleteIntegralSetup, .derivePrincipalResult, .statePrincipalSetup,
   .calculatePrincipalVariation, .stateCompleteIntegralLocalData]

def completeIntegralResultDependencySteps : List StepId :=
  [.deriveCompleteIntegralResult, .deriveCompleteIntegralSetup, .derivePrincipalResult,
   .statePrincipalSetup, .calculatePrincipalVariation, .stateCompleteIntegralLocalData,
   .calculateCompleteIntegralRecovery]

def extensionSetupDependencySteps : List StepId :=
  [.deriveExtensionSetup, .deriveCompleteIntegralResult, .deriveCompleteIntegralSetup,
   .derivePrincipalResult, .statePrincipalSetup, .calculatePrincipalVariation,
   .stateCompleteIntegralLocalData, .calculateCompleteIntegralRecovery, .stateExtensionLocalData]

def extensionResultDependencySteps : List StepId :=
  [.deriveExtensionResult, .deriveExtensionSetup, .deriveCompleteIntegralResult,
   .deriveCompleteIntegralSetup, .derivePrincipalResult, .statePrincipalSetup,
   .calculatePrincipalVariation, .stateCompleteIntegralLocalData,
   .calculateCompleteIntegralRecovery, .stateExtensionLocalData, .calculateExtension]

def autonomousResultDependencySteps : List StepId :=
  [.deriveAutonomousResult, .stateAutonomousSetup, .calculateAutonomousReduction]

def hamiltonScopeSetupDependencySteps : List StepId :=
  [.deriveHamiltonScopeSetup, .deriveAutonomousResult, .stateAutonomousSetup,
   .calculateAutonomousReduction, .stateHamiltonScopeLocalData]

def hamiltonScopeResultDependencySteps : List StepId :=
  [.deriveHamiltonScopeResult, .deriveHamiltonScopeSetup, .deriveAutonomousResult,
   .stateAutonomousSetup, .calculateAutonomousReduction, .stateHamiltonScopeLocalData,
   .calculateHamiltonScope]

def homogeneousSetupDependencySteps : List StepId :=
  [.deriveHomogeneousSetup, .deriveAutonomousResult, .stateAutonomousSetup,
   .calculateAutonomousReduction, .stateHomogeneousLocalData]

def homogeneousResultDependencySteps : List StepId :=
  [.deriveHomogeneousResult, .deriveHomogeneousSetup, .deriveAutonomousResult,
   .stateAutonomousSetup, .calculateAutonomousReduction, .stateHomogeneousLocalData,
   .calculateHomogeneousConsequences]

def keplerSetupDependencySteps : List StepId :=
  [.deriveKeplerSetup, .deriveAutonomousResult, .stateAutonomousSetup,
   .calculateAutonomousReduction, .stateKeplerLocalData]

def keplerResultDependencySteps : List StepId :=
  [.deriveKeplerResult, .deriveKeplerSetup, .deriveAutonomousResult, .stateAutonomousSetup,
   .calculateAutonomousReduction, .stateKeplerLocalData, .calculateKeplerFunction]

def generalPdeResultDependencySteps : List StepId :=
  [.deriveGeneralPdeResult, .stateGeneralPdeSetup, .calculateGeneralCharacteristics]

def converseSetupDependencySteps : List StepId :=
  [.deriveConverseSetup, .deriveGeneralPdeResult, .stateGeneralPdeSetup,
   .calculateGeneralCharacteristics, .stateConverseLocalData]

def converseResultDependencySteps : List StepId :=
  [.deriveConverseResult, .deriveConverseSetup, .deriveGeneralPdeResult, .stateGeneralPdeSetup,
   .calculateGeneralCharacteristics, .stateConverseLocalData, .calculateConverse]

def pfaffSetupDependencySteps : List StepId :=
  [.derivePfaffSetup, .deriveGeneralPdeResult, .stateGeneralPdeSetup,
   .calculateGeneralCharacteristics, .statePfaffLocalData]

def pfaffResultDependencySteps : List StepId :=
  [.derivePfaffResult, .derivePfaffSetup, .deriveGeneralPdeResult, .stateGeneralPdeSetup,
   .calculateGeneralCharacteristics, .statePfaffLocalData, .calculatePfaffComparison]

def completePaperResultDependencySteps : List StepId :=
  [.assembleCompletePaper, .derivePrincipalResult, .statePrincipalSetup,
   .calculatePrincipalVariation, .deriveCompleteIntegralResult, .deriveCompleteIntegralSetup,
   .stateCompleteIntegralLocalData, .calculateCompleteIntegralRecovery, .deriveExtensionResult,
   .deriveExtensionSetup, .stateExtensionLocalData, .calculateExtension,
   .deriveAutonomousResult, .stateAutonomousSetup, .calculateAutonomousReduction,
   .deriveHamiltonScopeResult, .deriveHamiltonScopeSetup, .stateHamiltonScopeLocalData,
   .calculateHamiltonScope, .deriveHomogeneousResult, .deriveHomogeneousSetup,
   .stateHomogeneousLocalData, .calculateHomogeneousConsequences, .deriveKeplerResult,
   .deriveKeplerSetup, .stateKeplerLocalData, .calculateKeplerFunction, .deriveGeneralPdeResult,
   .stateGeneralPdeSetup, .calculateGeneralCharacteristics, .deriveConverseResult,
   .deriveConverseSetup, .stateConverseLocalData, .calculateConverse, .derivePfaffResult,
   .derivePfaffSetup, .statePfaffLocalData, .calculatePfaffComparison]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .principalSetup, expectedSteps := [.statePrincipalSetup] },
   { claim := .principalCalculation, expectedSteps := [.calculatePrincipalVariation] },
   { claim := .principalResult, expectedSteps := principalResultDependencySteps },
   { claim := .completeIntegralLocalData, expectedSteps := [.stateCompleteIntegralLocalData] },
   { claim := .completeIntegralSetup, expectedSteps := completeIntegralSetupDependencySteps },
   { claim := .completeIntegralCalculation, expectedSteps := [.calculateCompleteIntegralRecovery] },
   { claim := .completeIntegralResult, expectedSteps := completeIntegralResultDependencySteps },
   { claim := .extensionLocalData, expectedSteps := [.stateExtensionLocalData] },
   { claim := .extensionSetup, expectedSteps := extensionSetupDependencySteps },
   { claim := .extensionCalculation, expectedSteps := [.calculateExtension] },
   { claim := .extensionResult, expectedSteps := extensionResultDependencySteps },
   { claim := .autonomousSetup, expectedSteps := [.stateAutonomousSetup] },
   { claim := .autonomousCalculation, expectedSteps := [.calculateAutonomousReduction] },
   { claim := .autonomousResult, expectedSteps := autonomousResultDependencySteps },
   { claim := .hamiltonScopeLocalData, expectedSteps := [.stateHamiltonScopeLocalData] },
   { claim := .hamiltonScopeSetup, expectedSteps := hamiltonScopeSetupDependencySteps },
   { claim := .hamiltonScopeCalculation, expectedSteps := [.calculateHamiltonScope] },
   { claim := .hamiltonScopeResult, expectedSteps := hamiltonScopeResultDependencySteps },
   { claim := .homogeneousLocalData, expectedSteps := [.stateHomogeneousLocalData] },
   { claim := .homogeneousSetup, expectedSteps := homogeneousSetupDependencySteps },
   { claim := .homogeneousCalculation, expectedSteps := [.calculateHomogeneousConsequences] },
   { claim := .homogeneousResult, expectedSteps := homogeneousResultDependencySteps },
   { claim := .keplerLocalData, expectedSteps := [.stateKeplerLocalData] },
   { claim := .keplerSetup, expectedSteps := keplerSetupDependencySteps },
   { claim := .keplerCalculation, expectedSteps := [.calculateKeplerFunction] },
   { claim := .keplerResult, expectedSteps := keplerResultDependencySteps },
   { claim := .generalPdeSetup, expectedSteps := [.stateGeneralPdeSetup] },
   { claim := .generalPdeCalculation, expectedSteps := [.calculateGeneralCharacteristics] },
   { claim := .generalPdeResult, expectedSteps := generalPdeResultDependencySteps },
   { claim := .converseLocalData, expectedSteps := [.stateConverseLocalData] },
   { claim := .converseSetup, expectedSteps := converseSetupDependencySteps },
   { claim := .converseCalculation, expectedSteps := [.calculateConverse] },
   { claim := .converseResult, expectedSteps := converseResultDependencySteps },
   { claim := .pfaffLocalData, expectedSteps := [.statePfaffLocalData] },
   { claim := .pfaffSetup, expectedSteps := pfaffSetupDependencySteps },
   { claim := .pfaffCalculation, expectedSteps := [.calculatePfaffComparison] },
   { claim := .pfaffResult, expectedSteps := pfaffResultDependencySteps },
   { claim := .completePaperResult, expectedSteps := completePaperResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .principalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .principalCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .principalResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .completeIntegralLocalData,
     expectedStatuses := [.definition] },
   { claim := .completeIntegralSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .completeIntegralCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .completeIntegralResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .extensionLocalData,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .extensionSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .extensionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .extensionResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .autonomousSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .autonomousCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .autonomousResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .hamiltonScopeLocalData,
     expectedStatuses := [.definition] },
   { claim := .hamiltonScopeSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .hamiltonScopeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .hamiltonScopeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .homogeneousLocalData,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .homogeneousSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .homogeneousCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .homogeneousResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .keplerLocalData,
     expectedStatuses := [.importedResult] },
   { claim := .keplerSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .importedResult] },
   { claim := .keplerCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .keplerResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .importedResult] },
   { claim := .generalPdeSetup,
     expectedStatuses := [.definition] },
   { claim := .generalPdeCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .generalPdeResult,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .converseLocalData,
     expectedStatuses := [.definition] },
   { claim := .converseSetup,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .converseCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .converseResult,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .pfaffLocalData,
     expectedStatuses := [.definition] },
   { claim := .pfaffSetup,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .pfaffCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .pfaffResult,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .completePaperResult,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .deferredCalculation, .definition, .importedResult] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .principalEquation, expectedRoutes := [] },
   { route := .completeIntegralRecovery, expectedRoutes := [.principalEquation] },
   { route := .constraintAndTimeExtension, expectedRoutes := [.completeIntegralRecovery] },
   { route := .autonomousReduction, expectedRoutes := [] },
   { route := .hamiltonScopeAssessment, expectedRoutes := [.autonomousReduction] },
   { route := .homogeneousStability, expectedRoutes := [.autonomousReduction] },
   { route := .keplerExample, expectedRoutes := [.autonomousReduction] },
   { route := .generalPdeReduction, expectedRoutes := [] },
   { route := .characteristicConverse, expectedRoutes := [.generalPdeReduction] },
   { route := .pfaffComparison, expectedRoutes := [.generalPdeReduction] },
   { route := .completePaper, expectedRoutes := [.principalEquation, .completeIntegralRecovery, .constraintAndTimeExtension, .autonomousReduction, .hamiltonScopeAssessment, .homogeneousStability, .keplerExample, .generalPdeReduction, .characteristicConverse, .pfaffComparison] }]

inductive BoundaryId where
  | namedPrincipalEquationNotPrintedHamiltonJacobiFormula
  | namedRecoveryNotPrintedDerivativeEquations
  | pdeSolutionNotCompleteParameterFamily
  | endpointPrincipalNotArbitraryCompleteIntegral
  | momentumReadoutNotCompleteTrajectoryFamily
  | timeDependentReconstructionNotConservedEnergy
  | sufficientSecondEndpointNotRequired
  | onePDESystemNotOneGeneralPfaffSystem
  | necessaryStationarityNotStableMinimum
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedPrincipalEquationNotPrintedHamiltonJacobiFormula =>
      PaperFidelity.Separates
        (NamedPrincipalEquationOutputAt wrongNamedPrincipalEquationReadout)
        (wrongNamedPrincipalEquationReadout.SourceFormulaAt)
  | .namedRecoveryNotPrintedDerivativeEquations =>
      PaperFidelity.Separates
        (NamedCompleteIntegralRecoveryOutputAt wrongNamedRecoveryReadout)
        (wrongNamedRecoveryReadout.SourceFormulaAt)
  | .pdeSolutionNotCompleteParameterFamily =>
      PaperFidelity.Separates
        (pdeSolutionWithoutCompleteParameterFamily.HasHamiltonJacobiSolution)
        (pdeSolutionWithoutCompleteParameterFamily.HasCompleteIntegral)
  | .endpointPrincipalNotArbitraryCompleteIntegral =>
      PaperFidelity.Separates
        (endpointPrincipalWithoutCompleteParameterFamily.HasEndpointPrincipalFunction)
        (endpointPrincipalWithoutCompleteParameterFamily.HasArbitraryCompleteIntegral)
  | .momentumReadoutNotCompleteTrajectoryFamily =>
      PaperFidelity.Separates
        (momentumReadoutWithoutTrajectoryFamily.HasMomentumReadout)
        (momentumReadoutWithoutTrajectoryFamily.HasCompleteTrajectoryFamily)
  | .timeDependentReconstructionNotConservedEnergy =>
      PaperFidelity.Separates
        (timeDependentReconstructionWithEnergyDrift.HasTimeDependentReconstruction)
        (timeDependentReconstructionWithEnergyDrift.HasConservedEnergy)
  | .sufficientSecondEndpointNotRequired =>
      PaperFidelity.Separates
        (sufficientSecondEndpointWithAlternativeRecovery.HasSufficientSecondEndpointEquation)
        (sufficientSecondEndpointWithAlternativeRecovery.RequiresSecondEndpointEquation)
  | .onePDESystemNotOneGeneralPfaffSystem =>
      PaperFidelity.Separates
        (singlePDEWithMultiplePfaffSystems.HasSinglePDECharacteristicSystem)
        (singlePDEWithMultiplePfaffSystems.HasSingleGeneralPfaffSystem)
  | .necessaryStationarityNotStableMinimum =>
      PaperFidelity.Separates
        (stationaryPointWithNegativeSecondVariation.HasNecessaryStationarity)
        (stationaryPointWithNegativeSecondVariation.HasSufficientStableMinimum)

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
  | namedPrincipalEquationNotPrintedHamiltonJacobiFormula =>
      exact named_principal_equation_does_not_supply_printed_hamilton_jacobi_formula
  | namedRecoveryNotPrintedDerivativeEquations =>
      exact named_recovery_does_not_supply_printed_derivative_equations
  | pdeSolutionNotCompleteParameterFamily =>
      exact a_pde_solution_need_not_be_a_complete_integral
  | endpointPrincipalNotArbitraryCompleteIntegral =>
      exact endpoint_principal_function_does_not_supply_an_arbitrary_complete_integral
  | momentumReadoutNotCompleteTrajectoryFamily =>
      exact momentum_readout_does_not_select_a_complete_trajectory_family
  | timeDependentReconstructionNotConservedEnergy =>
      exact time_dependent_principal_reconstruction_does_not_require_conserved_energy
  | sufficientSecondEndpointNotRequired =>
      exact a_sufficient_second_endpoint_equation_need_not_be_required
  | onePDESystemNotOneGeneralPfaffSystem =>
      exact one_system_for_first_order_pdes_does_not_collapse_general_pfaff_reduction
  | necessaryStationarityNotStableMinimum =>
      exact necessary_stability_conditions_do_not_establish_stability

theorem fidelity_certificate
    {T : JacobiTypes}
    (context : SemanticContext T)
    (principalEquation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .principalEquation)
    (completeIntegralRecovery : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeIntegralRecovery)
    (constraintAndTimeExtension : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .constraintAndTimeExtension)
    (autonomousReduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .autonomousReduction)
    (hamiltonScopeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hamiltonScopeAssessment)
    (homogeneousStability : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .homogeneousStability)
    (keplerExample : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .keplerExample)
    (generalPdeReduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalPdeReduction)
    (characteristicConverse : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .characteristicConverse)
    (pfaffComparison : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pfaffComparison)
    (completePaper : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | principalEquation => exact principalEquation
  | completeIntegralRecovery => exact completeIntegralRecovery
  | constraintAndTimeExtension => exact constraintAndTimeExtension
  | autonomousReduction => exact autonomousReduction
  | hamiltonScopeAssessment => exact hamiltonScopeAssessment
  | homogeneousStability => exact homogeneousStability
  | keplerExample => exact keplerExample
  | generalPdeReduction => exact generalPdeReduction
  | characteristicConverse => exact characteristicConverse
  | pfaffComparison => exact pfaffComparison
  | completePaper => exact completePaper

end Fidelity

end PhysicsLogic.Papers.JacobiPDEReduction1837

