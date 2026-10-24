import PhysicsLogic.Papers.Zerilli1970.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Zerilli1970

Inherited Schwarzschild parity data, corrected even equations, consistency checks, transformation calculation, printed master potential, source-free application scope, and absent stability claims remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Zerilli1970

open PhysicsLogic.Logic

namespace Fidelity

open Framework.Countermodels

def inheritedResultDependencySteps : List StepId :=
  [.establishInheritedSetup, .stateInheritedSetup]

def correctedResultDependencySteps : List StepId :=
  [.establishCorrectedSystem, .establishInheritedSetup, .stateInheritedSetup,
   .stateCorrectedSetup, .calculateCorrectedSystem]

def transformationResultDependencySteps : List StepId :=
  [.establishTransformation, .establishCorrectedSystem, .establishInheritedSetup,
   .stateInheritedSetup, .stateCorrectedSetup, .calculateCorrectedSystem,
   .stateTransformationSetup, .solveTransformation]

def masterFormulaDependencySteps : List StepId :=
  [.retainPrintedEvenMasterEquations, .establishTransformation,
   .establishCorrectedSystem, .establishInheritedSetup, .stateInheritedSetup,
   .stateCorrectedSetup, .calculateCorrectedSystem, .stateTransformationSetup,
   .solveTransformation, .stateMasterSetup, .calculateEvenMasterEquation]

def masterResultDependencySteps : List StepId :=
  [.establishMasterReduction, .establishTransformation, .establishCorrectedSystem,
   .establishInheritedSetup, .stateInheritedSetup, .stateCorrectedSetup,
   .calculateCorrectedSystem, .stateTransformationSetup, .solveTransformation,
   .stateMasterSetup, .calculateEvenMasterEquation, .retainPrintedEvenMasterEquations]

def applicationResultDependencySteps : List StepId :=
  [.establishApplicationScope, .establishMasterReduction, .establishTransformation,
   .establishCorrectedSystem, .establishInheritedSetup, .stateInheritedSetup,
   .stateCorrectedSetup, .calculateCorrectedSystem, .stateTransformationSetup,
   .solveTransformation, .stateMasterSetup, .calculateEvenMasterEquation,
   .retainPrintedEvenMasterEquations, .stateApplicationSetup,
   .stateApplicationExpectation, .retainScopeLimitation]

def completeResultDependencySteps : List StepId :=
  [.combineCompleteResult, .establishInheritedSetup, .stateInheritedSetup,
   .establishCorrectedSystem, .stateCorrectedSetup, .calculateCorrectedSystem,
   .establishTransformation, .stateTransformationSetup, .solveTransformation,
   .establishMasterReduction, .stateMasterSetup, .calculateEvenMasterEquation,
   .retainPrintedEvenMasterEquations, .establishApplicationScope,
   .stateApplicationSetup, .stateApplicationExpectation, .retainScopeLimitation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .inheritedSetup, expectedSteps := [.stateInheritedSetup] },
   { claim := .inheritedResult, expectedSteps := inheritedResultDependencySteps },
   { claim := .correctedSetup, expectedSteps := [.stateCorrectedSetup] },
   { claim := .correctedCalculation, expectedSteps := [.calculateCorrectedSystem] },
   { claim := .correctedResult, expectedSteps := correctedResultDependencySteps },
   { claim := .transformationSetup, expectedSteps := [.stateTransformationSetup] },
   { claim := .transformationCalculation, expectedSteps := [.solveTransformation] },
   { claim := .transformationResult, expectedSteps := transformationResultDependencySteps },
   { claim := .masterSetup, expectedSteps := [.stateMasterSetup] },
   { claim := .masterCalculation, expectedSteps := [.calculateEvenMasterEquation] },
   { claim := .masterFormula, expectedSteps := masterFormulaDependencySteps },
   { claim := .masterResult, expectedSteps := masterResultDependencySteps },
   { claim := .applicationSetup, expectedSteps := [.stateApplicationSetup] },
   { claim := .applicationExpectation, expectedSteps := [.stateApplicationExpectation] },
   { claim := .scopeLimitation, expectedSteps := [.retainScopeLimitation] },
   { claim := .applicationResult, expectedSteps := applicationResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .inheritedSetup,
     expectedStatuses := [.importedResult] },
   { claim := .inheritedResult,
     expectedStatuses := [.logicalRule, .importedResult] },
   { claim := .correctedSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .correctedCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .correctedResult,
     expectedStatuses := [.paperDerivation, .logicalRule, .importedResult, .physicalPrinciple] },
   { claim := .transformationSetup,
     expectedStatuses := [.logicalRule] },
   { claim := .transformationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .transformationResult,
     expectedStatuses := [.paperDerivation, .logicalRule, .importedResult, .physicalPrinciple] },
   { claim := .masterSetup,
     expectedStatuses := [.logicalRule] },
   { claim := .masterCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .masterFormula,
     expectedStatuses := [.paperDerivation, .logicalRule, .importedResult, .physicalPrinciple] },
   { claim := .masterResult,
     expectedStatuses := [.paperDerivation, .logicalRule, .importedResult, .physicalPrinciple] },
   { claim := .applicationSetup,
     expectedStatuses := [.logicalRule] },
   { claim := .applicationExpectation,
     expectedStatuses := [.authorExpectation] },
   { claim := .scopeLimitation,
     expectedStatuses := [.openObligation] },
   { claim := .applicationResult,
     expectedStatuses := [.logicalRule, .paperDerivation, .importedResult, .physicalPrinciple, .authorExpectation, .openObligation] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .importedResult, .paperDerivation, .physicalPrinciple, .authorExpectation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .inheritedParitySetup, expectedRoutes := [] },
   { route := .correctedEvenSystem, expectedRoutes := [.inheritedParitySetup] },
   { route := .transformationConstruction, expectedRoutes := [.correctedEvenSystem] },
   { route := .evenMasterReduction, expectedRoutes := [.transformationConstruction] },
   { route := .applicationScope, expectedRoutes := [.evenMasterReduction] },
   { route := .completeAssessment, expectedRoutes := [.inheritedParitySetup, .correctedEvenSystem, .transformationConstruction, .evenMasterReduction, .applicationScope] }]

inductive BoundaryId where
  | correctedEquationsNotConsistencyIdentity
  | coupledSystemNotMasterTransformation
  | namedMasterEquationNotPrintedFormula
  | printedPotentialNotBoundaryExclusion
  | masterReductionNotGrowingModeExclusion
  | homogeneousMasterNotSourcedSolution
  | technicalReductionNotTheoryWorldGrounding
  | groundingNotMasterReduction
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .correctedEquationsNotConsistencyIdentity =>
      PaperFidelity.Separates
        (HasCorrectedEvenEquationsAt correctedEquationsWithoutIdentity)
        (HasConsistentAlgebraicIdentityAt correctedEquationsWithoutIdentity)
  | .coupledSystemNotMasterTransformation =>
      PaperFidelity.Separates
        (HasCoupledEvenSystemAt coupledSystemWithoutMasterTransformation)
        (HasSolvedMasterTransformationAt coupledSystemWithoutMasterTransformation)
  | .namedMasterEquationNotPrintedFormula =>
      PaperFidelity.Separates
        (hasNamedEvenMasterEquation wrongPrintedEvenMasterEquationModel)
        (realizesPrintedEvenMasterEquation wrongPrintedEvenMasterEquationModel)
  | .printedPotentialNotBoundaryExclusion =>
      PaperFidelity.Separates
        (realizesPrintedEvenMasterEquation evenMasterEquationWithoutBoundaryAnalysis.masterEquation ∧ evenMasterEquationWithoutBoundaryAnalysis.masterEquation.transformedK ≠ 0)
        (evenBoundaryMismatchCalculatedAt evenMasterEquationWithoutBoundaryAnalysis)
  | .masterReductionNotGrowingModeExclusion =>
      PaperFidelity.Separates
        (zerilliMasterWithoutBoundaryExclusionReadout.HasHomogeneousMasterEquationAt ∧ realizesPrintedEvenMasterEquation evenMasterEquationWithoutBoundaryAnalysis.masterEquation)
        (zerilliMasterWithoutBoundaryExclusionReadout.HasGrowingModeBoundaryExclusionAt)
  | .homogeneousMasterNotSourcedSolution =>
      PaperFidelity.Separates
        (SatisfiesHomogeneousMasterEquationAt homogeneousEquationWithUnresolvedSource)
        (SatisfiesSourcedRadiationEquationAt homogeneousEquationWithUnresolvedSource)
  | .technicalReductionNotTheoryWorldGrounding =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.completedContext.EstablishedSchwarzschildMasterEquationReductionAt PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.completedModel)
        (PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.completedContext.TheoryModelGroundingAt PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.rejectingInterpretation () () PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.completedModel)
  | .groundingNotMasterReduction =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.groundingWithoutRouteContext.TheoryModelGroundingAt PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.allClaimsDeclaredTrue () () PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.groundingWithoutRouteModel)
        (PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.groundingWithoutRouteContext.SchwarzschildMasterEquationRouteApplicableAt PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.groundingWithoutRouteModel)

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
  | correctedEquationsNotConsistencyIdentity =>
      exact corrected_equations_do_not_supply_their_consistency_check
  | coupledSystemNotMasterTransformation =>
      exact a_coupled_system_does_not_supply_a_master_transformation
  | namedMasterEquationNotPrintedFormula =>
      exact named_even_master_equation_does_not_supply_printed_equations_two_through_five
  | printedPotentialNotBoundaryExclusion =>
      exact by have w := an_effective_potential_does_not_by_itself_prove_stability; exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩
  | masterReductionNotGrowingModeExclusion =>
      exact by have w := zerilli_realizes_shared_master_stability_boundary; exact ⟨⟨w.1, w.2.1⟩, w.2.2.1⟩
  | homogeneousMasterNotSourcedSolution =>
      exact a_homogeneous_master_equation_does_not_solve_a_sourced_problem
  | technicalReductionNotTheoryWorldGrounding =>
      exact technical_completion_does_not_supply_theory_world_grounding
  | groundingNotMasterReduction =>
      exact theory_world_grounding_does_not_reconstruct_the_reduction_route

theorem fidelity_certificate
    {T : ZerilliTypes}
    (context : SemanticContext T)
    (inheritedParitySetup : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .inheritedParitySetup)
    (correctedEvenSystem : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .correctedEvenSystem)
    (transformationConstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .transformationConstruction)
    (evenMasterReduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .evenMasterReduction)
    (applicationScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .applicationScope)
    (completeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | inheritedParitySetup => exact inheritedParitySetup
  | correctedEvenSystem => exact correctedEvenSystem
  | transformationConstruction => exact transformationConstruction
  | evenMasterReduction => exact evenMasterReduction
  | applicationScope => exact applicationScope
  | completeAssessment => exact completeAssessment

end Fidelity

end PhysicsLogic.Papers.Zerilli1970
