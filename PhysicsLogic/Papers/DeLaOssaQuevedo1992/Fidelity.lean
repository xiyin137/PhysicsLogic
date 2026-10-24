import PhysicsLogic.Papers.DeLaOssaQuevedo1992.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for DeLaOssaQuevedo1992

Non-Abelian parent-action reduction, loss of dual Killing isometries, local-versus-global CFT sectors, leading string beta equations, higher-order corrections, and unresolved orbifold twisted sectors remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.DeLaOssaQuevedo1992

open PhysicsLogic.Logic

namespace Fidelity

open Countermodels

def abelianResultDependencySteps : List StepId :=
  [.deriveAbelianResult, .stateAbelianSetup, .calculateAbelianReduction]

def nonAbelianSetupDependencySteps : List StepId :=
  [.stateNonAbelianSetup, .deriveAbelianResult, .stateAbelianSetup,
   .calculateAbelianReduction, .stateNonAbelianLocalSetup]

def parentPathIntegralDependencySteps : List StepId :=
  [.constructParentPathIntegral, .stateNonAbelianSetup, .deriveAbelianResult,
   .stateAbelianSetup, .calculateAbelianReduction, .stateNonAbelianLocalSetup,
   .supplyParentConstruction]

def originalRecoveryDependencySteps : List StepId :=
  [.recoverOriginal, .stateNonAbelianSetup, .deriveAbelianResult, .stateAbelianSetup,
   .calculateAbelianReduction, .stateNonAbelianLocalSetup,
   .constructParentPathIntegral, .supplyParentConstruction, .supplyParentCalculation]

def dualConstructionDependencySteps : List StepId :=
  [.constructDual, .stateNonAbelianSetup, .deriveAbelianResult, .stateAbelianSetup,
   .calculateAbelianReduction, .stateNonAbelianLocalSetup,
   .constructParentPathIntegral, .supplyParentConstruction, .supplyParentCalculation]

def nonAbelianResultDependencySteps : List StepId :=
  [.deriveNonAbelianResult, .stateNonAbelianSetup, .deriveAbelianResult,
   .stateAbelianSetup, .calculateAbelianReduction, .stateNonAbelianLocalSetup,
   .constructParentPathIntegral, .supplyParentConstruction, .recoverOriginal,
   .supplyParentCalculation, .constructDual]

def measureSetupDependencySteps : List StepId :=
  [.stateMeasureSetup, .deriveNonAbelianResult, .stateNonAbelianSetup,
   .deriveAbelianResult, .stateAbelianSetup, .calculateAbelianReduction,
   .stateNonAbelianLocalSetup, .constructParentPathIntegral,
   .supplyParentConstruction, .recoverOriginal, .supplyParentCalculation,
   .constructDual, .stateMeasureLocalSetup]

def measureResultDependencySteps : List StepId :=
  [.deriveMeasureResult, .stateMeasureSetup, .deriveNonAbelianResult,
   .stateNonAbelianSetup, .deriveAbelianResult, .stateAbelianSetup,
   .calculateAbelianReduction, .stateNonAbelianLocalSetup,
   .constructParentPathIntegral, .supplyParentConstruction, .recoverOriginal,
   .supplyParentCalculation, .constructDual, .stateMeasureLocalSetup,
   .calculateDeterminants]

def exampleSetupDependencySteps : List StepId :=
  [.stateExampleSetup, .deriveNonAbelianResult, .stateNonAbelianSetup,
   .deriveAbelianResult, .stateAbelianSetup, .calculateAbelianReduction,
   .stateNonAbelianLocalSetup, .constructParentPathIntegral,
   .supplyParentConstruction, .recoverOriginal, .supplyParentCalculation,
   .constructDual, .stateExampleLocalSetup]

def exampleResultDependencySteps : List StepId :=
  [.deriveExampleResult, .stateExampleSetup, .deriveNonAbelianResult,
   .stateNonAbelianSetup, .deriveAbelianResult, .stateAbelianSetup,
   .calculateAbelianReduction, .stateNonAbelianLocalSetup,
   .constructParentPathIntegral, .supplyParentConstruction, .recoverOriginal,
   .supplyParentCalculation, .constructDual, .stateExampleLocalSetup,
   .calculateExamples]

def blackHoleSetupDependencySteps : List StepId :=
  [.stateBlackHoleSetup, .deriveMeasureResult, .stateMeasureSetup,
   .deriveNonAbelianResult, .stateNonAbelianSetup, .deriveAbelianResult,
   .stateAbelianSetup, .calculateAbelianReduction, .stateNonAbelianLocalSetup,
   .constructParentPathIntegral, .supplyParentConstruction, .recoverOriginal,
   .supplyParentCalculation, .constructDual, .stateMeasureLocalSetup,
   .calculateDeterminants, .stateBlackHoleLocalSetup]

def blackHoleResultDependencySteps : List StepId :=
  [.deriveBlackHoleResult, .stateBlackHoleSetup, .deriveMeasureResult,
   .stateMeasureSetup, .deriveNonAbelianResult, .stateNonAbelianSetup,
   .deriveAbelianResult, .stateAbelianSetup, .calculateAbelianReduction,
   .stateNonAbelianLocalSetup, .constructParentPathIntegral,
   .supplyParentConstruction, .recoverOriginal, .supplyParentCalculation,
   .constructDual, .stateMeasureLocalSetup, .calculateDeterminants,
   .stateBlackHoleLocalSetup, .calculateBlackHoleDuals]

def globalSetupDependencySteps : List StepId :=
  [.stateGlobalSetup, .deriveNonAbelianResult, .stateNonAbelianSetup,
   .deriveAbelianResult, .stateAbelianSetup, .calculateAbelianReduction,
   .stateNonAbelianLocalSetup, .constructParentPathIntegral,
   .supplyParentConstruction, .recoverOriginal, .supplyParentCalculation,
   .constructDual, .stateGlobalLocalSetup]

def globalResultDependencySteps : List StepId :=
  [.deriveGlobalResult, .stateGlobalSetup, .deriveNonAbelianResult,
   .stateNonAbelianSetup, .deriveAbelianResult, .stateAbelianSetup,
   .calculateAbelianReduction, .stateNonAbelianLocalSetup,
   .constructParentPathIntegral, .supplyParentConstruction, .recoverOriginal,
   .supplyParentCalculation, .constructDual, .stateGlobalLocalSetup,
   .recordGlobalOpenProblem, .assessOrbifoldRelation]

def completePaperResultDependencySteps : List StepId :=
  [.assembleCompletePaper, .deriveAbelianResult, .stateAbelianSetup,
   .calculateAbelianReduction, .deriveNonAbelianResult, .stateNonAbelianSetup,
   .stateNonAbelianLocalSetup, .constructParentPathIntegral,
   .supplyParentConstruction, .recoverOriginal, .supplyParentCalculation,
   .constructDual, .deriveMeasureResult, .stateMeasureSetup, .stateMeasureLocalSetup,
   .calculateDeterminants, .deriveExampleResult, .stateExampleSetup,
   .stateExampleLocalSetup, .calculateExamples, .deriveBlackHoleResult,
   .stateBlackHoleSetup, .stateBlackHoleLocalSetup, .calculateBlackHoleDuals,
   .deriveGlobalResult, .stateGlobalSetup, .stateGlobalLocalSetup,
   .recordGlobalOpenProblem, .assessOrbifoldRelation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .abelianSetup, expectedSteps := [.stateAbelianSetup] },
   { claim := .abelianCalculation, expectedSteps := [.calculateAbelianReduction] },
   { claim := .abelianResult, expectedSteps := abelianResultDependencySteps },
   { claim := .nonAbelianLocalSetup, expectedSteps := [.stateNonAbelianLocalSetup] },
   { claim := .nonAbelianSetup, expectedSteps := nonAbelianSetupDependencySteps },
   { claim := .parentConstruction, expectedSteps := [.supplyParentConstruction] },
   { claim := .parentPathIntegral, expectedSteps := parentPathIntegralDependencySteps },
   { claim := .parentCalculation, expectedSteps := [.supplyParentCalculation] },
   { claim := .originalRecovery, expectedSteps := originalRecoveryDependencySteps },
   { claim := .dualConstruction, expectedSteps := dualConstructionDependencySteps },
   { claim := .nonAbelianResult, expectedSteps := nonAbelianResultDependencySteps },
   { claim := .measureLocalSetup, expectedSteps := [.stateMeasureLocalSetup] },
   { claim := .measureSetup, expectedSteps := measureSetupDependencySteps },
   { claim := .determinantCalculation, expectedSteps := [.calculateDeterminants] },
   { claim := .measureResult, expectedSteps := measureResultDependencySteps },
   { claim := .exampleLocalSetup, expectedSteps := [.stateExampleLocalSetup] },
   { claim := .exampleSetup, expectedSteps := exampleSetupDependencySteps },
   { claim := .exampleCalculation, expectedSteps := [.calculateExamples] },
   { claim := .exampleResult, expectedSteps := exampleResultDependencySteps },
   { claim := .blackHoleLocalSetup, expectedSteps := [.stateBlackHoleLocalSetup] },
   { claim := .blackHoleSetup, expectedSteps := blackHoleSetupDependencySteps },
   { claim := .blackHoleCalculation, expectedSteps := [.calculateBlackHoleDuals] },
   { claim := .blackHoleResult, expectedSteps := blackHoleResultDependencySteps },
   { claim := .globalLocalSetup, expectedSteps := [.stateGlobalLocalSetup] },
   { claim := .globalSetup, expectedSteps := globalSetupDependencySteps },
   { claim := .globalOpen, expectedSteps := [.recordGlobalOpenProblem] },
   { claim := .orbifoldAssessment, expectedSteps := [.assessOrbifoldRelation] },
   { claim := .globalResult, expectedSteps := globalResultDependencySteps },
   { claim := .completePaperResult, expectedSteps := completePaperResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .abelianSetup, expectedStatuses := [.definition] },
   { claim := .abelianCalculation, expectedStatuses := [.deferredCalculation] },
   { claim := .abelianResult, expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .nonAbelianLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .nonAbelianSetup, expectedStatuses := [.physicalPrinciple, .paperDerivation, .definition, .deferredCalculation] },
   { claim := .parentConstruction, expectedStatuses := [.deferredCalculation] },
   { claim := .parentPathIntegral, expectedStatuses := [.deferredCalculation, .physicalPrinciple, .paperDerivation, .definition] },
   { claim := .parentCalculation, expectedStatuses := [.deferredCalculation] },
   { claim := .originalRecovery, expectedStatuses := [.deferredCalculation, .physicalPrinciple, .paperDerivation, .definition] },
   { claim := .dualConstruction, expectedStatuses := [.deferredCalculation, .physicalPrinciple, .paperDerivation, .definition] },
   { claim := .nonAbelianResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .definition, .deferredCalculation] },
   { claim := .measureLocalSetup, expectedStatuses := [.controlledApproximation] },
   { claim := .measureSetup, expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple, .definition,
     .deferredCalculation] },
   { claim := .determinantCalculation, expectedStatuses := [.deferredCalculation] },
   { claim := .measureResult, expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple, .definition,
     .deferredCalculation] },
   { claim := .exampleLocalSetup, expectedStatuses := [.definition] },
   { claim := .exampleSetup, expectedStatuses := [.definition, .paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .exampleCalculation, expectedStatuses := [.deferredCalculation] },
   { claim := .exampleResult, expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple, .deferredCalculation] },
   { claim := .blackHoleLocalSetup, expectedStatuses := [.controlledApproximation] },
   { claim := .blackHoleSetup, expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple, .definition,
     .deferredCalculation] },
   { claim := .blackHoleCalculation, expectedStatuses := [.deferredCalculation] },
   { claim := .blackHoleResult, expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple, .definition,
     .deferredCalculation] },
   { claim := .globalLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .globalSetup, expectedStatuses := [.physicalPrinciple, .paperDerivation, .definition, .deferredCalculation] },
   { claim := .globalOpen, expectedStatuses := [.openObligation] },
   { claim := .orbifoldAssessment, expectedStatuses := [.interpretiveInference] },
   { claim := .globalResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .definition, .deferredCalculation,
     .openObligation, .interpretiveInference] },
   { claim := .completePaperResult, expectedStatuses := [.logicalRule, .paperDerivation, .definition, .deferredCalculation,
     .physicalPrinciple, .controlledApproximation, .openObligation,
     .interpretiveInference] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .abelianReview, expectedRoutes := [] },
   { route := .nonAbelianParentReduction, expectedRoutes := [.abelianReview] },
   { route := .measureAndDilaton, expectedRoutes := [.nonAbelianParentReduction] },
   { route := .soNExamples, expectedRoutes := [.nonAbelianParentReduction] },
   { route := .blackHoleApplications, expectedRoutes := [.measureAndDilaton] },
   { route := .globalEquivalenceCaveat, expectedRoutes := [.nonAbelianParentReduction] },
   { route := .completePaper, expectedRoutes := [.abelianReview, .nonAbelianParentReduction, .measureAndDilaton, .soNExamples,
     .blackHoleApplications, .globalEquivalenceCaveat] }]

inductive BoundaryId where
  | originalNonAbelianIsometryNotDualIsometry
  | localParentReductionNotGlobalEquivalence
  | leadingStringSolutionNotAllOrdersSolution
  | localOrbifoldRelationNotGlobalSectorEquivalence
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .originalNonAbelianIsometryNotDualIsometry =>
      PaperFidelity.Separates
        (nonAbelianIsometryWithoutDualKillingGenerator.HasOriginalNonAbelianIsometry)
        (nonAbelianIsometryWithoutDualKillingGenerator.RetainsDualIsometry)
  | .localParentReductionNotGlobalEquivalence =>
      PaperFidelity.Separates
        (localParentReductionWithMissingGlobalSector.HasLocalParentActionReduction)
        (localParentReductionWithMissingGlobalSector.HasGlobalCFTEquivalence)
  | .leadingStringSolutionNotAllOrdersSolution =>
      PaperFidelity.Separates
        (leadingStringSolutionWithHigherOrderCorrection.HasLeadingOrderStringSolution)
        (leadingStringSolutionWithHigherOrderCorrection.HasAllOrdersStringSolution)
  | .localOrbifoldRelationNotGlobalSectorEquivalence =>
      PaperFidelity.Separates
        (localOrbifoldRelationWithUnresolvedTwistedSector.HasQualifiedLocalOrbifoldRelation)
        (localOrbifoldRelationWithUnresolvedTwistedSector.HasGloballyEquivalentOrbifoldSectors)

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
  | originalNonAbelianIsometryNotDualIsometry =>
      exact nonabelian_isometry_does_not_force_dual_isometry
  | localParentReductionNotGlobalEquivalence =>
      exact local_parent_action_reduction_does_not_establish_global_cft_equivalence
  | leadingStringSolutionNotAllOrdersSolution =>
      exact leading_string_equations_do_not_establish_exact_all_orders_solution
  | localOrbifoldRelationNotGlobalSectorEquivalence =>
      exact qualified_orbifold_relation_does_not_supply_global_equivalence

theorem fidelity_certificate
    {T : DeLaOssaQuevedoTypes}
    (context : SemanticContext T)
    (abelianReview : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .abelianReview)
    (nonAbelianParentReduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonAbelianParentReduction)
    (measureAndDilaton : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .measureAndDilaton)
    (soNExamples : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .soNExamples)
    (blackHoleApplications : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .blackHoleApplications)
    (globalEquivalenceCaveat : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .globalEquivalenceCaveat)
    (completePaper : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | abelianReview => exact abelianReview
  | nonAbelianParentReduction => exact nonAbelianParentReduction
  | measureAndDilaton => exact measureAndDilaton
  | soNExamples => exact soNExamples
  | blackHoleApplications => exact blackHoleApplications
  | globalEquivalenceCaveat => exact globalEquivalenceCaveat
  | completePaper => exact completePaper

end Fidelity

end PhysicsLogic.Papers.DeLaOssaQuevedo1992

