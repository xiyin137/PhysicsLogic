import PhysicsLogic.Papers.Higgs1964.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Higgs's 1964 Gauge-Boson Mass Paper

The reviewed ledgers keep the broken vacuum, printed linearized mass formula,
zero-coupling mode interpretation, semisimple component selection, deferred
phenomenology, and explicitly conjectural quantized-theory interpretation
logically distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Higgs1964

open PhysicsLogic.Logic

namespace Fidelity

def brokenU1VacuumDependencySteps : List StepId :=
  [.establishBrokenU1Vacuum, .stateBrokenU1Setup,
    .selectBrokenU1Vacuum]

def linearizedGaugeMassFormulaDependencySteps : List StepId :=
  [.deriveLinearizedMassFormula, .establishBrokenU1Vacuum,
    .stateBrokenU1Setup, .selectBrokenU1Vacuum, .stateLinearizedSetup,
    .calculateLinearizedMass]

def linearizedClassicalMassDependencySteps : List StepId :=
  [.establishLinearizedMass, .establishBrokenU1Vacuum,
    .stateBrokenU1Setup, .selectBrokenU1Vacuum, .stateLinearizedSetup,
    .calculateLinearizedMass, .deriveLinearizedMassFormula]

def zeroCouplingModeConversionDependencySteps : List StepId :=
  [.establishZeroCouplingConversion, .establishLinearizedMass,
    .establishBrokenU1Vacuum, .stateBrokenU1Setup,
    .selectBrokenU1Vacuum, .stateLinearizedSetup,
    .calculateLinearizedMass, .deriveLinearizedMassFormula,
    .stateZeroCouplingSetup, .identifyZeroCouplingModes]

def semisimpleMassSelectionDependencySteps : List StepId :=
  [.establishSemisimpleSelection, .establishLinearizedMass,
    .establishBrokenU1Vacuum, .stateBrokenU1Setup,
    .selectBrokenU1Vacuum, .stateLinearizedSetup,
    .calculateLinearizedMass, .deriveLinearizedMassFormula,
    .stateSemisimpleSetup, .calculateSemisimpleSelection]

def qualifiedPhenomenologicalOutlookDependencySteps : List StepId :=
  [.establishOutlook, .establishSemisimpleSelection,
    .establishLinearizedMass, .establishBrokenU1Vacuum,
    .stateBrokenU1Setup, .selectBrokenU1Vacuum, .stateLinearizedSetup,
    .calculateLinearizedMass, .deriveLinearizedMassFormula,
    .stateSemisimpleSetup, .calculateSemisimpleSelection,
    .stateOutlookSetup, .statePhenomenologicalExpectations,
    .deferDetailedPhenomenology]

def quantizationScopeDependencySteps : List StepId :=
  [.establishScope, .establishLinearizedMass, .establishBrokenU1Vacuum,
    .stateBrokenU1Setup, .selectBrokenU1Vacuum, .stateLinearizedSetup,
    .calculateLinearizedMass, .deriveLinearizedMassFormula,
    .establishZeroCouplingConversion, .stateZeroCouplingSetup,
    .identifyZeroCouplingModes, .establishSemisimpleSelection,
    .stateSemisimpleSetup, .calculateSemisimpleSelection,
    .stateScopeSetup, .assessClassicalScope,
    .stateQuantumMassConjecture]

def completeScopedGaugeMassDependencySteps : List StepId :=
  [.combineCompleteResult, .establishBrokenU1Vacuum,
    .stateBrokenU1Setup, .selectBrokenU1Vacuum,
    .establishLinearizedMass, .stateLinearizedSetup,
    .calculateLinearizedMass, .deriveLinearizedMassFormula,
    .establishZeroCouplingConversion, .stateZeroCouplingSetup,
    .identifyZeroCouplingModes, .establishSemisimpleSelection,
    .stateSemisimpleSetup, .calculateSemisimpleSelection,
    .establishOutlook, .stateOutlookSetup,
    .statePhenomenologicalExpectations, .deferDetailedPhenomenology,
    .establishScope, .stateScopeSetup, .assessClassicalScope,
    .stateQuantumMassConjecture]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .vacuumResult,
     expectedSteps := brokenU1VacuumDependencySteps },
   { claim := .linearizedFormula,
     expectedSteps := linearizedGaugeMassFormulaDependencySteps },
   { claim := .linearizedResult,
     expectedSteps := linearizedClassicalMassDependencySteps },
   { claim := .zeroCouplingResult,
     expectedSteps := zeroCouplingModeConversionDependencySteps },
   { claim := .semisimpleResult,
     expectedSteps := semisimpleMassSelectionDependencySteps },
   { claim := .outlookResult,
     expectedSteps := qualifiedPhenomenologicalOutlookDependencySteps },
   { claim := .scopeResult,
     expectedSteps := quantizationScopeDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeScopedGaugeMassDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .vacuumResult,
     expectedStatuses :=
       [.paperDerivation, .definition, .physicalPrinciple] },
   { claim := .linearizedFormula,
     expectedStatuses :=
       [.paperDerivation, .definition, .physicalPrinciple,
         .controlledApproximation] },
   { claim := .linearizedResult,
     expectedStatuses :=
       [.paperDerivation, .definition, .physicalPrinciple,
         .controlledApproximation] },
   { claim := .zeroCouplingResult,
     expectedStatuses :=
       [.paperDerivation, .definition, .physicalPrinciple,
         .controlledApproximation, .deformationArgument,
         .interpretiveInference] },
   { claim := .semisimpleResult,
     expectedStatuses :=
       [.paperDerivation, .definition, .physicalPrinciple,
         .controlledApproximation] },
   { claim := .outlookResult,
     expectedStatuses :=
       [.logicalRule, .paperDerivation, .definition, .physicalPrinciple,
         .controlledApproximation, .authorExpectation,
         .deferredCalculation] },
   { claim := .scopeResult,
     expectedStatuses :=
       [.paperDerivation, .definition, .physicalPrinciple,
         .controlledApproximation, .deformationArgument,
         .interpretiveInference, .logicalRule, .openObligation,
         .conjecture] },
   { claim := .completeResult,
     expectedStatuses :=
       [.logicalRule, .paperDerivation, .definition, .physicalPrinciple,
         .controlledApproximation, .deformationArgument,
         .interpretiveInference, .authorExpectation,
         .deferredCalculation, .openObligation, .conjecture] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .brokenU1Vacuum, expectedRoutes := [] },
   { route := .linearizedMassGeneration,
     expectedRoutes := [.brokenU1Vacuum] },
   { route := .zeroCouplingModeConversion,
     expectedRoutes := [.linearizedMassGeneration] },
   { route := .semisimpleMassSelection,
     expectedRoutes := [.linearizedMassGeneration] },
   { route := .phenomenologicalOutlook,
     expectedRoutes := [.semisimpleMassSelection] },
   { route := .quantizationScope,
     expectedRoutes := [.linearizedMassGeneration,
       .zeroCouplingModeConversion, .semisimpleMassSelection] },
   { route := .completeAssessment,
     expectedRoutes := [.brokenU1Vacuum, .linearizedMassGeneration,
       .zeroCouplingModeConversion, .semisimpleMassSelection,
       .phenomenologicalOutlook, .quantizationScope] }]

inductive BoundaryId where
  | namedGaugeMassNotPrintedEquationFourCoefficient
  | brokenVacuumNotLinearizedFieldEquations
  | massiveVectorNotZeroCouplingModeBridge
  | u1MassNotSemisimpleComponentPattern
  | brokenDirectionNotMassiveResidualGaugeField
  | linearizedClassicalMassNotQuantizedMassPole
  | completedTechnicalRouteNotTheoryWorldGrounding
  | theoryWorldGroundingNotTechnicalMassRoute
deriving DecidableEq, Repr

open Framework.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedGaugeMassNotPrintedEquationFourCoefficient =>
      PaperFidelity.Separates
        (HasBrokenU1VacuumAt namedGaugeMassCalculationWithoutEquationFour ∧
          namedGaugeMassCalculationWithoutEquationFour.transformedVectorValue ≠
            0)
        (RealizesPrintedVectorEquationFourAt
          namedGaugeMassCalculationWithoutEquationFour)
  | .brokenVacuumNotLinearizedFieldEquations =>
      PaperFidelity.Separates
        (HasBrokenU1VacuumAt brokenVacuumWithoutLinearizedEquation)
        (RealizesReducedEquationsThreeAndFourAt
          brokenVacuumWithoutLinearizedEquation)
  | .massiveVectorNotZeroCouplingModeBridge =>
      PaperFidelity.Separates
        (RealizesFiniteCouplingVectorMassAt
          finiteVectorMassWithoutZeroCouplingBridge)
        (RealizesZeroCouplingModeBridgeAt
          finiteVectorMassWithoutZeroCouplingBridge)
  | .u1MassNotSemisimpleComponentPattern =>
      PaperFidelity.Separates
        (RealizesU1VectorMassAt u1MassWithoutSemisimplePattern)
        (RealizesSemisimpleMassPatternAt u1MassWithoutSemisimplePattern)
  | .brokenDirectionNotMassiveResidualGaugeField =>
      PaperFidelity.Separates
        (RealizesU1VectorMassAt brokenDirectionWithMasslessResidual ∧
          RealizesSemisimpleMassPatternAt
            brokenDirectionWithMasslessResidual)
        (0 < brokenDirectionWithMasslessResidual.residualDirectionMassSquareValue)
  | .linearizedClassicalMassNotQuantizedMassPole =>
      PaperFidelity.Separates
        (RealizesLinearizedClassicalMassAt classicalMassWithoutQuantizedProof)
        (RealizesQuantizedVectorMassPoleAt classicalMassWithoutQuantizedProof)
  | .completedTechnicalRouteNotTheoryWorldGrounding =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.completedContext.EstablishedGaugeFieldMassGenerationAt
          PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.completedModel)
        (PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.completedContext.TheoryModelGroundingAt
          PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.rejectingInterpretation
            () ()
          PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.completedModel)
  | .theoryWorldGroundingNotTechnicalMassRoute =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.groundingWithoutRouteContext.TheoryModelGroundingAt
          PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.allClaimsDeclaredTrue
            () ()
          PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.groundingWithoutRouteModel)
        (PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.groundingWithoutRouteContext.GaugeFieldMassGenerationRouteApplicableAt
          PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.groundingWithoutRouteModel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedGaugeMassNotPrintedEquationFourCoefficient =>
      obtain ⟨vacuum, nonzeroVector, notEquation⟩ :=
        named_gauge_mass_calculation_does_not_supply_equation_four_coefficient
      exact ⟨⟨vacuum, nonzeroVector⟩, notEquation⟩
  | brokenVacuumNotLinearizedFieldEquations =>
      exact broken_vacuum_does_not_supply_linearized_field_equations
  | massiveVectorNotZeroCouplingModeBridge =>
      exact massive_vector_does_not_supply_the_zero_coupling_mode_bridge
  | u1MassNotSemisimpleComponentPattern =>
      exact u1_mass_does_not_supply_a_semisimple_component_mass
  | brokenDirectionNotMassiveResidualGaugeField =>
      obtain ⟨u1Mass, semisimple, notMassive⟩ :=
        a_broken_direction_does_not_make_residual_gauge_fields_massive
      exact ⟨⟨u1Mass, semisimple⟩, notMassive⟩
  | linearizedClassicalMassNotQuantizedMassPole =>
      exact linearized_classical_mass_does_not_supply_a_quantized_theory_proof
  | completedTechnicalRouteNotTheoryWorldGrounding =>
      exact technical_completion_does_not_supply_theory_world_grounding
  | theoryWorldGroundingNotTechnicalMassRoute =>
      exact theory_world_grounding_does_not_reconstruct_technical_routes

theorem fidelity_certificate
    {T : HiggsTypes}
    (context : SemanticContext T)
    (vacuum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .brokenU1Vacuum)
    (linearized : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearizedMassGeneration)
    (zeroCoupling : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .zeroCouplingModeConversion)
    (semisimple : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .semisimpleMassSelection)
    (outlook : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .phenomenologicalOutlook)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quantizationScope)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | brokenU1Vacuum => exact vacuum
  | linearizedMassGeneration => exact linearized
  | zeroCouplingModeConversion => exact zeroCoupling
  | semisimpleMassSelection => exact semisimple
  | phenomenologicalOutlook => exact outlook
  | quantizationScope => exact scope
  | completeAssessment => exact complete

end Fidelity

end PhysicsLogic.Papers.Higgs1964
