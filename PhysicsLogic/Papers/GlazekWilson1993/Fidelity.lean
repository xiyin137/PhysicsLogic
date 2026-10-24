import PhysicsLogic.Papers.GlazekWilson1993.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for GlazekWilson1993

Finite unitary similarity transformation, band suppression, selected spectral preservation, perturbative counterterm recursion, the printed running-coupling formula, and the explicitly unresolved nonperturbative regime remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GlazekWilson1993

open PhysicsLogic.Logic

namespace Fidelity

open RunningCountertermFormulaReadout.Countermodels
open DiagnosticThreeLevelHamiltonianReadout.Countermodels
open PaperFramework.Countermodels

def diagnosisResultDependencySteps : List StepId :=
  [.deriveDiagnosis, .stateDiagnosisSetup, .calculateDiagnosis]

def diagnosisHamiltonianDependencySteps : List StepId :=
  [.retainDiagnosticThreeLevelHamiltonian, .deriveDiagnosis,
   .stateDiagnosisSetup, .calculateDiagnosis]

def similarityResultDependencySteps : List StepId :=
  [.deriveSimilarity, .deriveDiagnosis, .stateDiagnosisSetup, .calculateDiagnosis,
   .stateSimilaritySetup, .calculateSimilarity]

def recursionResultDependencySteps : List StepId :=
  [.deriveFiniteOrderResult, .deriveSimilarity, .deriveDiagnosis, .stateDiagnosisSetup,
   .calculateDiagnosis, .stateSimilaritySetup, .calculateSimilarity,
   .stateRecursionSetup, .deriveCountertermRecursion]

def modelResultDependencySteps : List StepId :=
  [.deriveModelResult, .deriveFiniteOrderResult, .deriveSimilarity, .deriveDiagnosis,
   .stateDiagnosisSetup, .calculateDiagnosis, .stateSimilaritySetup,
   .calculateSimilarity, .stateRecursionSetup, .deriveCountertermRecursion,
   .stateModelSetup, .calculateSolvableModel]

def modelFormulaDependencySteps : List StepId :=
  [.retainRunningCountertermFormula, .deriveModelResult, .deriveFiniteOrderResult,
   .deriveSimilarity, .deriveDiagnosis, .stateDiagnosisSetup, .calculateDiagnosis,
   .stateSimilaritySetup, .calculateSimilarity, .stateRecursionSetup,
   .deriveCountertermRecursion, .stateModelSetup, .calculateSolvableModel]

def scopeResultDependencySteps : List StepId :=
  [.deriveScopeResult, .deriveSimilarity, .deriveDiagnosis, .stateDiagnosisSetup,
   .calculateDiagnosis, .stateSimilaritySetup, .calculateSimilarity, .stateScopeSetup,
   .assessNonperturbativeScope]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveDiagnosis, .stateDiagnosisSetup, .calculateDiagnosis,
   .deriveSimilarity, .stateSimilaritySetup, .calculateSimilarity,
   .deriveFiniteOrderResult, .stateRecursionSetup, .deriveCountertermRecursion,
   .deriveModelResult, .stateModelSetup, .calculateSolvableModel, .deriveScopeResult,
   .stateScopeSetup, .assessNonperturbativeScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .diagnosisSetup, expectedSteps := [.stateDiagnosisSetup] },
   { claim := .diagnosisCalculation, expectedSteps := [.calculateDiagnosis] },
   { claim := .diagnosisResult, expectedSteps := diagnosisResultDependencySteps },
   { claim := .diagnosisHamiltonian,
     expectedSteps := diagnosisHamiltonianDependencySteps },
   { claim := .similaritySetup, expectedSteps := [.stateSimilaritySetup] },
   { claim := .similarityCalculation, expectedSteps := [.calculateSimilarity] },
   { claim := .similarityResult, expectedSteps := similarityResultDependencySteps },
   { claim := .recursionSetup, expectedSteps := [.stateRecursionSetup] },
   { claim := .recursionCalculation, expectedSteps := [.deriveCountertermRecursion] },
   { claim := .recursionResult, expectedSteps := recursionResultDependencySteps },
   { claim := .modelSetup, expectedSteps := [.stateModelSetup] },
   { claim := .modelCalculation, expectedSteps := [.calculateSolvableModel] },
   { claim := .modelResult, expectedSteps := modelResultDependencySteps },
   { claim := .modelFormula, expectedSteps := modelFormulaDependencySteps },
   { claim := .scopeSetup, expectedSteps := [.stateScopeSetup] },
   { claim := .scopeAssessment, expectedSteps := [.assessNonperturbativeScope] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .diagnosisSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .diagnosisCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .diagnosisResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .diagnosisHamiltonian,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple] },
   { claim := .similaritySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .similarityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .similarityResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .recursionSetup,
     expectedStatuses := [.logicalRule] },
   { claim := .recursionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .recursionResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .logicalRule] },
   { claim := .modelSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .modelCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .modelResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .logicalRule] },
   { claim := .modelFormula,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple] },
   { claim := .scopeSetup,
     expectedStatuses := [.logicalRule] },
   { claim := .scopeAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .scopeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .logicalRule, .openObligation] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .divergenceDiagnosis, expectedRoutes := [] },
   { route := .similarityConstruction, expectedRoutes := [.divergenceDiagnosis] },
   { route := .countertermRecursion, expectedRoutes := [.similarityConstruction] },
   { route := .solvableModel, expectedRoutes := [.countertermRecursion] },
   { route := .nonperturbativeScope, expectedRoutes := [.similarityConstruction] },
   { route := .completeAssessment, expectedRoutes := [.divergenceDiagnosis, .similarityConstruction, .countertermRecursion, .solvableModel, .nonperturbativeScope] }]

inductive BoundaryId where
  | namedObstacleSectorsNotOriginalThreeLevelMatrix
  | degenerateCouplingNotUltravioletJumps
  | ultravioletJumpsNotDegenerateCoupling
  | namedCountertermNotPrintedEquations
  | selectedSpectrumNotNonperturbativeControl
  | finiteCountertermOrderNotAllOrders
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedObstacleSectorsNotOriginalThreeLevelMatrix =>
      PaperFidelity.Separates
        namedObstaclesWithWrongCutoffScaling.NamedDistinctObstacleSectorsAt
        namedObstaclesWithWrongCutoffScaling.SourceMatrixAt
  | .degenerateCouplingNotUltravioletJumps =>
      PaperFidelity.Separates
        degenerateLowSectorWithoutUltravioletJumps.DegenerateLowEnergyCouplingsAt
        degenerateLowSectorWithoutUltravioletJumps.UltravioletJumpCouplingsAt
  | .ultravioletJumpsNotDegenerateCoupling =>
      PaperFidelity.Separates
        ultravioletJumpsWithoutDegenerateLowCoupling.UltravioletJumpCouplingsAt
        ultravioletJumpsWithoutDegenerateLowCoupling.DegenerateLowEnergyCouplingsAt
  | .namedCountertermNotPrintedEquations =>
      PaperFidelity.Separates
        (HasNamedRunningCounterterm namedRunningCountertermWithoutFormula)
        (namedRunningCountertermWithoutFormula.SourceFormulaAt)
  | .selectedSpectrumNotNonperturbativeControl =>
      PaperFidelity.Separates
        (preservedSpectrumWithOpenNonperturbativeDynamics.HasSelectedUnitarySpectrumPreservation)
        (preservedSpectrumWithOpenNonperturbativeDynamics.HasControlledNonperturbativeDynamics)
  | .finiteCountertermOrderNotAllOrders =>
      PaperFidelity.Separates
        (finiteOrderRenormalizationWithHigherOrderResidual.HasSelectedOrderRenormalization)
        (finiteOrderRenormalizationWithHigherOrderResidual.HasAllOrderCutoffIndependence)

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
  | namedObstacleSectorsNotOriginalThreeLevelMatrix =>
      exact named_obstacle_sectors_do_not_supply_the_original_three_level_matrix
  | degenerateCouplingNotUltravioletJumps =>
      exact degenerate_low_energy_coupling_does_not_supply_ultraviolet_jumps
  | ultravioletJumpsNotDegenerateCoupling =>
      exact ultraviolet_jumps_do_not_supply_degenerate_low_energy_coupling
  | namedCountertermNotPrintedEquations =>
      exact named_running_counterterm_does_not_supply_equations_four_two_and_four_three
  | selectedSpectrumNotNonperturbativeControl =>
      exact selected_unitary_spectrum_does_not_control_nonperturbative_dynamics
  | finiteCountertermOrderNotAllOrders =>
      exact finite_order_counterterms_do_not_establish_all_order_cutoff_independence

theorem fidelity_certificate
    {T : GlazekWilsonTypes}
    (context : SemanticContext T)
    (divergenceDiagnosis : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .divergenceDiagnosis)
    (similarityConstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .similarityConstruction)
    (countertermRecursion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .countertermRecursion)
    (solvableModel : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .solvableModel)
    (nonperturbativeScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonperturbativeScope)
    (completeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | divergenceDiagnosis => exact divergenceDiagnosis
  | similarityConstruction => exact similarityConstruction
  | countertermRecursion => exact countertermRecursion
  | solvableModel => exact solvableModel
  | nonperturbativeScope => exact nonperturbativeScope
  | completeAssessment => exact completeAssessment

end Fidelity

end PhysicsLogic.Papers.GlazekWilson1993
