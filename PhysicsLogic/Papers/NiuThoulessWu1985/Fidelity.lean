import PhysicsLogic.Papers.NiuThoulessWu1985.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for NiuThoulessWu1985

All original source claims preserve the interacting/disordered twisted-boundary Hamiltonian, printed topological Hall formulas, finite spectral gap, distinct twist averaging and pointwise response, degenerate-sector Chern sum, open deformation gap, and explicitly unproved edge or ground-state claims.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.NiuThoulessWu1985

open PhysicsLogic.Logic

namespace Fidelity

open PaperFramework.Countermodels
open HallTopologicalFormulaReadout.Countermodels

def KuboFormulaDependencySteps : List StepId :=
  [.retainKuboFormula, .stateTwistedBoundarySetup, .calculateKuboTwistResponse]

def KuboTwistResultDependencySteps : List StepId :=
  [.deriveKuboTwistResult, .stateTwistedBoundarySetup, .calculateKuboTwistResponse,
   .retainKuboFormula]

def averagingFormulaDependencySteps : List StepId :=
  [.retainAveragingFormula, .deriveKuboTwistResult, .stateTwistedBoundarySetup,
   .calculateKuboTwistResponse, .retainKuboFormula, .stateThermodynamicAveragingSetup,
   .calculateBoundaryInsensitivity]

def thermodynamicAveragingResultDependencySteps : List StepId :=
  [.deriveThermodynamicAveragingResult, .deriveKuboTwistResult, .stateTwistedBoundarySetup,
   .calculateKuboTwistResponse, .retainKuboFormula, .stateThermodynamicAveragingSetup,
   .calculateBoundaryInsensitivity, .retainAveragingFormula]

def integerFormulaDependencySteps : List StepId :=
  [.retainIntegerFormula, .deriveThermodynamicAveragingResult, .deriveKuboTwistResult,
   .stateTwistedBoundarySetup, .calculateKuboTwistResponse, .retainKuboFormula,
   .stateThermodynamicAveragingSetup, .calculateBoundaryInsensitivity,
   .retainAveragingFormula, .stateIntegerQuantizationSetup, .calculateIntegerTopology]

def integerQuantizedBulkHallResultDependencySteps : List StepId :=
  [.deriveIntegerQuantizedBulkHallResult, .deriveThermodynamicAveragingResult,
   .deriveKuboTwistResult, .stateTwistedBoundarySetup, .calculateKuboTwistResponse,
   .retainKuboFormula, .stateThermodynamicAveragingSetup, .calculateBoundaryInsensitivity,
   .retainAveragingFormula, .stateIntegerQuantizationSetup, .calculateIntegerTopology,
   .retainIntegerFormula]

def deformationStabilityResultDependencySteps : List StepId :=
  [.deriveDeformationStabilityResult, .deriveIntegerQuantizedBulkHallResult,
   .deriveThermodynamicAveragingResult, .deriveKuboTwistResult, .stateTwistedBoundarySetup,
   .calculateKuboTwistResponse, .retainKuboFormula, .stateThermodynamicAveragingSetup,
   .calculateBoundaryInsensitivity, .retainAveragingFormula, .stateIntegerQuantizationSetup,
   .calculateIntegerTopology, .retainIntegerFormula, .stateDeformationStabilitySetup,
   .calculateDeformationStability]

def fractionalFormulaDependencySteps : List StepId :=
  [.retainFractionalFormula, .stateFractionalDegenerateSetup, .calculateDegenerateChernAverage]

def conditionalFractionalTopologicalResultDependencySteps : List StepId :=
  [.deriveConditionalFractionalTopologicalResult, .stateFractionalDegenerateSetup,
   .calculateDegenerateChernAverage, .retainFractionalFormula]

def parentStateFormulaDependencySteps : List StepId :=
  [.retainParentStateFormula, .deriveConditionalFractionalTopologicalResult,
   .stateFractionalDegenerateSetup, .calculateDegenerateChernAverage,
   .retainFractionalFormula, .stateParentStateSetup, .calculateParentStateScenario]

def parentStateScenarioAssessmentDependencySteps : List StepId :=
  [.deriveParentStateScenarioAssessment, .deriveConditionalFractionalTopologicalResult,
   .stateFractionalDegenerateSetup, .calculateDegenerateChernAverage,
   .retainFractionalFormula, .stateParentStateSetup, .calculateParentStateScenario,
   .retainParentStateFormula, .recordParentStateNonrigorousStatus]

def bulkTransportScopeResultDependencySteps : List StepId :=
  [.deriveBulkTransportScopeResult, .deriveIntegerQuantizedBulkHallResult,
   .deriveThermodynamicAveragingResult, .deriveKuboTwistResult, .stateTwistedBoundarySetup,
   .calculateKuboTwistResponse, .retainKuboFormula, .stateThermodynamicAveragingSetup,
   .calculateBoundaryInsensitivity, .retainAveragingFormula, .stateIntegerQuantizationSetup,
   .calculateIntegerTopology, .retainIntegerFormula, .calculateBulkTransportScope]

def completeScopedResultDependencySteps : List StepId :=
  [.assembleCompleteScopedResult, .deriveKuboTwistResult, .stateTwistedBoundarySetup,
   .calculateKuboTwistResponse, .retainKuboFormula, .deriveThermodynamicAveragingResult,
   .stateThermodynamicAveragingSetup, .calculateBoundaryInsensitivity,
   .retainAveragingFormula, .deriveIntegerQuantizedBulkHallResult,
   .stateIntegerQuantizationSetup, .calculateIntegerTopology, .retainIntegerFormula,
   .deriveDeformationStabilityResult, .stateDeformationStabilitySetup,
   .calculateDeformationStability, .deriveConditionalFractionalTopologicalResult,
   .stateFractionalDegenerateSetup, .calculateDegenerateChernAverage,
   .retainFractionalFormula, .deriveParentStateScenarioAssessment, .stateParentStateSetup,
   .calculateParentStateScenario, .retainParentStateFormula,
   .recordParentStateNonrigorousStatus, .deriveBulkTransportScopeResult,
   .calculateBulkTransportScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .twistedBoundarySetup, expectedSteps := [.stateTwistedBoundarySetup] },
   { claim := .KuboTwistCalculation, expectedSteps := [.calculateKuboTwistResponse] },
   { claim := .KuboFormula, expectedSteps := KuboFormulaDependencySteps },
   { claim := .KuboTwistResult, expectedSteps := KuboTwistResultDependencySteps },
   { claim := .thermodynamicAveragingSetup, expectedSteps := [.stateThermodynamicAveragingSetup] },
   { claim := .boundaryInsensitivityCalculation, expectedSteps := [.calculateBoundaryInsensitivity] },
   { claim := .averagingFormula, expectedSteps := averagingFormulaDependencySteps },
   { claim := .thermodynamicAveragingResult, expectedSteps := thermodynamicAveragingResultDependencySteps },
   { claim := .integerQuantizationSetup, expectedSteps := [.stateIntegerQuantizationSetup] },
   { claim := .integerTopologicalCalculation, expectedSteps := [.calculateIntegerTopology] },
   { claim := .integerFormula, expectedSteps := integerFormulaDependencySteps },
   { claim := .integerQuantizedBulkHallResult, expectedSteps := integerQuantizedBulkHallResultDependencySteps },
   { claim := .deformationStabilitySetup, expectedSteps := [.stateDeformationStabilitySetup] },
   { claim := .deformationStabilityCalculation, expectedSteps := [.calculateDeformationStability] },
   { claim := .deformationStabilityResult, expectedSteps := deformationStabilityResultDependencySteps },
   { claim := .fractionalDegenerateSetup, expectedSteps := [.stateFractionalDegenerateSetup] },
   { claim := .fractionalDegenerateCalculation, expectedSteps := [.calculateDegenerateChernAverage] },
   { claim := .fractionalFormula, expectedSteps := fractionalFormulaDependencySteps },
   { claim := .conditionalFractionalTopologicalResult, expectedSteps := conditionalFractionalTopologicalResultDependencySteps },
   { claim := .parentStateSetup, expectedSteps := [.stateParentStateSetup] },
   { claim := .parentStateCalculation, expectedSteps := [.calculateParentStateScenario] },
   { claim := .parentStateFormula, expectedSteps := parentStateFormulaDependencySteps },
   { claim := .parentStateNonrigorousStatus, expectedSteps := [.recordParentStateNonrigorousStatus] },
   { claim := .parentStateScenarioAssessment, expectedSteps := parentStateScenarioAssessmentDependencySteps },
   { claim := .bulkTransportScopeCalculation, expectedSteps := [.calculateBulkTransportScope] },
   { claim := .bulkTransportScopeResult, expectedSteps := bulkTransportScopeResultDependencySteps },
   { claim := .completeScopedResult, expectedSteps := completeScopedResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .twistedBoundarySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .KuboTwistCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .KuboFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .KuboTwistResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .thermodynamicAveragingSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .boundaryInsensitivityCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .averagingFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .thermodynamicAveragingResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .integerQuantizationSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .integerTopologicalCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .integerFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .integerQuantizedBulkHallResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .deformationStabilitySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .deformationStabilityCalculation,
     expectedStatuses := [.deformationArgument] },
   { claim := .deformationStabilityResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult, .deformationArgument] },
   { claim := .fractionalDegenerateSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .fractionalDegenerateCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .fractionalFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .conditionalFractionalTopologicalResult,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple, .controlledApproximation, .paperDerivation] },
   { claim := .parentStateSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .parentStateCalculation,
     expectedStatuses := [.authorExpectation] },
   { claim := .parentStateFormula,
     expectedStatuses := [.paperDerivation, .interpretiveInference, .physicalPrinciple, .controlledApproximation, .authorExpectation] },
   { claim := .parentStateNonrigorousStatus,
     expectedStatuses := [.authorExpectation] },
   { claim := .parentStateScenarioAssessment,
     expectedStatuses := [.openObligation, .interpretiveInference, .physicalPrinciple, .controlledApproximation, .paperDerivation, .authorExpectation] },
   { claim := .bulkTransportScopeCalculation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .bulkTransportScopeResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple, .importedResult, .interpretiveInference] },
   { claim := .completeScopedResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult, .deformationArgument, .interpretiveInference, .controlledApproximation, .openObligation, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .twistedBoundaryKubo, expectedRoutes := [] },
   { route := .thermodynamicAveraging, expectedRoutes := [.twistedBoundaryKubo] },
   { route := .integerQuantization, expectedRoutes := [.thermodynamicAveraging] },
   { route := .deformationStability, expectedRoutes := [.integerQuantization] },
   { route := .fractionalDegenerateGroundSpace, expectedRoutes := [] },
   { route := .parentStateScenario, expectedRoutes := [.fractionalDegenerateGroundSpace] },
   { route := .bulkTransportScope, expectedRoutes := [.integerQuantization] },
   { route := .completeScopedResult, expectedRoutes := [.deformationStability, .parentStateScenario, .bulkTransportScope] }]

inductive BoundaryId where
  | responseCurvatureNotSameOrderChernNormalization
  | namedTopologicalHallNotPrintedFormulas
  | finiteGapNotTwistIndependence
  | integerTwistAverageNotPointwiseQuantization
  | nondegenerateIntegerRouteNotFractionalResponse
  | degeneracyNotTopologicalChernSum
  | parentCountingNotRigorousGroundStateDerivation
  | bulkTopologicalResponseNotEdgeCurrent
  | interactionsDisorderNotSpectralGap
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .responseCurvatureNotSameOrderChernNormalization =>
      PaperFidelity.Separates
        (orientedConstantReadout.FormulaDomainAt ∧ orientedConstantReadout.EquationTwoEightAt ∧
          orientedConstantReadout.EquationTwoNineAt)
        (SameOrderCurvatureNormalizationAt orientedConstantReadout)
  | .namedTopologicalHallNotPrintedFormulas =>
      PaperFidelity.Separates
        (NamedTopologicalHallOutputAt wrongNamedHallTopologicalFormulaReadout)
        wrongNamedHallTopologicalFormulaReadout.SourceFormulaAt
  | .finiteGapNotTwistIndependence =>
      PaperFidelity.Separates
        finiteGapWithoutTwistIndependence.HasFiniteTwistGapAt
        finiteGapWithoutTwistIndependence.HasBoundaryTwistIndependenceAt
  | .integerTwistAverageNotPointwiseQuantization =>
      PaperFidelity.Separates
        finiteGapWithoutTwistIndependence.HasIntegerTwistAverageAt
        finiteGapWithoutTwistIndependence.HasBoundaryTwistIndependenceAt
  | .nondegenerateIntegerRouteNotFractionalResponse =>
      PaperFidelity.Separates
        completeReducedNTWReadout.HasNondegenerateIntegerRouteAt
        completeReducedNTWReadout.HasFractionalResponseAt
  | .degeneracyNotTopologicalChernSum =>
      PaperFidelity.Separates
        degeneracyWithoutChernSum.HasDegenerateGroundSectorAt
        degeneracyWithoutChernSum.HasTopologicalChernSumAt
  | .parentCountingNotRigorousGroundStateDerivation =>
      PaperFidelity.Separates
        degeneracyWithoutChernSum.HasParentStateCountingScenarioAt
        degeneracyWithoutChernSum.HasRigorousParentStateDerivationAt
  | .bulkTopologicalResponseNotEdgeCurrent =>
      PaperFidelity.Separates
        completeReducedNTWReadout.HasBulkTopologicalResponseAt
        completeReducedNTWReadout.HasEdgeCurrentCalculationAt
  | .interactionsDisorderNotSpectralGap =>
      PaperFidelity.Separates
        interactionsAndDisorderWithoutGap.AllowsInteractionsAndDisorderAt
        interactionsAndDisorderWithoutGap.HasFiniteTwistGapAt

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
  | responseCurvatureNotSameOrderChernNormalization =>
      exact nonzero_curvature_retains_response_but_rejects_same_order_normalization
  | namedTopologicalHallNotPrintedFormulas =>
      exact named_topological_Hall_output_does_not_supply_printed_formulas
  | finiteGapNotTwistIndependence =>
      exact a_finite_gap_does_not_by_itself_supply_boundary_twist_independence
  | integerTwistAverageNotPointwiseQuantization =>
      exact an_integer_twist_average_does_not_imply_pointwise_finite_volume_quantization
  | nondegenerateIntegerRouteNotFractionalResponse =>
      exact the_nondegenerate_integer_route_does_not_produce_fractional_response
  | degeneracyNotTopologicalChernSum =>
      exact degeneracy_alone_does_not_supply_a_topological_Chern_sum
  | parentCountingNotRigorousGroundStateDerivation =>
      exact a_parent_state_counting_scenario_is_not_a_rigorous_ground_state_derivation
  | bulkTopologicalResponseNotEdgeCurrent =>
      exact a_bulk_topological_result_does_not_calculate_edge_currents
  | interactionsDisorderNotSpectralGap =>
      exact allowing_interactions_and_disorder_does_not_prove_that_a_gap_exists

theorem fidelity_certificate
    {T : NTWTypes}
    (context : SemanticContext T)
    (twistedBoundaryKubo : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twistedBoundaryKubo)
    (thermodynamicAveraging : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermodynamicAveraging)
    (integerQuantization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .integerQuantization)
    (deformationStability : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .deformationStability)
    (fractionalDegenerateGroundSpace : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fractionalDegenerateGroundSpace)
    (parentStateScenario : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parentStateScenario)
    (bulkTransportScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .bulkTransportScope)
    (completeScopedResult : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | twistedBoundaryKubo => exact twistedBoundaryKubo
  | thermodynamicAveraging => exact thermodynamicAveraging
  | integerQuantization => exact integerQuantization
  | deformationStability => exact deformationStability
  | fractionalDegenerateGroundSpace => exact fractionalDegenerateGroundSpace
  | parentStateScenario => exact parentStateScenario
  | bulkTransportScope => exact bulkTransportScope
  | completeScopedResult => exact completeScopedResult

end Fidelity

namespace SemanticContext

theorem certified_kubo_route_retains_actual_many_body_spectral_response
    {T : NTWTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twistedBoundaryKubo) (theta phi : Real) :
    (context.framework.originalVelocitySpectralDataAt context.framework.selectedHamiltonian
      context.framework.selectedGroundState theta phi).NonvacuousSpectralResponseAt
        (context.framework.groundFermiEnergyAt context.framework.selectedGroundSector theta phi)
        (context.framework.gapRadiusValueAt context.framework.selectedGap theta phi) ∧
    ∀ index,
      (context.framework.originalVelocitySpectralDataAt context.framework.selectedHamiltonian
        context.framework.selectedGroundState theta phi).occupied index ↔
          index = context.framework.groundStateIndexAt context.framework.selectedGroundState theta phi := by
  have result : context.interpretAtom .KuboTwistResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .twistedBoundaryKubo .KuboTwistResult (.atom .KuboTwistResult) certificate
      (by change ClaimId.KuboTwistResult ∈ twistedBoundaryKuboRoute.outputs; decide) (by rfl)
  exact ⟨context.framework.kubo_result_has_nonvacuous_many_body_spectral_response result theta phi,
    context.framework.kubo_result_has_a_single_ground_state_at_each_twist result theta phi⟩

theorem certified_kubo_route_retains_coherent_twist_hamiltonian
    {T : NTWTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twistedBoundaryKubo) (theta phi : Real) :
    context.framework.ShiftedHamiltonianCoherenceAt context.framework.selectedHamiltonian
      context.framework.selectedGroundState theta phi := by
  have result : context.interpretAtom .KuboTwistResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .twistedBoundaryKubo .KuboTwistResult (.atom .KuboTwistResult) certificate
      (by change ClaimId.KuboTwistResult ∈ twistedBoundaryKuboRoute.outputs; decide) (by rfl)
  exact context.framework.kubo_result_retains_coherent_twist_hamiltonian result theta phi

theorem certified_averaging_route_retains_integrable_oriented_curvature
    {T : NTWTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermodynamicAveraging) :
    PhysicsLogic.Framework.TwistCurvatureResponse.TorusIntegrableAt
      context.framework.hallTopologicalFormulaReadout.twistCurvatureBracketValueAt ∧
    context.framework.hallTopologicalFormulaReadout.NormalizedTwistCurvatureIntegralAt := by
  have result : context.interpretAtom .thermodynamicAveragingResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .thermodynamicAveraging .thermodynamicAveragingResult (.atom .thermodynamicAveragingResult)
      certificate
      (by change ClaimId.thermodynamicAveragingResult ∈ thermodynamicAveragingRoute.outputs; decide) (by rfl)
  exact context.framework.averaging_result_retains_integrable_oriented_curvature result

end SemanticContext

end PhysicsLogic.Papers.NiuThoulessWu1985
