import PhysicsLogic.Papers.THooft1974.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for THooft1974

Gauge-invariant source counting, exact topological weight equations, fixed-rescaled-coupling trajectories, planar selection, dual string analogy, light-cone reconstruction, conditional binding, and finite-rank scope remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.THooft1974

open PhysicsLogic.Logic

namespace Fidelity

open TopologicalWeightFormulaReadout.Countermodels
open PlanarGaugeFramework.Countermodels

def indexResultDependencySteps : List StepId :=
  [.deriveIndexResult, .stateCountingSetup, .supplyIndexCalculation]

def topologicalWeightSourceFormulaDependencySteps : List StepId :=
  [.retainTopologicalWeightSourceFormula, .supplyWeightCalculation]

def topologyClassificationDependencySteps : List StepId :=
  [.deriveTopologyClassification, .supplySurfaceCalculation,
   .retainTopologicalWeightSourceFormula, .supplyWeightCalculation]

def asymptoticOrganizationDependencySteps : List StepId :=
  [.deriveAsymptoticOrganization, .deriveTopologyClassification, .supplySurfaceCalculation,
   .retainTopologicalWeightSourceFormula, .supplyWeightCalculation, .stateRankTrajectory,
   .stateRankFamilyVariation, .stateHadronicObservable, .stateNonleadingContribution,
   .supplyDominanceCalculation]

def planarLeadingResultDependencySteps : List StepId :=
  [.derivePlanarLeadingResult, .deriveTopologyClassification, .supplySurfaceCalculation,
   .retainTopologicalWeightSourceFormula, .supplyWeightCalculation, .stateRankTrajectory,
   .stateLeadingSetup, .supplyDominanceCalculation]

def dualComparisonDependencySteps : List StepId :=
  [.deriveDualComparison, .deriveTopologyClassification, .supplySurfaceCalculation,
   .retainTopologicalWeightSourceFormula, .supplyWeightCalculation, .stateMeshSurface,
   .supplyDualCalculation]

def blockRepresentationDependencySteps : List StepId :=
  [.deriveBlockRepresentation, .derivePlanarLeadingResult, .deriveTopologyClassification,
   .supplySurfaceCalculation, .retainTopologicalWeightSourceFormula, .supplyWeightCalculation,
   .stateRankTrajectory, .stateLeadingSetup, .supplyDominanceCalculation,
   .stateLightConeSetup, .supplyLightConeCalculation]

def hamiltonianEstablishedDependencySteps : List StepId :=
  [.establishPlanarHamiltonian, .deriveBlockRepresentation, .derivePlanarLeadingResult,
   .deriveTopologyClassification, .supplySurfaceCalculation,
   .retainTopologicalWeightSourceFormula, .supplyWeightCalculation, .stateRankTrajectory,
   .stateLeadingSetup, .supplyDominanceCalculation, .stateLightConeSetup,
   .supplyLightConeCalculation, .stateHamiltonianSetup, .supplyHamiltonianCalculation]

def bindingConclusionDependencySteps : List StepId :=
  [.deriveConditionalBinding, .establishPlanarHamiltonian, .deriveBlockRepresentation,
   .derivePlanarLeadingResult, .deriveTopologyClassification, .supplySurfaceCalculation,
   .retainTopologicalWeightSourceFormula, .supplyWeightCalculation, .stateRankTrajectory,
   .stateLeadingSetup, .supplyDominanceCalculation, .stateLightConeSetup,
   .supplyLightConeCalculation, .stateHamiltonianSetup, .supplyHamiltonianCalculation,
   .stateQuarkSector, .stateBindingBridge, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .countingSetup, expectedSteps := [.stateCountingSetup] },
   { claim := .indexCalculation, expectedSteps := [.supplyIndexCalculation] },
   { claim := .indexResult, expectedSteps := indexResultDependencySteps },
   { claim := .surfaceCalculation, expectedSteps := [.supplySurfaceCalculation] },
   { claim := .weightCalculation, expectedSteps := [.supplyWeightCalculation] },
   { claim := .topologicalWeightSourceFormula, expectedSteps := topologicalWeightSourceFormulaDependencySteps },
   { claim := .topologyClassification, expectedSteps := topologyClassificationDependencySteps },
   { claim := .rankTrajectory, expectedSteps := [.stateRankTrajectory] },
   { claim := .familyVariation, expectedSteps := [.stateRankFamilyVariation] },
   { claim := .observableAvailable, expectedSteps := [.stateHadronicObservable] },
   { claim := .nonleadingWitness, expectedSteps := [.stateNonleadingContribution] },
   { claim := .leadingSetup, expectedSteps := [.stateLeadingSetup] },
   { claim := .dominanceCalculation, expectedSteps := [.supplyDominanceCalculation] },
   { claim := .asymptoticOrganization, expectedSteps := asymptoticOrganizationDependencySteps },
   { claim := .planarLeadingResult, expectedSteps := planarLeadingResultDependencySteps },
   { claim := .meshSurface, expectedSteps := [.stateMeshSurface] },
   { claim := .dualCalculation, expectedSteps := [.supplyDualCalculation] },
   { claim := .dualComparison, expectedSteps := dualComparisonDependencySteps },
   { claim := .lightConeSetup, expectedSteps := [.stateLightConeSetup] },
   { claim := .lightConeCalculation, expectedSteps := [.supplyLightConeCalculation] },
   { claim := .blockRepresentation, expectedSteps := blockRepresentationDependencySteps },
   { claim := .hamiltonianSetup, expectedSteps := [.stateHamiltonianSetup] },
   { claim := .hamiltonianCalculation, expectedSteps := [.supplyHamiltonianCalculation] },
   { claim := .hamiltonianEstablished, expectedSteps := hamiltonianEstablishedDependencySteps },
   { claim := .quarkSector, expectedSteps := [.stateQuarkSector] },
   { claim := .bindingBridge, expectedSteps := [.stateBindingBridge] },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .bindingConclusion, expectedSteps := bindingConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .countingSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .indexCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .indexResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .surfaceCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .weightCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .topologicalWeightSourceFormula,
     expectedStatuses := [.paperDerivation] },
   { claim := .topologyClassification,
     expectedStatuses := [.paperDerivation] },
   { claim := .rankTrajectory,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .familyVariation,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .observableAvailable,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .nonleadingWitness,
     expectedStatuses := [.paperDerivation] },
   { claim := .leadingSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .dominanceCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .asymptoticOrganization,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple] },
   { claim := .planarLeadingResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .meshSurface,
     expectedStatuses := [.paperDerivation] },
   { claim := .dualCalculation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .dualComparison,
     expectedStatuses := [.interpretiveInference, .paperDerivation] },
   { claim := .lightConeSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .lightConeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .blockRepresentation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .hamiltonianSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .hamiltonianCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .hamiltonianEstablished,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .quarkSector,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .bindingBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .scopeAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .bindingConclusion,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple, .controlledApproximation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .indexCounting, expectedRoutes := [] },
   { route := .topologicalRankCounting, expectedRoutes := [] },
   { route := .planarLargeRankDominance, expectedRoutes := [.topologicalRankCounting] },
   { route := .dualStringComparison, expectedRoutes := [.topologicalRankCounting] },
   { route := .lightConeSurfaceRepresentation, expectedRoutes := [.planarLargeRankDominance] },
   { route := .planarHamiltonian, expectedRoutes := [.lightConeSurfaceRepresentation] },
   { route := .bindingAndScope, expectedRoutes := [.planarHamiltonian] }]

inductive BoundaryId where
  | partialTopologyFormulasNotTopologicalWeight
  | fixedTrajectoryNotTopologicalDominance
  | planarDiagramNotLeadingRankOrder
  | topologicalAnalogyNotContinuumStringBridge
  | planarHamiltonianNotDiscreteSpectrum
  | finiteRankLeadingOrderNotExact
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .partialTopologyFormulasNotTopologicalWeight =>
      PaperFidelity.Separates
        ((missingVertexDotCount.EquationThreeTwoAt ∧ missingVertexDotCount.EquationThreeFourAt ∧ missingVertexDotCount.EquationThreeFiveAt ∧ missingVertexDotCount.EquationThreeSevenAt))
        (missingVertexDotCount.EquationThreeSixAt)
  | .fixedTrajectoryNotTopologicalDominance =>
      PaperFidelity.Separates
        (HasFixedRescaledTrajectoryAt fixedTrajectoryWithoutTopologicalDominance)
        (HasTopologicalSelectionAt fixedTrajectoryWithoutTopologicalDominance)
  | .planarDiagramNotLeadingRankOrder =>
      PaperFidelity.Separates
        ((HasTopologicalSelectionAt planarTwoBoundaryNonleadingReadout ∧ planarTwoBoundaryNonleadingReadout.selectedHandleCountValue = 0))
        (HasPlanarLeadingOrderAt planarTwoBoundaryNonleadingReadout)
  | .topologicalAnalogyNotContinuumStringBridge =>
      PaperFidelity.Separates
        (HasTopologicalStringAnalogyAt completeReducedPlanarGaugeReadout)
        (HasContinuumStringBridgeAt completeReducedPlanarGaugeReadout)
  | .planarHamiltonianNotDiscreteSpectrum =>
      PaperFidelity.Separates
        (HasPlanarHamiltonianReconstructionAt completeReducedPlanarGaugeReadout)
        (HasDiscreteInteractingSpectrumAt completeReducedPlanarGaugeReadout)
  | .finiteRankLeadingOrderNotExact =>
      PaperFidelity.Separates
        ((HasPlanarLeadingOrderAt completeReducedPlanarGaugeReadout ∧ HasFiniteRankCorrectionAccountingAt completeReducedPlanarGaugeReadout))
        (HasFiniteRankLeadingExactnessAt completeReducedPlanarGaugeReadout)

set_option maxRecDepth 2200000 in
set_option maxHeartbeats 2000000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | partialTopologyFormulasNotTopologicalWeight =>
      have witness := equations_three_two_four_five_and_seven_do_not_supply_three_six_without_vertex_dot_count
      exact ⟨⟨witness.2.2.1, witness.2.2.2.1, witness.2.2.2.2.1, witness.2.2.2.2.2.1⟩, witness.2.2.2.2.2.2.2⟩
  | fixedTrajectoryNotTopologicalDominance =>
      exact fixed_rescaled_coupling_does_not_supply_topological_dominance
  | planarDiagramNotLeadingRankOrder =>
      have witness := planar_diagram_label_does_not_establish_leading_order
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.2.2⟩
  | topologicalAnalogyNotContinuumStringBridge =>
      exact topological_string_analogy_does_not_supply_continuum_bridge
  | planarHamiltonianNotDiscreteSpectrum =>
      exact planar_hamiltonian_does_not_supply_discrete_spectrum
  | finiteRankLeadingOrderNotExact =>
      have witness := large_rank_leading_order_need_not_be_exact_at_finite_rank
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩

theorem fidelity_certificate
    {T : THooftTypes}
    (context : SemanticContext T)
    (indexCounting : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .indexCounting)
    (topologicalRankCounting : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .topologicalRankCounting)
    (planarLargeRankDominance : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .planarLargeRankDominance)
    (dualStringComparison : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dualStringComparison)
    (lightConeSurfaceRepresentation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lightConeSurfaceRepresentation)
    (planarHamiltonian : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .planarHamiltonian)
    (bindingAndScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .bindingAndScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | indexCounting => exact indexCounting
  | topologicalRankCounting => exact topologicalRankCounting
  | planarLargeRankDominance => exact planarLargeRankDominance
  | dualStringComparison => exact dualStringComparison
  | lightConeSurfaceRepresentation => exact lightConeSurfaceRepresentation
  | planarHamiltonian => exact planarHamiltonian
  | bindingAndScope => exact bindingAndScope

end Fidelity

end PhysicsLogic.Papers.THooft1974

