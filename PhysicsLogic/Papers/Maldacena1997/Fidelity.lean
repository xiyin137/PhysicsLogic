import PhysicsLogic.Papers.Maldacena1997.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Maldacena's 1997 Conjecture

The checked ledgers preserve the difference between the D3 decoupling-sector
result, the full-quantum duality conjecture, its unresolved AdS boundary
condition, conditional strong/weak observable transfer, and the interpretive
nonperturbative-definition proposal. Physical countermodels prevent matched
symmetries or couplings, fixed Higgs scale, a named metric calculation,
incomplete curvature control, or reliability alone from acquiring unearned
conclusions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Maldacena1997

open PhysicsLogic.Logic

namespace Fidelity

universe u v w x y z

/-- The actual D3-sector result retains its independently needed source steps. -/
def d3SectorDependencySteps : List StepId :=
  [
    .concludeSupergravitySector,
    .identifyWorldvolumeTheory,
    .specifyD3Setup,
    .takeDecouplingLimit,
    .interpretFixedUAsHiggsScale,
    .selectSuperconformalPoint,
    .deriveCoincidentBranes,
    .decomposeOpenStringLowEnergyTheory,
    .takeNearHorizonLimit,
    .dropHarmonicConstantTerm,
    .stateFullD3MetricEquation,
    .decomposeClosedStringLowEnergyTheory,
    .establishSupergravityRegime,
    .deriveRadiusScaling,
    .enterStrongCouplingRegime,
    .useWorldvolumeUnitarity,
    .retainFiniteProperExcitations,
    .computeProperEnergyScaling,
    .inferHawkingFlux,
    .inferFiniteHawkingTemperature,
    .retainFiniteNearExtremalHorizon,
    .fixNearExtremalEnergyDensity,
    .deriveNearExtremalHorizonRelation,
    .retainFixedNearExtremalHorizon
  ]

/-- Leaving the AdS boundary condition open inherits the near-horizon setup. -/
def boundaryOpenProblemDependencySteps : List StepId :=
  [
    .leaveBoundaryConditionOpen,
    .requireBoundaryCondition,
    .takeNearHorizonLimit,
    .specifyD3Setup,
    .takeDecouplingLimit,
    .dropHarmonicConstantTerm,
    .stateFullD3MetricEquation
  ]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [
    { claim := .supergravitySector,
      expectedSteps := d3SectorDependencySteps },
    { claim := .fullDualityConjecture,
      expectedSteps := [.formulateFullDualityConjecture] },
    { claim := .boundaryOpenProblem,
      expectedSteps := boundaryOpenProblemDependencySteps },
    { claim := .conditionalObservableTransfer,
      expectedSteps := [.transferBulkCalculation] },
    { claim := .nonperturbativeDefinitionProposal,
      expectedSteps := [.proposeNonperturbativeDefinition] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [
    { claim := .supergravitySector,
      expectedStatuses :=
        [.paperDerivation, .definition, .controlledApproximation,
          .physicalPrinciple, .deferredCalculation, .importedResult] },
    { claim := .fullDualityConjecture,
      expectedStatuses := [.conjecture] },
    { claim := .boundaryOpenProblem,
      expectedStatuses :=
        [.openObligation, .physicalPrinciple, .deferredCalculation,
          .definition, .controlledApproximation, .paperDerivation] },
    { claim := .conditionalObservableTransfer,
      expectedStatuses := [.logicalRule] },
    { claim := .nonperturbativeDefinitionProposal,
      expectedStatuses := [.interpretiveInference] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [
    { route := .d3Decoupling, expectedRoutes := [] },
    { route := .exactDuality, expectedRoutes := [.d3Decoupling] },
    { route := .strongWeakCalculation, expectedRoutes := [.d3Decoupling] },
    { route := .interpretation, expectedRoutes := [] }
  ]

inductive BoundaryId where
  | fixedHiggsScaleNotSuperconformalPoint
  | radialCoordinateNotBraneSeparation
  | directFrameLargeCouplingNotFullCurvatureControl
  | namedMetricCalculationNotPrintedEquation
  | reliabilityNotSelectedEnergyWindow
  | matchedEvidenceNotDualityConjecture
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .fixedHiggsScaleNotSuperconformalPoint =>
      PaperFidelity.Separates
        (D3Framework.Countermodels.fixedNonzeroHiggsProfile.FixedHiggsExpectationScale ∧
          D3Framework.Countermodels.fixedNonzeroHiggsProfile.FixedStretchedStringMass)
        D3Framework.Countermodels.fixedNonzeroHiggsProfile.AtSuperconformalPoint
  | .radialCoordinateNotBraneSeparation =>
      PaperFidelity.Separates
        (D3Framework.Countermodels.fixedNonzeroHiggsProfile.bulkRadialCoordinate 0 = 2 ∧
          D3Framework.Countermodels.fixedNonzeroHiggsProfile.interBraneSeparation 0 = 1)
        (D3Framework.Countermodels.fixedNonzeroHiggsProfile.bulkRadialCoordinate 0 =
          D3Framework.Countermodels.fixedNonzeroHiggsProfile.interBraneSeparation 0)
  | .directFrameLargeCouplingNotFullCurvatureControl =>
      PaperFidelity.Separates
        (D3Framework.Countermodels.TestScaleIsLarge ((2 : Real) * (2 : Nat)))
        (((2 : Real) ≤ 1 ∧
            D3Framework.Countermodels.TestScaleIsLarge
              ((2 : Real) * (2 : Nat))) ∨
          (1 < (2 : Real) ∧
            D3Framework.Countermodels.TestScaleIsLarge
              ((2 : Nat) / (2 : Real))))
  | .namedMetricCalculationNotPrintedEquation =>
      PaperFidelity.Separates
        (D3Framework.Countermodels.namedFullD3MetricCalculation ())
        D3Framework.Countermodels.energyWindowCountermodel.EquationTwoTwoFullD3MetricFormula
  | .reliabilityNotSelectedEnergyWindow =>
      PaperFidelity.Separates
        (D3Framework.Countermodels.energyWindowCountermodel.SupergravityReliableAtLargeN ∧
          D3Framework.Countermodels.energyWindowCountermodel.admissibleBoundaryCondition () ∧
            D3Framework.Countermodels.energyWindowCountermodel.localSupergravityComputes ())
        (D3Framework.Countermodels.energyWindowCountermodel.LocalSupergravityProcessEnergyWindow ())
  | .matchedEvidenceNotDualityConjecture =>
      PaperFidelity.Separates
        (D3Framework.Countermodels.positiveCouplingEvidenceWithoutDuality.CoreDualityEvidence ∧
          0 < D3Framework.Countermodels.positiveCouplingEvidenceWithoutDuality.scaling.stringCouplingStrength)
        D3Framework.Countermodels.positiveCouplingEvidenceWithoutDuality.FullQuantumDualityConjecture

set_option maxRecDepth 100000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | fixedHiggsScaleNotSuperconformalPoint =>
      rcases
          D3Framework.Countermodels.fixed_higgs_scale_does_not_select_superconformal_point with
        ⟨fixedHiggs, fixedString, notSuperconformal⟩
      exact ⟨⟨fixedHiggs, fixedString⟩, notSuperconformal⟩
  | radialCoordinateNotBraneSeparation =>
      exact
        ⟨by norm_num [D3Framework.Countermodels.fixedNonzeroHiggsProfile],
          D3Framework.Countermodels.bulk_radial_coordinate_is_not_interbrane_separation⟩
  | directFrameLargeCouplingNotFullCurvatureControl =>
      exact
        D3Framework.Countermodels.large_gn_alone_does_not_establish_curvature_control
  | namedMetricCalculationNotPrintedEquation =>
      exact
        D3Framework.Countermodels.named_d3_metric_calculation_does_not_supply_equation_two_two_formula
  | reliabilityNotSelectedEnergyWindow =>
      rcases
          D3Framework.Countermodels.reliability_boundary_and_calculation_do_not_supply_local_energy_window with
        ⟨reliability, boundary, calculation, notWindow⟩
      exact ⟨⟨reliability, boundary, calculation⟩, notWindow⟩
  | matchedEvidenceNotDualityConjecture =>
      rcases
          D3Framework.Countermodels.matched_symmetry_and_coupling_evidence_do_not_establish_duality with
        ⟨evidence, positiveCoupling, notDuality⟩
      exact ⟨⟨evidence, positiveCoupling⟩, notDuality⟩

/-- Every certified branch remains an explicit premise of the fidelity claim. -/
theorem fidelity_certificate
    {Boundary : Type u} {Observable : Type v} {Value : Type w}
    {Symmetry : Type x} {Coupling : Type y} {Effect : Type z}
    (context :
      SemanticContext Boundary Observable Value Symmetry Coupling Effect)
    (decoupling :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .d3Decoupling)
    (duality :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactDuality)
    (calculation :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .strongWeakCalculation)
    (interpretation :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .interpretation) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | d3Decoupling => exact decoupling
  | exactDuality => exact duality
  | strongWeakCalculation => exact calculation
  | interpretation => exact interpretation

end Fidelity

end PhysicsLogic.Papers.Maldacena1997
