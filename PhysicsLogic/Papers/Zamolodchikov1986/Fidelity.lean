import PhysicsLogic.Papers.Zamolodchikov1986.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Zamolodchikov1986

Two-dimensional field-theory and stress-tensor assumptions, printed correlator formulas, the running c-function, a separately calculated gradient identity, coupling-metric positivity, RG integration, and fixed-point central charges remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Zamolodchikov1986

open PhysicsLogic.Logic

namespace Fidelity

open CTheoremFramework.Countermodels

def positiveRunningCDependencySteps : List StepId :=
  [.derivePositiveRunningC, .stateFlowSetup, .constructCorrelatorCFunction,
   .linkRunningCToCorrelatorCFunction, .supplyCFunctionPositivity]

def pointwiseNonincreaseDependencySteps : List StepId :=
  [.derivePointwiseNonincrease, .stateFlowSetup, .constructCorrelatorCFunction,
   .supplyStressTensorCalculation, .supplyMetricPositivity]

def strictAwayDependencySteps : List StepId :=
  [.deriveStrictDecreaseAwayFromFixedPoints, .stateFlowSetup, .constructCorrelatorCFunction,
   .supplyStressTensorCalculation, .supplyMetricPositivity]

def runningNonincreaseDependencySteps : List StepId :=
  [.deriveRunningNonincrease, .linkRunningCToCorrelatorCFunction, .derivePointwiseNonincrease,
   .stateFlowSetup, .constructCorrelatorCFunction, .supplyStressTensorCalculation,
   .supplyMetricPositivity, .deriveStrictDecreaseAwayFromFixedPoints,
   .supplyIntegrationCalculation]

def strictRunningOrderDependencySteps : List StepId :=
  [.deriveStrictRunningOrder, .linkRunningCToCorrelatorCFunction, .derivePointwiseNonincrease,
   .stateFlowSetup, .constructCorrelatorCFunction, .supplyStressTensorCalculation,
   .supplyMetricPositivity, .deriveStrictDecreaseAwayFromFixedPoints,
   .supplyIntegrationCalculation]

def fixedPointCalculationDependencySteps : List StepId :=
  [.deriveFixedPointCentralChargeCalculation, .stateFlowSetup, .constructCorrelatorCFunction,
   .linkRunningCToCorrelatorCFunction, .supplyVanishingBetaContractionCalculation,
   .supplyFixedPointStressTensorCoefficientCalculation]

def fixedPointStationarityDependencySteps : List StepId :=
  [.deriveFixedPointStationarity, .stateFlowSetup,
   .supplyFixedPointPerturbativeExpansion]

def endpointIdentificationDependencySteps : List StepId :=
  [.identifyEndpointCentralCharges, .stateFlowSetup, .deriveFixedPointCentralChargeCalculation,
   .constructCorrelatorCFunction, .linkRunningCToCorrelatorCFunction,
   .supplyVanishingBetaContractionCalculation,
   .supplyFixedPointStressTensorCoefficientCalculation]

def centralChargeOrderDependencySteps : List StepId :=
  [.deriveStrictCentralChargeOrder, .deriveStrictRunningOrder,
   .linkRunningCToCorrelatorCFunction, .derivePointwiseNonincrease, .stateFlowSetup,
   .constructCorrelatorCFunction, .supplyStressTensorCalculation, .supplyMetricPositivity,
   .deriveStrictDecreaseAwayFromFixedPoints, .supplyIntegrationCalculation,
   .identifyEndpointCentralCharges, .deriveFixedPointCentralChargeCalculation,
   .supplyVanishingBetaContractionCalculation,
   .supplyFixedPointStressTensorCoefficientCalculation]

def sharedMonotonicityDependencySteps : List StepId :=
  [.realizeSharedEndpointMonotonicity, .stateFlowSetup, .deriveRunningNonincrease,
   .linkRunningCToCorrelatorCFunction, .derivePointwiseNonincrease,
   .constructCorrelatorCFunction, .supplyStressTensorCalculation, .supplyMetricPositivity,
   .deriveStrictDecreaseAwayFromFixedPoints, .supplyIntegrationCalculation,
   .identifyEndpointCentralCharges, .deriveFixedPointCentralChargeCalculation,
   .supplyVanishingBetaContractionCalculation,
   .supplyFixedPointStressTensorCoefficientCalculation, .deriveStrictCentralChargeOrder,
   .deriveStrictRunningOrder]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .setup, expectedSteps := [.stateFlowSetup] },
   { claim := .correlatorCFunction, expectedSteps := [.constructCorrelatorCFunction] },
   { claim := .runningCTracks, expectedSteps := [.linkRunningCToCorrelatorCFunction] },
   { claim := .stressTensorCalculation, expectedSteps := [.supplyStressTensorCalculation] },
   { claim := .metricPositivity, expectedSteps := [.supplyMetricPositivity] },
   { claim := .cFunctionPositivity, expectedSteps := [.supplyCFunctionPositivity] },
   { claim := .positiveRunningC, expectedSteps := positiveRunningCDependencySteps },
   { claim := .pointwiseNonincrease, expectedSteps := pointwiseNonincreaseDependencySteps },
   { claim := .strictAway, expectedSteps := strictAwayDependencySteps },
   { claim := .integrationCalculation, expectedSteps := [.supplyIntegrationCalculation] },
   { claim := .runningNonincrease, expectedSteps := runningNonincreaseDependencySteps },
   { claim := .strictRunningOrder, expectedSteps := strictRunningOrderDependencySteps },
   { claim := .vanishingBetaContractions, expectedSteps := [.supplyVanishingBetaContractionCalculation] },
   { claim := .fixedPointExpansion,
     expectedSteps := [.supplyFixedPointPerturbativeExpansion] },
   { claim := .fixedPointStationarity,
     expectedSteps := fixedPointStationarityDependencySteps },
   { claim := .fixedPointCoefficient, expectedSteps := [.supplyFixedPointStressTensorCoefficientCalculation] },
   { claim := .fixedPointCalculation, expectedSteps := fixedPointCalculationDependencySteps },
   { claim := .endpointIdentification, expectedSteps := endpointIdentificationDependencySteps },
   { claim := .centralChargeOrder, expectedSteps := centralChargeOrderDependencySteps },
   { claim := .sharedMonotonicity, expectedSteps := sharedMonotonicityDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .setup,
     expectedStatuses := [.paperDerivation] },
   { claim := .correlatorCFunction,
     expectedStatuses := [.paperDerivation] },
   { claim := .runningCTracks,
     expectedStatuses := [.paperDerivation] },
   { claim := .stressTensorCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .metricPositivity,
     expectedStatuses := [.importedResult] },
   { claim := .cFunctionPositivity,
     expectedStatuses := [.paperDerivation] },
   { claim := .positiveRunningC,
     expectedStatuses := [.paperDerivation] },
   { claim := .pointwiseNonincrease,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .strictAway,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .integrationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .runningNonincrease,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .strictRunningOrder,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .vanishingBetaContractions,
     expectedStatuses := [.paperDerivation] },
   { claim := .fixedPointExpansion,
     expectedStatuses := [.paperDerivation] },
   { claim := .fixedPointStationarity,
     expectedStatuses := [.paperDerivation] },
   { claim := .fixedPointCoefficient,
     expectedStatuses := [.paperDerivation] },
   { claim := .fixedPointCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .endpointIdentification,
     expectedStatuses := [.paperDerivation] },
   { claim := .centralChargeOrder,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .sharedMonotonicity,
     expectedStatuses := [.paperDerivation, .importedResult] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .differentialDecrease, expectedRoutes := [] },
   { route := .integratedFlow, expectedRoutes := [.differentialDecrease] },
   { route := .endpointIdentification, expectedRoutes := [.differentialDecrease] },
   { route := .completeCTheorem, expectedRoutes := [.integratedFlow, .endpointIdentification] }]

inductive BoundaryId where
  | namedCorrelatorValuesNotEquationsSixAndNine
  | fieldTheorySetupNotStressTensorGradientIdentity
  | correlatorConstructionNotStressTensorGradientIdentity
  | positiveMetricAndGradientFormulaNotPositiveC
  | vanishingBetaAndDirectionalDerivativeNotStationarity
  | fixedPointCentralChargeIdentificationNotStationarity
  | normalCoordinatesNotZeroLinearExpansion
  | zeroLinearExpansionWithoutGradientIdentificationNotStationarity
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedCorrelatorValuesNotEquationsSixAndNine =>
      PaperFidelity.Separates
        ((wrongNamedCorrelatorFormula.normalizationPointSquaredValue = 1 ∧ wrongNamedCorrelatorFormula.cCoefficientValueAt () = 1))
        (wrongNamedCorrelatorFormula.SourceFormulaAt)
  | .fieldTheorySetupNotStressTensorGradientIdentity =>
      PaperFidelity.Separates
        (assumptionsWithoutCorrelationCalculation.FieldTheorySetup)
        (assumptionsWithoutCorrelationCalculation.StressTensorCorrelationCalculation)
  | .correlatorConstructionNotStressTensorGradientIdentity =>
      PaperFidelity.Separates
        ((assumptionsWithoutCorrelationCalculation.FieldTheorySetup ∧ assumptionsWithoutCorrelationCalculation.CorrelatorCFunctionConstruction ∧ assumptionsWithoutCorrelationCalculation.RunningCTracksCorrelatorCFunction))
        (assumptionsWithoutCorrelationCalculation.StressTensorCorrelationCalculation)
  | .positiveMetricAndGradientFormulaNotPositiveC =>
      PaperFidelity.Separates
        (negativeCDespitePositiveMetricReadout.HasPositiveCouplingMetric ∧
          negativeCDespitePositiveMetricReadout.RealizesDirectionalGradientFormula)
        (negativeCDespitePositiveMetricReadout.HasPositiveC)
  | .vanishingBetaAndDirectionalDerivativeNotStationarity =>
      PaperFidelity.Separates
        (nonstationaryFixedPointDespiteVanishingBeta.HasVanishingBeta ∧
          nonstationaryFixedPointDespiteVanishingBeta.HasVanishingDirectionalDerivative ∧
          nonstationaryFixedPointDespiteVanishingBeta.RealizesDirectionalGradientFormula)
        (nonstationaryFixedPointDespiteVanishingBeta.HasStationaryCGradient)
  | .fixedPointCentralChargeIdentificationNotStationarity =>
      PaperFidelity.Separates
        (nonstationaryFixedPointDespiteVanishingBeta.MatchesFixedPointCentralCharge ∧
          nonstationaryFixedPointDespiteVanishingBeta.HasPositiveC)
        (nonstationaryFixedPointDespiteVanishingBeta.HasStationaryCGradient)
  | .normalCoordinatesNotZeroLinearExpansion =>
      PaperFidelity.Separates
        (normalCoordinatesWithLinearCTerm.HasNormalCoordinateAndMetric ∧
          normalCoordinatesWithLinearCTerm.GradientReadsLinearExpansion)
        (normalCoordinatesWithLinearCTerm.HasZeroLinearExpansionTerm)
  | .zeroLinearExpansionWithoutGradientIdentificationNotStationarity =>
      PaperFidelity.Separates
        (nonstationaryFixedPointDespiteVanishingBeta.HasZeroLinearExpansionTerm ∧
          nonstationaryFixedPointDespiteVanishingBeta.HasSourceQuadraticCoefficient)
        (nonstationaryFixedPointDespiteVanishingBeta.HasStationaryCGradient)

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
  | namedCorrelatorValuesNotEquationsSixAndNine =>
      exact ⟨⟨rfl, rfl⟩, named_correlator_coefficients_do_not_supply_equations_six_and_nine⟩
  | fieldTheorySetupNotStressTensorGradientIdentity =>
      exact field_theory_assumptions_do_not_supply_gradient_identity
  | correlatorConstructionNotStressTensorGradientIdentity =>
      have witness :=
        correlator_c_function_construction_does_not_supply_gradient_identity
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | positiveMetricAndGradientFormulaNotPositiveC =>
      have witness := positive_metric_and_gradient_formula_do_not_imply_positive_c
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | vanishingBetaAndDirectionalDerivativeNotStationarity =>
      have witness := vanishing_beta_and_directional_derivative_do_not_imply_stationarity
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | fixedPointCentralChargeIdentificationNotStationarity =>
      have witness := fixed_point_central_charge_identification_does_not_imply_stationarity
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | normalCoordinatesNotZeroLinearExpansion =>
      have witness := normal_coordinates_and_metric_do_not_imply_zero_linear_c_term
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | zeroLinearExpansionWithoutGradientIdentificationNotStationarity =>
      have witness :=
        zero_linear_expansion_without_gradient_identification_does_not_imply_stationarity
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩

theorem fidelity_certificate
    {T : ZamolodchikovTypes}
    (context : SemanticContext T)
    (differentialDecrease : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .differentialDecrease)
    (integratedFlow : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .integratedFlow)
    (endpointIdentification : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .endpointIdentification)
    (completeCTheorem : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeCTheorem)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | differentialDecrease => exact differentialDecrease
  | integratedFlow => exact integratedFlow
  | endpointIdentification => exact endpointIdentification
  | completeCTheorem => exact completeCTheorem

end Fidelity

end PhysicsLogic.Papers.Zamolodchikov1986
