import PhysicsLogic.Papers.Kerr1963.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Kerr's 1963 Exterior Solution

The exact stationary exterior, printed line elements and radial relation,
asymptotic analyticity, approximate physical interpretation, missing matter
interior, and independent theory/world grounding remain logically distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kerr1963

open PhysicsLogic.Logic

namespace Fidelity

universe
  uMetric uCongruence uTetrad uCoordinate uEquation uTransformation
  uExpression uParameter uQuantity uExpansion uApproximation uLocus

def twistingAnsatzDependencySteps : List StepId :=
  [.deriveAnsatzResult, .stateAlgebraicSetup, .supplyTetradCalculation]

def choiceAClassificationDependencySteps : List StepId :=
  [.deriveChoiceAResult] ++ twistingAnsatzDependencySteps ++
    [.stateChoiceASetup, .supplyChoiceACalculation]

def massiveIntegrabilityDependencySteps : List StepId :=
  [.deriveMassiveResult] ++ choiceAClassificationDependencySteps ++
    [.stateMassiveSetup, .supplyMassiveCalculation]

def degenerateBranchDependencySteps : List StepId :=
  [.deriveDegenerateResult] ++ choiceAClassificationDependencySteps ++
    [.stateDegenerateSetup, .supplyDegenerateCalculation]

def exactStationaryExteriorDependencySteps : List StepId :=
  [.deriveStationaryResult] ++ degenerateBranchDependencySteps ++
    [.stateStationarySetup, .supplyStationaryCalculation]

def printedStationaryMetricDependencySteps : List StepId :=
  [.retainStationaryLineElementFormula] ++
    exactStationaryExteriorDependencySteps

def asymptoticAnalyticExteriorDependencySteps : List StepId :=
  [.deriveAsymptoticResult] ++ exactStationaryExteriorDependencySteps ++
    [.stateAsymptoticSetup, .supplyAsymptoticCalculation]

def printedKerrSchildFormulaDependencySteps : List StepId :=
  [.retainEquationFiveSourceFormulaPackage] ++
    asymptoticAnalyticExteriorDependencySteps

def approximatePhysicalIdentificationDependencySteps : List StepId :=
  [.deriveIdentificationResult] ++
    asymptoticAnalyticExteriorDependencySteps ++
    [.stateIdentificationSetup, .supplyIdentificationCalculation]

def completeQualifiedArgumentDependencySteps : List StepId :=
  [.combineCompleteResult, .deriveAnsatzResult, .stateAlgebraicSetup,
    .supplyTetradCalculation, .deriveChoiceAResult, .stateChoiceASetup,
    .supplyChoiceACalculation, .deriveMassiveResult, .stateMassiveSetup,
    .supplyMassiveCalculation, .deriveDegenerateResult,
    .stateDegenerateSetup, .supplyDegenerateCalculation,
    .deriveStationaryResult, .stateStationarySetup,
    .supplyStationaryCalculation, .deriveAsymptoticResult,
    .stateAsymptoticSetup, .supplyAsymptoticCalculation,
    .deriveIdentificationResult, .stateIdentificationSetup,
    .supplyIdentificationCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .algebraicSetup, expectedSteps := [.stateAlgebraicSetup] },
   { claim := .tetradCalculation,
     expectedSteps := [.supplyTetradCalculation] },
   { claim := .ansatzResult, expectedSteps := twistingAnsatzDependencySteps },
   { claim := .choiceASetup, expectedSteps := [.stateChoiceASetup] },
   { claim := .choiceACalculation,
     expectedSteps := [.supplyChoiceACalculation] },
   { claim := .choiceAResult,
     expectedSteps := choiceAClassificationDependencySteps },
   { claim := .massiveSetup, expectedSteps := [.stateMassiveSetup] },
   { claim := .massiveCalculation,
     expectedSteps := [.supplyMassiveCalculation] },
   { claim := .massiveResult,
     expectedSteps := massiveIntegrabilityDependencySteps },
   { claim := .degenerateSetup,
     expectedSteps := [.stateDegenerateSetup] },
   { claim := .degenerateCalculation,
     expectedSteps := [.supplyDegenerateCalculation] },
   { claim := .degenerateResult,
     expectedSteps := degenerateBranchDependencySteps },
   { claim := .stationarySetup,
     expectedSteps := [.stateStationarySetup] },
   { claim := .stationaryCalculation,
     expectedSteps := [.supplyStationaryCalculation] },
   { claim := .stationaryResult,
     expectedSteps := exactStationaryExteriorDependencySteps },
   { claim := .stationaryFormula,
     expectedSteps := printedStationaryMetricDependencySteps },
   { claim := .asymptoticSetup,
     expectedSteps := [.stateAsymptoticSetup] },
   { claim := .asymptoticCalculation,
     expectedSteps := [.supplyAsymptoticCalculation] },
   { claim := .asymptoticResult,
     expectedSteps := asymptoticAnalyticExteriorDependencySteps },
   { claim := .asymptoticFormula,
     expectedSteps := printedKerrSchildFormulaDependencySteps },
   { claim := .identificationSetup,
     expectedSteps := [.stateIdentificationSetup] },
   { claim := .identificationCalculation,
     expectedSteps := [.supplyIdentificationCalculation] },
   { claim := .identificationResult,
     expectedSteps := approximatePhysicalIdentificationDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeQualifiedArgumentDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .algebraicSetup, expectedStatuses := [.importedResult] },
   { claim := .tetradCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .ansatzResult,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .choiceASetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .choiceACalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .choiceAResult,
     expectedStatuses := [.paperDerivation, .importedResult,
       .physicalPrinciple] },
   { claim := .massiveSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .massiveCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .massiveResult,
     expectedStatuses := [.paperDerivation, .importedResult,
       .physicalPrinciple] },
   { claim := .degenerateSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .degenerateCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .degenerateResult,
     expectedStatuses := [.paperDerivation, .importedResult,
       .physicalPrinciple] },
   { claim := .stationarySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .stationaryCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .stationaryResult,
     expectedStatuses := [.paperDerivation, .importedResult,
       .physicalPrinciple] },
   { claim := .stationaryFormula,
     expectedStatuses := [.paperDerivation, .importedResult,
       .physicalPrinciple] },
   { claim := .asymptoticSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .asymptoticCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .asymptoticResult,
     expectedStatuses := [.paperDerivation, .importedResult,
       .physicalPrinciple] },
   { claim := .asymptoticFormula,
     expectedStatuses := [.paperDerivation, .importedResult,
       .physicalPrinciple] },
   { claim := .identificationSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .identificationCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .identificationResult,
     expectedStatuses := [.openObligation, .paperDerivation,
       .importedResult, .physicalPrinciple, .controlledApproximation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .importedResult,
       .physicalPrinciple, .openObligation, .controlledApproximation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .divergingTwistingAnsatz, expectedRoutes := [] },
   { route := .choiceAAndMasslessBranch,
     expectedRoutes := [.divergingTwistingAnsatz] },
   { route := .massiveIntegrability,
     expectedRoutes := [.choiceAAndMasslessBranch] },
   { route := .degenerateBranch,
     expectedRoutes := [.choiceAAndMasslessBranch] },
   { route := .stationaryAxisymmetricMetric,
     expectedRoutes := [.degenerateBranch] },
   { route := .asymptoticAnalyticScope,
     expectedRoutes := [.stationaryAxisymmetricMetric] },
   { route := .physicalIdentification,
     expectedRoutes := [.asymptoticAnalyticScope] },
   { route := .completeAssessment,
     expectedRoutes := [.divergingTwistingAnsatz,
       .choiceAAndMasslessBranch, .massiveIntegrability,
       .degenerateBranch, .stationaryAxisymmetricMetric,
       .asymptoticAnalyticScope, .physicalIdentification] }]

inductive BoundaryId where
  | stationaryAxisymmetryNotVacuumEquation
  | exactTypeDMetricNotRealRotationParameter
  | namedExactMetricNotPrintedStationaryLineElement
  | namedTransformedMetricNotPrintedKerrSchildFormula
  | selectedParameterNotPhysicalIdentification
  | asymptoticFlatnessNotImplicitRadialRelation
  | namedRadialRelationNotPrintedQuartic
  | exteriorAnalyticityNotGlobalAnalyticity
  | approximateMultipolesNotExactInvariants
  | desiredMatterInteriorNotConstructedInterior
  | completeTechnicalRoutesNotWorldGrounding
deriving DecidableEq, Repr

open Framework.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .stationaryAxisymmetryNotVacuumEquation =>
      PaperFidelity.Separates
        (stationaryAt stationaryAndAxialWithoutVacuum ∧
          axiallySymmetricAt stationaryAndAxialWithoutVacuum)
        (vacuumEquationSatisfiedAt stationaryAndAxialWithoutVacuum)
  | .exactTypeDMetricNotRealRotationParameter =>
      PaperFidelity.Separates
        (exactTypeDVacuumMetricAt exactMetricWithoutRealRotation)
        (rotationParameterRealAt exactMetricWithoutRealRotation)
  | .namedExactMetricNotPrintedStationaryLineElement =>
      PaperFidelity.Separates
        (namedExactMetricExpressionCalculated
          namedStationaryWithoutLineElement)
        (stationaryLineElementFormulaRetained
          namedStationaryWithoutLineElement)
  | .namedTransformedMetricNotPrintedKerrSchildFormula =>
      PaperFidelity.Separates
        (namedTransformedMetricExpressionCalculated
          namedTransformedWithoutKerrSchild)
        (asymptoticKerrSchildFormulaRetained
          namedTransformedWithoutKerrSchild)
  | .selectedParameterNotPhysicalIdentification =>
      PaperFidelity.Separates
        (selectedParameter selectedParametersWithoutIdentification)
        (physicallyIdentified selectedParametersWithoutIdentification)
  | .asymptoticFlatnessNotImplicitRadialRelation =>
      PaperFidelity.Separates
        (candidateAsymptoticallyFlat flatWithoutRadialRelation)
        (candidateHasImplicitRadialRelation flatWithoutRadialRelation)
  | .namedRadialRelationNotPrintedQuartic =>
      PaperFidelity.Separates
        (candidateHasImplicitRadialRelation namedRadialWithoutQuartic)
        (candidateHasRadialQuarticFormula namedRadialWithoutQuartic)
  | .exteriorAnalyticityNotGlobalAnalyticity =>
      PaperFidelity.Separates
        (analyticExteriorEstablished exteriorWithExceptionalRing)
        (globallyAnalytic exteriorWithExceptionalRing)
  | .approximateMultipolesNotExactInvariants =>
      PaperFidelity.Separates
        (approximationMultipoleResultEstablished
          approximationWithoutExactInvariant)
        (exactInvariantMultipoleResultEstablished
          approximationWithoutExactInvariant)
  | .desiredMatterInteriorNotConstructedInterior =>
      PaperFidelity.Separates
        (interiorDesired desiredInteriorWithoutConstruction)
        (interiorConstructed desiredInteriorWithoutConstruction)
  | .completeTechnicalRoutesNotWorldGrounding =>
      PaperFidelity.Separates
        (technicalRouteComplete technicalWithoutGrounding)
        (theoryWorldGrounded technicalWithoutGrounding)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 25000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | stationaryAxisymmetryNotVacuumEquation =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        stationaryAt, axiallySymmetricAt,
        vacuumEquationSatisfiedAt, stationaryAndAxialWithoutVacuum,
        completeReducedKerrReadout]
  | exactTypeDMetricNotRealRotationParameter =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        exactTypeDVacuumMetricAt, vacuumEquationSatisfiedAt,
        rotationParameterRealAt, exactMetricWithoutRealRotation,
        completeReducedKerrReadout]
  | namedExactMetricNotPrintedStationaryLineElement =>
      exact
        named_exact_metric_expression_does_not_supply_stationary_line_element_formula
  | namedTransformedMetricNotPrintedKerrSchildFormula =>
      exact
        named_transformed_metric_expression_does_not_supply_equation_five_kerr_schild_formula
  | selectedParameterNotPhysicalIdentification =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        selectedParameter, physicallyIdentified,
        selectedParametersWithoutIdentification, completeReducedKerrReadout]
  | asymptoticFlatnessNotImplicitRadialRelation =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        candidateAsymptoticallyFlat,
        candidateHasImplicitRadialRelation, flatWithoutRadialRelation,
        completeReducedKerrReadout]
  | namedRadialRelationNotPrintedQuartic =>
      exact named_implicit_radial_relation_does_not_supply_quartic_formula
  | exteriorAnalyticityNotGlobalAnalyticity =>
      exact analytic_exterior_does_not_establish_global_analyticity
  | approximateMultipolesNotExactInvariants =>
      exact
        approximation_multipole_result_does_not_supply_exact_invariant_result
  | desiredMatterInteriorNotConstructedInterior =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        interiorDesired, interiorConstructed,
        desiredInteriorWithoutConstruction, completeReducedKerrReadout]
  | completeTechnicalRoutesNotWorldGrounding =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        technicalRouteComplete, stationaryAt, axiallySymmetricAt,
        exactTypeDVacuumMetricAt, vacuumEquationSatisfiedAt,
        rotationParameterRealAt, namedExactMetricExpressionCalculated,
        stationaryLineElementFormulaRetained,
        namedTransformedMetricExpressionCalculated,
        asymptoticKerrSchildFormulaRetained, candidateAsymptoticallyFlat,
        candidateHasImplicitRadialRelation, candidateHasRadialQuarticFormula,
        analyticExteriorEstablished, theoryWorldGrounded,
        technicalWithoutGrounding, completeReducedKerrReadout]

theorem fidelity_certificate
    {T : KerrTypes.{uMetric, uCongruence, uTetrad, uCoordinate,
      uEquation, uTransformation, uExpression, uParameter, uQuantity,
      uExpansion, uApproximation, uLocus}}
    (context : SemanticContext T)
    (ansatz : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .divergingTwistingAnsatz)
    (choiceA : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .choiceAAndMasslessBranch)
    (massive : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .massiveIntegrability)
    (degenerate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .degenerateBranch)
    (stationary : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stationaryAxisymmetricMetric)
    (asymptotic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .asymptoticAnalyticScope)
    (identification : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .physicalIdentification)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | divergingTwistingAnsatz => exact ansatz
  | choiceAAndMasslessBranch => exact choiceA
  | massiveIntegrability => exact massive
  | degenerateBranch => exact degenerate
  | stationaryAxisymmetricMetric => exact stationary
  | asymptoticAnalyticScope => exact asymptotic
  | physicalIdentification => exact identification
  | completeAssessment => exact complete

end Fidelity

end PhysicsLogic.Papers.Kerr1963
