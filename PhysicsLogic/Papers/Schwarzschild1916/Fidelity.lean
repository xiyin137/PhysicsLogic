import PhysicsLogic.Papers.Schwarzschild1916.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Schwarzschild 1916

Exact exterior integration, displayed metric coefficients, uniqueness,
finite-order approximation, printed orbital first integrals, Mercury's
correction, circular-orbit limits, and speculative molecular relevance differ.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Schwarzschild1916

open PhysicsLogic.Logic

namespace Fidelity

def exactIntegrationDependencySteps : List StepId :=
  [.stateProblemConditions, .statePolarConstruction, .stateFieldReduction,
    .stateExactIntegration]

def exactSolutionDependencySteps : List StepId :=
  [.deriveExactSolution] ++ exactIntegrationDependencySteps

def continuityRelationDependencySteps : List StepId :=
  [.exposeContinuityRelation] ++ exactIntegrationDependencySteps

def approximationNonuniquenessDependencySteps : List StepId :=
  [.deriveApproximationNonuniqueness] ++
    continuityRelationDependencySteps ++
    [.stateFiniteApproximation, .stateIndependentConstants,
      .stateApproximationCalculation]

def exactOrbitCalculationDependencySteps : List StepId :=
  exactSolutionDependencySteps ++
    [.stateFreeWorldline, .stateOrbitalCalculation]

def orbitEquationDependencySteps : List StepId :=
  [.deriveOrbitEquation] ++ exactOrbitCalculationDependencySteps

def radialSubstitutionDependencySteps : List StepId :=
  [.deriveRadialSubstitution] ++ exactSolutionDependencySteps ++
    [.deriveOrbitEquation, .stateFreeWorldline, .stateOrbitalCalculation,
      .deriveEinsteinAgreement, .stateRadialSubstitutionCalculation]

def radialCorrectionDependencySteps : List StepId :=
  [.deriveRadialCorrection] ++ radialSubstitutionDependencySteps ++
    [.statePracticalCalculation]

def circularFrequencyDependencySteps : List StepId :=
  [.deriveFrequencyLaw, .deriveOrbitEquation] ++
    exactOrbitCalculationDependencySteps ++
    [.stateCircularSetup, .stateCircularCalculation]

def finiteFrequencyLimitDependencySteps : List StepId :=
  [.deriveFiniteLimit] ++ circularFrequencyDependencySteps ++
    [.stateFiniteLimitCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .problemConditions,
     expectedSteps := [.stateProblemConditions] },
   { claim := .polarConstruction,
     expectedSteps := [.statePolarConstruction] },
   { claim := .fieldReduction,
     expectedSteps := [.stateFieldReduction] },
   { claim := .integrationCalculation,
     expectedSteps := [.stateExactIntegration] },
   { claim := .coefficientSolution,
     expectedSteps := [.deriveCoefficientSolution] ++
       exactIntegrationDependencySteps },
   { claim := .constantRelation,
     expectedSteps := [.deriveConstantRelation] ++
       exactIntegrationDependencySteps },
   { claim := .continuityVisibility,
     expectedSteps := continuityRelationDependencySteps },
   { claim := .exactSolution,
     expectedSteps := exactSolutionDependencySteps },
   { claim := .lineElementFormula,
     expectedSteps := [.projectEquationFourteenFormula] ++
       exactSolutionDependencySteps },
   { claim := .uniqueness,
     expectedSteps := [.deriveUniqueness] ++ exactSolutionDependencySteps },
   { claim := .finiteApproximation,
     expectedSteps := [.stateFiniteApproximation] },
   { claim := .independentConstants,
     expectedSteps := [.stateIndependentConstants] },
   { claim := .approximationCalculation,
     expectedSteps := [.stateApproximationCalculation] },
   { claim := .approximationNonuniqueness,
     expectedSteps := approximationNonuniquenessDependencySteps },
   { claim := .freeWorldline,
     expectedSteps := [.stateFreeWorldline] },
   { claim := .orbitalCalculation,
     expectedSteps := [.stateOrbitalCalculation] },
   { claim := .orbitFormula,
     expectedSteps := [.retainOrbitFormula] ++
       exactOrbitCalculationDependencySteps },
   { claim := .metricMotion,
     expectedSteps := [.deriveMetricMotion] ++
       exactOrbitCalculationDependencySteps },
   { claim := .orbitEquation,
     expectedSteps := orbitEquationDependencySteps },
   { claim := .einsteinAgreement,
     expectedSteps := [.deriveEinsteinAgreement] ++
       exactOrbitCalculationDependencySteps },
   { claim := .mercuryResult,
     expectedSteps := [.deriveMercuryResult] ++
       exactOrbitCalculationDependencySteps },
   { claim := .radialSubstitutionCalculation,
     expectedSteps := [.stateRadialSubstitutionCalculation] },
   { claim := .radialSubstitution,
     expectedSteps := radialSubstitutionDependencySteps },
   { claim := .practicalCalculation,
     expectedSteps := [.statePracticalCalculation] },
   { claim := .radialCorrection,
     expectedSteps := radialCorrectionDependencySteps },
   { claim := .practicalAssessment,
     expectedSteps := [.statePracticalAssessment] },
   { claim := .practicalAdequacy,
     expectedSteps := [.derivePracticalAdequacy] ++
       radialCorrectionDependencySteps ++ [.statePracticalAssessment] },
   { claim := .circularSetup,
     expectedSteps := [.stateCircularSetup] },
   { claim := .circularCalculation,
     expectedSteps := [.stateCircularCalculation] },
   { claim := .frequencyLaw,
     expectedSteps := circularFrequencyDependencySteps },
   { claim := .solarDeviationCalculation,
     expectedSteps := [.stateSolarDeviationCalculation] },
   { claim := .solarDeviation,
     expectedSteps := [.deriveSolarDeviation] ++
       circularFrequencyDependencySteps ++
       [.stateSolarDeviationCalculation] },
   { claim := .finiteLimitCalculation,
     expectedSteps := [.stateFiniteLimitCalculation] },
   { claim := .finiteLimit,
     expectedSteps := finiteFrequencyLimitDependencySteps },
   { claim := .solarLimitCalculation,
     expectedSteps := [.stateSolarLimitCalculation] },
   { claim := .solarLimitValue,
     expectedSteps := [.deriveSolarLimitValue] ++
       finiteFrequencyLimitDependencySteps ++
       [.stateSolarLimitCalculation] },
   { claim := .molecularAnalogy,
     expectedSteps := [.stateMolecularAnalogy] },
   { claim := .molecularExpectation,
     expectedSteps := [.stateMolecularExpectation] },
   { claim := .molecularRelevance,
     expectedSteps := [.deriveMolecularRelevance] ++
       finiteFrequencyLimitDependencySteps ++
       [.stateMolecularAnalogy, .stateMolecularExpectation] }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .problemConditions,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .polarConstruction,
     expectedStatuses := [.deferredCalculation] },
   { claim := .fieldReduction,
     expectedStatuses := [.deferredCalculation] },
   { claim := .integrationCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .coefficientSolution,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .constantRelation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .continuityVisibility,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .exactSolution,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .lineElementFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .uniqueness,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .finiteApproximation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .independentConstants,
     expectedStatuses := [.controlledApproximation] },
   { claim := .approximationCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .approximationNonuniqueness,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation, .controlledApproximation] },
   { claim := .freeWorldline,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .orbitalCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .orbitFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .metricMotion,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .orbitEquation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .einsteinAgreement,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .mercuryResult,
     expectedStatuses := [.importedResult, .paperDerivation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .radialSubstitutionCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .radialSubstitution,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .practicalCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .radialCorrection,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .practicalAssessment,
     expectedStatuses := [.controlledApproximation] },
   { claim := .practicalAdequacy,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .circularSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .circularCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .frequencyLaw,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .solarDeviationCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .solarDeviation,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .finiteLimitCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .finiteLimit,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .solarLimitCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .solarLimitValue,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .molecularAnalogy,
     expectedStatuses := [.authorExpectation] },
   { claim := .molecularExpectation,
     expectedStatuses := [.authorExpectation] },
   { claim := .molecularRelevance,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .deferredCalculation, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .problemAndCoordinates, expectedRoutes := [] },
   { route := .exactSolution,
     expectedRoutes := [.problemAndCoordinates] },
   { route := .approximationUniqueness,
     expectedRoutes := [.exactSolution] },
   { route := .orbitalMotion,
     expectedRoutes := [.exactSolution] },
   { route := .practicalApproximation,
     expectedRoutes := [.orbitalMotion] },
   { route := .circularOrbits,
     expectedRoutes := [.orbitalMotion] },
   { route := .molecularExpectation,
     expectedRoutes := [.circularOrbits] }]

open EquatorialOrbitFormulaReadout
open EquatorialOrbitFormulaReadout.Countermodels
open PointMassFramework.Countermodels

inductive BoundaryId where
  | namedExactOrbitNotPrintedEquationsFifteenThroughEighteen
  | namedExactOrbitNotAngularMomentumFirstIntegral
  | namedExactOrbitNotTimeFirstIntegral
  | namedExactOrbitNotPrintedReciprocalRadiusEquation
  | namedExactMetricNotPrintedEquationFourteen
  | namedExactMetricNotPositivePrintedTimeCoefficient
  | finiteMetricAgreementNotExactMetricIdentity
  | finiteMetricAgreementNotContinuityConstantIdentity
  | firstFiniteMetricApproximationNotSecondContinuityValue
  | secondFiniteMetricApproximationNotFirstContinuityValue
deriving DecidableEq, Repr

noncomputable def countermodelMatrix :
    PaperFidelity.CountermodelMatrix BoundaryId
  | .namedExactOrbitNotPrintedEquationsFifteenThroughEighteen =>
      PaperFidelity.Separates
        (NamedExactOrbitEquationAt wrongNamedEquatorialOrbit)
        wrongNamedEquatorialOrbit.SourceFormulaAt
  | .namedExactOrbitNotAngularMomentumFirstIntegral =>
      PaperFidelity.Separates
        (NamedExactOrbitEquationAt wrongNamedEquatorialOrbit)
        wrongNamedEquatorialOrbit.EquationSixteenAt
  | .namedExactOrbitNotTimeFirstIntegral =>
      PaperFidelity.Separates
        (NamedExactOrbitEquationAt wrongNamedEquatorialOrbit)
        wrongNamedEquatorialOrbit.EquationSeventeenAt
  | .namedExactOrbitNotPrintedReciprocalRadiusEquation =>
      PaperFidelity.Separates
        (NamedExactOrbitEquationAt wrongNamedEquatorialOrbit)
        wrongNamedEquatorialOrbit.EquationEighteenAt
  | .namedExactMetricNotPrintedEquationFourteen =>
      PaperFidelity.Separates
        (hasNamedExactLineElement namedLineElementWithoutEquationFourteen)
        (namedLineElementWithoutEquationFourteen.reportedTimeCoefficientValue =
          PointMassFramework.equationFourteenTimeCoefficientValue
            namedLineElementWithoutEquationFourteen.massParameterValue
            namedLineElementWithoutEquationFourteen.arealRadiusValue)
  | .namedExactMetricNotPositivePrintedTimeCoefficient =>
      PaperFidelity.Separates
        (hasNamedExactLineElement namedLineElementWithoutEquationFourteen)
        (0 < namedLineElementWithoutEquationFourteen.reportedTimeCoefficientValue)
  | .finiteMetricAgreementNotExactMetricIdentity =>
      PaperFidelity.Separates
        (sameFiniteApproximation firstFiniteMetricCandidate ∧
          sameFiniteApproximation secondFiniteMetricCandidate)
        (firstFiniteMetricCandidate = secondFiniteMetricCandidate)
  | .finiteMetricAgreementNotContinuityConstantIdentity =>
      PaperFidelity.Separates
        (sameFiniteApproximation firstFiniteMetricCandidate ∧
          sameFiniteApproximation secondFiniteMetricCandidate)
        (firstFiniteMetricCandidate.continuityConstantValue =
          secondFiniteMetricCandidate.continuityConstantValue)
  | .firstFiniteMetricApproximationNotSecondContinuityValue =>
      PaperFidelity.Separates
        (sameFiniteApproximation firstFiniteMetricCandidate)
        (firstFiniteMetricCandidate.continuityConstantValue =
          secondFiniteMetricCandidate.continuityConstantValue)
  | .secondFiniteMetricApproximationNotFirstContinuityValue =>
      PaperFidelity.Separates
        (sameFiniteApproximation secondFiniteMetricCandidate)
        (secondFiniteMetricCandidate.continuityConstantValue =
          firstFiniteMetricCandidate.continuityConstantValue)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 185000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedExactOrbitNotPrintedEquationsFifteenThroughEighteen =>
      exact
        named_exact_orbit_equation_does_not_supply_equations_fifteen_through_eighteen
  | namedExactOrbitNotAngularMomentumFirstIntegral =>
      refine
        ⟨named_exact_orbit_equation_does_not_supply_equations_fifteen_through_eighteen.1,
          ?_⟩
      norm_num [EquationSixteenAt, wrongNamedEquatorialOrbit]
  | namedExactOrbitNotTimeFirstIntegral =>
      refine
        ⟨named_exact_orbit_equation_does_not_supply_equations_fifteen_through_eighteen.1,
          ?_⟩
      norm_num [EquationSeventeenAt, wrongNamedEquatorialOrbit]
  | namedExactOrbitNotPrintedReciprocalRadiusEquation =>
      refine
        ⟨named_exact_orbit_equation_does_not_supply_equations_fifteen_through_eighteen.1,
          ?_⟩
      norm_num [EquationEighteenAt, wrongNamedEquatorialOrbit]
  | namedExactMetricNotPrintedEquationFourteen =>
      exact named_exact_line_element_does_not_supply_equation_fourteen_formula
  | namedExactMetricNotPositivePrintedTimeCoefficient =>
      refine
        ⟨named_exact_line_element_does_not_supply_equation_fourteen_formula.1,
          ?_⟩
      norm_num [namedLineElementWithoutEquationFourteen]
  | finiteMetricAgreementNotExactMetricIdentity =>
      exact
        ⟨⟨finite_order_agreement_does_not_identify_an_exact_metric.1,
            finite_order_agreement_does_not_identify_an_exact_metric.2.1⟩,
          finite_order_agreement_does_not_identify_an_exact_metric.2.2⟩
  | finiteMetricAgreementNotContinuityConstantIdentity =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        sameFiniteApproximation, firstFiniteMetricCandidate,
        secondFiniteMetricCandidate]
  | firstFiniteMetricApproximationNotSecondContinuityValue =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        sameFiniteApproximation, firstFiniteMetricCandidate,
        secondFiniteMetricCandidate]
  | secondFiniteMetricApproximationNotFirstContinuityValue =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        sameFiniteApproximation, firstFiniteMetricCandidate,
        secondFiniteMetricCandidate]

theorem fidelity_certificate
    {T : SchwarzschildTypes}
    (context : SemanticContext T)
    (problem : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .problemAndCoordinates)
    (exactSolution : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactSolution)
    (approximation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .approximationUniqueness)
    (orbitalMotion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .orbitalMotion)
    (practical : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .practicalApproximation)
    (circular : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .circularOrbits)
    (molecular : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .molecularExpectation) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  exact context.route_semantic_realization_is_exhaustive
    problem exactSolution approximation orbitalMotion practical circular
      molecular route.id

end Fidelity

end PhysicsLogic.Papers.Schwarzschild1916
