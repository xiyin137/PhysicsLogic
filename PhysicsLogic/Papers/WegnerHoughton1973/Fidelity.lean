import PhysicsLogic.Papers.WegnerHoughton1973.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for the 1973 Sharp-Cutoff RG Equation

Sharp shell elimination establishes an infinitesimal Wilsonian generator. Its
printed equation, perturbative coefficients, fixed-point analysis, large-N
limit, finite-step expectation, and physical grounding remain distinct claims.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WegnerHoughton1973

open PhysicsLogic.Logic

namespace Fidelity

def exactGeneratorDependencySteps : List StepId :=
  [.deriveExactGenerator, .stateExactSetup, .supplyExactCalculation]

def exactFormulaDependencySteps : List StepId :=
  [.retainEquationTwentyFormula, .stateExactSetup, .supplyExactCalculation]

def fixedPointDependencySteps : List StepId :=
  [.deriveFixedResult] ++ exactGeneratorDependencySteps ++
    [.stateFixedSetup, .supplyFixedCalculation]

def projectionDependencySteps : List StepId :=
  [.deriveProjectionResult] ++ exactGeneratorDependencySteps ++
    [.stateProjectionSetup, .supplyProjectionCalculation]

def epsilonExpansionDependencySteps : List StepId :=
  [.deriveEpsilonResult] ++ projectionDependencySteps ++
    [.stateEpsilonSetup, .supplyEpsilonCalculation]

def epsilonFormulaDependencySteps : List StepId :=
  [.retainEpsilonCoefficientFormulaPackage] ++
    epsilonExpansionDependencySteps

def largeNDependencySteps : List StepId :=
  [.deriveLargeNResult] ++ exactGeneratorDependencySteps ++
    [.stateLargeNSetup, .supplyLargeNCalculation]

def finiteScopeDependencySteps : List StepId :=
  [.deriveFiniteScope, .retainFiniteExpectation, .retainFiniteOpenScope]

def completeScopedDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveExactGenerator, .stateExactSetup,
    .supplyExactCalculation, .deriveFixedResult, .stateFixedSetup,
    .supplyFixedCalculation, .deriveProjectionResult, .stateProjectionSetup,
    .supplyProjectionCalculation, .deriveEpsilonResult, .stateEpsilonSetup,
    .supplyEpsilonCalculation, .deriveLargeNResult, .stateLargeNSetup,
    .supplyLargeNCalculation, .deriveFiniteScope, .retainFiniteExpectation,
    .retainFiniteOpenScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .exactSetup, expectedSteps := [.stateExactSetup] },
   { claim := .exactCalculation, expectedSteps := [.supplyExactCalculation] },
   { claim := .exactFormula, expectedSteps := exactFormulaDependencySteps },
   { claim := .exactGenerator,
     expectedSteps := exactGeneratorDependencySteps },
   { claim := .fixedSetup, expectedSteps := [.stateFixedSetup] },
   { claim := .fixedCalculation, expectedSteps := [.supplyFixedCalculation] },
   { claim := .fixedResult, expectedSteps := fixedPointDependencySteps },
   { claim := .projectionSetup, expectedSteps := [.stateProjectionSetup] },
   { claim := .projectionCalculation,
     expectedSteps := [.supplyProjectionCalculation] },
   { claim := .projectionResult,
     expectedSteps := projectionDependencySteps },
   { claim := .epsilonSetup, expectedSteps := [.stateEpsilonSetup] },
   { claim := .epsilonCalculation,
     expectedSteps := [.supplyEpsilonCalculation] },
   { claim := .epsilonResult,
     expectedSteps := epsilonExpansionDependencySteps },
   { claim := .epsilonFormula, expectedSteps := epsilonFormulaDependencySteps },
   { claim := .largeNSetup, expectedSteps := [.stateLargeNSetup] },
   { claim := .largeNCalculation,
     expectedSteps := [.supplyLargeNCalculation] },
   { claim := .largeNResult, expectedSteps := largeNDependencySteps },
   { claim := .finiteExpectation,
     expectedSteps := [.retainFiniteExpectation] },
   { claim := .finiteOpen, expectedSteps := [.retainFiniteOpenScope] },
   { claim := .finiteResult, expectedSteps := finiteScopeDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeScopedDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .exactSetup, expectedStatuses := [.paperDerivation] },
   { claim := .exactCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .exactFormula, expectedStatuses := [.paperDerivation] },
   { claim := .exactGenerator, expectedStatuses := [.paperDerivation] },
   { claim := .fixedSetup, expectedStatuses := [.paperDerivation] },
   { claim := .fixedCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .fixedResult, expectedStatuses := [.paperDerivation] },
   { claim := .projectionSetup, expectedStatuses := [.paperDerivation] },
   { claim := .projectionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .projectionResult, expectedStatuses := [.paperDerivation] },
   { claim := .epsilonSetup, expectedStatuses := [.controlledApproximation] },
   { claim := .epsilonCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .epsilonResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation] },
   { claim := .epsilonFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .largeNSetup, expectedStatuses := [.paperDerivation] },
   { claim := .largeNCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .largeNResult, expectedStatuses := [.paperDerivation] },
   { claim := .finiteExpectation, expectedStatuses := [.authorExpectation] },
   { claim := .finiteOpen, expectedStatuses := [.openObligation] },
   { claim := .finiteResult,
     expectedStatuses := [.authorExpectation, .openObligation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .authorExpectation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .exactGenerator, expectedRoutes := [] },
   { route := .fixedPointInterpretation,
     expectedRoutes := [.exactGenerator] },
   { route := .exactNVectorProjection,
     expectedRoutes := [.exactGenerator] },
   { route := .epsilonExpansion,
     expectedRoutes := [.exactNVectorProjection] },
   { route := .largeNLimit, expectedRoutes := [.exactGenerator] },
   { route := .finiteStepScope, expectedRoutes := [.exactGenerator] },
   { route := .completeScopedResult,
     expectedRoutes := [.fixedPointInterpretation, .exactNVectorProjection,
       .epsilonExpansion, .largeNLimit, .finiteStepScope] }]

inductive BoundaryId where
  | namedSharpGeneratorNotPrintedEquationTwenty
  | namedEpsilonExpansionNotPrintedCoefficientFormulas
  | exactGeneratorNotFixedPoint
  | exactGeneratorNotEpsilonExpansion
  | exactGeneratorNotLargeNLimit
  | epsilonExpansionNotLargeNLimit
  | epsilonExpansionNotFiniteScaleRecursion
  | infinitesimalGeneratorNotFiniteScaleRecursion
  | fixedPointNotLargeNLimit
  | fixedPointNotPhysicalGrounding
  | epsilonExpansionNotPhysicalGrounding
deriving DecidableEq, Repr

open Framework.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedSharpGeneratorNotPrintedEquationTwenty =>
      PaperFidelity.Separates
        (SharpShellFormulaReadout.Countermodels.NamedExactGeneratorOutputAt
          SharpShellFormulaReadout.Countermodels.wrongNamedGeneratorOutput)
        (SharpShellFormulaReadout.Countermodels.wrongNamedGeneratorOutput
          |>.EquationTwentyAt)
  | .namedEpsilonExpansionNotPrintedCoefficientFormulas =>
      PaperFidelity.Separates
        (EpsilonExpansionFormulaReadout.Countermodels.NamedEpsilonExpansionOutputAt
          EpsilonExpansionFormulaReadout.Countermodels.wrongNamedEpsilonReadout)
        (EpsilonExpansionFormulaReadout.Countermodels.wrongNamedEpsilonReadout
          |>.SourceFormulaAt)
  | .exactGeneratorNotFixedPoint =>
      PaperFidelity.Separates
        (exactGeneratorEstablished exactWithoutFixedPoint)
        (fixedPointSolutionEstablished exactWithoutFixedPoint)
  | .exactGeneratorNotEpsilonExpansion =>
      PaperFidelity.Separates
        (exactGeneratorEstablished exactWithoutFixedPoint)
        (epsilonExpansionEstablished exactWithoutFixedPoint)
  | .exactGeneratorNotLargeNLimit =>
      PaperFidelity.Separates
        (exactGeneratorEstablished exactWithoutFixedPoint)
        (largeNResultEstablished exactWithoutFixedPoint)
  | .epsilonExpansionNotLargeNLimit =>
      PaperFidelity.Separates
        (epsilonExpansionEstablished perturbativeWithoutLargeN)
        (largeNResultEstablished perturbativeWithoutLargeN)
  | .epsilonExpansionNotFiniteScaleRecursion =>
      PaperFidelity.Separates
        (epsilonExpansionEstablished perturbativeWithoutLargeN)
        (finiteStepRecursionEstablished perturbativeWithoutLargeN)
  | .infinitesimalGeneratorNotFiniteScaleRecursion =>
      PaperFidelity.Separates
        (exactGeneratorEstablished perturbativeWithoutLargeN)
        (finiteStepRecursionEstablished perturbativeWithoutLargeN)
  | .fixedPointNotLargeNLimit =>
      PaperFidelity.Separates
        (fixedPointSolutionEstablished perturbativeWithoutLargeN)
        (largeNResultEstablished perturbativeWithoutLargeN)
  | .fixedPointNotPhysicalGrounding =>
      PaperFidelity.Separates
        (fixedPointSolutionEstablished perturbativeWithoutLargeN)
        (physicalGroundingEstablished perturbativeWithoutLargeN)
  | .epsilonExpansionNotPhysicalGrounding =>
      PaperFidelity.Separates
        (epsilonExpansionEstablished perturbativeWithoutLargeN)
        (physicalGroundingEstablished perturbativeWithoutLargeN)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedSharpGeneratorNotPrintedEquationTwenty =>
      exact SharpShellFormulaReadout.Countermodels.named_exact_generator_output_does_not_supply_equation_twenty
  | namedEpsilonExpansionNotPrintedCoefficientFormulas =>
      exact EpsilonExpansionFormulaReadout.Countermodels.named_epsilon_output_does_not_supply_printed_coefficient_formulas
  | exactGeneratorNotFixedPoint =>
      exact
        ⟨exact_flow_does_not_supply_fixed_point_or_exponents.1,
          exact_flow_does_not_supply_fixed_point_or_exponents.2.1⟩
  | exactGeneratorNotEpsilonExpansion =>
      exact
        ⟨exact_flow_does_not_supply_fixed_point_or_exponents.1,
          exact_flow_does_not_supply_fixed_point_or_exponents.2.2⟩
  | exactGeneratorNotLargeNLimit =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        exactGeneratorEstablished,
        largeNResultEstablished,
        exactWithoutFixedPoint]
  | epsilonExpansionNotLargeNLimit =>
      exact epsilon_expansion_does_not_supply_large_n_solution
  | epsilonExpansionNotFiniteScaleRecursion =>
      exact
        ⟨epsilon_expansion_does_not_supply_large_n_solution.1,
          infinitesimal_generator_does_not_supply_finite_recursion.2⟩
  | infinitesimalGeneratorNotFiniteScaleRecursion =>
      exact infinitesimal_generator_does_not_supply_finite_recursion
  | fixedPointNotLargeNLimit =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        fixedPointSolutionEstablished,
        largeNResultEstablished,
        perturbativeWithoutLargeN]
  | fixedPointNotPhysicalGrounding =>
      exact technical_results_do_not_supply_physical_grounding
  | epsilonExpansionNotPhysicalGrounding =>
      exact
        ⟨epsilon_expansion_does_not_supply_large_n_solution.1,
          technical_results_do_not_supply_physical_grounding.2⟩

theorem fidelity_certificate
    {T : WegnerHoughtonTypes}
    (context : SemanticContext T)
    (exactSetup : context.framework.InfinitesimalRenormalizationSetup)
    (exactCalculation : context.framework.InfinitesimalShellCalculation)
    (fixedSetup : context.interpretAtom .fixedPointSetup)
    (fixedCalculation : context.interpretAtom .magneticScalingCalculation)
    (projectionSetup : context.framework.NVectorProjectionSetup)
    (projectionCalculation : context.framework.NVectorProjectionCalculation)
    (epsilonSetup : context.framework.EpsilonExpansionSetup)
    (epsilonCalculation : context.framework.EpsilonExpansionCalculation)
    (largeNSetup : context.framework.LargeNSetup)
    (largeNCalculation : context.framework.LargeNFixedPointCalculation)
    (finiteExpectation :
      context.framework.finiteCutoffIntegrationExpectedToYieldRecursionsAt
        context.framework.exactGeneratorEquation context.framework.baseRegime)
    (finiteOpen :
      ¬context.framework.finiteCutoffRecursionsDerivedInPaperAt
        context.framework.exactGeneratorEquation context.framework.baseRegime) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route routeMem
  have routeIdMem : route.id ∈ routedArgument.routeIds := by
    exact List.mem_map_of_mem routeMem
  exact context.route_semantic_realization_is_exhaustive
    exactSetup exactCalculation fixedSetup fixedCalculation projectionSetup
      projectionCalculation epsilonSetup epsilonCalculation largeNSetup
      largeNCalculation finiteExpectation finiteOpen route.id routeIdMem

end Fidelity

end PhysicsLogic.Papers.WegnerHoughton1973
