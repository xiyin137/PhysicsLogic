import PhysicsLogic.Logic.Route

/-!
# Source Map for Zerilli 1970

This auxiliary graph records paper order, provenance, dependencies, and
epistemic status. Semantic content lives in the paper root and coverage file.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Zerilli1970

open PhysicsLogic.Logic

inductive Atom where
  | inheritedSetup
  | establishedInheritedSetup
  | correctedSetup
  | correctedCalculation
  | establishedCorrectedSystem
  | transformationSetup
  | transformationCalculation
  | establishedTransformation
  | masterSetup
  | masterCalculation
  | printedEvenMasterEquationsTwoThroughFive
  | establishedMasterReduction
  | applicationSetup
  | applicationExpectation
  | scopeLimitation
  | establishedApplicationScope
  | completeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | inheritedSetup
  | inheritedResult
  | correctedSetup
  | correctedCalculation
  | correctedResult
  | transformationSetup
  | transformationCalculation
  | transformationResult
  | masterSetup
  | masterCalculation
  | masterFormula
  | masterResult
  | applicationSetup
  | applicationExpectation
  | scopeLimitation
  | applicationResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateInheritedSetup
  | establishInheritedSetup
  | stateCorrectedSetup
  | calculateCorrectedSystem
  | establishCorrectedSystem
  | stateTransformationSetup
  | solveTransformation
  | establishTransformation
  | stateMasterSetup
  | calculateEvenMasterEquation
  | retainPrintedEvenMasterEquations
  | establishMasterReduction
  | stateApplicationSetup
  | stateApplicationExpectation
  | retainScopeLimitation
  | establishApplicationScope
  | combineCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | inheritedParitySetup
  | correctedEvenSystem
  | transformationConstruction
  | evenMasterReduction
  | applicationScope
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | importedParitySetup
  | correctedEquationSystem
  | solvedMasterTransformation
  | evenEffectivePotentialReduction
  | expectedComputationalUse
  | scopedSynthesis
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "F. J. Zerilli, Effective Potential for Even-Parity Regge-Wheeler Gravitational Perturbation Equations, Physical Review Letters 24 (1970) 737-738"
    locator := "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .inheritedSetup .inheritedSetup .setupPremise
      [originalPaper 737
        "adopt the Regge-Wheeler tensor-harmonic odd/even decomposition and canonical even variables"],
    paperClaim .inheritedResult .establishedInheritedSetup .mainConclusion
      [originalPaper 737 "select the even-parity Schwarzschild perturbation system"],

    paperClaim .correctedSetup .correctedSetup .setupPremise
      [originalPaper 737 "identify minor errors in the previously printed even equations"],
    paperClaim .correctedCalculation .correctedCalculation .intermediate
      [originalPaper 737
        "use the corrected equations to derive two coupled first-order equations and an algebraic identity"],
    paperClaim .correctedResult .establishedCorrectedSystem .mainConclusion
      [originalPaper 737 "verify consistency and obtain the corrected coupled system"],

    paperClaim .transformationSetup .transformationSetup .setupPremise
      [originalPaper 737 "introduce a general linear transformation and a new radial coordinate"],
    paperClaim .transformationCalculation .transformationCalculation .intermediate
      [originalPaper 738
        "choose the tortoise-coordinate factor and solve the transformation coefficient functions"
        .reconstructedStep],
    paperClaim .transformationResult .establishedTransformation .mainConclusion
      [originalPaper 738 "obtain the transformed first-order master-variable pair"],

    paperClaim .masterSetup .masterSetup .setupPremise
      [originalPaper 738 "combine the transformed first-order equations"],
    paperClaim .masterCalculation .masterCalculation .intermediate
      [originalPaper 738
        "calculate the even-parity effective potential and equation (4)"
        .reconstructedStep],
    paperClaim .masterFormula
      .printedEvenMasterEquationsTwoThroughFive .intermediate
      [originalPaper 738
        "equations (2)-(5) retain the solved transformation coefficients, lambda, tortoise coordinate, transformed first-order pair, explicit potential, and second-order Schrodinger equation"],
    paperClaim .masterResult .establishedMasterReduction .mainConclusion
      [originalPaper 738 "write the single homogeneous Schrodinger-type equation"],

    paperClaim .applicationSetup .applicationSetup .setupPremise
      [originalPaper 737 "motivate the reduction by radiation calculations"],
    paperClaim .applicationExpectation .applicationExpectation .intermediate
      [originalPaper 737
        "expect the effective-potential form to simplify radiation calculations"],
    paperClaim .scopeLimitation .scopeLimitation .intermediate
      [originalPaper 738
        "retain transformation nonuniqueness and stop at the homogeneous linear equation"],
    paperClaim .applicationResult .establishedApplicationScope .mainConclusion
      [originalPaper 738
        "state the effective-potential result without a stability or nonlinear conclusion"],

    paperClaim .completeResult .completeResult .mainConclusion
      [originalPaper 737 "corrected even equations",
       originalPaper 738 "master equation and potential"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateInheritedSetup, premises := [],
      conclusion := .inheritedSetup, inference := .introduce,
      justification := .importedResult },
    { id := .establishInheritedSetup, premises := [.inheritedSetup],
      conclusion := .inheritedResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateCorrectedSetup, premises := [],
      conclusion := .correctedSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateCorrectedSystem, premises := [],
      conclusion := .correctedCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .establishCorrectedSystem,
      premises := [.inheritedResult, .correctedSetup,
        .correctedCalculation],
      conclusion := .correctedResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateTransformationSetup, premises := [],
      conclusion := .transformationSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .solveTransformation, premises := [],
      conclusion := .transformationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .establishTransformation,
      premises := [.correctedResult, .transformationSetup,
        .transformationCalculation],
      conclusion := .transformationResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateMasterSetup, premises := [],
      conclusion := .masterSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .calculateEvenMasterEquation, premises := [],
      conclusion := .masterCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPrintedEvenMasterEquations,
      premises := [.transformationResult, .masterSetup,
        .masterCalculation],
      conclusion := .masterFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .establishMasterReduction,
      premises := [.transformationResult, .masterSetup,
        .masterCalculation, .masterFormula],
      conclusion := .masterResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateApplicationSetup, premises := [],
      conclusion := .applicationSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .stateApplicationExpectation, premises := [],
      conclusion := .applicationExpectation, inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .retainScopeLimitation, premises := [],
      conclusion := .scopeLimitation, inference := .obstruction,
      justification := .openObligation },
    { id := .establishApplicationScope,
      premises := [.masterResult, .applicationSetup,
        .applicationExpectation, .scopeLimitation],
      conclusion := .applicationResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .combineCompleteResult,
      premises := [.inheritedResult, .correctedResult,
        .transformationResult, .masterResult, .applicationResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateInheritedSetup => [originalPaper 737 "Regge-Wheeler decomposition"]
  | .establishInheritedSetup => [originalPaper 737 "even-parity variables"]
  | .stateCorrectedSetup => [originalPaper 737 "minor errors in prior equations"]
  | .calculateCorrectedSystem => [originalPaper 737 "corrected equations and identity"]
  | .establishCorrectedSystem => [originalPaper 737 "consistency verification"]
  | .stateTransformationSetup => [originalPaper 737 "general transformation"]
  | .solveTransformation => [originalPaper 738 "equations (2)-(3)"]
  | .establishTransformation => [originalPaper 738 "transformed first-order pair"]
  | .stateMasterSetup => [originalPaper 738 "master-variable pair"]
  | .calculateEvenMasterEquation => [originalPaper 738 "equations (4)-(5)"]
  | .retainPrintedEvenMasterEquations =>
      [originalPaper 738 "equations (2)-(5) and displayed Schrodinger form"]
  | .establishMasterReduction => [originalPaper 738 "Schrodinger form"]
  | .stateApplicationSetup => [originalPaper 737 "radiation motivation"]
  | .stateApplicationExpectation => [originalPaper 737 "expected simplification"]
  | .retainScopeLimitation => [originalPaper 738 "homogeneous linear scope"]
  | .establishApplicationScope => [originalPaper 738 "qualified result"]
  | .combineCompleteResult =>
      [originalPaper 737 "corrected system", originalPaper 738 "master equation"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Effective Potential for Even-Parity Regge-Wheeler Gravitational Perturbation Equations (1970)"
    sources := [originalPaper 737 "complete original paper, pp. 737-738"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def inheritedRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .inheritedParitySetup, kind := .importedParitySetup,
    dependsOn := [],
    steps := [.stateInheritedSetup, .establishInheritedSetup],
    outputs := [.inheritedResult] }

def correctedRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .correctedEvenSystem, kind := .correctedEquationSystem,
    dependsOn := [.inheritedParitySetup],
    steps := [.stateCorrectedSetup, .calculateCorrectedSystem,
      .establishCorrectedSystem], outputs := [.correctedResult] }

def transformationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .transformationConstruction, kind := .solvedMasterTransformation,
    dependsOn := [.correctedEvenSystem],
    steps := [.stateTransformationSetup, .solveTransformation,
      .establishTransformation], outputs := [.transformationResult] }

def masterRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .evenMasterReduction, kind := .evenEffectivePotentialReduction,
    dependsOn := [.transformationConstruction],
    steps := [.stateMasterSetup, .calculateEvenMasterEquation,
      .retainPrintedEvenMasterEquations, .establishMasterReduction],
    outputs := [.masterResult] }

def applicationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .applicationScope, kind := .expectedComputationalUse,
    dependsOn := [.evenMasterReduction],
    steps := [.stateApplicationSetup, .stateApplicationExpectation,
      .retainScopeLimitation, .establishApplicationScope],
    outputs := [.applicationResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .scopedSynthesis,
    dependsOn := [.inheritedParitySetup, .correctedEvenSystem,
      .transformationConstruction, .evenMasterReduction, .applicationScope],
    steps := [.combineCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [inheritedRoute, correctedRoute, transformationRoute, masterRoute,
    applicationRoute, completeRoute]

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    inheritedRoute.dependsOn = [] ∧
      correctedRoute.dependsOn = [.inheritedParitySetup] ∧
      transformationRoute.dependsOn = [.correctedEvenSystem] ∧
      masterRoute.dependsOn = [.transformationConstruction] ∧
      applicationRoute.dependsOn = [.evenMasterReduction] ∧
      completeRoute.dependsOn =
        [.inheritedParitySetup, .correctedEvenSystem,
          .transformationConstruction, .evenMasterReduction,
          .applicationScope] := by
  decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds inheritedRoute = [] ∧
      routedArgument.routeDependencyIds correctedRoute =
        [.inheritedParitySetup] ∧
      routedArgument.routeDependencyIds transformationRoute =
        [.correctedEvenSystem, .inheritedParitySetup] ∧
      routedArgument.routeDependencyIds masterRoute =
        [.transformationConstruction, .correctedEvenSystem,
          .inheritedParitySetup] ∧
      routedArgument.routeDependencyIds applicationRoute =
        [.evenMasterReduction, .transformationConstruction,
          .correctedEvenSystem, .inheritedParitySetup] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.inheritedParitySetup, .correctedEvenSystem,
          .transformationConstruction, .evenMasterReduction,
          .applicationScope] := by
  decide

-- Local validity assumptions and implication-shaped calculations are source
-- inputs. Result steps below join them to inherited predecessor outputs.
theorem local_inputs_and_contracts_are_independent_hypotheses :
    argument.stepRule? .stateInheritedSetup =
        some ([], .inheritedSetup) ∧
      argument.stepRule? .stateCorrectedSetup =
        some ([], .correctedSetup) ∧
      argument.stepRule? .calculateCorrectedSystem =
        some ([], .correctedCalculation) ∧
      argument.stepRule? .stateTransformationSetup =
        some ([], .transformationSetup) ∧
      argument.stepRule? .solveTransformation =
        some ([], .transformationCalculation) ∧
      argument.stepRule? .stateMasterSetup =
        some ([], .masterSetup) ∧
      argument.stepRule? .calculateEvenMasterEquation =
        some ([], .masterCalculation) ∧
      argument.stepRule? .stateApplicationSetup =
        some ([], .applicationSetup) ∧
      argument.stepRule? .stateApplicationExpectation =
        some ([], .applicationExpectation) ∧
      argument.stepRule? .retainScopeLimitation =
        some ([], .scopeLimitation) := by
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor <;> rfl

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .establishInheritedSetup =
        some ([.inheritedSetup], .inheritedResult) ∧
      argument.stepRule? .establishCorrectedSystem =
        some ([.inheritedResult, .correctedSetup,
          .correctedCalculation], .correctedResult) ∧
      argument.stepRule? .establishTransformation =
        some ([.correctedResult, .transformationSetup,
          .transformationCalculation], .transformationResult) ∧
      argument.stepRule? .establishMasterReduction =
        some ([.transformationResult, .masterSetup,
          .masterCalculation, .masterFormula], .masterResult) ∧
      argument.stepRule? .establishApplicationScope =
        some ([.masterResult, .applicationSetup,
          .applicationExpectation, .scopeLimitation],
          .applicationResult) ∧
      argument.stepRule? .combineCompleteResult =
        some ([.inheritedResult, .correctedResult,
          .transformationResult, .masterResult, .applicationResult],
          .completeResult) := by
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor <;> rfl

theorem printed_even_master_equations_are_retained_from_exact_calculation_inputs :
    argument.stepRule? .retainPrintedEvenMasterEquations =
      some ([.transformationResult, .masterSetup, .masterCalculation],
        .masterFormula) := by
  native_decide

theorem inherited_result_retains_imported_status :
    argument.ClaimReliesOnJustification
      .inheritedResult .importedResult := by
  decide

theorem application_result_retains_expected_and_open_status :
    argument.ClaimReliesOnJustification
        .applicationResult .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .applicationResult .openObligation := by
  decide

theorem complete_result_retains_imported_expected_and_open_inputs :
    argument.ClaimReliesOnJustification
        .completeResult .importedResult ∧
      argument.ClaimReliesOnJustification
          .completeResult .authorExpectation ∧
        argument.ClaimReliesOnJustification
          .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.Zerilli1970
