import PhysicsLogic.Logic.Route

/-!
# Source Map for Kerr 1963

This auxiliary graph records the order and provenance of the original
two-page Letter. Semantic content is supplied by `Kerr1963.lean` and its
coverage module, not by this graph.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kerr1963

open PhysicsLogic.Logic

inductive Atom where
  | algebraicallySpecialSetup
  | nullTetradAnsatzCalculation
  | divergingTwistingAnsatz
  | choiceAFieldEquationSetup
  | choiceAFieldEquationCalculation
  | choiceAAndMasslessBranch
  | massiveIntegrabilitySetup
  | massiveIntegrabilityCalculation
  | massiveIntegrabilityReduction
  | degenerateBranchSetup
  | degenerateBranchCalculation
  | degenerateBranchReduction
  | stationaryAxisymmetricSetup
  | stationaryAxisymmetricCalculation
  | stationaryAxisymmetricVacuumMetric
  | stationaryLineElementFormula
  | asymptoticAnalyticSetup
  | asymptoticAnalyticCalculation
  | asymptoticAndAnalyticScope
  | equationFiveSourceFormulaPackage
  | physicalIdentificationSetup
  | physicalIdentificationCalculation
  | qualifiedPhysicalIdentification
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | algebraicSetup
  | tetradCalculation
  | ansatzResult
  | choiceASetup
  | choiceACalculation
  | choiceAResult
  | massiveSetup
  | massiveCalculation
  | massiveResult
  | degenerateSetup
  | degenerateCalculation
  | degenerateResult
  | stationarySetup
  | stationaryCalculation
  | stationaryResult
  | stationaryFormula
  | asymptoticSetup
  | asymptoticCalculation
  | asymptoticResult
  | asymptoticFormula
  | identificationSetup
  | identificationCalculation
  | identificationResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateAlgebraicSetup
  | supplyTetradCalculation
  | deriveAnsatzResult
  | stateChoiceASetup
  | supplyChoiceACalculation
  | deriveChoiceAResult
  | stateMassiveSetup
  | supplyMassiveCalculation
  | deriveMassiveResult
  | stateDegenerateSetup
  | supplyDegenerateCalculation
  | deriveDegenerateResult
  | stateStationarySetup
  | supplyStationaryCalculation
  | deriveStationaryResult
  | retainStationaryLineElementFormula
  | stateAsymptoticSetup
  | supplyAsymptoticCalculation
  | deriveAsymptoticResult
  | retainEquationFiveSourceFormulaPackage
  | stateIdentificationSetup
  | supplyIdentificationCalculation
  | deriveIdentificationResult
  | combineCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | divergingTwistingAnsatz
  | choiceAAndMasslessBranch
  | massiveIntegrability
  | degenerateBranch
  | stationaryAxisymmetricMetric
  | asymptoticAnalyticScope
  | physicalIdentification
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | importedCharacterizationAndTetradAnsatz
  | coordinateFieldEquationsAndConditionalClassification
  | massiveIntegrabilityReduction
  | degenerateCoordinateReduction
  | stationaryAxisymmetricVacuumSolution
  | asymptoticTransformationAndAnalyticScope
  | approximationQualifiedPhysicalIdentification
  | scopedSynthesis
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "R. P. Kerr, Gravitational Field of a Spinning Mass as an Example of Algebraically Special Metrics, Physical Review Letters 11 (1963) 237-238"
    locator := "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .algebraicSetup .algebraicallySpecialSetup .setupPremise
      [originalPaper 237
        "import the Goldberg-Sachs characterization and select a geodesic, shear-free, diverging, non-hypersurface-orthogonal ray congruence"
        .normalizedStatement],
    paperClaim .tetradCalculation .nullTetradAnsatzCalculation .intermediate
      [originalPaper 237
        "introduce the complex null tetrad and calculate the general coordinate form, equation (1)"
        .reconstructedStep],
    paperClaim .ansatzResult .divergingTwistingAnsatz .mainConclusion
      [originalPaper 237
        "present the class with diverging congruence not necessarily hypersurface orthogonal"],

    paperClaim .choiceASetup .choiceAFieldEquationSetup .setupPremise
      [originalPaper 237
        "choose P = 1 as coordinate choice A"],
    paperClaim .choiceACalculation .choiceAFieldEquationCalculation
      .intermediate
      [originalPaper 237
        "state field equations (2)-(4) and the conditional m = 0 integrability result"],
    paperClaim .choiceAResult .choiceAAndMasslessBranch .mainConclusion
      [originalPaper 238
        "classify the m = 0 solutions as Type III and null spaces with nonzero divergence"
        .normalizedStatement],

    paperClaim .massiveSetup .massiveIntegrabilitySetup .setupPremise
      [originalPaper 238
        "select m nonzero with either Delta or the congruence derivative nonzero"],
    paperClaim .massiveCalculation .massiveIntegrabilityCalculation
      .intermediate
      [originalPaper 238
        "solve the integrability conditions for m, substitute back, and extract further conditions"
        .reconstructedStep],
    paperClaim .massiveResult .massiveIntegrabilityReduction .mainConclusion
      [originalPaper 238
        "reduce the nonzero-mass branch to conditions on Omega and its derivatives"
        .normalizedStatement],

    paperClaim .degenerateSetup .degenerateBranchSetup .setupPremise
      [originalPaper 238
        "select the branch in which both Delta and the congruence derivative vanish"],
    paperClaim .degenerateCalculation .degenerateBranchCalculation
      .intermediate
      [originalPaper 238
        "transform to the pure-imaginary Omega coordinate system and calculate the reduced equations"],
    paperClaim .degenerateResult .degenerateBranchReduction .mainConclusion
      [originalPaper 238
        "derive that c = 0 makes the u derivative a Killing vector"],

    paperClaim .stationarySetup .stationaryAxisymmetricSetup .setupPremise
      [originalPaper 238
        "select the c = 0 stationary and axially symmetric solution"],
    paperClaim .stationaryCalculation .stationaryAxisymmetricCalculation
      .intermediate
      [originalPaper 238
        "set B = 0, take real m and a, identify Type D and the Schwarzschild member, and retain the displayed stationary line element"
        .reconstructedStep],
    paperClaim .stationaryResult .stationaryAxisymmetricVacuumMetric
      .mainConclusion
      [originalPaper 238
        "obtain the stationary axisymmetric empty-space metric containing Schwarzschild"],
    paperClaim .stationaryFormula .stationaryLineElementFormula
      .intermediate
      [originalPaper 238
        "retain the displayed stationary line element as an output of the established stationary metric"],

    paperClaim .asymptoticSetup .asymptoticAnalyticSetup .setupPremise
      [originalPaper 238
        "introduce the transformation to asymptotically flat coordinates"],
    paperClaim .asymptoticCalculation .asymptoticAnalyticCalculation
      .intermediate
      [originalPaper 238
        "retain equation (5)'s Kerr-Schild line element and defining one-form, retain the quartic implicit radial equation and Euclidean R-squared relation, and state the large-R relation"
        .reconstructedStep],
    paperClaim .asymptoticResult .asymptoticAndAnalyticScope .mainConclusion
      [originalPaper 238
        "state asymptotic flatness and analyticity except at R = a, z = 0 while retaining the transformed equation-(5) formula"],
    paperClaim .asymptoticFormula .equationFiveSourceFormulaPackage
      .intermediate
      [originalPaper 238
        "retain equation (5)'s Kerr-Schild line element and defining one-form together with the Euclidean R-squared relation and quartic implicit radial equation"],

    paperClaim .identificationSetup .physicalIdentificationSetup .setupPremise
      [originalPaper 238
        "expand in m and a with assigned orders and select the third-order Einstein-Infeld-Hoffmann comparison"],
    paperClaim .identificationCalculation .physicalIdentificationCalculation
      .intermediate
      [originalPaper 238
        "compare the expansion with the spinning-particle approximation and identify m and ma"
        .reconstructedStep],
    paperClaim .identificationResult .qualifiedPhysicalIdentification
      .mainConclusion
      [originalPaper 238
        "identify mass and angular momentum only through the approximation, deny an invariant exact multipole definition, and request an interior solution"
        .normalizedStatement],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper 238
        "combine the exact metric and asymptotic results with approximation-qualified physical identification and open interior scope"
        .normalizedStatement]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateAlgebraicSetup, premises := [],
      conclusion := .algebraicSetup, inference := .introduce,
      justification := .importedResult },
    { id := .supplyTetradCalculation, premises := [],
      conclusion := .tetradCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveAnsatzResult,
      premises := [.algebraicSetup, .tetradCalculation],
      conclusion := .ansatzResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateChoiceASetup, premises := [],
      conclusion := .choiceASetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyChoiceACalculation, premises := [],
      conclusion := .choiceACalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveChoiceAResult,
      premises := [.ansatzResult, .choiceASetup, .choiceACalculation],
      conclusion := .choiceAResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateMassiveSetup, premises := [],
      conclusion := .massiveSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyMassiveCalculation, premises := [],
      conclusion := .massiveCalculation, inference := .reduction,
      justification := .paperDerivation },
    { id := .deriveMassiveResult,
      premises := [.choiceAResult, .massiveSetup, .massiveCalculation],
      conclusion := .massiveResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateDegenerateSetup, premises := [],
      conclusion := .degenerateSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyDegenerateCalculation, premises := [],
      conclusion := .degenerateCalculation, inference := .reduction,
      justification := .paperDerivation },
    { id := .deriveDegenerateResult,
      premises := [.choiceAResult, .degenerateSetup, .degenerateCalculation],
      conclusion := .degenerateResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateStationarySetup, premises := [],
      conclusion := .stationarySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyStationaryCalculation, premises := [],
      conclusion := .stationaryCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveStationaryResult,
      premises := [.degenerateResult, .stationarySetup,
        .stationaryCalculation],
      conclusion := .stationaryResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainStationaryLineElementFormula,
      premises := [.stationaryResult],
      conclusion := .stationaryFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateAsymptoticSetup, premises := [],
      conclusion := .asymptoticSetup, inference := .transport,
      justification := .physicalPrinciple },
    { id := .supplyAsymptoticCalculation, premises := [],
      conclusion := .asymptoticCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveAsymptoticResult,
      premises := [.stationaryResult, .asymptoticSetup,
        .asymptoticCalculation],
      conclusion := .asymptoticResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainEquationFiveSourceFormulaPackage,
      premises := [.asymptoticResult],
      conclusion := .asymptoticFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateIdentificationSetup, premises := [],
      conclusion := .identificationSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyIdentificationCalculation,
      premises := [],
      conclusion := .identificationCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveIdentificationResult,
      premises := [.asymptoticResult, .identificationSetup,
        .identificationCalculation],
      conclusion := .identificationResult, inference := .logicalComposition,
      justification := .openObligation },

    { id := .combineCompleteResult,
      premises := [.ansatzResult, .choiceAResult, .massiveResult,
        .degenerateResult, .stationaryResult, .asymptoticResult,
        .identificationResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId -> List SourceRef
  | .stateAlgebraicSetup =>
      [originalPaper 237 "Goldberg-Sachs result and selected congruence"]
  | .supplyTetradCalculation =>
      [originalPaper 237 "complex null tetrad and equation (1)"]
  | .deriveAnsatzResult =>
      [originalPaper 237 "diverging, not necessarily orthogonal class"]
  | .stateChoiceASetup => [originalPaper 237 "coordinate choice A"]
  | .supplyChoiceACalculation =>
      [originalPaper 237 "equations (2)-(4)"]
  | .deriveChoiceAResult =>
      [originalPaper 237 "m = 0 integrability", originalPaper 238
        "Type III and null classification"]
  | .stateMassiveSetup =>
      [originalPaper 238 "m nonzero integrability branch"]
  | .supplyMassiveCalculation =>
      [originalPaper 238 "solve, substitute, and extract conditions"]
  | .deriveMassiveResult =>
      [originalPaper 238 "conditions on Omega and derivatives"]
  | .stateDegenerateSetup =>
      [originalPaper 238 "Delta and congruence derivative both zero"]
  | .supplyDegenerateCalculation =>
      [originalPaper 238 "choice-B transformation and reduced equations"]
  | .deriveDegenerateResult =>
      [originalPaper 238 "c = 0 Killing-vector consequence"]
  | .stateStationarySetup =>
      [originalPaper 238 "stationary axially symmetric selection"]
  | .supplyStationaryCalculation =>
      [originalPaper 238
        "Type D specialization and displayed stationary line element"]
  | .deriveStationaryResult =>
      [originalPaper 238 "stationary rotating empty-space solution"]
  | .retainStationaryLineElementFormula =>
      [originalPaper 238 "displayed stationary line element"]
  | .stateAsymptoticSetup =>
      [originalPaper 238 "asymptotically flat transformation"]
  | .supplyAsymptoticCalculation =>
      [originalPaper 238
        "equation (5) and the quartic implicit r equation"]
  | .deriveAsymptoticResult =>
      [originalPaper 238 "asymptotic and analytic scope"]
  | .retainEquationFiveSourceFormulaPackage =>
      [originalPaper 238
        "equation (5) and the quartic implicit r equation"]
  | .stateIdentificationSetup =>
      [originalPaper 238 "m/a order assignment and EIH comparison"]
  | .supplyIdentificationCalculation =>
      [originalPaper 238 "third-order physical parameter calculation"]
  | .deriveIdentificationResult =>
      [originalPaper 238 "exact-multipole limitation and interior request"]
  | .combineCompleteResult =>
      [originalPaper 238 "end of original Letter"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Kerr spinning-mass metric argument (1963)"
    sources := [originalPaper 237 "complete original Letter, pp. 237-238"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def ansatzRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .divergingTwistingAnsatz,
    kind := .importedCharacterizationAndTetradAnsatz,
    dependsOn := [],
    steps := [.stateAlgebraicSetup, .supplyTetradCalculation,
      .deriveAnsatzResult],
    outputs := [.ansatzResult] }

def choiceARoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .choiceAAndMasslessBranch,
    kind := .coordinateFieldEquationsAndConditionalClassification,
    dependsOn := [.divergingTwistingAnsatz],
    steps := [.stateChoiceASetup, .supplyChoiceACalculation,
      .deriveChoiceAResult],
    outputs := [.choiceAResult] }

def massiveRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .massiveIntegrability, kind := .massiveIntegrabilityReduction,
    dependsOn := [.choiceAAndMasslessBranch],
    steps := [.stateMassiveSetup, .supplyMassiveCalculation,
      .deriveMassiveResult],
    outputs := [.massiveResult] }

def degenerateRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .degenerateBranch, kind := .degenerateCoordinateReduction,
    dependsOn := [.choiceAAndMasslessBranch],
    steps := [.stateDegenerateSetup, .supplyDegenerateCalculation,
      .deriveDegenerateResult],
    outputs := [.degenerateResult] }

def stationaryRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stationaryAxisymmetricMetric,
    kind := .stationaryAxisymmetricVacuumSolution,
    dependsOn := [.degenerateBranch],
    steps := [.stateStationarySetup, .supplyStationaryCalculation,
      .deriveStationaryResult, .retainStationaryLineElementFormula],
    outputs := [.stationaryFormula, .stationaryResult] }

def asymptoticRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .asymptoticAnalyticScope,
    kind := .asymptoticTransformationAndAnalyticScope,
    dependsOn := [.stationaryAxisymmetricMetric],
    steps := [.stateAsymptoticSetup, .supplyAsymptoticCalculation,
      .deriveAsymptoticResult, .retainEquationFiveSourceFormulaPackage],
    outputs := [.asymptoticFormula, .asymptoticResult] }

def identificationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .physicalIdentification,
    kind := .approximationQualifiedPhysicalIdentification,
    dependsOn := [.asymptoticAnalyticScope],
    steps := [.stateIdentificationSetup, .supplyIdentificationCalculation,
      .deriveIdentificationResult],
    outputs := [.identificationResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .scopedSynthesis,
    dependsOn := [.divergingTwistingAnsatz, .choiceAAndMasslessBranch,
      .massiveIntegrability, .degenerateBranch,
      .stationaryAxisymmetricMetric, .asymptoticAnalyticScope,
      .physicalIdentification],
    steps := [.combineCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [ansatzRoute, choiceARoute, massiveRoute, degenerateRoute,
    stationaryRoute, asymptoticRoute, identificationRoute, completeRoute]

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
    ansatzRoute.dependsOn = [] ∧
      choiceARoute.dependsOn = [.divergingTwistingAnsatz] ∧
      massiveRoute.dependsOn = [.choiceAAndMasslessBranch] ∧
      degenerateRoute.dependsOn = [.choiceAAndMasslessBranch] ∧
      stationaryRoute.dependsOn = [.degenerateBranch] ∧
      asymptoticRoute.dependsOn = [.stationaryAxisymmetricMetric] ∧
      identificationRoute.dependsOn = [.asymptoticAnalyticScope] ∧
      completeRoute.dependsOn =
        [.divergingTwistingAnsatz, .choiceAAndMasslessBranch,
          .massiveIntegrability, .degenerateBranch,
          .stationaryAxisymmetricMetric, .asymptoticAnalyticScope,
          .physicalIdentification] := by
  native_decide

-- Each calculation is an implication-valued source contract. The result
-- steps below apply it to the selected setup; they do not treat the contract
-- itself as an output of that setup.
theorem calculation_contracts_are_premise_free :
    argument.stepRule? .supplyTetradCalculation =
        some ([], .tetradCalculation) ∧
      argument.stepRule? .supplyChoiceACalculation =
        some ([], .choiceACalculation) ∧
      argument.stepRule? .supplyMassiveCalculation =
        some ([], .massiveCalculation) ∧
      argument.stepRule? .supplyDegenerateCalculation =
        some ([], .degenerateCalculation) ∧
      argument.stepRule? .supplyStationaryCalculation =
        some ([], .stationaryCalculation) ∧
      argument.stepRule? .supplyAsymptoticCalculation =
        some ([], .asymptoticCalculation) ∧
      argument.stepRule? .supplyIdentificationCalculation =
        some ([], .identificationCalculation) := by
  native_decide

theorem local_setup_steps_are_premise_free :
    argument.stepRule? .stateAlgebraicSetup =
        some ([], .algebraicSetup) ∧
      argument.stepRule? .stateChoiceASetup =
        some ([], .choiceASetup) ∧
      argument.stepRule? .stateMassiveSetup =
        some ([], .massiveSetup) ∧
      argument.stepRule? .stateDegenerateSetup =
        some ([], .degenerateSetup) ∧
      argument.stepRule? .stateStationarySetup =
        some ([], .stationarySetup) ∧
      argument.stepRule? .stateAsymptoticSetup =
        some ([], .asymptoticSetup) ∧
      argument.stepRule? .stateIdentificationSetup =
        some ([], .identificationSetup) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveAnsatzResult =
        some ([.algebraicSetup, .tetradCalculation], .ansatzResult) ∧
      argument.stepRule? .deriveChoiceAResult =
        some ([.ansatzResult, .choiceASetup, .choiceACalculation],
          .choiceAResult) ∧
      argument.stepRule? .deriveMassiveResult =
        some ([.choiceAResult, .massiveSetup, .massiveCalculation],
          .massiveResult) ∧
      argument.stepRule? .deriveDegenerateResult =
        some ([.choiceAResult, .degenerateSetup, .degenerateCalculation],
          .degenerateResult) ∧
      argument.stepRule? .deriveStationaryResult =
        some ([.degenerateResult, .stationarySetup,
          .stationaryCalculation],
          .stationaryResult) ∧
      argument.stepRule? .deriveAsymptoticResult =
        some ([.stationaryResult, .asymptoticSetup,
          .asymptoticCalculation],
          .asymptoticResult) ∧
      argument.stepRule? .deriveIdentificationResult =
        some ([.asymptoticResult, .identificationSetup,
          .identificationCalculation],
          .identificationResult) ∧
      argument.stepRule? .combineCompleteResult =
        some ([.ansatzResult, .choiceAResult, .massiveResult,
          .degenerateResult, .stationaryResult, .asymptoticResult,
          .identificationResult], .completeResult) := by
  native_decide

theorem formula_routes_expose_checked_source_formulae :
    stationaryRoute.steps =
        [.stateStationarySetup, .supplyStationaryCalculation,
          .deriveStationaryResult, .retainStationaryLineElementFormula] ∧
      stationaryRoute.outputs =
        [.stationaryFormula, .stationaryResult] ∧
      argument.stepRule? .retainStationaryLineElementFormula =
        some ([.stationaryResult], .stationaryFormula) ∧
      asymptoticRoute.steps =
        [.stateAsymptoticSetup, .supplyAsymptoticCalculation,
          .deriveAsymptoticResult,
          .retainEquationFiveSourceFormulaPackage] ∧
      asymptoticRoute.outputs =
        [.asymptoticFormula, .asymptoticResult] ∧
      argument.stepRule? .retainEquationFiveSourceFormulaPackage =
        some ([.asymptoticResult], .asymptoticFormula) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep .choiceAResult .deriveAnsatzResult ∧
      argument.ClaimReliesOnStep .massiveResult .deriveChoiceAResult ∧
      argument.ClaimReliesOnStep .degenerateResult .deriveChoiceAResult ∧
      argument.ClaimReliesOnStep .stationaryResult .deriveDegenerateResult ∧
      argument.ClaimReliesOnStep
        .stationaryFormula .deriveStationaryResult ∧
      argument.ClaimReliesOnStep .asymptoticResult .deriveStationaryResult ∧
      argument.ClaimReliesOnStep
        .asymptoticFormula .deriveAsymptoticResult ∧
      argument.ClaimReliesOnStep
        .identificationResult .deriveAsymptoticResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveAnsatzResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveChoiceAResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveMassiveResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveDegenerateResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveStationaryResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveAsymptoticResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveIdentificationResult := by
  native_decide

theorem ansatz_retains_imported_goldberg_sachs_input :
    argument.ClaimReliesOnJustification .ansatzResult .importedResult := by
  decide

theorem identification_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .identificationResult .controlledApproximation := by
  decide

theorem identification_retains_open_exact_multipole_and_interior_scope :
    argument.ClaimReliesOnJustification
      .identificationResult .openObligation := by
  decide

theorem complete_result_retains_imported_approximate_and_open_inputs :
    argument.ClaimReliesOnJustification .completeResult .importedResult ∧
      argument.ClaimReliesOnJustification
          .completeResult .controlledApproximation ∧
        argument.ClaimReliesOnJustification
          .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.Kerr1963
