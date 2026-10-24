import PhysicsLogic.Logic.Route

/-!
# Miller 1964 Source Map

Auxiliary provenance and route order for Miller's parallel-trajectory,
collective-force, irreversibility, and calculation-scope arguments.
The semantic formalization is in `PhysicsLogic.Papers.Miller1964`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Miller1964

open PhysicsLogic.Logic

inductive Atom where
  | parallelExperimentSetup
  | trajectoryDeterminismRealization
  | parallelSeparationCalculation
  | parallelSeparationSourceFormula
  | trajectoryDivergence
  | encounterAmplificationCalculation
  | encounterAmplificationSourceFormula
  | closeEncounterAmplification
  | collectiveScalingCalculation
  | collectiveInverseSquareScaling
  | shortRangeComparisonCalculation
  | noShortRangeCollectiveScaling
  | irreversibilityInterpretationBridge
  | qualifiedMacroscopicIrreversibility
  | pointPredictionReliabilityBridge
  | individualPredictionLimitation
  | ensembleValidityUnresolved
  | sharedFinitePrecisionPredictabilityLimit
deriving DecidableEq, Repr

inductive ClaimId where
  | parallelSetup
  | trajectoryDeterminism
  | separationCalculation
  | separationSourceFormula
  | divergence
  | encounterCalculation
  | encounterSourceFormula
  | encounterAmplification
  | collectiveCalculation
  | collectiveScaling
  | shortRangeCalculation
  | shortRangeComparison
  | irreversibilityBridge
  | irreversibility
  | predictionBridge
  | individualLimitation
  | ensembleOpen
  | sharedLimit
deriving DecidableEq, Repr

inductive StepId where
  | stateParallelSetup
  | supplyTrajectoryDeterminism
  | supplySeparationCalculation
  | retainParallelSeparationSourceFormula
  | deriveTrajectoryDivergence
  | supplyEncounterCalculation
  | retainEncounterAmplificationSourceFormula
  | deriveEncounterAmplification
  | supplyCollectiveCalculation
  | deriveCollectiveScaling
  | supplyShortRangeCalculation
  | deriveShortRangeComparison
  | supplyIrreversibilityBridge
  | deriveQualifiedIrreversibility
  | supplyPredictionBridge
  | deriveIndividualLimitation
  | stateEnsembleQuestionOpen
  | realizeSharedPredictabilityLimit
deriving DecidableEq, Repr

inductive RouteId where
  | parallelTrajectoryDivergence
  | collectiveForceLawMechanism
  | irreversibilityInterpretation
  | predictionAndEnsembleScope
deriving DecidableEq, Repr

inductive RouteKind where
  | pairedNumericalEvolution
  | encounterAndForceLawComparison
  | reversibleToMacroscopicInterpretation
  | pointwisePredictionScope
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "R. H. Miller, Irreversibility in Small Stellar Dynamical Systems, Astrophysical Journal 140 (1964) 250-256"
    locator := locator
    relation := relation }

def page
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("ApJ p. " ++ toString number ++ ": " ++ description)
    relation

def pageRange
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("ApJ " ++ pages ++ ": " ++ description) relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .parallelSetup .parallelExperimentSetup .setupPremise
      [pageRange "pp. 250, 252-253"
        "deterministic reversible equal-mass stellar dynamics, paired integration, common time steps, and a controlled small perturbation"],
    paperClaim .trajectoryDeterminism .trajectoryDeterminismRealization
      .intermediate
      [page 250
        "physical phase-space trajectories cannot cross, realizing forward uniqueness at the selected reference state and time"
        .reconstructedStep],
    paperClaim .separationCalculation .parallelSeparationCalculation
      .intermediate
      [pageRange "pp. 253-254, eq. (2), Figs. 2-3"
        "calculate the phase-space distance and track its logarithm"
        .reconstructedStep],
    paperClaim .separationSourceFormula .parallelSeparationSourceFormula
      .intermediate
      [page 253
        "retain equation (2), the logarithm of the summed squared position and velocity differences between corresponding particles"
        .directStatement],
    paperClaim .divergence .trajectoryDivergence .mainConclusion
      [page 254
        "the minima show steady exponential separation over factors of 10^8-10^9"],
    paperClaim .encounterCalculation .encounterAmplificationCalculation
      .intermediate
      [pageRange "pp. 250-251, eq. (1)"
        "derive amplification of angular error across encounters and the binary estimate"
        .reconstructedStep],
    paperClaim .encounterSourceFormula
      .encounterAmplificationSourceFormula .intermediate
      [page 251
        "retain equation (1), the angular-error amplification factor, and the stated e-folding time before comparing with collective scaling"
        .directStatement],
    paperClaim .encounterAmplification .closeEncounterAmplification
      .intermediate
      [pageRange "pp. 251, 254-255"
        "associate separation spikes and amplification with close encounters"],
    paperClaim .collectiveCalculation .collectiveScalingCalculation
      .intermediate
      [page 255
        "compare the measured dimensionless encounter-time growth rate for n = 4, 8, 12, 16, 24, 32 with binary-collision scaling"
        .reconstructedStep],
    paperClaim .collectiveScaling .collectiveInverseSquareScaling
      .mainConclusion
      [page 255
        "for n = 4, 8, 12, 16, 24, 32, inverse-square systems have 0.2 <= tau (d log Delta / dt) / n <= 0.3 and only approximately 4 tau / n relaxation"],
    paperClaim .shortRangeCalculation .shortRangeComparisonCalculation
      .intermediate
      [page 255
        "repeat the comparison for a repulsive inverse-sixth-power force"
        .reconstructedStep],
    paperClaim .shortRangeComparison .noShortRangeCollectiveScaling
      .mainConclusion
      [page 255
        "the short-range repulsive system does not show the inverse-square collective effect"],
    paperClaim .irreversibilityBridge .irreversibilityInterpretationBridge
      .intermediate
      [pageRange "pp. 250, 255"
        "interpret divergence of reversible trajectories as macroscopic irreversibility"
        .reconstructedStep],
    paperClaim .irreversibility .qualifiedMacroscopicIrreversibility
      .interpretation
      [pageRange "pp. 250, 255"
        "retain microscopic time reversibility while assigning a macroscopic irreversibility interpretation"],
    paperClaim .predictionBridge .pointPredictionReliabilityBridge
      .intermediate
      [page 256
        "connect exponentially amplified computational displacement to limited individual calculational reliability"
        .reconstructedStep],
    paperClaim .individualLimitation .individualPredictionLimitation
      .mainConclusion
      [pageRange "pp. 250, 255-256"
        "individual stellar n-body calculations are of limited usefulness once errors amplify"],
    paperClaim .ensembleOpen .ensembleValidityUnresolved .intermediate
      [page 256
        "it is not clear that the numerical sequence populates constrained phase space like the physical system"],
    paperClaim .sharedLimit .sharedFinitePrecisionPredictabilityLimit
      .mainConclusion
      [pageRange "pp. 253-256"
        "deterministic evolution plus a finite perturbation and calculated divergence excludes the selected point prediction"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateParallelSetup, premises := [],
      conclusion := .parallelSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTrajectoryDeterminism, premises := [],
      conclusion := .trajectoryDeterminism, inference := .introduce,
      justification := .importedResult },
    { id := .supplySeparationCalculation, premises := [],
      conclusion := .separationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainParallelSeparationSourceFormula,
      premises := [.parallelSetup, .separationCalculation],
      conclusion := .separationSourceFormula,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveTrajectoryDivergence,
      premises := [.parallelSetup, .separationCalculation],
      conclusion := .divergence, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyEncounterCalculation, premises := [],
      conclusion := .encounterCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainEncounterAmplificationSourceFormula,
      premises := [.divergence, .encounterCalculation],
      conclusion := .encounterSourceFormula,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveEncounterAmplification,
      premises := [.divergence, .encounterCalculation],
      conclusion := .encounterAmplification,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyCollectiveCalculation, premises := [],
      conclusion := .collectiveCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyShortRangeCalculation, premises := [],
      conclusion := .shortRangeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveShortRangeComparison,
      premises := [.divergence, .shortRangeCalculation],
      conclusion := .shortRangeComparison,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveCollectiveScaling,
      premises := [.divergence, .encounterCalculation,
        .encounterAmplification, .collectiveCalculation,
        .shortRangeComparison],
      conclusion := .collectiveScaling,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyIrreversibilityBridge, premises := [],
      conclusion := .irreversibilityBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveQualifiedIrreversibility,
      premises := [.collectiveScaling, .irreversibilityBridge],
      conclusion := .irreversibility, inference := .interpretation,
      justification := .interpretiveInference },
    { id := .supplyPredictionBridge, premises := [],
      conclusion := .predictionBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveIndividualLimitation,
      premises := [.divergence, .predictionBridge],
      conclusion := .individualLimitation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateEnsembleQuestionOpen, premises := [],
      conclusion := .ensembleOpen, inference := .introduce,
      justification := .openObligation },
    { id := .realizeSharedPredictabilityLimit,
      premises := [.parallelSetup, .trajectoryDeterminism,
        .separationCalculation, .predictionBridge],
      conclusion := .sharedLimit, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateParallelSetup =>
      [pageRange "pp. 250, 252-253" "state the physical and paired-run setup"]
  | .supplyTrajectoryDeterminism =>
      [page 250
        "realize the noncrossing physical trajectories as selected-state forward uniqueness"
        .reconstructedStep]
  | .supplySeparationCalculation =>
      [pageRange "pp. 253-254" "evaluate equation (2) along the paired runs"
        .reconstructedStep]
  | .retainParallelSeparationSourceFormula =>
      [page 253 "retain the literal logged phase-space separation formula"]
  | .deriveTrajectoryDivergence =>
      [page 254 "read the linear trend of log separation"
        .reconstructedStep]
  | .supplyEncounterCalculation =>
      [pageRange "pp. 250-251" "derive equation (1) and the encounter estimate"
        .reconstructedStep]
  | .retainEncounterAmplificationSourceFormula =>
      [page 251 "retain the literal encounter-amplification formula"]
  | .deriveEncounterAmplification =>
      [pageRange "pp. 254-255" "identify close encounters with separation spikes"
        .reconstructedStep]
  | .supplyCollectiveCalculation =>
      [page 255 "compare observed and binary particle-number scaling"
        .reconstructedStep]
  | .deriveCollectiveScaling =>
      [page 255 "infer cooperative inverse-square behavior"
        .reconstructedStep]
  | .supplyShortRangeCalculation =>
      [page 255 "repeat with the inverse-sixth-power potential"
        .reconstructedStep]
  | .deriveShortRangeComparison =>
      [page 255 "contrast short-range and inverse-square behavior"
        .reconstructedStep]
  | .supplyIrreversibilityBridge =>
      [pageRange "pp. 250, 255" "state the macroscopic interpretation"]
  | .deriveQualifiedIrreversibility =>
      [pageRange "pp. 250, 255" "retain microscopic reversibility"]
  | .supplyPredictionBridge =>
      [page 256 "interpret amplified errors as loss of individual reliability"]
  | .deriveIndividualLimitation =>
      [page 256 "conclude limited usefulness for individual calculations"
        .reconstructedStep]
  | .stateEnsembleQuestionOpen =>
      [page 256 "leave constrained-phase-space ensemble sampling unresolved"]
  | .realizeSharedPredictabilityLimit =>
      [pageRange "pp. 253-256" "assemble the finite-precision point-prediction reductio"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def parallelRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .parallelTrajectoryDivergence, kind := .pairedNumericalEvolution,
    dependsOn := [],
    steps := [.stateParallelSetup, .supplySeparationCalculation,
      .retainParallelSeparationSourceFormula, .deriveTrajectoryDivergence],
    outputs := [.parallelSetup, .separationCalculation,
      .separationSourceFormula, .divergence] }

def collectiveRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .collectiveForceLawMechanism,
    kind := .encounterAndForceLawComparison,
    dependsOn := [.parallelTrajectoryDivergence],
    steps := [.supplyEncounterCalculation,
      .retainEncounterAmplificationSourceFormula,
      .deriveEncounterAmplification,
      .supplyCollectiveCalculation, .supplyShortRangeCalculation,
      .deriveShortRangeComparison, .deriveCollectiveScaling],
    outputs := [.encounterSourceFormula, .collectiveScaling] }

def irreversibilityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .irreversibilityInterpretation,
    kind := .reversibleToMacroscopicInterpretation,
    dependsOn := [.collectiveForceLawMechanism],
    steps := [.supplyIrreversibilityBridge,
      .deriveQualifiedIrreversibility],
    outputs := [.irreversibility] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .predictionAndEnsembleScope, kind := .pointwisePredictionScope,
    dependsOn := [.parallelTrajectoryDivergence],
    steps := [.supplyTrajectoryDeterminism, .supplyPredictionBridge,
      .deriveIndividualLimitation, .stateEnsembleQuestionOpen,
      .realizeSharedPredictabilityLimit],
    outputs := [.individualLimitation, .ensembleOpen, .sharedLimit] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [parallelRoute, collectiveRoute, irreversibilityRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Miller deterministic stellar trajectory divergence and scope (1964)"
    sources :=
      [originalPaper "complete paper, pp. 250-256" .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .individualLimitation }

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
    parallelRoute.dependsOn = [] ∧
      collectiveRoute.dependsOn = [.parallelTrajectoryDivergence] ∧
      irreversibilityRoute.dependsOn = [.collectiveForceLawMechanism] ∧
      scopeRoute.dependsOn = [.parallelTrajectoryDivergence] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds parallelRoute = [] ∧
      routedArgument.routeDependencyIds collectiveRoute =
        [.parallelTrajectoryDivergence] ∧
      routedArgument.routeDependencyIds irreversibilityRoute =
        [.collectiveForceLawMechanism,
          .parallelTrajectoryDivergence] ∧
      routedArgument.routeDependencyIds scopeRoute =
        [.parallelTrajectoryDivergence] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    parallelRoute.outputs =
        [.parallelSetup, .separationCalculation,
          .separationSourceFormula, .divergence] ∧
      collectiveRoute.outputs =
        [.encounterSourceFormula, .collectiveScaling] ∧
      irreversibilityRoute.outputs = [.irreversibility] ∧
      scopeRoute.outputs =
        [.individualLimitation, .ensembleOpen, .sharedLimit] := by
  native_decide

theorem source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateParallelSetup =
        some ([], .parallelSetup) ∧
      argument.stepRule? .supplyTrajectoryDeterminism =
        some ([], .trajectoryDeterminism) ∧
      argument.stepRule? .supplySeparationCalculation =
        some ([], .separationCalculation) ∧
      argument.stepRule? .supplyEncounterCalculation =
        some ([], .encounterCalculation) ∧
      argument.stepRule? .supplyCollectiveCalculation =
        some ([], .collectiveCalculation) ∧
      argument.stepRule? .supplyShortRangeCalculation =
        some ([], .shortRangeCalculation) ∧
      argument.stepRule? .supplyIrreversibilityBridge =
        some ([], .irreversibilityBridge) ∧
      argument.stepRule? .supplyPredictionBridge =
        some ([], .predictionBridge) ∧
      argument.stepRule? .stateEnsembleQuestionOpen =
        some ([], .ensembleOpen) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveTrajectoryDivergence =
        some ([.parallelSetup, .separationCalculation], .divergence) ∧
      argument.stepRule? .deriveEncounterAmplification =
        some ([.divergence, .encounterCalculation],
          .encounterAmplification) ∧
      argument.stepRule? .deriveCollectiveScaling =
        some ([.divergence, .encounterCalculation,
          .encounterAmplification, .collectiveCalculation,
          .shortRangeComparison], .collectiveScaling) ∧
      argument.stepRule? .deriveShortRangeComparison =
        some ([.divergence, .shortRangeCalculation],
          .shortRangeComparison) ∧
      argument.stepRule? .deriveQualifiedIrreversibility =
        some ([.collectiveScaling, .irreversibilityBridge],
          .irreversibility) ∧
      argument.stepRule? .deriveIndividualLimitation =
        some ([.divergence, .predictionBridge],
          .individualLimitation) ∧
      argument.stepRule? .realizeSharedPredictabilityLimit =
        some ([.parallelSetup, .trajectoryDeterminism,
          .separationCalculation, .predictionBridge],
          .sharedLimit) := by
  native_decide

theorem source_formula_steps_apply_exact_semantic_inputs :
    argument.stepRule? .retainParallelSeparationSourceFormula =
        some ([.parallelSetup, .separationCalculation],
          .separationSourceFormula) ∧
      argument.stepRule? .retainEncounterAmplificationSourceFormula =
        some ([.divergence, .encounterCalculation],
          .encounterSourceFormula) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
      argument.stepRule? .deriveEncounterAmplification =
        some ([.divergence, .encounterCalculation],
          .encounterAmplification) ∧
      argument.stepRule? .deriveCollectiveScaling =
        some ([.divergence, .encounterCalculation,
          .encounterAmplification, .collectiveCalculation,
          .shortRangeComparison], .collectiveScaling) ∧
      argument.stepRule? .deriveShortRangeComparison =
        some ([.divergence, .shortRangeCalculation],
          .shortRangeComparison) ∧
      argument.stepRule? .deriveQualifiedIrreversibility =
        some ([.collectiveScaling, .irreversibilityBridge],
          .irreversibility) ∧
      argument.stepRule? .deriveIndividualLimitation =
        some ([.divergence, .predictionBridge],
          .individualLimitation) ∧
      argument.stepRule? .realizeSharedPredictabilityLimit =
        some ([.parallelSetup, .trajectoryDeterminism,
          .separationCalculation, .predictionBridge],
          .sharedLimit) := by
  native_decide

theorem ensemble_question_retains_unresolved_status :
    argument.ClaimReliesOnJustification .ensembleOpen .openObligation := by
  decide

end PhysicsLogic.Papers.Miller1964
