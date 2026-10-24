import PhysicsLogic.Logic.Route

/-!
# Kennard 1927 Source Map

This auxiliary module records provenance, route order, and epistemic status
for *Zur Quantenmechanik einfacher Bewegungstypen*. Proposition-valued
physics remains in `PhysicsLogic.Papers.Kennard1927`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kennard1927

open PhysicsLogic.Logic

inductive Atom where
  | transformationProbabilitySetup
  | transformationProbabilityCalculation
  | dualProbabilityDescription
  | precisionLocalSetup
  | precisionSetup
  | gaussianMinimumLocalSetup
  | gaussianMinimumSetup
  | gaussianMinimumCalculation
  | gaussianMinimum
  | generalPositivityCalculation
  | generalKennardInequality
  | sharedStateDispersionUncertainty
  | alternativeExactObservationLocalSetup
  | alternativeExactObservationSetup
  | alternativeExactObservationCalculation
  | alternativeExactObservationInterpretation
  | jointLimitedObservationSetup
  | jointObservationInterpretationCalculation
  | jointObservationInterpretation
  | simpleMotionSetup
  | simpleMotionCalculation
  | simpleMotionScope
  | noncommutativeScopeCalculation
  | noncommutativeScopeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | transformationSetup
  | transformationCalculation
  | dualProbability
  | precisionLocalSetup
  | precisionSetup
  | gaussianLocalSetup
  | gaussianSetup
  | gaussianCalculation
  | gaussianResult
  | positivityCalculation
  | generalResult
  | sharedResult
  | alternativeLocalSetup
  | alternativeSetup
  | alternativeCalculation
  | alternativeResult
  | jointSetup
  | jointCalculation
  | jointResult
  | simpleSetup
  | simpleCalculation
  | simpleResult
  | scopeCalculation
  | scopeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateTransformationSetup
  | supplyTransformationCalculation
  | deriveDualProbability
  | statePrecisionLocalSetup
  | assemblePrecisionSetup
  | stateGaussianLocalSetup
  | assembleGaussianSetup
  | supplyGaussianCalculation
  | deriveGaussianResult
  | supplyPositivityCalculation
  | deriveGeneralResult
  | realizeSharedResult
  | stateAlternativeLocalSetup
  | assembleAlternativeSetup
  | supplyAlternativeCalculation
  | deriveAlternativeResult
  | stateJointSetup
  | supplyJointCalculation
  | deriveJointResult
  | stateSimpleSetup
  | supplySimpleCalculation
  | deriveSimpleResult
  | supplyScopeCalculation
  | deriveScopeResult
deriving DecidableEq, Repr

inductive RouteId where
  | transformationProbability
  | precisionDefinitions
  | gaussianMinimum
  | generalInequality
  | alternativeExactObservations
  | jointLimitedObservation
  | simpleMotionAndScope
deriving DecidableEq, Repr

inductive RouteKind where
  | transformationAmplitudeProbability
  | doubledVarianceDefinition
  | gaussianSaturationCalculation
  | generalPositivityProof
  | mutuallyExclusiveObservationInterpretation
  | limitedJointMeasurementInterpretation
  | classicalFormAndNoncommutativeScope
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "E. H. Kennard, Zur Quantenmechanik einfacher Bewegungstypen, Zeitschrift fuer Physik 44 (1927) 326-352"
    locator :=
      "Original journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .transformationSetup .transformationProbabilitySetup
      .setupPremise
      [originalPaper 327
        "a state is represented by probability amplitudes whose squared magnitudes give exact-measurement probabilities"],
    paperClaim .transformationCalculation
      .transformationProbabilityCalculation .intermediate
      [originalPaper 327
        "M M* times a value interval gives the exact-measurement probability",
       originalPaper 328
        "transformation matrices relate amplitudes in different variable schemes"
        .reconstructedStep,
       originalPaper 331 "epsilon is h/(2 pi i)",
       originalPaper 337
        "equation (26) uses the positive Fourier kernel and normalization 1/sqrt(h)"],
    paperClaim .dualProbability .dualProbabilityDescription
      .mainConclusion
      [originalPaper 327
        "coordinate and conjugate-variable amplitudes determine probability curves with M M* densities"],

    paperClaim .precisionLocalSetup .precisionLocalSetup .setupPremise
      [originalPaper 337
        "equation (25): q_i squared is twice the centered second moment; q_m is the first moment",
       originalPaper 338
        "define p_m and p_i squared by the corresponding momentum integrals"],
    paperClaim .precisionSetup .precisionSetup .intermediate
      [originalPaper 338
        "combine the dual probability description with the local precision definitions"
        .reconstructedStep],
    paperClaim .gaussianLocalSetup .gaussianMinimumLocalSetup .setupPremise
      [originalPaper 338
        "select the normalized Gaussian with nonzero width and ZERO quadratic phase"],
    paperClaim .gaussianSetup .gaussianMinimumSetup .intermediate
      [originalPaper 338
        "combine the established precision setup with the local Gaussian choice"
        .reconstructedStep],
    paperClaim .gaussianCalculation .gaussianMinimumCalculation
      .intermediate
      [originalPaper 338
        "calculate the unchirped Fourier Gaussian width p_i squared = h squared/(4 pi squared q_i squared)"
        .reconstructedStep],
    paperClaim .gaussianResult .gaussianMinimum .mainConclusion
      [originalPaper 338
        "the b=0 Gaussian reaches the minimum precision product h/(2 pi)"],

    paperClaim .positivityCalculation .generalPositivityCalculation
      .intermediate
      [originalPaper 338 "Fourier first and second moment identities",
       originalPaper 339
        "factor by the Gaussian with the SAME q_m, q_i and p_m; integrate the derivative norm and phase current"
        .reconstructedStep],
    paperClaim .generalResult .generalKennardInequality
      .mainConclusion
      [originalPaper 339
        "normalization and doubled variance plus matched-mean cancellation give the nonnegative remainder balance, then equation (27) within the finite-moment calculus domain"],
    paperClaim .sharedResult .sharedStateDispersionUncertainty
      .mainConclusion
      [originalPaper 339
        "represented state dispersions obey the selected canonical lower bound"
        .normalizedStatement],

    paperClaim .alternativeLocalSetup
      .alternativeExactObservationLocalSetup
      .setupPremise
      [originalPaper 339
        "coordinate and momentum can each be observed exactly only in alternative experiments"],
    paperClaim .alternativeSetup .alternativeExactObservationSetup
      .intermediate
      [originalPaper 339
        "combine the dual probability curves with the local alternative exact-observation selections"
        .reconstructedStep],
    paperClaim .alternativeCalculation
      .alternativeExactObservationCalculation .intermediate
      [originalPaper 340
        "identify the two amplitude-squared curves with the outcomes of the alternative exact observations"
        .reconstructedStep],
    paperClaim .alternativeResult
      .alternativeExactObservationInterpretation .interpretation
      [originalPaper 340
        "equation (27) relates probability curves for mutually exclusive exact observations"],

    paperClaim .jointSetup .jointLimitedObservationSetup .setupPremise
      [originalPaper 340
        "one observation may measure both variables only with limited accuracy and necessarily disturbs the system"],
    paperClaim .jointCalculation
      .jointObservationInterpretationCalculation .intermediate
      [originalPaper 340
        "reinterpret pre- or post-observation probability curves without arrangement-independent true values"
        .reconstructedStep],
    paperClaim .jointResult .jointObservationInterpretation
      .interpretation
      [originalPaper 340
        "the author asserts that joint-observation precisions obey equation (27) and measurement error merges with statistical uncertainty"],

    paperClaim .simpleSetup .simpleMotionSetup .setupPremise
      [originalPaper 344
        "select the paper's uniform electric, uniform magnetic, and harmonic-force motions"],
    paperClaim .simpleCalculation .simpleMotionCalculation .intermediate
      [originalPaper 344
        "solve the selected quantum equations and compare packet centers and precisions with classical propagation"
        .reconstructedStep],
    paperClaim .simpleResult .simpleMotionScope .mainConclusion
      [originalPaper 352
        "for the three selected cases the quantum peculiarity lies in unavoidable initial uncertainty while the equations retain classical form"],
    paperClaim .scopeCalculation .noncommutativeScopeCalculation
      .intermediate
      [originalPaper 352
        "separate cases in which noncommutative multiplication changes the form of the equations"
        .reconstructedStep],
    paperClaim .scopeResult .noncommutativeScopeResult .interpretation
      [originalPaper 352
        "additional departures are expected when noncommutative multiplication changes the equation form and need not follow by transferring the uncertainty relation into classical formulas"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateTransformationSetup, premises := [],
      conclusion := .transformationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTransformationCalculation, premises := [],
      conclusion := .transformationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDualProbability,
      premises := [.transformationSetup, .transformationCalculation],
      conclusion := .dualProbability,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePrecisionLocalSetup, premises := [],
      conclusion := .precisionLocalSetup, inference := .introduce,
      justification := .definition },
    { id := .assemblePrecisionSetup,
      premises := [.dualProbability, .precisionLocalSetup],
      conclusion := .precisionSetup, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .stateGaussianLocalSetup, premises := [],
      conclusion := .gaussianLocalSetup, inference := .introduce,
      justification := .definition },
    { id := .assembleGaussianSetup,
      premises := [.precisionSetup, .gaussianLocalSetup],
      conclusion := .gaussianSetup, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .supplyGaussianCalculation, premises := [],
      conclusion := .gaussianCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveGaussianResult,
      premises := [.gaussianSetup, .gaussianCalculation],
      conclusion := .gaussianResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyPositivityCalculation, premises := [],
      conclusion := .positivityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveGeneralResult,
      premises := [.precisionSetup, .positivityCalculation],
      conclusion := .generalResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .realizeSharedResult,
      premises := [.generalResult],
      conclusion := .sharedResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateAlternativeLocalSetup, premises := [],
      conclusion := .alternativeLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assembleAlternativeSetup,
      premises := [.dualProbability, .alternativeLocalSetup],
      conclusion := .alternativeSetup, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .supplyAlternativeCalculation, premises := [],
      conclusion := .alternativeCalculation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveAlternativeResult,
      premises := [.alternativeSetup, .alternativeCalculation],
      conclusion := .alternativeResult,
      inference := .interpretation,
      justification := .interpretiveInference },

    { id := .stateJointSetup, premises := [],
      conclusion := .jointSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyJointCalculation, premises := [],
      conclusion := .jointCalculation,
      inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .deriveJointResult,
      premises := [.generalResult, .jointSetup, .jointCalculation],
      conclusion := .jointResult,
      inference := .interpretation,
      justification := .interpretiveInference },

    { id := .stateSimpleSetup, premises := [],
      conclusion := .simpleSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySimpleCalculation, premises := [],
      conclusion := .simpleCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSimpleResult,
      premises := [.simpleSetup, .simpleCalculation],
      conclusion := .simpleResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .supplyScopeCalculation, premises := [],
      conclusion := .scopeCalculation, inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .deriveScopeResult,
      premises := [.scopeCalculation],
      conclusion := .scopeResult,
      inference := .interpretation,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateTransformationSetup =>
      [originalPaper 327 "state the probability-amplitude interpretation"]
  | .supplyTransformationCalculation =>
      [originalPaper 328 "apply the transformation-matrix rule",
       originalPaper 337 "equation (26): positive Fourier exponent and 1/sqrt(h)"]
  | .deriveDualProbability =>
      [originalPaper 327 "obtain both M M* probability curves"]
  | .statePrecisionLocalSetup =>
      [originalPaper 337 "equation (25): precision SQUARED equals twice variance",
       originalPaper 338 "the corresponding momentum mean and precision definition"]
  | .assemblePrecisionSetup =>
      [originalPaper 338 "combine probability curves with precision definitions"
        .reconstructedStep]
  | .stateGaussianLocalSetup =>
      [originalPaper 338 "select the Gaussian amplitude with zero quadratic phase"]
  | .assembleGaussianSetup =>
      [originalPaper 338 "combine precision setup with the unchirped Gaussian choice"
        .reconstructedStep]
  | .supplyGaussianCalculation =>
      [originalPaper 338 "calculate the unchirped momentum width"]
  | .deriveGaussianResult =>
      [originalPaper 338 "derive equality at the minimum h/(2 pi)"]
  | .supplyPositivityCalculation =>
      [originalPaper 338
        "calculate Fourier first and second moments",
       originalPaper 339
        "differentiate M=f M0 and integrate by parts before cancellation"]
  | .deriveGeneralResult =>
      [originalPaper 339
        "matched p_m cancels the factor current; the actual derivative remainder is nonnegative; derive equation (27)"]
  | .realizeSharedResult =>
      [originalPaper 339 "read equation (27) as a state-dispersion bound"]
  | .stateAlternativeLocalSetup =>
      [originalPaper 339 "select alternative exact experiments"]
  | .assembleAlternativeSetup =>
      [originalPaper 339 "combine probability curves with exact observations"
        .reconstructedStep]
  | .supplyAlternativeCalculation =>
      [originalPaper 340 "interpret the two probability curves"]
  | .deriveAlternativeResult =>
      [originalPaper 340 "relate mutually exclusive exact outcomes"]
  | .stateJointSetup =>
      [originalPaper 340 "select one limited joint observation"]
  | .supplyJointCalculation =>
      [originalPaper 340 "reinterpret error and pre/post-observation values"]
  | .deriveJointResult =>
      [originalPaper 340 "state the qualified joint-observation conclusion"]
  | .stateSimpleSetup =>
      [originalPaper 344 "select the three simple force types"]
  | .supplySimpleCalculation =>
      [originalPaper 344 "solve and compare packet motion"]
  | .deriveSimpleResult =>
      [originalPaper 352 "state the simple-motion conclusion"]
  | .supplyScopeCalculation =>
      [originalPaper 352 "identify the noncommutative equation-form boundary"]
  | .deriveScopeResult =>
      [originalPaper 352 "state the expected additional departures"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def transformationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .transformationProbability,
    kind := .transformationAmplitudeProbability,
    dependsOn := [],
    steps := [.stateTransformationSetup, .supplyTransformationCalculation,
      .deriveDualProbability],
    outputs := [.dualProbability] }

def gaussianRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .gaussianMinimum,
    kind := .gaussianSaturationCalculation,
    dependsOn := [.precisionDefinitions],
    steps := [.stateGaussianLocalSetup, .assembleGaussianSetup,
      .supplyGaussianCalculation, .deriveGaussianResult],
    outputs := [.gaussianResult] }

def precisionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .precisionDefinitions,
    kind := .doubledVarianceDefinition,
    dependsOn := [.transformationProbability],
    steps := [.statePrecisionLocalSetup, .assemblePrecisionSetup],
    outputs := [.precisionSetup] }

def generalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .generalInequality,
    kind := .generalPositivityProof,
    dependsOn := [.precisionDefinitions],
    steps := [.supplyPositivityCalculation,
      .deriveGeneralResult, .realizeSharedResult],
    outputs := [.generalResult, .sharedResult] }

def alternativeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .alternativeExactObservations,
    kind := .mutuallyExclusiveObservationInterpretation,
    dependsOn := [.transformationProbability],
    steps := [.stateAlternativeLocalSetup, .assembleAlternativeSetup,
      .supplyAlternativeCalculation,
      .deriveAlternativeResult],
    outputs := [.alternativeResult] }

def jointRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .jointLimitedObservation,
    kind := .limitedJointMeasurementInterpretation,
    dependsOn := [.generalInequality],
    steps := [.stateJointSetup, .supplyJointCalculation,
      .deriveJointResult],
    outputs := [.jointResult] }

def simpleRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .simpleMotionAndScope,
    kind := .classicalFormAndNoncommutativeScope,
    dependsOn := [],
    steps := [.stateSimpleSetup, .supplySimpleCalculation,
      .deriveSimpleResult, .supplyScopeCalculation, .deriveScopeResult],
    outputs := [.simpleResult, .scopeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [transformationRoute, precisionRoute, gaussianRoute, generalRoute,
    alternativeRoute, jointRoute, simpleRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Kennard uncertainty and simple-motion argument (1927)"
    sources :=
      [originalPaper 326 "complete original article, pp. 326-352"]
    claims := claims
    steps := steps
    mainConclusion := .generalResult }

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
    transformationRoute.dependsOn = [] ∧
      precisionRoute.dependsOn = [.transformationProbability] ∧
      gaussianRoute.dependsOn = [.precisionDefinitions] ∧
      generalRoute.dependsOn = [.precisionDefinitions] ∧
      alternativeRoute.dependsOn = [.transformationProbability] ∧
      jointRoute.dependsOn = [.generalInequality] ∧
      simpleRoute.dependsOn = [] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds transformationRoute = [] ∧
      routedArgument.routeDependencyIds precisionRoute =
        [.transformationProbability] ∧
      routedArgument.routeDependencyIds gaussianRoute =
        [.precisionDefinitions, .transformationProbability] ∧
      routedArgument.routeDependencyIds generalRoute =
        [.precisionDefinitions, .transformationProbability] ∧
      routedArgument.routeDependencyIds alternativeRoute =
        [.transformationProbability] ∧
      routedArgument.routeDependencyIds jointRoute =
        [.generalInequality, .precisionDefinitions,
          .transformationProbability] ∧
      routedArgument.routeDependencyIds simpleRoute = [] := by
  native_decide

theorem local_setup_steps_are_premise_free :
    argument.stepRule? .stateTransformationSetup =
        some ([], .transformationSetup) ∧
      argument.stepRule? .statePrecisionLocalSetup =
        some ([], .precisionLocalSetup) ∧
      argument.stepRule? .stateGaussianLocalSetup =
        some ([], .gaussianLocalSetup) ∧
      argument.stepRule? .stateAlternativeLocalSetup =
        some ([], .alternativeLocalSetup) ∧
      argument.stepRule? .stateJointSetup =
        some ([], .jointSetup) ∧
      argument.stepRule? .stateSimpleSetup =
        some ([], .simpleSetup) := by
  native_decide

theorem independent_contract_steps_are_premise_free :
    argument.stepRule? .supplyTransformationCalculation =
        some ([], .transformationCalculation) ∧
      argument.stepRule? .supplyGaussianCalculation =
        some ([], .gaussianCalculation) ∧
      argument.stepRule? .supplyPositivityCalculation =
        some ([], .positivityCalculation) ∧
      argument.stepRule? .supplyAlternativeCalculation =
        some ([], .alternativeCalculation) ∧
      argument.stepRule? .supplyJointCalculation =
        some ([], .jointCalculation) ∧
      argument.stepRule? .supplySimpleCalculation =
        some ([], .simpleCalculation) ∧
      argument.stepRule? .supplyScopeCalculation =
        some ([], .scopeCalculation) := by
  native_decide

theorem setup_assembly_steps_consume_exact_semantic_inputs :
    argument.stepRule? .assemblePrecisionSetup =
        some ([.dualProbability, .precisionLocalSetup],
          .precisionSetup) ∧
      argument.stepRule? .assembleGaussianSetup =
        some ([.precisionSetup, .gaussianLocalSetup],
          .gaussianSetup) ∧
      argument.stepRule? .assembleAlternativeSetup =
        some ([.dualProbability, .alternativeLocalSetup],
          .alternativeSetup) := by
  native_decide

theorem result_steps_consume_exact_semantic_inputs :
    argument.stepRule? .deriveDualProbability =
        some ([.transformationSetup, .transformationCalculation],
          .dualProbability) ∧
      argument.stepRule? .deriveGaussianResult =
        some ([.gaussianSetup, .gaussianCalculation], .gaussianResult) ∧
      argument.stepRule? .deriveGeneralResult =
        some ([.precisionSetup, .positivityCalculation], .generalResult) ∧
      argument.stepRule? .realizeSharedResult =
        some ([.generalResult], .sharedResult) ∧
      argument.stepRule? .deriveAlternativeResult =
        some ([.alternativeSetup, .alternativeCalculation],
          .alternativeResult) ∧
      argument.stepRule? .deriveJointResult =
        some ([.generalResult, .jointSetup, .jointCalculation],
          .jointResult) ∧
      argument.stepRule? .deriveSimpleResult =
        some ([.simpleSetup, .simpleCalculation], .simpleResult) ∧
      argument.stepRule? .deriveScopeResult =
        some ([.scopeCalculation], .scopeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .precisionSetup .deriveDualProbability ∧
      argument.ClaimReliesOnStep
        .gaussianSetup .assemblePrecisionSetup ∧
      argument.ClaimReliesOnStep
        .generalResult .assemblePrecisionSetup ∧
      argument.ClaimReliesOnStep
        .alternativeSetup .deriveDualProbability ∧
      argument.ClaimReliesOnStep
        .alternativeResult .deriveDualProbability ∧
      argument.ClaimReliesOnStep
        .jointResult .deriveGeneralResult := by
  native_decide

theorem alternative_observation_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .alternativeResult .interpretiveInference := by
  decide

theorem joint_observation_retains_expectational_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .jointResult .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .jointResult .interpretiveInference := by
  decide

theorem noncommutative_scope_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .scopeResult .authorExpectation := by
  decide

end PhysicsLogic.Papers.Kennard1927
