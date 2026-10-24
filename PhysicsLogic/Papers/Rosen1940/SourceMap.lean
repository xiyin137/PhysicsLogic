import PhysicsLogic.Logic.Route

/-!
# Rosen 1940 Source Map

Auxiliary provenance, paper order, and epistemic classification for Nathan
Rosen's paired papers *General Relativity and Flat Space. I-II*. Proposition-
valued physical content lives in `PhysicsLogic.Papers.Rosen1940`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Rosen1940

open PhysicsLogic.Logic

inductive Atom where
  | formalTwoMetricSetup
  | covarianceCalculation
  | formalTwoMetricResult
  | tensorReformulationCalculation
  | partITensorFormula
  | tensorReformulationResult
  | covariantConditionCalculation
  | covariantConditionResult
  | physicalReinterpretationAssessment
  | physicalReinterpretationResult
  | covariantFixedBackgroundResult
  | flatSpaceMotionCalculation
  | flatSpaceMotionResult
  | partIIMotionFormula
  | scopedEmpiricalAgreementCalculation
  | scopedEmpiricalAgreementResult
  | discriminatingPredictionAssessment
  | discriminatingPredictionResult
  | millerExplanationSuggested
  | millerAnalysisDeferred
  | cosmologicalAssessment
  | cosmologicalResult
  | alternativeEquationsDeferred
  | independentFoundationsOpen
  | openFoundationalResult
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | formalSetup
  | covarianceCalculation
  | formalResult
  | tensorCalculation
  | tensorFormula
  | tensorResult
  | conditionCalculation
  | conditionResult
  | physicalAssessment
  | physicalResult
  | fixedBackgroundResult
  | motionCalculation
  | motionResult
  | motionFormula
  | agreementCalculation
  | agreementResult
  | discriminationAssessment
  | discriminationResult
  | millerSuggestion
  | millerDeferred
  | cosmologyAssessment
  | cosmologyResult
  | alternativeEquations
  | independentFoundations
  | openFoundations
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateFormalSetup
  | supplyCovarianceCalculation
  | deriveFormalResult
  | supplyTensorCalculation
  | retainTensorFormula
  | deriveTensorResult
  | supplyConditionCalculation
  | deriveConditionResult
  | statePhysicalAssessment
  | derivePhysicalResult
  | deriveFixedBackgroundResult
  | supplyMotionCalculation
  | deriveMotionResult
  | retainMotionFormula
  | supplyAgreementCalculation
  | deriveAgreementResult
  | stateDiscriminationAssessment
  | deriveDiscriminationResult
  | retainMillerSuggestion
  | retainMillerDeferral
  | stateCosmologyAssessment
  | deriveCosmologyResult
  | retainAlternativeEquationScope
  | retainIndependentFoundationScope
  | assembleOpenFoundations
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | formalTwoMetric
  | tensorReformulation
  | covariantConditions
  | physicalReinterpretation
  | motionAndMass
  | empiricalAgreement
  | discriminatingPredictions
  | cosmologicalConsequences
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | formalAuxiliaryTwoMetric
  | tensorEnergyReformulation
  | exactCovariantCondition
  | physicalFlatSpaceReinterpretation
  | flatIntervalVariableMass
  | scopedEmpiricalEquivalence
  | absoluteFrameDiscrimination
  | flatSpaceCosmology
  | completeQualifiedAssessment
deriving DecidableEq, Repr

def originalPaper
    (part : Nat) (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "Nathan Rosen, General Relativity and Flat Space. " ++
        (if part = 1 then "I" else "II") ++
        ", Physical Review 57 (1940), " ++
        (if part = 1 then "147-150" else "150-153")
    locator := "part " ++ toString part ++ ", " ++ locator ++ ": " ++ description
    relation := relation }

def partI
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper 1 ("Physical Review " ++ pages) description relation

def partII
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper 2 ("Physical Review " ++ pages) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .formalSetup .formalTwoMetricSetup .setupPremise
      [partI "pp. 147-148"
        "introduce a second flat metric beside the gravitational metric, compare the two spaces pointwise, and explicitly deny any new physical postulate at this stage"],
    paperClaim .covarianceCalculation .covarianceCalculation .intermediate
      [partI "pp. 147-149, eqs. (6)-(22)"
        "rewrite the generally covariant formalism using the flat-metric covariant derivative"
        .reconstructedStep],
    paperClaim .formalResult .formalTwoMetricResult .mainConclusion
      [partI "pp. 147-150"
        "obtain a two-metric covariant formalism while retaining the flat metric as a formal auxiliary"],

    paperClaim .tensorCalculation .tensorReformulationCalculation .intermediate
      [partI "pp. 147-149, eqs. (6)-(21)"
        "calculate the connection-difference tensor, curvature rewrite, gravitational energy tensor, and covariant conservation law"
        .reconstructedStep],
    paperClaim .tensorFormula .partITensorFormula .intermediate
      [partI "pp. 147-148, eqs. (7)-(10)"
        "retain the printed connection difference, inverse-metric derivative formula, curvature rewrite, and square-root determinant factor with nonzero gravitational and flat metric determinants"],
    paperClaim .tensorResult .tensorReformulationResult .mainConclusion
      [partI "pp. 148-149"
        "replace the gravitational pseudotensor by a tensor and express total energy conservation covariantly"],

    paperClaim .conditionCalculation .covariantConditionCalculation .intermediate
      [partI "pp. 149-150, eqs. (23)-(31)"
        "construct exact covariant supplementary conditions and solve the static spherical example"
        .reconstructedStep],
    paperClaim .conditionResult .covariantConditionResult .mainConclusion
      [partI "pp. 149-150"
        "use the supplementary conditions to relate the metrics and restrict coordinate ambiguity in the solution"],

    paperClaim .physicalAssessment .physicalReinterpretationAssessment .intermediate
      [partII "p. 150"
        "reinterpret the flat metric as physical geometry, treat the gravitational metric as a field, and provisionally retain Einstein's field equations"],
    paperClaim .physicalResult .physicalReinterpretationResult .mainConclusion
      [partII "p. 150"
        "make the flat geometry physical while keeping the gravitational metric source-governed and distinct from that geometry"
        .normalizedStatement],
    paperClaim .fixedBackgroundResult .covariantFixedBackgroundResult .mainConclusion
      [partI "pp. 147-149"
        "retain generally covariant tensor equations",
       partII "p. 150"
        "assign physical significance to the flat metric while retaining a dynamical gravitational field"
        .reconstructedStep],

    paperClaim .motionCalculation .flatSpaceMotionCalculation .intermediate
      [partII "pp. 150-152, eqs. (1)-(21)"
        "rewrite geodesic motion with the flat interval, derive variable proper mass, and check consistency with the field equations"
        .reconstructedStep],
    paperClaim .motionResult .flatSpaceMotionResult .mainConclusion
      [partII "pp. 151-152"
        "put particle motion in a four-dimensional Newtonian form with variable mass while retaining equality of inertial and gravitational mass"],
    paperClaim .motionFormula .partIIMotionFormula .intermediate
      [partII "p. 151, eqs. (6), (10), (12), and (13)"
        "retain the interval-ratio proper mass, reciprocal scalar law, square-root rest-frame metric ratio, equal inertial and gravitational mass, and separately qualified weak-field approximation"],

    paperClaim .agreementCalculation .scopedEmpiricalAgreementCalculation
      .intermediate
      [partII "p. 152"
        "compare the shared motion equations for the three crucial tests and gravitational redshift"
        .reconstructedStep],
    paperClaim .agreementResult .scopedEmpiricalAgreementResult .mainConclusion
      [partII "p. 152"
        "claim agreement on the three crucial tests and redshift, while limiting equivalence to coordinates rather than intervals"],

    paperClaim .discriminationAssessment
      .discriminatingPredictionAssessment .intermediate
      [partII "p. 153"
        "contrast the flat-space absolute-frame prediction with the Einstein-theory exclusion of ether drift"],
    paperClaim .discriminationResult .discriminatingPredictionResult
      .mainConclusion
      [partII "p. 153"
        "identify a physical prediction that distinguishes the two interpretations and state the associated Miller qualification"],
    paperClaim .millerSuggestion .millerExplanationSuggested .mainConclusion
      [partII "p. 153"
        "suggest, with 'may account,' that the absolute-frame effect could explain Miller's principal ether-drift results"],
    paperClaim .millerDeferred .millerAnalysisDeferred .mainConclusion
      [partII "p. 153"
        "defer discussion of the Miller question to a separate paper because it would lead too far afield"],

    paperClaim .cosmologyAssessment .cosmologicalAssessment .intermediate
      [partII "p. 153"
        "assess the cosmological term, expansion, homogeneity, and geometrization under the physical flat-space interpretation"],
    paperClaim .cosmologyResult .cosmologicalResult .mainConclusion
      [partII "p. 153"
        "reject the cosmological term under asymptotic flatness, reinterpret expansion as matter motion in flat space, and abandon geometrized gravity"],

    paperClaim .alternativeEquations .alternativeEquationsDeferred
      .mainConclusion
      [partI "p. 150"
        "note that the added flat metric permits alternative field equations and explicitly require further investigation"],
    paperClaim .independentFoundations .independentFoundationsOpen
      .mainConclusion
      [partII "p. 153"
        "judge reinterpretation of Einstein's equations unsatisfactory and defer an independent postulate-based construction"],
    paperClaim .openFoundations .openFoundationalResult .mainConclusion
      [partI "p. 150" "leave alternative field equations under investigation",
       partII "p. 153" "leave independent foundations to future work"],
    paperClaim .completeResult .completePaperResult .mainConclusion
      [partI "pp. 147-150" "formal two-metric and tensor routes",
       partII "pp. 150-153"
        "physical reinterpretation, motion, empirical, discriminating, cosmological, and open-foundation routes"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateFormalSetup, premises := [], conclusion := .formalSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyCovarianceCalculation, premises := [],
      conclusion := .covarianceCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFormalResult,
      premises := [.formalSetup, .covarianceCalculation],
      conclusion := .formalResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyTensorCalculation, premises := [],
      conclusion := .tensorCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainTensorFormula,
      premises := [.formalResult, .tensorCalculation],
      conclusion := .tensorFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveTensorResult,
      premises := [.formalResult, .tensorCalculation, .tensorFormula],
      conclusion := .tensorResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyConditionCalculation, premises := [],
      conclusion := .conditionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveConditionResult,
      premises := [.tensorResult, .conditionCalculation],
      conclusion := .conditionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePhysicalAssessment, premises := [],
      conclusion := .physicalAssessment, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .derivePhysicalResult,
      premises := [.formalResult, .physicalAssessment],
      conclusion := .physicalResult, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .deriveFixedBackgroundResult,
      premises := [.formalResult, .physicalResult],
      conclusion := .fixedBackgroundResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .supplyMotionCalculation, premises := [],
      conclusion := .motionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveMotionResult,
      premises := [.physicalResult, .motionCalculation],
      conclusion := .motionResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainMotionFormula,
      premises := [.motionResult],
      conclusion := .motionFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyAgreementCalculation, premises := [],
      conclusion := .agreementCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveAgreementResult,
      premises := [.motionResult, .agreementCalculation],
      conclusion := .agreementResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateDiscriminationAssessment,
      premises := [], conclusion := .discriminationAssessment,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveDiscriminationResult,
      premises := [.agreementResult, .discriminationAssessment],
      conclusion := .discriminationResult,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .retainMillerSuggestion,
      premises := [.discriminationResult], conclusion := .millerSuggestion,
      inference := .logicalComposition, justification := .authorExpectation },
    { id := .retainMillerDeferral,
      premises := [.discriminationResult], conclusion := .millerDeferred,
      inference := .obstruction, justification := .openObligation },

    { id := .stateCosmologyAssessment, premises := [],
      conclusion := .cosmologyAssessment,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveCosmologyResult,
      premises := [.physicalResult, .cosmologyAssessment],
      conclusion := .cosmologyResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .retainAlternativeEquationScope,
      premises := [], conclusion := .alternativeEquations,
      inference := .obstruction, justification := .openObligation },
    { id := .retainIndependentFoundationScope,
      premises := [], conclusion := .independentFoundations,
      inference := .obstruction, justification := .openObligation },
    { id := .assembleOpenFoundations,
      premises := [.alternativeEquations, .independentFoundations],
      conclusion := .openFoundations, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .assembleCompleteResult,
      premises := [.formalResult, .tensorResult, .conditionResult,
        .physicalResult, .motionResult, .agreementResult,
        .discriminationResult, .cosmologyResult, .openFoundations],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateFormalSetup =>
      [partI "pp. 147-148" "introduce the second metric as a formal auxiliary"]
  | .supplyCovarianceCalculation =>
      [partI "pp. 147-149, eqs. (6)-(22)"
        "perform the covariant two-metric rewrite" .reconstructedStep]
  | .deriveFormalResult =>
      [partI "p. 150" "summarize the formal advantages of the construction"]
  | .supplyTensorCalculation =>
      [partI "pp. 147-149, eqs. (6)-(21)"
        "derive the tensor and conservation formulas" .reconstructedStep]
  | .retainTensorFormula =>
      [partI "pp. 147-148, eqs. (7)-(10)"
        "retain the printed component formulas before the named tensor result"
        .reconstructedStep]
  | .deriveTensorResult =>
      [partI "pp. 148-149" "state the tensorial energy result"]
  | .supplyConditionCalculation =>
      [partI "pp. 149-150, eqs. (23)-(31)"
        "derive and apply the exact supplementary conditions"
        .reconstructedStep]
  | .deriveConditionResult =>
      [partI "pp. 149-150" "state the restriction of solution ambiguity"]
  | .statePhysicalAssessment =>
      [partII "p. 150" "assign physical geometry to the flat metric"]
  | .derivePhysicalResult =>
      [partII "p. 150" "separate flat geometry from the gravitational field"
        .reconstructedStep]
  | .deriveFixedBackgroundResult =>
      [partI "pp. 147-149" "retain covariant law form",
       partII "p. 150" "combine fixed flat geometry with a gravitational field"
        .reconstructedStep]
  | .supplyMotionCalculation =>
      [partII "pp. 150-152, eqs. (1)-(21)"
        "derive the flat-interval motion and mass formulas"
        .reconstructedStep]
  | .deriveMotionResult =>
      [partII "pp. 151-152" "state variable-mass motion and field consistency"]
  | .retainMotionFormula =>
      [partII "p. 151, eqs. (6), (10), (12), and (13)"
        "retain the exact proper-mass laws and the separate weak-field approximation"]
  | .supplyAgreementCalculation =>
      [partII "p. 152" "compare test and redshift predictions"
        .reconstructedStep]
  | .deriveAgreementResult =>
      [partII "p. 152" "state prediction agreement and the interval qualifier"]
  | .stateDiscriminationAssessment =>
      [partII "p. 153" "compare the two theories' ether-drift conclusions"]
  | .deriveDiscriminationResult =>
      [partII "p. 153" "identify the absolute-frame discriminator"]
  | .retainMillerSuggestion =>
      [partII "p. 153" "retain the qualified 'may account' suggestion"]
  | .retainMillerDeferral =>
      [partII "p. 153" "retain the promised separate analysis"]
  | .stateCosmologyAssessment =>
      [partII "p. 153" "apply the physical flat-space viewpoint to cosmology"]
  | .deriveCosmologyResult =>
      [partII "p. 153" "state the cosmological reinterpretation and scope"]
  | .retainAlternativeEquationScope =>
      [partI "p. 150" "leave alternative field equations for investigation"]
  | .retainIndependentFoundationScope =>
      [partII "p. 153" "leave independent postulates and construction open"]
  | .assembleOpenFoundations =>
      [partI "p. 150" "retain the first open program",
       partII "p. 153" "retain the second open program"
        .reconstructedStep]
  | .assembleCompleteResult =>
      [partI "pp. 147-150" "collect Part I routes",
       partII "pp. 150-153" "collect Part II routes" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def formalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .formalTwoMetric, kind := .formalAuxiliaryTwoMetric,
    dependsOn := [],
    steps := [.stateFormalSetup, .supplyCovarianceCalculation,
      .deriveFormalResult],
    outputs := [.formalResult] }

def tensorRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .tensorReformulation, kind := .tensorEnergyReformulation,
    dependsOn := [.formalTwoMetric],
    steps := [.supplyTensorCalculation, .retainTensorFormula,
      .deriveTensorResult],
    outputs := [.tensorFormula, .tensorResult] }

def conditionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .covariantConditions, kind := .exactCovariantCondition,
    dependsOn := [.tensorReformulation],
    steps := [.supplyConditionCalculation, .deriveConditionResult],
    outputs := [.conditionResult] }

def physicalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .physicalReinterpretation,
    kind := .physicalFlatSpaceReinterpretation,
    dependsOn := [.formalTwoMetric],
    steps := [.statePhysicalAssessment, .derivePhysicalResult,
      .deriveFixedBackgroundResult],
    outputs := [.physicalResult, .fixedBackgroundResult] }

def motionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .motionAndMass, kind := .flatIntervalVariableMass,
    dependsOn := [.physicalReinterpretation],
    steps := [.supplyMotionCalculation, .deriveMotionResult,
      .retainMotionFormula],
    outputs := [.motionResult, .motionFormula] }

def agreementRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .empiricalAgreement, kind := .scopedEmpiricalEquivalence,
    dependsOn := [.motionAndMass],
    steps := [.supplyAgreementCalculation, .deriveAgreementResult],
    outputs := [.agreementResult] }

def discriminationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .discriminatingPredictions, kind := .absoluteFrameDiscrimination,
    dependsOn := [.empiricalAgreement],
    steps := [.stateDiscriminationAssessment,
      .deriveDiscriminationResult, .retainMillerSuggestion,
      .retainMillerDeferral],
    outputs := [.discriminationResult, .millerSuggestion, .millerDeferred] }

def cosmologyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .cosmologicalConsequences, kind := .flatSpaceCosmology,
    dependsOn := [.physicalReinterpretation],
    steps := [.stateCosmologyAssessment, .deriveCosmologyResult],
    outputs := [.cosmologyResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .completeQualifiedAssessment,
    dependsOn := [.formalTwoMetric, .tensorReformulation,
      .covariantConditions, .physicalReinterpretation, .motionAndMass,
      .empiricalAgreement, .discriminatingPredictions,
      .cosmologicalConsequences],
    steps := [.retainAlternativeEquationScope,
      .retainIndependentFoundationScope, .assembleOpenFoundations,
      .assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [formalRoute, tensorRoute, conditionRoute, physicalRoute, motionRoute,
    agreementRoute, discriminationRoute, cosmologyRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Rosen's formal and physical flat-space routes (1940)"
    sources :=
      [originalPaper 1 "complete article" "Physical Review pp. 147-150",
       originalPaper 2 "complete article" "Physical Review pp. 150-153"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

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
    formalRoute.dependsOn = [] ∧
      tensorRoute.dependsOn = [.formalTwoMetric] ∧
      conditionRoute.dependsOn = [.tensorReformulation] ∧
      physicalRoute.dependsOn = [.formalTwoMetric] ∧
      motionRoute.dependsOn = [.physicalReinterpretation] ∧
      agreementRoute.dependsOn = [.motionAndMass] ∧
      discriminationRoute.dependsOn = [.empiricalAgreement] ∧
      cosmologyRoute.dependsOn = [.physicalReinterpretation] ∧
      completeRoute.dependsOn =
        [.formalTwoMetric, .tensorReformulation, .covariantConditions,
          .physicalReinterpretation, .motionAndMass,
          .empiricalAgreement, .discriminatingPredictions,
          .cosmologicalConsequences] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds formalRoute = [] ∧
      routedArgument.routeDependencyIds tensorRoute =
        [.formalTwoMetric] ∧
      routedArgument.routeDependencyIds conditionRoute =
        [.tensorReformulation, .formalTwoMetric] ∧
      routedArgument.routeDependencyIds physicalRoute =
        [.formalTwoMetric] ∧
      routedArgument.routeDependencyIds motionRoute =
        [.physicalReinterpretation, .formalTwoMetric] ∧
      routedArgument.routeDependencyIds agreementRoute =
        [.motionAndMass, .physicalReinterpretation, .formalTwoMetric] ∧
      routedArgument.routeDependencyIds discriminationRoute =
        [.empiricalAgreement, .motionAndMass,
          .physicalReinterpretation, .formalTwoMetric] ∧
      routedArgument.routeDependencyIds cosmologyRoute =
        [.physicalReinterpretation, .formalTwoMetric] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.formalTwoMetric, .tensorReformulation, .covariantConditions,
          .physicalReinterpretation, .motionAndMass,
          .empiricalAgreement, .discriminatingPredictions,
          .cosmologicalConsequences] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    formalRoute.outputs = [.formalResult] ∧
      tensorRoute.outputs = [.tensorFormula, .tensorResult] ∧
      conditionRoute.outputs = [.conditionResult] ∧
      physicalRoute.outputs = [.physicalResult, .fixedBackgroundResult] ∧
      motionRoute.outputs = [.motionResult, .motionFormula] ∧
      agreementRoute.outputs = [.agreementResult] ∧
      discriminationRoute.outputs =
        [.discriminationResult, .millerSuggestion, .millerDeferred] ∧
      cosmologyRoute.outputs = [.cosmologyResult] ∧
      completeRoute.outputs = [.completeResult] := by
  native_decide

-- Implication-valued calculations and interpretive assessments are paper
-- inputs. In particular, Part II's physical interpretation and both open
-- future-work statements are not manufactured by Part I route certificates.
theorem early_source_inputs_and_contracts_are_premise_free :
    argument.stepRule? .stateFormalSetup =
        some ([], .formalSetup) ∧
      argument.stepRule? .supplyCovarianceCalculation =
        some ([], .covarianceCalculation) ∧
      argument.stepRule? .supplyTensorCalculation =
        some ([], .tensorCalculation) ∧
      argument.stepRule? .supplyConditionCalculation =
        some ([], .conditionCalculation) ∧
      argument.stepRule? .statePhysicalAssessment =
        some ([], .physicalAssessment) := by
  native_decide

theorem late_source_inputs_and_contracts_are_premise_free :
    argument.stepRule? .supplyMotionCalculation =
        some ([], .motionCalculation) ∧
      argument.stepRule? .supplyAgreementCalculation =
        some ([], .agreementCalculation) ∧
      argument.stepRule? .stateDiscriminationAssessment =
        some ([], .discriminationAssessment) ∧
      argument.stepRule? .stateCosmologyAssessment =
        some ([], .cosmologyAssessment) ∧
      argument.stepRule? .retainAlternativeEquationScope =
        some ([], .alternativeEquations) ∧
      argument.stepRule? .retainIndependentFoundationScope =
        some ([], .independentFoundations) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveFormalResult =
        some ([.formalSetup, .covarianceCalculation], .formalResult) ∧
      argument.stepRule? .retainTensorFormula =
        some ([.formalResult, .tensorCalculation], .tensorFormula) ∧
      argument.stepRule? .deriveTensorResult =
        some ([.formalResult, .tensorCalculation, .tensorFormula],
          .tensorResult) ∧
      argument.stepRule? .deriveConditionResult =
        some ([.tensorResult, .conditionCalculation], .conditionResult) ∧
      argument.stepRule? .derivePhysicalResult =
        some ([.formalResult, .physicalAssessment], .physicalResult) ∧
      argument.stepRule? .deriveFixedBackgroundResult =
        some ([.formalResult, .physicalResult],
          .fixedBackgroundResult) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveMotionResult =
        some ([.physicalResult, .motionCalculation], .motionResult) ∧
      argument.stepRule? .retainMotionFormula =
        some ([.motionResult], .motionFormula) ∧
      argument.stepRule? .deriveAgreementResult =
        some ([.motionResult, .agreementCalculation], .agreementResult) ∧
      argument.stepRule? .deriveDiscriminationResult =
        some ([.agreementResult, .discriminationAssessment],
          .discriminationResult) ∧
      argument.stepRule? .retainMillerSuggestion =
        some ([.discriminationResult], .millerSuggestion) ∧
      argument.stepRule? .retainMillerDeferral =
        some ([.discriminationResult], .millerDeferred) ∧
      argument.stepRule? .deriveCosmologyResult =
        some ([.physicalResult, .cosmologyAssessment], .cosmologyResult) ∧
      argument.stepRule? .assembleOpenFoundations =
        some ([.alternativeEquations, .independentFoundations],
          .openFoundations) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.formalResult, .tensorResult, .conditionResult,
          .physicalResult, .motionResult, .agreementResult,
          .discriminationResult, .cosmologyResult, .openFoundations],
          .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .retainTensorFormula =
        some ([.formalResult, .tensorCalculation], .tensorFormula) ∧
      argument.stepRule? .deriveTensorResult =
        some ([.formalResult, .tensorCalculation, .tensorFormula],
          .tensorResult) ∧
      argument.stepRule? .deriveConditionResult =
        some ([.tensorResult, .conditionCalculation], .conditionResult) ∧
      argument.stepRule? .derivePhysicalResult =
        some ([.formalResult, .physicalAssessment], .physicalResult) ∧
      argument.stepRule? .deriveMotionResult =
        some ([.physicalResult, .motionCalculation], .motionResult) ∧
      argument.stepRule? .deriveAgreementResult =
        some ([.motionResult, .agreementCalculation], .agreementResult) ∧
      argument.stepRule? .deriveDiscriminationResult =
        some ([.agreementResult, .discriminationAssessment],
          .discriminationResult) ∧
      argument.stepRule? .deriveCosmologyResult =
        some ([.physicalResult, .cosmologyAssessment], .cosmologyResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.formalResult, .tensorResult, .conditionResult,
          .physicalResult, .motionResult, .agreementResult,
          .discriminationResult, .cosmologyResult, .openFoundations],
          .completeResult) := by
  native_decide

theorem tensor_route_exposes_part_i_equations_seven_through_ten :
    argument.stepRule? .retainTensorFormula =
        some ([.formalResult, .tensorCalculation], .tensorFormula) ∧
      tensorRoute.outputs.contains .tensorFormula = true := by
  native_decide

theorem motion_route_exposes_part_ii_variable_mass_formulas :
    argument.stepRule? .retainMotionFormula =
        some ([.motionResult], .motionFormula) ∧
      motionRoute.outputs.contains .motionFormula = true := by
  native_decide

theorem physical_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .physicalResult .interpretiveInference := by
  decide

theorem miller_suggestion_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .millerSuggestion .authorExpectation := by
  decide

theorem miller_analysis_retains_open_obligation :
    argument.ClaimReliesOnJustification
      .millerDeferred .openObligation := by
  decide

theorem complete_result_retains_open_foundational_scope :
    argument.ClaimReliesOnJustification
      .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.Rosen1940
