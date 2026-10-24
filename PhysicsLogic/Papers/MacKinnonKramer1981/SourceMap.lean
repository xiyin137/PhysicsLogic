import PhysicsLogic.Logic.Route

/-!
# MacKinnon-Kramer 1981 Source Map

Auxiliary provenance, paper order, and epistemic classification for the
paper-local proposition-valued formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.MacKinnonKramer1981

open PhysicsLogic.Logic

inductive Atom where
  | finiteBarSetup
  | recursiveLocalizationCalculation
  | resolventDecayInterpretation
  | establishedControlledFiniteBarLocalizationLength
  | literalResolventRateExcluded
  | sampledRangeLocalData
  | sampledDataSetup
  | finiteSizeScalingCalculation
  | establishedOneParameterFiniteSizeCollapse
  | twoDimensionalBranchCalculation
  | establishedSampledTwoDimensionalLocalization
  | threeDimensionalBranchCalculation
  | establishedThreeDimensionalAndersonTransition
  | conductanceReconstructionLocalData
  | conductanceReconstructionSetup
  | conductanceFlowCalculation
  | establishedReconstructedConductanceFlow
  | numericalSupportCalculation
  | establishedNumericalScalingSupport
  | scopeAssessment
  | establishedQualifiedScope
  | distinctDimensionalSectors
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | finiteBarSetup
  | recursionCalculation
  | decayInterpretation
  | finiteBarResult
  | literalRateAudit
  | sampledRangeData
  | sampledDataSetup
  | collapseCalculation
  | collapseResult
  | twoDimensionalCalculation
  | twoDimensionalResult
  | threeDimensionalCalculation
  | threeDimensionalResult
  | conductanceData
  | conductanceSetup
  | conductanceCalculation
  | conductanceResult
  | supportCalculation
  | supportResult
  | scopeCalculation
  | scopeResult
  | distinctSectors
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | selectFiniteAndersonBar
  | calculateRecursiveLocalizationLength
  | interpretResolventDecayNormalization
  | deriveControlledFiniteBarResult
  | auditLiteralResolventRate
  | selectSampledDataRanges
  | deriveSampledDataSetup
  | calculateFiniteSizeCollapse
  | deriveFiniteSizeCollapse
  | calculateTwoDimensionalBranch
  | deriveSampledTwoDimensionalLocalization
  | calculateThreeDimensionalBranches
  | deriveThreeDimensionalTransition
  | selectConductanceReconstructionAssumptions
  | deriveConductanceReconstructionSetup
  | calculateConductanceFlow
  | deriveConductanceFlow
  | calculateNumericalScalingSupport
  | deriveNumericalScalingSupport
  | assessFiniteRangeAndNumericalScope
  | deriveQualifiedScope
  | selectDistinctDimensionalSectors
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | controlledFiniteBarLocalizationLength
  | oneParameterFiniteSizeCollapse
  | sampledTwoDimensionalLocalization
  | threeDimensionalAndersonTransition
  | reconstructedConductanceFlow
  | numericalScalingSupport
  | qualifiedScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | recursiveResolventAndErrorControl
  | numericalFiniteSizeCollapse
  | sampledTwoDimensionalLowerBranch
  | threeDimensionalBranchSeparation
  | landauerConductanceReconstruction
  | aPosterioriScalingEvidence
  | finiteRangeAndNumericalScope
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "A. MacKinnon and B. Kramer, One-Parameter Scaling of Localization Length and Conductance in Disordered Systems, Physical Review Letters 47 (1981) 1546-1549"
    locator := "journal " ++ locator ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .finiteBarSetup .finiteBarSetup .setupPremise
      [originalPaper "pp. 1546-1547"
        "select the quasi-one-dimensional Anderson bar, rectangular diagonal disorder, normalized nearest-neighbor hopping, and periodic transverse boundaries"],
    paperClaim .recursionCalculation .recursiveLocalizationCalculation
      .intermediate
      [originalPaper "pp. 1546-1547, Eqs. (1)-(2)"
        "retain the selected resolvent readout and exact matrix recursion, stabilize it, verify frequency dependence, and control variance and stopping error without silently choosing the sign of the limiting rate"],
    paperClaim .decayInterpretation .resolventDecayInterpretation .setupPremise
      [originalPaper "p. 1546, Eq. (1); p. 1548, Eq. (5)"
        "reconstruct positive localization length through negative logarithmic resolvent decay at fixed width; keep this interpretation separate from the literal positive sign printed in equation (1), without asserting an author-approved correction"
        .reconstructedStep],
    paperClaim .finiteBarResult
      .establishedControlledFiniteBarLocalizationLength .mainConclusion
      [originalPaper "pp. 1546-1547"
        "obtain quantitatively controlled finite-bar localization lengths with the explicitly selected decay interpretation and exact recursion, without treating finite extrapolation as exact"
        .reconstructedStep],
    paperClaim .literalRateAudit .literalResolventRateExcluded .intermediate
      [originalPaper "p. 1546, Eq. (1); p. 1548, Eq. (5)"
        "compare the actual normalized negative decay rate with the literal positive printed rate: a positive localization length cannot satisfy both for the same kernel"
        .reconstructedStep],

    paperClaim .sampledRangeData .sampledRangeLocalData .setupPremise
      [originalPaper "p. 1547"
        "select the reported two- and three-dimensional disorder and width ranges"],
    paperClaim .sampledDataSetup .sampledDataSetup .intermediate
      [originalPaper "p. 1547"
        "combine the checked finite-bar localization output with the selected disorder and width ranges"
        .reconstructedStep],
    paperClaim .collapseCalculation .finiteSizeScalingCalculation
      .intermediate
      [originalPaper "p. 1547, Eqs. (3)-(4), Fig. 1"
        "retain the finite-size scaling equality and conducting-branch large-width asymptotic, introduce the disorder-dependent scale, minimize collapse variance, and obtain two- and three-dimensional scaling functions without assuming their shapes"],
    paperClaim .collapseResult
      .establishedOneParameterFiniteSizeCollapse .mainConclusion
      [originalPaper "p. 1547"
        "retain the value-level one-parameter finite-size collapse as the paper's main numerical result, not as a proof of the scaling hypothesis"
        .reconstructedStep],

    paperClaim .twoDimensionalCalculation
      .twoDimensionalBranchCalculation .intermediate
      [originalPaper "pp. 1547-1548"
        "interpret the monotone lower branch, identify the large-width localization length, and inspect the data down to W=4"],
    paperClaim .twoDimensionalResult
      .establishedSampledTwoDimensionalLocalization .mainConclusion
      [originalPaper "pp. 1547-1548"
        "find only localized states in the sampled two-dimensional range while placing any unseen transition below W=4"
        .reconstructedStep],

    paperClaim .threeDimensionalCalculation
      .threeDimensionalBranchCalculation .intermediate
      [originalPaper "pp. 1547-1548, Fig. 1"
        "separate localized and conducting branches, estimate the critical disorder, and fit localization and conductivity exponents"],
    paperClaim .threeDimensionalResult
      .establishedThreeDimensionalAndersonTransition .mainConclusion
      [originalPaper "abstract and pp. 1547-1548"
        "infer a continuous three-dimensional Anderson transition with stated uncertainties"
        .reconstructedStep],

    paperClaim .conductanceData .conductanceReconstructionLocalData
      .setupPremise
      [originalPaper "p. 1548, Eqs. (5)-(9)"
        "assume exponential transmission, Landauer conductance, fixed aspect ratio, transmission-only dependence, and a dominant channel before using the printed transport formulas"],
    paperClaim .conductanceSetup .conductanceReconstructionSetup
      .intermediate
      [originalPaper "p. 1548, Eqs. (5)-(9)"
        "combine the checked finite-size collapse with the selected transport assumptions"
        .reconstructedStep],
    paperClaim .conductanceCalculation .conductanceFlowCalculation
      .intermediate
      [originalPaper "p. 1548, Eqs. (5)-(9), Fig. 2"
        "retain transmission, large-conductance, conductivity, logarithmic differential, and beta-chain formulas while reconstructing flow from the localization-length scaling functions"],
    paperClaim .conductanceResult
      .establishedReconstructedConductanceFlow .mainConclusion
      [originalPaper "p. 1548"
        "obtain the selected equation-(5)-(9) transport package and localized, two-dimensional, and three-dimensional conductance-flow asymptotics conditional on transport assumptions"
        .reconstructedStep],

    paperClaim .supportCalculation .numericalSupportCalculation
      .intermediate
      [originalPaper "pp. 1548-1549"
        "differentiate the smooth fitted scaling functions and analyze channel counting in the large-width limit"],
    paperClaim .supportResult .establishedNumericalScalingSupport .evidence
      [originalPaper "p. 1549"
        "treat the numerical beta functions as a posteriori support for continuity, monotonicity, and a single scaling variable, not as microscopic proofs"
        .reconstructedStep],

    paperClaim .scopeCalculation .scopeAssessment .intermediate
      [originalPaper "pp. 1546-1549"
        "retain finite precision, finite width and disorder ranges, extrapolation, fitting, and channel assumptions"],
    paperClaim .scopeResult .establishedQualifiedScope .mainConclusion
      [originalPaper "pp. 1546-1549"
        "restrict the conclusions to sampled and explicitly extrapolated regimes"
        .reconstructedStep],

    paperClaim .distinctSectors .distinctDimensionalSectors .setupPremise
      [originalPaper "pp. 1547-1548, Figs. 1-2"
        "analyze separate two- and three-dimensional scaling branches"],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "pp. 1546-1549"
        "assemble the recursion, collapse, distinct two- and three-dimensional branches, conductance, evidence, and scope routes"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .selectFiniteAndersonBar, premises := [],
      conclusion := .finiteBarSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateRecursiveLocalizationLength,
      premises := [], conclusion := .recursionCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .interpretResolventDecayNormalization,
      premises := [], conclusion := .decayInterpretation,
      inference := .introduce, justification := .interpretiveInference },
    { id := .deriveControlledFiniteBarResult,
      premises := [.finiteBarSetup, .recursionCalculation, .decayInterpretation],
      conclusion := .finiteBarResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .auditLiteralResolventRate,
      premises := [.finiteBarResult], conclusion := .literalRateAudit,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .selectSampledDataRanges,
      premises := [], conclusion := .sampledRangeData,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .deriveSampledDataSetup,
      premises := [.finiteBarResult, .sampledRangeData],
      conclusion := .sampledDataSetup,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .calculateFiniteSizeCollapse,
      premises := [], conclusion := .collapseCalculation,
      inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveFiniteSizeCollapse,
      premises := [.sampledDataSetup, .collapseCalculation],
      conclusion := .collapseResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .calculateTwoDimensionalBranch,
      premises := [],
      conclusion := .twoDimensionalCalculation,
      inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveSampledTwoDimensionalLocalization,
      premises := [.collapseResult, .twoDimensionalCalculation],
      conclusion := .twoDimensionalResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .calculateThreeDimensionalBranches,
      premises := [],
      conclusion := .threeDimensionalCalculation,
      inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveThreeDimensionalTransition,
      premises := [.collapseResult, .threeDimensionalCalculation],
      conclusion := .threeDimensionalResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .selectConductanceReconstructionAssumptions,
      premises := [], conclusion := .conductanceData,
      inference := .introduce, justification := .importedResult },
    { id := .deriveConductanceReconstructionSetup,
      premises := [.collapseResult, .conductanceData],
      conclusion := .conductanceSetup,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .calculateConductanceFlow,
      premises := [], conclusion := .conductanceCalculation,
      inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveConductanceFlow,
      premises := [.conductanceSetup, .conductanceCalculation],
      conclusion := .conductanceResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .calculateNumericalScalingSupport,
      premises := [], conclusion := .supportCalculation,
      inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveNumericalScalingSupport,
      premises := [.conductanceResult, .supportCalculation],
      conclusion := .supportResult,
      inference := .evidentialSupport,
      justification := .interpretiveInference },

    { id := .assessFiniteRangeAndNumericalScope,
      premises := [],
      conclusion := .scopeCalculation,
      inference := .logicalComposition,
      justification := .openObligation },
    { id := .deriveQualifiedScope,
      premises := [.finiteBarResult, .collapseResult,
        .twoDimensionalResult, .threeDimensionalResult, .supportResult,
        .scopeCalculation],
      conclusion := .scopeResult,
      inference := .logicalComposition,
      justification := .openObligation },

    { id := .selectDistinctDimensionalSectors, premises := [],
      conclusion := .distinctSectors, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assembleCompleteResult,
      premises := [.finiteBarResult, .collapseResult,
        .twoDimensionalResult, .threeDimensionalResult,
        .conductanceResult, .supportResult, .scopeResult, .distinctSectors],
      conclusion := .completeResult,
      inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId -> List SourceRef
  | .selectFiniteAndersonBar =>
      [originalPaper "pp. 1546-1547"
        "select the finite Anderson bar and boundary conditions"]
  | .calculateRecursiveLocalizationLength =>
      [originalPaper "pp. 1546-1547, Eqs. (1)-(2)"
        "retain the calibrated resolvent data and exact matrix recursion with variance control, separately from the decay-rate interpretation"]
  | .interpretResolventDecayNormalization =>
      [originalPaper "p. 1546, Eq. (1); p. 1548, Eq. (5)"
        "select the negative rate appropriate to decay with positive localization length at fixed width, while retaining the contrary printed sign for comparison"
        .reconstructedStep]
  | .deriveControlledFiniteBarResult =>
      [originalPaper "pp. 1546-1547"
        "obtain finite-bar values at the stated relative accuracy"
        .reconstructedStep]
  | .auditLiteralResolventRate =>
      [originalPaper "p. 1546, Eq. (1); p. 1548, Eq. (5)"
        "use uniqueness of the actual limiting rate to reject identifying the literal positive rate with the interpreted negative decay rate"
        .reconstructedStep]
  | .selectSampledDataRanges =>
      [originalPaper "p. 1547"
        "select W=4 to 15 and M up to 32 in 2D, and W=10 to 28 and M up to 7 in 3D"]
  | .deriveSampledDataSetup =>
      [originalPaper "p. 1547"
        "combine the finite-bar output with the selected sampled ranges"
        .reconstructedStep]
  | .calculateFiniteSizeCollapse =>
      [originalPaper "p. 1547, Eqs. (3)-(4), Fig. 1"
        "retain the collapse equality and conducting asymptotic while fitting the disorder-only scaling parameter"]
  | .deriveFiniteSizeCollapse =>
      [originalPaper "p. 1547"
        "state the finite-size scaling laws as the main numerical result"
        .reconstructedStep]
  | .calculateTwoDimensionalBranch =>
      [originalPaper "pp. 1547-1548"
        "interpret the two-dimensional lower branch and finite large-width localization length"]
  | .deriveSampledTwoDimensionalLocalization =>
      [originalPaper "p. 1548"
        "limit the no-transition result to W at least 4"
        .reconstructedStep]
  | .calculateThreeDimensionalBranches =>
      [originalPaper "pp. 1547-1548"
        "separate the branches and fit critical disorder and exponents"]
  | .deriveThreeDimensionalTransition =>
      [originalPaper "abstract and p. 1548"
        "state the continuous three-dimensional transition with uncertainties"
        .reconstructedStep]
  | .selectConductanceReconstructionAssumptions =>
      [originalPaper "p. 1548, Eqs. (5)-(9)"
        "import the Landauer relation and select fixed-aspect and channel assumptions"]
  | .deriveConductanceReconstructionSetup =>
      [originalPaper "p. 1548, Eqs. (5)-(9)"
        "combine the finite-size collapse with the transport assumptions"
        .reconstructedStep]
  | .calculateConductanceFlow =>
      [originalPaper "p. 1548, Eqs. (5)-(9), Fig. 2"
        "retain transmission, conductivity, logarithmic differential, and beta formulas while calculating flow from localization-length scaling"]
  | .deriveConductanceFlow =>
      [originalPaper "p. 1548"
        "derive the conductance-flow asymptotics"
        .reconstructedStep]
  | .calculateNumericalScalingSupport =>
      [originalPaper "pp. 1548-1549"
        "differentiate smooth data collapse and analyze large-width channel counting"]
  | .deriveNumericalScalingSupport =>
      [originalPaper "p. 1549"
        "interpret the numerical results as support for the scaling assumptions"
        .reconstructedStep]
  | .assessFiniteRangeAndNumericalScope =>
      [originalPaper "pp. 1546-1549"
        "retain finite-range, fitting, precision, extrapolation, and channel limitations"]
  | .deriveQualifiedScope =>
      [originalPaper "pp. 1546-1549"
        "restrict conclusions to sampled and extrapolated regimes"
        .reconstructedStep]
  | .selectDistinctDimensionalSectors =>
      [originalPaper "pp. 1547-1548, Figs. 1-2"
        "distinguish the sampled two-dimensional branch from the three-dimensional branches"]
  | .assembleCompleteResult =>
      [originalPaper "pp. 1546-1549"
        "assemble the complete scoped numerical argument"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def finiteBarRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .controlledFiniteBarLocalizationLength,
    kind := .recursiveResolventAndErrorControl,
    dependsOn := [],
    steps := [.selectFiniteAndersonBar,
      .calculateRecursiveLocalizationLength,
      .interpretResolventDecayNormalization,
      .deriveControlledFiniteBarResult, .auditLiteralResolventRate],
    outputs := [.finiteBarResult, .literalRateAudit] }

def collapseRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oneParameterFiniteSizeCollapse,
    kind := .numericalFiniteSizeCollapse,
    dependsOn := [.controlledFiniteBarLocalizationLength],
    steps := [.selectSampledDataRanges, .deriveSampledDataSetup,
      .calculateFiniteSizeCollapse, .deriveFiniteSizeCollapse],
    outputs := [.collapseResult] }

def twoDimensionalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .sampledTwoDimensionalLocalization,
    kind := .sampledTwoDimensionalLowerBranch,
    dependsOn := [.oneParameterFiniteSizeCollapse],
    steps := [.calculateTwoDimensionalBranch,
      .deriveSampledTwoDimensionalLocalization],
    outputs := [.twoDimensionalResult] }

def threeDimensionalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .threeDimensionalAndersonTransition,
    kind := .threeDimensionalBranchSeparation,
    dependsOn := [.oneParameterFiniteSizeCollapse],
    steps := [.calculateThreeDimensionalBranches,
      .deriveThreeDimensionalTransition],
    outputs := [.threeDimensionalResult] }

def conductanceRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .reconstructedConductanceFlow,
    kind := .landauerConductanceReconstruction,
    dependsOn := [.oneParameterFiniteSizeCollapse],
    steps := [.selectConductanceReconstructionAssumptions,
      .deriveConductanceReconstructionSetup, .calculateConductanceFlow,
      .deriveConductanceFlow],
    outputs := [.conductanceResult] }

def supportRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .numericalScalingSupport,
    kind := .aPosterioriScalingEvidence,
    dependsOn := [.reconstructedConductanceFlow],
    steps := [.calculateNumericalScalingSupport,
      .deriveNumericalScalingSupport],
    outputs := [.supportResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedScope, kind := .finiteRangeAndNumericalScope,
    dependsOn := [.controlledFiniteBarLocalizationLength,
      .oneParameterFiniteSizeCollapse, .sampledTwoDimensionalLocalization,
      .threeDimensionalAndersonTransition, .numericalScalingSupport],
    steps := [.assessFiniteRangeAndNumericalScope, .deriveQualifiedScope],
    outputs := [.scopeResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.controlledFiniteBarLocalizationLength,
      .oneParameterFiniteSizeCollapse, .sampledTwoDimensionalLocalization,
      .threeDimensionalAndersonTransition, .reconstructedConductanceFlow,
      .numericalScalingSupport, .qualifiedScope],
    steps := [.selectDistinctDimensionalSectors, .assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [finiteBarRoute, collapseRoute, twoDimensionalRoute,
    threeDimensionalRoute, conductanceRoute, supportRoute,
    scopeRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Numerical one-parameter localization scaling (1981)"
    sources := [originalPaper "pp. 1546-1549" "complete original article"]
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
    finiteBarRoute.dependsOn = [] ∧
      collapseRoute.dependsOn =
        [.controlledFiniteBarLocalizationLength] ∧
      twoDimensionalRoute.dependsOn =
        [.oneParameterFiniteSizeCollapse] ∧
      threeDimensionalRoute.dependsOn =
        [.oneParameterFiniteSizeCollapse] ∧
      conductanceRoute.dependsOn =
        [.oneParameterFiniteSizeCollapse] ∧
      supportRoute.dependsOn = [.reconstructedConductanceFlow] ∧
      scopeRoute.dependsOn =
        [.controlledFiniteBarLocalizationLength,
          .oneParameterFiniteSizeCollapse,
          .sampledTwoDimensionalLocalization,
          .threeDimensionalAndersonTransition,
          .numericalScalingSupport] ∧
      completeRoute.dependsOn =
        [.controlledFiniteBarLocalizationLength,
          .oneParameterFiniteSizeCollapse,
          .sampledTwoDimensionalLocalization,
          .threeDimensionalAndersonTransition,
          .reconstructedConductanceFlow,
          .numericalScalingSupport, .qualifiedScope] := by
  native_decide

theorem source_contracts_and_local_data_are_independent_hypotheses :
    argument.stepRule? .selectFiniteAndersonBar =
        some ([], .finiteBarSetup) ∧
      argument.stepRule? .calculateRecursiveLocalizationLength =
        some ([], .recursionCalculation) ∧
      argument.stepRule? .interpretResolventDecayNormalization =
        some ([], .decayInterpretation) ∧
      argument.stepRule? .selectSampledDataRanges =
        some ([], .sampledRangeData) ∧
      argument.stepRule? .calculateFiniteSizeCollapse =
        some ([], .collapseCalculation) ∧
      argument.stepRule? .calculateTwoDimensionalBranch =
        some ([], .twoDimensionalCalculation) ∧
      argument.stepRule? .calculateThreeDimensionalBranches =
        some ([], .threeDimensionalCalculation) ∧
      argument.stepRule? .selectConductanceReconstructionAssumptions =
        some ([], .conductanceData) ∧
      argument.stepRule? .calculateConductanceFlow =
        some ([], .conductanceCalculation) ∧
      argument.stepRule? .calculateNumericalScalingSupport =
        some ([], .supportCalculation) ∧
      argument.stepRule? .assessFiniteRangeAndNumericalScope =
        some ([], .scopeCalculation) ∧
      argument.stepRule? .selectDistinctDimensionalSectors =
        some ([], .distinctSectors) := by
  native_decide

theorem setup_and_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveControlledFiniteBarResult =
        some ([.finiteBarSetup, .recursionCalculation, .decayInterpretation],
          .finiteBarResult) ∧
      argument.stepRule? .auditLiteralResolventRate =
        some ([.finiteBarResult], .literalRateAudit) ∧
      argument.stepRule? .deriveSampledDataSetup =
        some ([.finiteBarResult, .sampledRangeData],
          .sampledDataSetup) ∧
      argument.stepRule? .deriveFiniteSizeCollapse =
        some ([.sampledDataSetup, .collapseCalculation],
          .collapseResult) ∧
      argument.stepRule? .deriveSampledTwoDimensionalLocalization =
        some ([.collapseResult, .twoDimensionalCalculation],
          .twoDimensionalResult) ∧
      argument.stepRule? .deriveThreeDimensionalTransition =
        some ([.collapseResult, .threeDimensionalCalculation],
          .threeDimensionalResult) ∧
      argument.stepRule? .deriveConductanceReconstructionSetup =
        some ([.collapseResult, .conductanceData],
          .conductanceSetup) ∧
      argument.stepRule? .deriveConductanceFlow =
        some ([.conductanceSetup, .conductanceCalculation],
          .conductanceResult) ∧
      argument.stepRule? .deriveNumericalScalingSupport =
        some ([.conductanceResult, .supportCalculation],
          .supportResult) ∧
      argument.stepRule? .deriveQualifiedScope =
        some ([.finiteBarResult, .collapseResult,
          .twoDimensionalResult, .threeDimensionalResult,
          .supportResult, .scopeCalculation], .scopeResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.finiteBarResult, .collapseResult,
          .twoDimensionalResult, .threeDimensionalResult,
          .conductanceResult, .supportResult, .scopeResult,
          .distinctSectors], .completeResult) := by
  native_decide

theorem finite_bar_result_retains_controlled_numerical_status :
    argument.ClaimReliesOnJustification
      .finiteBarResult .controlledApproximation := by
  decide

theorem the_physical_finite_bar_route_retains_the_separate_decay_interpretation :
    argument.ClaimReliesOnJustification .finiteBarResult .interpretiveInference ∧
      argument.ClaimReliesOnJustification .literalRateAudit .logicalRule ∧
      argument.ClaimReliesOnJustification .literalRateAudit .interpretiveInference := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem collapse_retains_controlled_numerical_status :
    argument.ClaimReliesOnJustification
      .collapseResult .controlledApproximation := by
  decide

theorem conductance_flow_retains_imported_landauer_input :
    argument.ClaimReliesOnJustification
      .conductanceResult .importedResult := by
  decide

theorem scaling_support_retains_evidential_interpretation :
    argument.ClaimReliesOnJustification
      .supportResult .interpretiveInference := by
  decide

theorem scope_retains_open_obligations :
    argument.ClaimReliesOnJustification
      .scopeResult .openObligation := by
  decide

end PhysicsLogic.Papers.MacKinnonKramer1981
