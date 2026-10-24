import PhysicsLogic.Logic.Route

/-!
# Abrahams-Anderson-Licciardello-Ramakrishnan 1979 Source Map

Auxiliary provenance, paper order, and epistemic classification for the
paper-local proposition-valued formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AbrahamsAndersonLicciardelloRamakrishnan1979

open PhysicsLogic.Logic

inductive Atom where
  | finiteHypercubeSetup
  | boundarySensitivityCalculation
  | equationThreeThoulessNumberFormula
  | establishedFiniteScaleConductanceIdentification
  | oneParameterScalingLocalSetup
  | oneParameterScalingSetup
  | oneParameterCompositionHypothesis
  | equationsFourAndFiveScalingFlowFormula
  | establishedOneParameterFlow
  | asymptoticCalculation
  | equationsSixThroughNineAsymptoticFormula
  | establishedLocalizedAndDiffusiveAsymptotics
  | flowRegularityLocalAssumptions
  | flowRegularityAssumptions
  | flowTopologyCalculation
  | establishedRegularFlowTopology
  | threeDimensionalCriticalCalculation
  | establishedThreeDimensionalCriticality
  | twoDimensionalFlowCalculation
  | twoDimensionalContinuumInputs
  | establishedTwoDimensionalNoTrueMetal
  | crossoverCalculation
  | equationsFifteenAndSixteenCrossoverFormula
  | establishedLogarithmicToExponentialCrossover
  | scopeAssessmentSetup
  | scopeAssessment
  | establishedQualifiedScope
  | distinctDimensionalSectors
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | finiteSetup
  | boundaryCalculation
  | thoulessNumberFormula
  | conductanceIdentification
  | scalingLocalSetup
  | scalingSetup
  | compositionHypothesis
  | scalingFlowFormula
  | oneParameterFlow
  | asymptoticCalculation
  | asymptoticFormula
  | asymptoticResult
  | regularityLocalAssumptions
  | regularityAssumptions
  | topologyCalculation
  | topologyResult
  | threeDimensionalCalculation
  | threeDimensionalResult
  | twoDimensionalCalculation
  | twoDimensionalContinuation
  | twoDimensionalResult
  | crossoverCalculation
  | crossoverFormula
  | crossoverResult
  | scopeSetup
  | scopeCalculation
  | scopeResult
  | distinctSectors
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | selectFiniteHypercube
  | calculateBoundarySensitivity
  | retainEquationThreeFormula
  | deriveConductanceIdentification
  | stateScalingLocalSetup
  | assembleScalingSetup
  | stateOneParameterComposition
  | retainEquationsFourAndFiveFormula
  | deriveOneParameterFlow
  | calculateAsymptotics
  | retainEquationsSixThroughNineFormula
  | deriveAsymptoticLimits
  | stateRegularityLocalAssumptions
  | assembleRegularityAssumptions
  | calculateFlowTopology
  | deriveRegularFlowTopology
  | calculateThreeDimensionalCriticality
  | deriveThreeDimensionalCriticality
  | calculateTwoDimensionalFlow
  | stateTwoDimensionalContinuation
  | deriveTwoDimensionalNoMetal
  | calculateCrossover
  | retainEquationsFifteenAndSixteenFormula
  | deriveCrossover
  | assembleScopeSetup
  | supplyScopeAssessment
  | deriveQualifiedScope
  | selectDistinctDimensionalSectors
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | finiteScaleConductanceIdentification
  | oneParameterFlow
  | localizedAndDiffusiveAsymptotics
  | regularFlowTopology
  | threeDimensionalCriticality
  | twoDimensionalNoTrueMetal
  | logarithmicToExponentialCrossover
  | qualifiedScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | boundarySensitivityToConductance
  | oneParameterBlockComposition
  | localizedAndOhmicAsymptotics
  | assumedContinuousMonotoneFlow
  | unstableThreeDimensionalFixedPoint
  | negativeTwoDimensionalFlow
  | twoDimensionalCrossover
  | unresolvedAssumptionsAndDeferredWork
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "E. Abrahams, P. W. Anderson, D. C. Licciardello, and T. V. Ramakrishnan, Scaling Theory of Localization: Absence of Quantum Diffusion in Two Dimensions, Physical Review Letters 42 (1979) 673-676"
    locator := "journal " ++ locator ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .finiteSetup .finiteHypercubeSetup .setupPremise
      [originalPaper "pp. 673-674, ideas (I)"
        "select a zero-temperature disordered finite hypercube, a scale above the microscopic size, and periodic versus antiperiodic boundary conditions"],
    paperClaim .boundaryCalculation .boundarySensitivityCalculation
      .intermediate
      [originalPaper "pp. 673-674, Eqs. (2)-(3)"
        "use level shifts or boundary-phase curvature over mean level spacing to define the Thouless number and compare it with finite-sample conductance"],
    paperClaim .thoulessNumberFormula
      .equationThreeThoulessNumberFormula .intermediate
      [originalPaper "p. 673, Eq. (3)"
        "retain g(L) = Delta E(L)/(dE(L)/dN) = G(L)/(e^2/(2 hbar)) as a value-level formula"],
    paperClaim .conductanceIdentification
      .establishedFiniteScaleConductanceIdentification .mainConclusion
      [originalPaper "pp. 673-674"
        "retain the dimensionless-conductance interpretation while distinguishing it from macroscopic conductivity and noting the imprecise Kubo equivalence"
        .reconstructedStep],

    paperClaim .scalingLocalSetup .oneParameterScalingLocalSetup
      .setupPremise
      [originalPaper "p. 674, ideas (II)-(III)"
        "restrict the scaling regime to scales beyond the mean free path"],
    paperClaim .scalingSetup .oneParameterScalingSetup .intermediate
      [originalPaper "p. 674, ideas (I)-(III)"
        "combine the established finite-scale conductance identification with the local beyond-mean-free-path regime"
        .reconstructedStep],
    paperClaim .compositionHypothesis .oneParameterCompositionHypothesis
      .setupPremise
      [originalPaper "p. 674, ideas (II)-(III), Eqs. (4)-(5)"
        "hypothesize that block composition depends only on g and define beta as the logarithmic scale derivative"],
    paperClaim .scalingFlowFormula
      .equationsFourAndFiveScalingFlowFormula .intermediate
      [originalPaper "p. 674, Eqs. (4)-(5)"
        "retain g(b L) = f(b, g(L)) and d ln g(L)/d ln L = beta(g(L)) as value-level formulas"],
    paperClaim .oneParameterFlow .establishedOneParameterFlow
      .mainConclusion
      [originalPaper "p. 674"
        "state that the scaling trajectory has the single parameter g without claiming a microscopic derivation"
        .reconstructedStep],

    paperClaim .asymptoticCalculation .asymptoticCalculation .intermediate
      [originalPaper "pp. 674-675, Eqs. (6)-(9)"
        "derive exponential-localization and Ohmic large-conductance asymptotics and estimate the leading weak-localization correction"],
    paperClaim .asymptoticFormula
      .equationsSixThroughNineAsymptoticFormula .intermediate
      [originalPaper "p. 674, Eqs. (6)-(9)"
        "retain the large-g and small-g beta asymptotics, locator series, and logarithmic-scale derivative formula as value-level limit and remainder propositions"],
    paperClaim .asymptoticResult
      .establishedLocalizedAndDiffusiveAsymptotics .mainConclusion
      [originalPaper "pp. 674-675"
        "retain the small-g localized and large-g diffusive beta-function limits"
        .reconstructedStep],

    paperClaim .regularityLocalAssumptions
      .flowRegularityLocalAssumptions
      .setupPremise
      [originalPaper "p. 674, discussion after Eqs. (6)-(7)"
        "assume continuity and monotonicity of beta as physical regularity conditions rather than microscopic theorems"],
    paperClaim .regularityAssumptions .flowRegularityAssumptions
      .intermediate
      [originalPaper "p. 674, Fig. 1 discussion"
        "combine established asymptotic limits with the local continuity and monotonicity assumptions"
        .reconstructedStep],
    paperClaim .topologyCalculation .flowTopologyCalculation .intermediate
      [originalPaper "p. 674, Fig. 1 discussion"
        "exclude a built-in cusp and allow singular behavior only at fixed points"],
    paperClaim .topologyResult .establishedRegularFlowTopology
      .mainConclusion
      [originalPaper "p. 674"
        "obtain the regular flow topology conditional on continuity and monotonicity"
        .reconstructedStep],

    paperClaim .threeDimensionalCalculation
      .threeDimensionalCriticalCalculation .intermediate
      [originalPaper "p. 675, Eqs. (10)-(14)"
        "linearize beta near the three-dimensional zero and derive mobility-edge and exponent relations"],
    paperClaim .threeDimensionalResult
      .establishedThreeDimensionalCriticality .mainConclusion
      [originalPaper "p. 675"
        "identify an unstable three-dimensional fixed point with continuous critical scaling rather than a conductivity jump"
        .reconstructedStep],

    paperClaim .twoDimensionalCalculation
      .twoDimensionalFlowCalculation .intermediate
      [originalPaper "p. 675, paragraph beginning 'In two dimensions'"
        "apply the regular flow shape to obtain an always-negative two-dimensional beta function"],
    paperClaim .twoDimensionalContinuation .twoDimensionalContinuumInputs .intermediate
      [originalPaper "p. 674, Eq. (5) and Fig. 1; p. 675, two-dimensional conclusion"
        "make explicit the continuation of the same d=2 trajectory to every future scale and monotonicity of its actual beta function"
        .reconstructedStep],
    paperClaim .twoDimensionalResult
      .establishedTwoDimensionalNoTrueMetal .mainConclusion
      [originalPaper "abstract and p. 675"
        "conclude conditionally that conductance flows to zero and there is no true metallic behavior, sharp mobility edge, or universal jump"
        .reconstructedStep],

    paperClaim .crossoverCalculation .crossoverCalculation .intermediate
      [originalPaper "p. 675, Eqs. (15)-(16)"
        "integrate the extrapolated weak-localization flow to a crossover length and then use exponential localization"],
    paperClaim .crossoverFormula
      .equationsFifteenAndSixteenCrossoverFormula .intermediate
      [originalPaper "p. 675, Eqs. (15)-(16)"
        "retain the approximate logarithmic conductance branch and displayed crossover-length equality with an explicit tolerance family"],
    paperClaim .crossoverResult
      .establishedLogarithmicToExponentialCrossover .mainConclusion
      [originalPaper "abstract and p. 675"
        "state a logarithmic-to-exponential crossover that may resemble, but does not establish, a mobility edge"
        .reconstructedStep],

    paperClaim .scopeSetup .scopeAssessmentSetup .intermediate
      [originalPaper "pp. 673-675"
        "assemble the conductance, scaling, two-dimensional, and crossover results whose qualifications are assessed"
        .reconstructedStep],
    paperClaim .scopeCalculation .scopeAssessment .intermediate
      [originalPaper "pp. 673-675"
        "record the unresolved exact equivalence, mean-free-path relevance, large-g series, and promised fuller paper"],
    paperClaim .scopeResult .establishedQualifiedScope .mainConclusion
      [originalPaper "pp. 673-675"
        "retain the conditional and deferred status of the scaling conclusions"
        .reconstructedStep],

    paperClaim .distinctSectors .distinctDimensionalSectors .setupPremise
      [originalPaper "pp. 674-675, Fig. 1"
        "treat the two- and three-dimensional beta-function sectors as distinct physical cases"],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "pp. 673-676"
        "assemble the conductance, scaling, asymptotic, regularity, distinct two- and three-dimensional, crossover, and scope routes"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .selectFiniteHypercube, premises := [],
      conclusion := .finiteSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateBoundarySensitivity,
      premises := [], conclusion := .boundaryCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .retainEquationThreeFormula,
      premises := [.finiteSetup, .boundaryCalculation],
      conclusion := .thoulessNumberFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveConductanceIdentification,
      premises := [.finiteSetup, .boundaryCalculation],
      conclusion := .conductanceIdentification,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateScalingLocalSetup, premises := [],
      conclusion := .scalingLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assembleScalingSetup,
      premises := [.conductanceIdentification, .scalingLocalSetup],
      conclusion := .scalingSetup, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .stateOneParameterComposition,
      premises := [], conclusion := .compositionHypothesis,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .retainEquationsFourAndFiveFormula,
      premises := [.scalingSetup, .compositionHypothesis],
      conclusion := .scalingFlowFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveOneParameterFlow,
      premises := [.scalingSetup, .compositionHypothesis],
      conclusion := .oneParameterFlow,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateAsymptotics,
      premises := [], conclusion := .asymptoticCalculation,
      inference := .approximation,
      justification := .controlledApproximation },
    { id := .retainEquationsSixThroughNineFormula,
      premises := [.oneParameterFlow, .asymptoticCalculation],
      conclusion := .asymptoticFormula,
      inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .deriveAsymptoticLimits,
      premises := [.oneParameterFlow, .asymptoticCalculation],
      conclusion := .asymptoticResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateRegularityLocalAssumptions, premises := [],
      conclusion := .regularityLocalAssumptions,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .assembleRegularityAssumptions,
      premises := [.asymptoticResult, .regularityLocalAssumptions],
      conclusion := .regularityAssumptions,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .calculateFlowTopology,
      premises := [],
      conclusion := .topologyCalculation,
      inference := .computation,
      justification := .paperDerivation },
    { id := .deriveRegularFlowTopology,
      premises := [.regularityAssumptions, .topologyCalculation],
      conclusion := .topologyResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateThreeDimensionalCriticality,
      premises := [],
      conclusion := .threeDimensionalCalculation,
      inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveThreeDimensionalCriticality,
      premises := [.topologyResult, .threeDimensionalCalculation],
      conclusion := .threeDimensionalResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .calculateTwoDimensionalFlow,
      premises := [],
      conclusion := .twoDimensionalCalculation,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateTwoDimensionalContinuation,
      premises := [], conclusion := .twoDimensionalContinuation,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .deriveTwoDimensionalNoMetal,
      premises := [.topologyResult, .twoDimensionalCalculation, .twoDimensionalContinuation],
      conclusion := .twoDimensionalResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateCrossover,
      premises := [],
      conclusion := .crossoverCalculation,
      inference := .approximation,
      justification := .controlledApproximation },
    { id := .retainEquationsFifteenAndSixteenFormula,
      premises := [.twoDimensionalResult, .crossoverCalculation],
      conclusion := .crossoverFormula,
      inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .deriveCrossover,
      premises := [.twoDimensionalResult, .crossoverCalculation],
      conclusion := .crossoverResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .assembleScopeSetup,
      premises := [.conductanceIdentification, .oneParameterFlow,
        .twoDimensionalResult, .crossoverResult],
      conclusion := .scopeSetup,
      inference := .logicalComposition,
      justification := .logicalRule },
    { id := .supplyScopeAssessment, premises := [],
      conclusion := .scopeCalculation, inference := .introduce,
      justification := .openObligation },
    { id := .deriveQualifiedScope,
      premises := [.scopeSetup, .scopeCalculation],
      conclusion := .scopeResult,
      inference := .logicalComposition,
      justification := .openObligation },

    { id := .selectDistinctDimensionalSectors, premises := [],
      conclusion := .distinctSectors, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assembleCompleteResult,
      premises := [.conductanceIdentification, .oneParameterFlow,
        .asymptoticResult, .topologyResult, .threeDimensionalResult,
        .twoDimensionalResult, .crossoverResult, .scopeResult,
        .distinctSectors],
      conclusion := .completeResult,
      inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId -> List SourceRef
  | .selectFiniteHypercube =>
      [originalPaper "pp. 673-674" "select the finite disordered hypercube"]
  | .calculateBoundarySensitivity =>
      [originalPaper "pp. 673-674, Eqs. (2)-(3)"
        "calculate boundary-condition sensitivity over level spacing"]
  | .retainEquationThreeFormula =>
      [originalPaper "p. 673, Eq. (3)"
        "retain g(L) = Delta E(L)/(dE(L)/dN) = G(L)/(e^2/(2 hbar))"
        .directStatement]
  | .deriveConductanceIdentification =>
      [originalPaper "pp. 673-674"
        "identify the Thouless number with finite-scale conductance subject to the stated qualifications"
        .reconstructedStep]
  | .stateScalingLocalSetup =>
      [originalPaper "p. 674, ideas (II)-(III)"
        "move to scales beyond the mean free path"]
  | .assembleScalingSetup =>
      [originalPaper "p. 674, ideas (I)-(III)"
        "combine finite-scale conductance with the local scaling regime"
        .reconstructedStep]
  | .stateOneParameterComposition =>
      [originalPaper "p. 674, Eqs. (4)-(5)"
        "state the one-parameter block-composition hypothesis"]
  | .retainEquationsFourAndFiveFormula =>
      [originalPaper "p. 674, Eqs. (4)-(5)"
        "retain g(b L) = f(b, g(L)) and d ln g(L)/d ln L = beta(g(L))"
        .directStatement]
  | .deriveOneParameterFlow =>
      [originalPaper "p. 674"
        "derive the one-parameter beta-function description"
        .reconstructedStep]
  | .calculateAsymptotics =>
      [originalPaper "pp. 674-675, Eqs. (6)-(9)"
        "calculate localized, Ohmic, and weak-localization asymptotics"]
  | .retainEquationsSixThroughNineFormula =>
      [originalPaper "p. 674, Eqs. (6)-(9)"
        "retain lim beta_d(g) = d - 2, the small-g logarithmic asymptotic, the locator series, and dg/d ln L = g(d - 2 - alpha/g + ...)"
        .directStatement]
  | .deriveAsymptoticLimits =>
      [originalPaper "pp. 674-675"
        "retain the asymptotic beta-function limits"
        .reconstructedStep]
  | .stateRegularityLocalAssumptions =>
      [originalPaper "p. 674, Fig. 1 discussion"
        "state continuity and monotonicity as central assumptions"]
  | .assembleRegularityAssumptions =>
      [originalPaper "p. 674, Fig. 1 discussion"
        "combine asymptotic limits with local regularity assumptions"
        .reconstructedStep]
  | .calculateFlowTopology =>
      [originalPaper "p. 674"
        "exclude a cusp and restrict singularities to fixed points"]
  | .deriveRegularFlowTopology =>
      [originalPaper "p. 674, Fig. 1"
        "assemble the regular beta-function topology"
        .reconstructedStep]
  | .calculateThreeDimensionalCriticality =>
      [originalPaper "p. 675, Eqs. (10)-(14)"
        "linearize around the unstable three-dimensional fixed point"]
  | .deriveThreeDimensionalCriticality =>
      [originalPaper "p. 675"
        "derive the three-dimensional critical relations"
        .reconstructedStep]
  | .calculateTwoDimensionalFlow =>
      [originalPaper "p. 675"
        "apply the asymptotics and regularity assumptions in two dimensions"]
  | .stateTwoDimensionalContinuation =>
      [originalPaper "p. 674, Eq. (5) and Fig. 1; p. 675"
        "retain global continuation and actual beta monotonicity as premises of the infinite-scale inference, not consequences of finite-scale data"
        .reconstructedStep]
  | .deriveTwoDimensionalNoMetal =>
      [originalPaper "abstract and p. 675"
        "derive the conditional absence of a true two-dimensional metal"
        .reconstructedStep]
  | .calculateCrossover =>
      [originalPaper "p. 675, Eqs. (15)-(16)"
        "calculate the logarithmic-to-exponential crossover"]
  | .retainEquationsFifteenAndSixteenFormula =>
      [originalPaper "p. 675, Eqs. (15)-(16)"
        "retain g ~= g_0 - A g_c ln(L/L_0) and L_1/L_0 = exp[(1/A)(g_0/g_c - 1)]"
        .directStatement]
  | .deriveCrossover =>
      [originalPaper "p. 675"
        "distinguish experimental resemblance from a true mobility edge"
        .reconstructedStep]
  | .assembleScopeSetup =>
      [originalPaper "pp. 673-675"
        "assemble the results whose qualifications are assessed"
        .reconstructedStep]
  | .supplyScopeAssessment =>
      [originalPaper "pp. 673-675"
        "retain unresolved equivalence, cutoff, and mean-free-path questions"]
  | .deriveQualifiedScope =>
      [originalPaper "pp. 673-675"
        "state that the two-dimensional conclusion remains conditional"
        .reconstructedStep]
  | .selectDistinctDimensionalSectors =>
      [originalPaper "pp. 674-675, Fig. 1"
        "distinguish the two-dimensional flow from the three-dimensional fixed-point case"]
  | .assembleCompleteResult =>
      [originalPaper "pp. 673-676"
        "assemble the complete scoped scaling argument"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def identificationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteScaleConductanceIdentification,
    kind := .boundarySensitivityToConductance,
    dependsOn := [],
    steps := [.selectFiniteHypercube, .calculateBoundarySensitivity,
      .retainEquationThreeFormula, .deriveConductanceIdentification],
    outputs := [.thoulessNumberFormula, .conductanceIdentification] }

def flowRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oneParameterFlow, kind := .oneParameterBlockComposition,
    dependsOn := [.finiteScaleConductanceIdentification],
    steps := [.stateScalingLocalSetup, .assembleScalingSetup,
      .stateOneParameterComposition, .retainEquationsFourAndFiveFormula,
      .deriveOneParameterFlow],
    outputs := [.scalingFlowFormula, .oneParameterFlow] }

def asymptoticRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .localizedAndDiffusiveAsymptotics,
    kind := .localizedAndOhmicAsymptotics,
    dependsOn := [.oneParameterFlow],
    steps := [.calculateAsymptotics,
      .retainEquationsSixThroughNineFormula, .deriveAsymptoticLimits],
    outputs := [.asymptoticFormula, .asymptoticResult] }

def topologyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .regularFlowTopology, kind := .assumedContinuousMonotoneFlow,
    dependsOn := [.localizedAndDiffusiveAsymptotics],
    steps := [.stateRegularityLocalAssumptions,
      .assembleRegularityAssumptions, .calculateFlowTopology,
      .deriveRegularFlowTopology],
    outputs := [.topologyResult] }

def threeDimensionalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .threeDimensionalCriticality,
    kind := .unstableThreeDimensionalFixedPoint,
    dependsOn := [.regularFlowTopology],
    steps := [.calculateThreeDimensionalCriticality,
      .deriveThreeDimensionalCriticality],
    outputs := [.threeDimensionalResult] }

def twoDimensionalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .twoDimensionalNoTrueMetal,
    kind := .negativeTwoDimensionalFlow,
    dependsOn := [.regularFlowTopology],
    steps := [.calculateTwoDimensionalFlow, .stateTwoDimensionalContinuation, .deriveTwoDimensionalNoMetal],
    outputs := [.twoDimensionalResult] }

def crossoverRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .logarithmicToExponentialCrossover,
    kind := .twoDimensionalCrossover,
    dependsOn := [.twoDimensionalNoTrueMetal],
    steps := [.calculateCrossover,
      .retainEquationsFifteenAndSixteenFormula, .deriveCrossover],
    outputs := [.crossoverFormula, .crossoverResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedScope,
    kind := .unresolvedAssumptionsAndDeferredWork,
    dependsOn := [.finiteScaleConductanceIdentification,
      .oneParameterFlow, .twoDimensionalNoTrueMetal,
      .logarithmicToExponentialCrossover],
    steps := [.assembleScopeSetup, .supplyScopeAssessment,
      .deriveQualifiedScope],
    outputs := [.scopeResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.finiteScaleConductanceIdentification,
      .oneParameterFlow, .localizedAndDiffusiveAsymptotics,
      .regularFlowTopology, .threeDimensionalCriticality,
      .twoDimensionalNoTrueMetal, .logarithmicToExponentialCrossover,
      .qualifiedScope],
    steps := [.selectDistinctDimensionalSectors, .assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [identificationRoute, flowRoute, asymptoticRoute, topologyRoute,
    threeDimensionalRoute, twoDimensionalRoute, crossoverRoute,
    scopeRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "One-parameter scaling theory of localization (1979)"
    sources := [originalPaper "pp. 673-676" "complete original article"]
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
    identificationRoute.dependsOn = [] ∧
      flowRoute.dependsOn = [.finiteScaleConductanceIdentification] ∧
      asymptoticRoute.dependsOn = [.oneParameterFlow] ∧
      topologyRoute.dependsOn =
        [.localizedAndDiffusiveAsymptotics] ∧
      threeDimensionalRoute.dependsOn = [.regularFlowTopology] ∧
      twoDimensionalRoute.dependsOn = [.regularFlowTopology] ∧
      crossoverRoute.dependsOn = [.twoDimensionalNoTrueMetal] ∧
      scopeRoute.dependsOn =
        [.finiteScaleConductanceIdentification, .oneParameterFlow,
          .twoDimensionalNoTrueMetal,
          .logarithmicToExponentialCrossover] ∧
      completeRoute.dependsOn =
        [.finiteScaleConductanceIdentification, .oneParameterFlow,
          .localizedAndDiffusiveAsymptotics, .regularFlowTopology,
          .threeDimensionalCriticality, .twoDimensionalNoTrueMetal,
          .logarithmicToExponentialCrossover, .qualifiedScope] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds identificationRoute = [] ∧
      routedArgument.routeDependencyIds flowRoute =
        [.finiteScaleConductanceIdentification] ∧
      routedArgument.routeDependencyIds asymptoticRoute =
        [.oneParameterFlow, .finiteScaleConductanceIdentification] ∧
      routedArgument.routeDependencyIds topologyRoute =
        [.localizedAndDiffusiveAsymptotics, .oneParameterFlow,
          .finiteScaleConductanceIdentification] ∧
      routedArgument.routeDependencyIds threeDimensionalRoute =
        [.regularFlowTopology, .localizedAndDiffusiveAsymptotics,
          .oneParameterFlow, .finiteScaleConductanceIdentification] ∧
      routedArgument.routeDependencyIds twoDimensionalRoute =
        [.regularFlowTopology, .localizedAndDiffusiveAsymptotics,
          .oneParameterFlow, .finiteScaleConductanceIdentification] ∧
      routedArgument.routeDependencyIds crossoverRoute =
        [.twoDimensionalNoTrueMetal, .regularFlowTopology,
          .localizedAndDiffusiveAsymptotics, .oneParameterFlow,
          .finiteScaleConductanceIdentification] ∧
      routedArgument.routeDependencyIds scopeRoute =
        [.finiteScaleConductanceIdentification, .oneParameterFlow,
          .twoDimensionalNoTrueMetal,
          .logarithmicToExponentialCrossover, .regularFlowTopology,
          .localizedAndDiffusiveAsymptotics] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.finiteScaleConductanceIdentification, .oneParameterFlow,
          .localizedAndDiffusiveAsymptotics, .regularFlowTopology,
          .threeDimensionalCriticality, .twoDimensionalNoTrueMetal,
          .logarithmicToExponentialCrossover, .qualifiedScope] := by
  native_decide

set_option maxRecDepth 2048 in
theorem source_inputs_and_calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .selectFiniteHypercube =
        some ([], .finiteSetup) ∧
      argument.stepRule? .calculateBoundarySensitivity =
        some ([], .boundaryCalculation) ∧
      argument.stepRule? .stateScalingLocalSetup =
        some ([], .scalingLocalSetup) ∧
      argument.stepRule? .stateOneParameterComposition =
        some ([], .compositionHypothesis) ∧
      argument.stepRule? .calculateAsymptotics =
        some ([], .asymptoticCalculation) ∧
      argument.stepRule? .stateRegularityLocalAssumptions =
        some ([], .regularityLocalAssumptions) ∧
      argument.stepRule? .calculateFlowTopology =
        some ([], .topologyCalculation) ∧
      argument.stepRule? .calculateThreeDimensionalCriticality =
        some ([], .threeDimensionalCalculation) ∧
      argument.stepRule? .calculateTwoDimensionalFlow =
        some ([], .twoDimensionalCalculation) ∧
      argument.stepRule? .stateTwoDimensionalContinuation =
        some ([], .twoDimensionalContinuation) ∧
      argument.stepRule? .calculateCrossover =
        some ([], .crossoverCalculation) ∧
      argument.stepRule? .supplyScopeAssessment =
        some ([], .scopeCalculation) ∧
      argument.stepRule? .selectDistinctDimensionalSectors =
        some ([], .distinctSectors) := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem continuation_is_local_to_the_two_dimensional_deduction :
    argument.ClaimReliesOnStep .twoDimensionalResult .stateTwoDimensionalContinuation ∧
      argument.ClaimReliesOnStep .crossoverResult .stateTwoDimensionalContinuation ∧
      ¬argument.ClaimReliesOnStep .threeDimensionalResult .stateTwoDimensionalContinuation := by
  decide +kernel

theorem setup_and_result_steps_apply_exact_inputs :
    argument.stepRule? .deriveConductanceIdentification =
        some ([.finiteSetup, .boundaryCalculation],
          .conductanceIdentification) ∧
      argument.stepRule? .assembleScalingSetup =
        some ([.conductanceIdentification, .scalingLocalSetup],
          .scalingSetup) ∧
      argument.stepRule? .deriveOneParameterFlow =
        some ([.scalingSetup, .compositionHypothesis],
          .oneParameterFlow) ∧
      argument.stepRule? .deriveAsymptoticLimits =
        some ([.oneParameterFlow, .asymptoticCalculation],
          .asymptoticResult) ∧
      argument.stepRule? .assembleRegularityAssumptions =
        some ([.asymptoticResult, .regularityLocalAssumptions],
          .regularityAssumptions) ∧
      argument.stepRule? .deriveRegularFlowTopology =
        some ([.regularityAssumptions, .topologyCalculation],
          .topologyResult) ∧
      argument.stepRule? .deriveThreeDimensionalCriticality =
        some ([.topologyResult, .threeDimensionalCalculation],
          .threeDimensionalResult) ∧
      argument.stepRule? .deriveTwoDimensionalNoMetal =
        some ([.topologyResult, .twoDimensionalCalculation, .twoDimensionalContinuation],
          .twoDimensionalResult) ∧
      argument.stepRule? .deriveCrossover =
        some ([.twoDimensionalResult, .crossoverCalculation],
          .crossoverResult) ∧
      argument.stepRule? .assembleScopeSetup =
        some ([.conductanceIdentification, .oneParameterFlow,
          .twoDimensionalResult, .crossoverResult], .scopeSetup) ∧
      argument.stepRule? .deriveQualifiedScope =
        some ([.scopeSetup, .scopeCalculation], .scopeResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.conductanceIdentification, .oneParameterFlow,
          .asymptoticResult, .topologyResult,
          .threeDimensionalResult, .twoDimensionalResult,
          .crossoverResult, .scopeResult, .distinctSectors],
          .completeResult) := by
  native_decide

theorem formula_retention_steps_apply_exact_inputs :
    argument.stepRule? .retainEquationThreeFormula =
        some ([.finiteSetup, .boundaryCalculation],
          .thoulessNumberFormula) ∧
      argument.stepRule? .retainEquationsFourAndFiveFormula =
        some ([.scalingSetup, .compositionHypothesis],
          .scalingFlowFormula) ∧
        argument.stepRule? .retainEquationsSixThroughNineFormula =
          some ([.oneParameterFlow, .asymptoticCalculation],
            .asymptoticFormula) ∧
          argument.stepRule? .retainEquationsFifteenAndSixteenFormula =
            some ([.twoDimensionalResult, .crossoverCalculation],
              .crossoverFormula) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .scalingSetup .deriveConductanceIdentification ∧
      argument.ClaimReliesOnStep
        .oneParameterFlow .deriveConductanceIdentification ∧
      argument.ClaimReliesOnStep
        .asymptoticResult .deriveOneParameterFlow ∧
      argument.ClaimReliesOnStep
        .regularityAssumptions .deriveAsymptoticLimits ∧
      argument.ClaimReliesOnStep
        .topologyResult .deriveAsymptoticLimits ∧
      argument.ClaimReliesOnStep
        .threeDimensionalResult .deriveRegularFlowTopology ∧
      argument.ClaimReliesOnStep
        .twoDimensionalResult .deriveRegularFlowTopology ∧
      argument.ClaimReliesOnStep
        .crossoverResult .deriveTwoDimensionalNoMetal ∧
      argument.ClaimReliesOnStep
        .scopeSetup .deriveConductanceIdentification ∧
      argument.ClaimReliesOnStep
        .scopeSetup .deriveOneParameterFlow ∧
      argument.ClaimReliesOnStep
        .scopeSetup .deriveTwoDimensionalNoMetal ∧
      argument.ClaimReliesOnStep
        .scopeSetup .deriveCrossover ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveConductanceIdentification ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveOneParameterFlow ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveAsymptoticLimits ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveRegularFlowTopology ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveThreeDimensionalCriticality ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveTwoDimensionalNoMetal ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveCrossover ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveQualifiedScope := by
  native_decide

theorem scaling_formula_claims_depend_on_source_calculations :
    argument.ClaimReliesOnStep
        .thoulessNumberFormula .retainEquationThreeFormula ∧
      argument.ClaimReliesOnStep
        .thoulessNumberFormula .calculateBoundarySensitivity ∧
      argument.ClaimReliesOnStep
        .scalingFlowFormula .retainEquationsFourAndFiveFormula ∧
      argument.ClaimReliesOnStep
        .scalingFlowFormula .stateOneParameterComposition := by
  decide

theorem asymptotic_formula_claim_depends_on_source_calculation :
    argument.ClaimReliesOnStep
        .asymptoticFormula .retainEquationsSixThroughNineFormula ∧
      argument.ClaimReliesOnStep
        .asymptoticFormula .calculateAsymptotics ∧
      argument.ClaimReliesOnStep
        .asymptoticFormula .deriveOneParameterFlow := by
  decide

theorem crossover_formula_claim_depends_on_source_calculation :
    argument.ClaimReliesOnStep
        .crossoverFormula .retainEquationsFifteenAndSixteenFormula ∧
      argument.ClaimReliesOnStep
        .crossoverFormula .calculateCrossover ∧
      argument.ClaimReliesOnStep
        .crossoverFormula .deriveTwoDimensionalNoMetal := by
  decide

theorem flow_retains_physical_one_parameter_hypothesis :
    argument.ClaimReliesOnJustification
      .oneParameterFlow .physicalPrinciple := by
  decide

theorem topology_retains_assumed_regularity :
    argument.ClaimReliesOnJustification
      .topologyResult .physicalPrinciple := by
  decide

theorem three_dimensional_result_retains_approximation :
    argument.ClaimReliesOnJustification
      .threeDimensionalResult .controlledApproximation := by
  decide

theorem crossover_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .crossoverResult .controlledApproximation := by
  decide

theorem scope_retains_open_obligations :
    argument.ClaimReliesOnJustification
      .scopeResult .openObligation := by
  decide

end PhysicsLogic.Papers.AbrahamsAndersonLicciardelloRamakrishnan1979
