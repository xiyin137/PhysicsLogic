import PhysicsLogic.Logic.Route

/-!
# BBCKK 2004 Source Map

This auxiliary module records provenance, paper order, route dependencies, and
epistemic status. The proposition-valued physics lives in
`PhysicsLogic.Papers.BiskupBorgsChayesKotecky2004`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BiskupBorgsChayesKotecky2004

open PhysicsLogic.Logic

inductive Atom where
  | finiteRangeLatticeSetup
  | assumptionC
  | contourRepresentationCalculation
  | exactContourRepresentation
  | clusterExpansionCalculation
  | controlledClusterExpansion
  | metastableFreeEnergyCalculation
  | controlledMetastableFreeEnergies
  | selectedCoexistenceSetup
  | physicalPhaseInterpretationCalculation
  | physicalCoexistence
  | torusPhaseSumCalculation
  | controlledTorusPhaseSum
  | importedPreviousZeroTheorem
  | partitionZeroControl
  | physicalSingularityBoundaryBridge
  | sharedBoundaryZeroCorrespondence
  | standardIsingSetup
  | standardIsingCalculation
  | standardIsingCircleAndDensity
  | perturbedIsingSetup
  | perturbedIsingCalculation
  | perturbedIsingLocalization
  | blumeCapelSetup
  | blumeCapelCalculation
  | blumeCapelZeroCurves
  | scopeAssessment
  | scopeConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | modelSetup
  | assumptionC
  | contourCalculation
  | contourResult
  | clusterCalculation
  | clusterResult
  | metastableCalculation
  | metastableResult
  | coexistenceSetup
  | phaseInterpretation
  | coexistenceResult
  | torusCalculation
  | torusResult
  | importedZeroTheorem
  | zeroResult
  | singularityBoundaryBridge
  | sharedCorrespondence
  | isingSetup
  | isingCalculation
  | isingResult
  | perturbedSetup
  | perturbedCalculation
  | perturbedResult
  | blumeSetup
  | blumeCalculation
  | blumeResult
  | scopeAssessment
  | scopeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateModelSetup
  | stateAssumptionC
  | supplyContourCalculation
  | deriveContourResult
  | supplyClusterCalculation
  | deriveClusterResult
  | supplyMetastableCalculation
  | deriveMetastableResult
  | stateCoexistenceSetup
  | supplyPhaseInterpretation
  | deriveCoexistenceResult
  | supplyTorusCalculation
  | deriveTorusResult
  | importPreviousZeroTheorem
  | deriveZeroResult
  | supplySingularityBoundaryBridge
  | deriveSharedCorrespondence
  | stateIsingSetup
  | supplyIsingCalculation
  | deriveIsingResult
  | statePerturbedSetup
  | supplyPerturbedCalculation
  | derivePerturbedResult
  | stateBlumeSetup
  | supplyBlumeCalculation
  | deriveBlumeResult
  | stateScopeAssessment
  | deriveScopeResult
deriving DecidableEq, Repr

inductive RouteId where
  | assumptionsAndContours
  | clusterExpansionAndMetastability
  | physicalCoexistence
  | periodicTorusPhaseSum
  | zeroLocationAndPhaseBoundary
  | standardIsing
  | perturbedIsingAndBlumeCapel
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | lowTemperaturePirogovSinaiSetup
  | clusterExpansionToMetastableWeights
  | distinguishableGibbsPhases
  | finiteVolumePhaseSum
  | importedZeroLocationApplication
  | symmetricIsingApplication
  | perturbedAndMultiplePhaseApplications
  | limitationsAndPrecision
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "M. Biskup, C. Borgs, J. T. Chayes, and R. Kotecky, Partition function zeros at first-order phase transitions: Pirogov-Sinai theory, Journal of Statistical Physics 116, 97-155 (2004), arXiv:math-ph/0312041v2"
    locator := locator ++ ": " ++ description
    relation := relation }

def precedingPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "M. Biskup, C. Borgs, J. T. Chayes, and R. Kotecky, General theory of Lee-Yang zeros in models with first-order phase transitions, Physical Review Letters 84, 4794-4797 (2000)"
    locator := locator ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .modelSetup .finiteRangeLatticeSetup .setupPremise
      [originalPaper "Section 1.2, pp. 101-104"
        "define finite-state, finite-range translation-invariant lattice models on periodic tori and their regular finite partition family at physical controls, including Ising, perturbed Ising, Blume-Capel, and Potts examples"],
    paperClaim .assumptionC .assumptionC .setupPremise
      [originalPaper "Assumption C, pp. 105-107"
        "require holomorphic weights, derivative bounds, Peierls suppression, pairwise nondegeneracy, and strict convexity on the extended complex domain containing epsilon-neighborhoods of the selected domain"],
    paperClaim .contourCalculation .contourRepresentationCalculation
      .intermediate
      [originalPaper "Section 3.1, pp. 115-119"
        "construct the contour representation of finite-volume and torus partition functions"
        .reconstructedStep],
    paperClaim .contourResult .exactContourRepresentation .mainConclusion
      [originalPaper "Proposition 3.3, pp. 118-119"
        "represent the torus partition function by compatible contour families"],

    paperClaim .clusterCalculation .clusterExpansionCalculation
      .intermediate
      [originalPaper "Sections 3.3 and 4.1, pp. 122-130"
        "truncate unstable contours and apply convergent polymer-cluster expansions with derivative bounds"
        .reconstructedStep],
    paperClaim .clusterResult .controlledClusterExpansion .mainConclusion
      [originalPaper "Lemmas 3.8-3.10 and Section 4.1"
        "obtain convergent expansions, suppression of large unstable contours, and derivative control"],
    paperClaim .metastableCalculation .metastableFreeEnergyCalculation
      .intermediate
      [originalPaper "Section 4.2, pp. 130-136"
        "construct phase-indexed metastable free energies from truncated contour partition functions"
        .reconstructedStep],
    paperClaim .metastableResult .controlledMetastableFreeEnergies
      .mainConclusion
      [originalPaper "Theorem A, pp. 107-109"
        "metastable weights are holomorphic near stability, close to ground-state weights, differentiably controlled, and identify stable phases"],

    paperClaim .coexistenceSetup .selectedCoexistenceSetup .setupPremise
      [originalPaper "discussion after Theorem A, pp. 109-110"
        "select two distinct stable and distinguishable phases at one physical control point"],
    paperClaim .phaseInterpretation
      .physicalPhaseInterpretationCalculation .intermediate
      [originalPaper "pp. 109-110"
        "associate stable labels with distinct infinite-volume Gibbs states and define coexistence through distinguishable phases"
        .reconstructedStep],
    paperClaim .coexistenceResult .physicalCoexistence .mainConclusion
      [originalPaper "pp. 109-110"
        "the selected stable distinguishable phases coexist physically and mark a phase boundary"],

    paperClaim .torusCalculation .torusPhaseSumCalculation .intermediate
      [originalPaper "Sections 4.4 and 5.3, pp. 141-151"
        "for L at least L_0, construct analytic finite phase weights with exp(-tau L/8) corrections, factorial derivative control, overlap nondegeneracy, and a Q-indexed torus phase sum on U_{kappa/L}(Q)"
        .reconstructedStep],
    paperClaim .torusResult .controlledTorusPhaseSum .mainConclusion
      [originalPaper "Theorem B, pp. 110-112"
        "for L >= L_0 and kappa = tau/4, retain extended-domain partition analyticity, analytic nonzero finite phase weights with exp(-tau L/8) correction, (ell!)^2 M_0^ell derivative and alpha-2exp(-tau/2) separation bounds, and the U_{kappa/L}(Q) phase sum with exp(-tau L/16) remainder"],

    paperClaim .importedZeroTheorem .importedPreviousZeroTheorem
      .intermediate
      [precedingPaper "main zero-location theorem"
        "locate zeros through destructive interference among stable phase terms and control their degeneracy"
        .normalizedStatement,
       originalPaper "Introduction and Section 2.3, pp. 98-100 and 112-115"
        "explicitly invoke the preceding paper after verifying its assumptions"],
    paperClaim .zeroResult .partitionZeroControl .mainConclusion
      [originalPaper "Section 2.3, pp. 112-115"
        "all zeros lie near coexistence; along two-phase curves they satisfy equal-magnitude and phase equations, have inverse-volume spacing and a density, while multiplicity is controlled near multiple points"],
    paperClaim .singularityBoundaryBridge
      .physicalSingularityBoundaryBridge .intermediate
      [originalPaper "Introduction and Section 2.3"
        "interpret singular limiting behavior at a physical control as a phase boundary"
        .reconstructedStep],
    paperClaim .sharedCorrespondence .sharedBoundaryZeroCorrespondence
      .mainConclusion
      [originalPaper "Introduction and Section 2.3"
        "combine physical coexistence with zero localization to identify phase boundaries with accumulation of finite-volume zeros"
        .reconstructedStep],

    paperClaim .isingSetup .standardIsingSetup .setupPremise
      [originalPaper "Sections 1.2 and 2.4, pp. 102 and 115-117"
        "specialize to the low-temperature ferromagnetic Ising model with plus-minus symmetry"],
    paperClaim .isingCalculation .standardIsingCalculation .intermediate
      [originalPaper "Section 2.4, pp. 115-117"
        "insert Ising metastable weights into the two-phase zero equations and use symmetry"
        .reconstructedStep],
    paperClaim .isingResult .standardIsingCircleAndDensity .mainConclusion
      [originalPaper "Section 2.4, pp. 115-117"
        "recover unit-circle location and derive the nonuniform density and inverse-volume spacing of zeros"],

    paperClaim .perturbedSetup .perturbedIsingSetup .setupPremise
      [originalPaper "Sections 1.2 and 2.4"
        "allow finite-range perturbations of the Ising interaction satisfying Assumption C"],
    paperClaim .perturbedCalculation .perturbedIsingCalculation .intermediate
      [originalPaper "Section 2.4, pp. 117-118"
        "apply the general two-phase equations and separately test whether plus-minus symmetry survives"
        .reconstructedStep],
    paperClaim .perturbedResult .perturbedIsingLocalization .mainConclusion
      [originalPaper "Section 2.4, pp. 117-118"
        "retain near-coexistence zero control generally, but exact circle location only under the relevant symmetry"],
    paperClaim .blumeSetup .blumeCapelSetup .setupPremise
      [originalPaper "Sections 1.2 and 2.4, pp. 103 and 118-120"
        "select the low-temperature Blume-Capel model near its three-phase point"],
    paperClaim .blumeCalculation .blumeCapelCalculation .intermediate
      [originalPaper "Section 2.4, pp. 118-120"
        "evaluate the competing three metastable weights and two-phase branches"
        .reconstructedStep],
    paperClaim .blumeResult .blumeCapelZeroCurves .mainConclusion
      [originalPaper "Section 2.4, pp. 118-120"
        "zeros concentrate on two curves meeting at bifurcation points, with stable-phase-count multiplicity control"],

    paperClaim .scopeAssessment .scopeAssessment .setupPremise
      [originalPaper "Introduction, Assumption C, and discussion after Theorem B"
        "record low-temperature, periodic-boundary, symmetry, and multiple-point precision restrictions"],
    paperClaim .scopeResult .scopeConclusion .mainConclusion
      [originalPaper "Sections 2.2-2.4"
        "do not upgrade the result to all temperatures, unconditional circle location, or exponential precision at multiple points"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateModelSetup, premises := [], conclusion := .modelSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateAssumptionC, premises := [],
      conclusion := .assumptionC, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyContourCalculation, premises := [],
      conclusion := .contourCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveContourResult,
      premises := [.assumptionC, .contourCalculation],
      conclusion := .contourResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyClusterCalculation, premises := [],
      conclusion := .clusterCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveClusterResult,
      premises := [.assumptionC, .contourResult, .clusterCalculation],
      conclusion := .clusterResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyMetastableCalculation, premises := [],
      conclusion := .metastableCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveMetastableResult,
      premises := [.assumptionC, .clusterResult, .metastableCalculation],
      conclusion := .metastableResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCoexistenceSetup, premises := [],
      conclusion := .coexistenceSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyPhaseInterpretation,
      premises := [],
      conclusion := .phaseInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveCoexistenceResult,
      premises := [.metastableResult, .coexistenceSetup,
        .phaseInterpretation],
      conclusion := .coexistenceResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .supplyTorusCalculation, premises := [],
      conclusion := .torusCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTorusResult,
      premises := [.assumptionC, .metastableResult, .torusCalculation],
      conclusion := .torusResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .importPreviousZeroTheorem,
      premises := [],
      conclusion := .importedZeroTheorem, inference := .transport,
      justification := .importedResult },
    { id := .deriveZeroResult,
      premises := [.coexistenceSetup, .torusResult, .importedZeroTheorem],
      conclusion := .zeroResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplySingularityBoundaryBridge, premises := [],
      conclusion := .singularityBoundaryBridge,
      inference := .introduce, justification := .interpretiveInference },
    { id := .deriveSharedCorrespondence,
      premises := [.torusResult, .coexistenceSetup, .coexistenceResult,
        .zeroResult, .singularityBoundaryBridge],
      conclusion := .sharedCorrespondence,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateIsingSetup, premises := [],
      conclusion := .isingSetup, inference := .reduction,
      justification := .physicalPrinciple },
    { id := .supplyIsingCalculation,
      premises := [],
      conclusion := .isingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveIsingResult,
      premises := [.isingSetup, .zeroResult, .isingCalculation],
      conclusion := .isingResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePerturbedSetup, premises := [],
      conclusion := .perturbedSetup, inference := .reduction,
      justification := .controlledApproximation },
    { id := .supplyPerturbedCalculation,
      premises := [],
      conclusion := .perturbedCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePerturbedResult,
      premises := [.perturbedSetup, .zeroResult, .perturbedCalculation],
      conclusion := .perturbedResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateBlumeSetup, premises := [],
      conclusion := .blumeSetup, inference := .reduction,
      justification := .controlledApproximation },
    { id := .supplyBlumeCalculation,
      premises := [],
      conclusion := .blumeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveBlumeResult,
      premises := [.blumeSetup, .zeroResult, .blumeCalculation],
      conclusion := .blumeResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .deriveScopeResult, premises := [.scopeAssessment],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateModelSetup =>
      [originalPaper "Section 1.2" "state the lattice model class"]
  | .stateAssumptionC =>
      [originalPaper "Assumption C" "state the low-temperature hypotheses"]
  | .supplyContourCalculation =>
      [originalPaper "Section 3.1" "construct contours and compatibility"
        .reconstructedStep]
  | .deriveContourResult =>
      [originalPaper "Proposition 3.3" "obtain the exact contour sum"]
  | .supplyClusterCalculation =>
      [originalPaper "Sections 3.3 and 4.1"
        "perform truncation and cluster expansion" .reconstructedStep]
  | .deriveClusterResult =>
      [originalPaper "Lemmas 3.8-3.10"
        "collect convergence and derivative estimates"]
  | .supplyMetastableCalculation =>
      [originalPaper "Section 4.2"
        "construct metastable free energies" .reconstructedStep]
  | .deriveMetastableResult =>
      [originalPaper "Theorem A" "establish metastable-weight properties"]
  | .stateCoexistenceSetup =>
      [originalPaper "discussion after Theorem A"
        "select distinguishable stable phases"]
  | .supplyPhaseInterpretation =>
      [originalPaper "pp. 109-110"
        "associate stable phases with distinct Gibbs states"]
  | .deriveCoexistenceResult =>
      [originalPaper "pp. 109-110" "identify physical coexistence"]
  | .supplyTorusCalculation =>
      [originalPaper "Sections 4.4 and 5.3"
        "control the periodic phase sum" .reconstructedStep]
  | .deriveTorusResult =>
      [originalPaper "Theorem B" "establish the torus approximation"]
  | .importPreviousZeroTheorem =>
      [precedingPaper "main theorem" "import the zero-location result"
        .normalizedStatement]
  | .deriveZeroResult =>
      [originalPaper "Section 2.3" "apply the preceding theorem"
        .reconstructedStep]
  | .supplySingularityBoundaryBridge =>
      [originalPaper "Introduction and Section 2.3"
        "retain the physical singularity-to-boundary interpretation"]
  | .deriveSharedCorrespondence =>
      [originalPaper "Introduction and Section 2.3"
        "connect coexistence and zero accumulation" .reconstructedStep]
  | .stateIsingSetup =>
      [originalPaper "Sections 1.2 and 2.4" "specialize to Ising"]
  | .supplyIsingCalculation =>
      [originalPaper "Section 2.4" "evaluate the Ising zero equations"
        .reconstructedStep]
  | .deriveIsingResult =>
      [originalPaper "Section 2.4" "record circle and density results"]
  | .statePerturbedSetup =>
      [originalPaper "Sections 1.2 and 2.4" "specialize to perturbed Ising"]
  | .supplyPerturbedCalculation =>
      [originalPaper "Section 2.4" "evaluate perturbed two-phase equations"
        .reconstructedStep]
  | .derivePerturbedResult =>
      [originalPaper "Section 2.4" "separate localization from symmetry"]
  | .stateBlumeSetup =>
      [originalPaper "Sections 1.2 and 2.4" "specialize to Blume-Capel"]
  | .supplyBlumeCalculation =>
      [originalPaper "Section 2.4" "evaluate three competing phases"
        .reconstructedStep]
  | .deriveBlumeResult =>
      [originalPaper "Section 2.4" "obtain two zero curves"]
  | .stateScopeAssessment =>
      [originalPaper "Sections 2.2-2.4" "state limitations"]
  | .deriveScopeResult =>
      [originalPaper "discussion after Theorem B"
        "retain temperature, symmetry, and precision restrictions"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def assumptionsAndContoursRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .assumptionsAndContours,
    kind := .lowTemperaturePirogovSinaiSetup,
    dependsOn := [],
    steps := [.stateModelSetup, .stateAssumptionC,
      .supplyContourCalculation, .deriveContourResult],
    outputs := [.modelSetup, .assumptionC, .contourResult] }

def clusterExpansionAndMetastabilityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .clusterExpansionAndMetastability,
    kind := .clusterExpansionToMetastableWeights,
    dependsOn := [.assumptionsAndContours],
    steps := [.supplyClusterCalculation, .deriveClusterResult,
      .supplyMetastableCalculation, .deriveMetastableResult],
    outputs := [.clusterResult, .metastableResult] }

def physicalCoexistenceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .physicalCoexistence,
    kind := .distinguishableGibbsPhases,
    dependsOn := [.clusterExpansionAndMetastability],
    steps := [.stateCoexistenceSetup, .supplyPhaseInterpretation,
      .deriveCoexistenceResult],
    outputs := [.coexistenceSetup, .coexistenceResult] }

def periodicTorusPhaseSumRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .periodicTorusPhaseSum,
    kind := .finiteVolumePhaseSum,
    dependsOn := [.clusterExpansionAndMetastability],
    steps := [.supplyTorusCalculation, .deriveTorusResult],
    outputs := [.torusResult] }

def zeroLocationAndPhaseBoundaryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .zeroLocationAndPhaseBoundary,
    kind := .importedZeroLocationApplication,
    dependsOn := [.physicalCoexistence, .periodicTorusPhaseSum],
    steps := [.importPreviousZeroTheorem, .deriveZeroResult,
      .supplySingularityBoundaryBridge, .deriveSharedCorrespondence],
    outputs := [.importedZeroTheorem, .zeroResult, .sharedCorrespondence] }

def standardIsingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .standardIsing,
    kind := .symmetricIsingApplication,
    dependsOn := [.zeroLocationAndPhaseBoundary],
    steps := [.stateIsingSetup, .supplyIsingCalculation,
      .deriveIsingResult],
    outputs := [.isingResult] }

def perturbedIsingAndBlumeCapelRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .perturbedIsingAndBlumeCapel,
    kind := .perturbedAndMultiplePhaseApplications,
    dependsOn := [.zeroLocationAndPhaseBoundary],
    steps := [.statePerturbedSetup, .supplyPerturbedCalculation,
      .derivePerturbedResult, .stateBlumeSetup,
      .supplyBlumeCalculation, .deriveBlumeResult],
    outputs := [.perturbedResult, .blumeResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .limitationsAndPrecision,
    dependsOn := [],
    steps := [.stateScopeAssessment, .deriveScopeResult],
    outputs := [.scopeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [assumptionsAndContoursRoute, clusterExpansionAndMetastabilityRoute,
    physicalCoexistenceRoute, periodicTorusPhaseSumRoute,
    zeroLocationAndPhaseBoundaryRoute, standardIsingRoute,
    perturbedIsingAndBlumeCapelRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "BBCKK's Pirogov-Sinai route from metastable phase sums to partition-function zeros"
    sources :=
      [originalPaper "complete original paper"
        "author TeX and stable arXiv PDF" .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .zeroResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by rfl
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    assumptionsAndContoursRoute.dependsOn = [] /\
      clusterExpansionAndMetastabilityRoute.dependsOn =
        [.assumptionsAndContours] /\
      physicalCoexistenceRoute.dependsOn =
        [.clusterExpansionAndMetastability] /\
      periodicTorusPhaseSumRoute.dependsOn =
        [.clusterExpansionAndMetastability] /\
      zeroLocationAndPhaseBoundaryRoute.dependsOn =
        [.physicalCoexistence, .periodicTorusPhaseSum] /\
      standardIsingRoute.dependsOn =
        [.zeroLocationAndPhaseBoundary] /\
      perturbedIsingAndBlumeCapelRoute.dependsOn =
        [.zeroLocationAndPhaseBoundary] /\
      scopeRoute.dependsOn = [] := by
  native_decide

theorem construction_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateAssumptionC = some ([], .assumptionC) /\
      argument.stepRule? .supplyContourCalculation =
        some ([], .contourCalculation) /\
      argument.stepRule? .supplyClusterCalculation =
        some ([], .clusterCalculation) /\
      argument.stepRule? .supplyMetastableCalculation =
        some ([], .metastableCalculation) /\
      argument.stepRule? .stateCoexistenceSetup =
        some ([], .coexistenceSetup) /\
      argument.stepRule? .supplyPhaseInterpretation =
        some ([], .phaseInterpretation) /\
      argument.stepRule? .supplyTorusCalculation =
        some ([], .torusCalculation) /\
      argument.stepRule? .importPreviousZeroTheorem =
        some ([], .importedZeroTheorem) /\
      argument.stepRule? .supplySingularityBoundaryBridge =
        some ([], .singularityBoundaryBridge) := by
  native_decide

theorem application_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateIsingSetup = some ([], .isingSetup) /\
      argument.stepRule? .supplyIsingCalculation =
        some ([], .isingCalculation) /\
      argument.stepRule? .statePerturbedSetup =
        some ([], .perturbedSetup) /\
      argument.stepRule? .supplyPerturbedCalculation =
        some ([], .perturbedCalculation) /\
      argument.stepRule? .stateBlumeSetup = some ([], .blumeSetup) /\
      argument.stepRule? .supplyBlumeCalculation =
        some ([], .blumeCalculation) := by
  native_decide

theorem core_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveContourResult =
        some ([.assumptionC, .contourCalculation], .contourResult) /\
      argument.stepRule? .deriveClusterResult =
        some ([.assumptionC, .contourResult, .clusterCalculation],
          .clusterResult) /\
      argument.stepRule? .deriveMetastableResult =
        some ([.assumptionC, .clusterResult, .metastableCalculation],
          .metastableResult) /\
      argument.stepRule? .deriveCoexistenceResult =
        some ([.metastableResult, .coexistenceSetup,
          .phaseInterpretation], .coexistenceResult) /\
      argument.stepRule? .deriveTorusResult =
        some ([.assumptionC, .metastableResult, .torusCalculation],
          .torusResult) := by
  native_decide

theorem zero_and_application_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveZeroResult =
        some ([.coexistenceSetup, .torusResult, .importedZeroTheorem],
          .zeroResult) /\
      argument.stepRule? .deriveSharedCorrespondence =
        some ([.torusResult, .coexistenceSetup, .coexistenceResult,
          .zeroResult, .singularityBoundaryBridge],
          .sharedCorrespondence) /\
      argument.stepRule? .deriveIsingResult =
        some ([.isingSetup, .zeroResult, .isingCalculation],
          .isingResult) /\
      argument.stepRule? .derivePerturbedResult =
        some ([.perturbedSetup, .zeroResult, .perturbedCalculation],
          .perturbedResult) /\
      argument.stepRule? .deriveBlumeResult =
        some ([.blumeSetup, .zeroResult, .blumeCalculation],
          .blumeResult) /\
      argument.stepRule? .deriveScopeResult =
        some ([.scopeAssessment], .scopeResult) := by
  native_decide

theorem dependent_routes_consume_checked_outputs :
    argument.ClaimReliesOnStep .clusterResult .deriveContourResult /\
      argument.ClaimReliesOnStep
        .metastableResult .deriveClusterResult /\
      argument.ClaimReliesOnStep
        .coexistenceResult .deriveMetastableResult /\
      argument.ClaimReliesOnStep .torusResult .deriveMetastableResult /\
      argument.ClaimReliesOnStep .zeroResult .deriveTorusResult /\
      argument.ClaimReliesOnStep
        .sharedCorrespondence .deriveCoexistenceResult /\
      argument.ClaimReliesOnStep .isingResult .deriveZeroResult /\
      argument.ClaimReliesOnStep .perturbedResult .deriveZeroResult /\
      argument.ClaimReliesOnStep .blumeResult .deriveZeroResult := by
  native_decide

theorem scope_route_is_independent_of_zero_control :
    scopeRoute.dependsOn = [] /\
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  native_decide

theorem zero_control_retains_imported_previous_zero_theorem :
    argument.claimDependsOnJustification
      .zeroResult .importedResult = true := by
  rfl

theorem metastable_result_retains_low_temperature_control :
    argument.claimDependsOnJustification
      .metastableResult .controlledApproximation = true := by
  rfl

theorem coexistence_result_retains_physical_interpretation :
    argument.claimDependsOnJustification
      .coexistenceResult .interpretiveInference = true := by
  rfl

theorem scope_result_retains_open_precision_and_temperature_limits :
    argument.claimDependsOnJustification
      .scopeResult .openObligation = true := by
  rfl

end PhysicsLogic.Papers.BiskupBorgsChayesKotecky2004
