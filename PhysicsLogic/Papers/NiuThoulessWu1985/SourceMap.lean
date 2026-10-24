import PhysicsLogic.Logic.Route

/-!
# Niu-Thouless-Wu 1985 Source Map

Auxiliary provenance, route order, and epistemic status for
`PhysicsLogic.Papers.NiuThoulessWu1985`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.NiuThoulessWu1985

open PhysicsLogic.Logic

inductive Atom where
  | twistedBoundarySetup
  | KuboTwistCalculation
  | KuboFormulaPackage
  | KuboTwistResult
  | thermodynamicAveragingSetup
  | boundaryInsensitivityCalculation
  | averagingFormulaPackage
  | thermodynamicAveragingResult
  | integerQuantizationSetup
  | integerTopologicalCalculation
  | integerFormulaPackage
  | integerQuantizedBulkHallResult
  | deformationStabilitySetup
  | deformationStabilityCalculation
  | deformationStabilityResult
  | fractionalDegenerateSetup
  | fractionalDegenerateCalculation
  | fractionalFormulaPackage
  | conditionalFractionalTopologicalResult
  | parentStateSetup
  | parentStateCalculation
  | parentStateFormulaPackage
  | parentStateNonrigorousStatus
  | parentStateScenarioAssessment
  | bulkTransportScopeCalculation
  | bulkTransportScopeResult
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | twistedBoundarySetup
  | KuboTwistCalculation
  | KuboFormula
  | KuboTwistResult
  | thermodynamicAveragingSetup
  | boundaryInsensitivityCalculation
  | averagingFormula
  | thermodynamicAveragingResult
  | integerQuantizationSetup
  | integerTopologicalCalculation
  | integerFormula
  | integerQuantizedBulkHallResult
  | deformationStabilitySetup
  | deformationStabilityCalculation
  | deformationStabilityResult
  | fractionalDegenerateSetup
  | fractionalDegenerateCalculation
  | fractionalFormula
  | conditionalFractionalTopologicalResult
  | parentStateSetup
  | parentStateCalculation
  | parentStateFormula
  | parentStateNonrigorousStatus
  | parentStateScenarioAssessment
  | bulkTransportScopeCalculation
  | bulkTransportScopeResult
  | completeScopedResult
deriving DecidableEq, Repr

inductive StepId where
  | stateTwistedBoundarySetup
  | calculateKuboTwistResponse
  | retainKuboFormula
  | deriveKuboTwistResult
  | stateThermodynamicAveragingSetup
  | calculateBoundaryInsensitivity
  | retainAveragingFormula
  | deriveThermodynamicAveragingResult
  | stateIntegerQuantizationSetup
  | calculateIntegerTopology
  | retainIntegerFormula
  | deriveIntegerQuantizedBulkHallResult
  | stateDeformationStabilitySetup
  | calculateDeformationStability
  | deriveDeformationStabilityResult
  | stateFractionalDegenerateSetup
  | calculateDegenerateChernAverage
  | retainFractionalFormula
  | deriveConditionalFractionalTopologicalResult
  | stateParentStateSetup
  | calculateParentStateScenario
  | retainParentStateFormula
  | recordParentStateNonrigorousStatus
  | deriveParentStateScenarioAssessment
  | calculateBulkTransportScope
  | deriveBulkTransportScopeResult
  | assembleCompleteScopedResult
deriving DecidableEq, Repr

inductive RouteId where
  | twistedBoundaryKubo
  | thermodynamicAveraging
  | integerQuantization
  | deformationStability
  | fractionalDegenerateGroundSpace
  | parentStateScenario
  | bulkTransportScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | manyBodyTwistDerivativeResponse
  | boundaryConditionInsensitivity
  | nondegenerateChernQuantization
  | gapPreservingTopologicalStability
  | degenerateGroundSpaceAverage
  | nonrigorousFractionalParentConstruction
  | transportAndEdgeQualification
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "Q. Niu, D. J. Thouless, and Y.-S. Wu, Quantized Hall conductance as a topological invariant, Physical Review B 31 (1985), 3372-3377"
    locator := locator ++ ": " ++ description
    relation := relation }

def journalPage
    (page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal p. " ++ page) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .twistedBoundarySetup .twistedBoundarySetup .setupPremise
      [journalPage "3372-3374"
        "select an interacting, possibly disordered two-dimensional many-body system, bulk geometry, gauge-covariant twists, a nondegenerate ground state, and a finite gap for every twist"],
    paperClaim .KuboTwistCalculation .KuboTwistCalculation .intermediate
      [journalPage "3373-3374, eqs. (2.1)-(2.8)"
        "identify the complete many-body eigenbasis and operator actions under the boundary-phase unitary, then reduce the convergent Kubo sum to actual ground-state derivatives"
        .reconstructedStep],
    paperClaim .KuboFormula .KuboFormulaPackage .intermediate
      [journalPage "3373-3374, eqs. (2.1), (2.6), and (2.8)"
        "derive the transformed Kubo and fixed-twist prefactors from the original spectral expression and the exact state-derivative reduction"],
    paperClaim .KuboTwistResult .KuboTwistResult .mainConclusion
      [journalPage "3374"
        "express the fixed-boundary bulk Hall response as twist-space curvature"],

    paperClaim .thermodynamicAveragingSetup
      .thermodynamicAveragingSetup .setupPremise
      [journalPage "3373-3374, 3377"
        "assume no long-range ground-state correlations and take the bulk thermodynamic limit"],
    paperClaim .boundaryInsensitivityCalculation
      .boundaryInsensitivityCalculation .intermediate
      [journalPage "3374, 3377 and Appendix"
        "control boundary-condition sensitivity and replace the fixed-twist response by its twist average"
        .reconstructedStep],
    paperClaim .averagingFormula .averagingFormulaPackage .intermediate
      [journalPage "3374, eq. (2.9)"
        "retain the two 0-to-2pi twist ranges, fixed-response equality to the actual average, integrability, and the reversed derivative bracket in the normalized torus integral"],
    paperClaim .thermodynamicAveragingResult
      .thermodynamicAveragingResult .mainConclusion
      [journalPage "3374, eq. (2.9)"
        "identify the bulk Hall response with the twist-averaged curvature integral in the limit"],

    paperClaim .integerQuantizationSetup .integerQuantizationSetup
      .setupPremise
      [journalPage "3374"
        "use uniqueness and gap protection so the ground state returns up to phase around the twist torus"],
    paperClaim .integerTopologicalCalculation
      .integerTopologicalCalculation .intermediate
      [journalPage "3374"
        "identify the integral with the first Chern class and normalize it by the conductance unit"
        .reconstructedStep],
    paperClaim .integerFormula .integerFormulaPackage .intermediate
      [journalPage "3374, after eq. (2.9)"
        "retain e-squared-over-h and the integer first-Chern normalization as selected values"],
    paperClaim .integerQuantizedBulkHallResult
      .integerQuantizedBulkHallResult .mainConclusion
      [journalPage "3372, 3374"
        "a nondegenerate many-body ground state separated by a finite gap gives integer-quantized bulk Hall conductance"],

    paperClaim .deformationStabilitySetup .deformationStabilitySetup
      .setupPremise
      [journalPage "3372, 3374"
        "vary magnetic, substrate, disorder, or interaction data while retaining the finite gap"],
    paperClaim .deformationStabilityCalculation
      .deformationStabilityCalculation .intermediate
      [journalPage "3372, 3374"
        "use topological invariance to retain the Chern value along a gap-preserving variation"
        .reconstructedStep],
    paperClaim .deformationStabilityResult .deformationStabilityResult
      .mainConclusion
      [journalPage "3372, 3374"
        "the integer Hall value is stable while the gap stays open, independently of which listed mechanism generated it"],

    paperClaim .fractionalDegenerateSetup .fractionalDegenerateSetup
      .setupPremise
      [journalPage "3372, 3374-3375"
        "select the same interacting twisted-boundary method with a finite gap, short-range correlations, the thermodynamic limit, and a finite macroscopically separated degenerate ground space"],
    paperClaim .fractionalDegenerateCalculation
      .fractionalDegenerateCalculation .intermediate
      [journalPage "3374-3375, eq. (3.1)"
        "continue the boundary-averaging method, sum the curvature integrals over the ground space, and divide the integer topological value by the degeneracy"
        .reconstructedStep],
    paperClaim .fractionalFormula .fractionalFormulaPackage .intermediate
      [journalPage "3374-3375, eq. (3.1)"
        "retain the separate d-fold degenerate curvature sum and its response normalization as selected values"],
    paperClaim .conditionalFractionalTopologicalResult
      .conditionalFractionalTopologicalResult .mainConclusion
      [journalPage "3372, 3374-3375"
        "obtain a conditional fractional topological route requiring degeneracy, discrete symmetry breaking, and an interaction-generated gap"],

    paperClaim .parentStateSetup .parentStateSetup .setupPremise
      [journalPage "3375-3376"
        "construct fractional-filling parent states in distinct magnetic-translation sectors"],
    paperClaim .parentStateCalculation .parentStateCalculation .intermediate
      [journalPage "3375-3376, eqs. (3.2)-(3.10)"
        "propose adiabatic interaction switching and count the resulting ground-state sectors"
        .reconstructedStep],
    paperClaim .parentStateFormula .parentStateFormulaPackage .intermediate
      [journalPage "3375, eqs. (3.11)-(3.12)"
        "retain the parent-state identification d equals p, the extended-zone Chern integral, and the c-over-p response"],
    paperClaim .parentStateNonrigorousStatus
      .parentStateNonrigorousStatus .evidence
      [journalPage "3376"
        "the authors explicitly say they do not mean to give a rigorous proof and leave geometry and even-denominator questions open"],
    paperClaim .parentStateScenarioAssessment
      .parentStateScenarioAssessment .mainConclusion
      [journalPage "3375-3376"
        "retain parent-state degeneracy and symmetry breaking as a nonrigorous scenario rather than an established derivation"],

    paperClaim .bulkTransportScopeCalculation
      .bulkTransportScopeCalculation .intermediate
      [journalPage "3373, 3376-3377"
        "relate the averaged response to transported charge, compare with Laughlin's approximation, exclude edge currents, and state mobility-gap scope"
        .reconstructedStep],
    paperClaim .bulkTransportScopeResult .bulkTransportScopeResult
      .mainConclusion
      [journalPage "3373, 3376-3377"
        "preserve the bulk-only, transport, approximation, and mobility-gap qualifications"],
    paperClaim .completeScopedResult .completeScopedResult .mainConclusion
      [journalPage "3372-3377"
        "collect the integer theorem, conditional fractional extension, parent-state status, and bulk scope"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateTwistedBoundarySetup, premises := [],
      conclusion := .twistedBoundarySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateKuboTwistResponse, premises := [],
      conclusion := .KuboTwistCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainKuboFormula,
      premises := [.twistedBoundarySetup, .KuboTwistCalculation],
      conclusion := .KuboFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveKuboTwistResult,
      premises := [.twistedBoundarySetup, .KuboTwistCalculation,
        .KuboFormula],
      conclusion := .KuboTwistResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateThermodynamicAveragingSetup,
      premises := [],
      conclusion := .thermodynamicAveragingSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateBoundaryInsensitivity, premises := [],
      conclusion := .boundaryInsensitivityCalculation,
      inference := .transport, justification := .importedResult },
    { id := .retainAveragingFormula,
      premises := [.KuboTwistResult, .thermodynamicAveragingSetup,
        .boundaryInsensitivityCalculation],
      conclusion := .averagingFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveThermodynamicAveragingResult,
      premises :=
        [.KuboTwistResult, .thermodynamicAveragingSetup,
          .boundaryInsensitivityCalculation, .averagingFormula],
      conclusion := .thermodynamicAveragingResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateIntegerQuantizationSetup,
      premises := [],
      conclusion := .integerQuantizationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateIntegerTopology, premises := [],
      conclusion := .integerTopologicalCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .retainIntegerFormula,
      premises := [.thermodynamicAveragingResult,
        .integerQuantizationSetup, .integerTopologicalCalculation],
      conclusion := .integerFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveIntegerQuantizedBulkHallResult,
      premises :=
        [.thermodynamicAveragingResult, .integerQuantizationSetup,
          .integerTopologicalCalculation, .integerFormula],
      conclusion := .integerQuantizedBulkHallResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateDeformationStabilitySetup,
      premises := [],
      conclusion := .deformationStabilitySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateDeformationStability, premises := [],
      conclusion := .deformationStabilityCalculation,
      inference := .deformation, justification := .deformationArgument },
    { id := .deriveDeformationStabilityResult,
      premises :=
        [.integerQuantizedBulkHallResult, .deformationStabilitySetup,
          .deformationStabilityCalculation],
      conclusion := .deformationStabilityResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateFractionalDegenerateSetup,
      premises := [],
      conclusion := .fractionalDegenerateSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateDegenerateChernAverage, premises := [],
      conclusion := .fractionalDegenerateCalculation,
      inference := .computation, justification := .controlledApproximation },
    { id := .retainFractionalFormula,
      premises := [.fractionalDegenerateSetup,
        .fractionalDegenerateCalculation],
      conclusion := .fractionalFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveConditionalFractionalTopologicalResult,
      premises :=
        [.fractionalDegenerateSetup, .fractionalDegenerateCalculation,
          .fractionalFormula],
      conclusion := .conditionalFractionalTopologicalResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateParentStateSetup,
      premises := [],
      conclusion := .parentStateSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateParentStateScenario, premises := [],
      conclusion := .parentStateCalculation, inference := .computation,
      justification := .authorExpectation },
    { id := .retainParentStateFormula,
      premises := [.conditionalFractionalTopologicalResult,
        .parentStateSetup, .parentStateCalculation],
      conclusion := .parentStateFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .recordParentStateNonrigorousStatus, premises := [],
      conclusion := .parentStateNonrigorousStatus,
      inference := .evidentialSupport, justification := .authorExpectation },
    { id := .deriveParentStateScenarioAssessment,
      premises :=
        [.conditionalFractionalTopologicalResult, .parentStateSetup,
          .parentStateCalculation,
          .parentStateFormula, .parentStateNonrigorousStatus],
      conclusion := .parentStateScenarioAssessment,
      inference := .logicalComposition, justification := .openObligation },

    { id := .calculateBulkTransportScope, premises := [],
      conclusion := .bulkTransportScopeCalculation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveBulkTransportScopeResult,
      premises :=
        [.integerQuantizedBulkHallResult, .bulkTransportScopeCalculation],
      conclusion := .bulkTransportScopeResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .assembleCompleteScopedResult,
      premises :=
        [.KuboTwistResult, .thermodynamicAveragingResult,
          .integerQuantizedBulkHallResult, .deformationStabilityResult,
          .conditionalFractionalTopologicalResult,
          .parentStateScenarioAssessment, .bulkTransportScopeResult],
      conclusion := .completeScopedResult,
      inference := .logicalComposition, justification := .paperDerivation }
  ]

def stepSources : StepId -> List SourceRef
  | .stateTwistedBoundarySetup =>
      [journalPage "3372-3374" "state the many-body twisted-boundary setup"]
  | .calculateKuboTwistResponse =>
      [journalPage "3373-3374" "derive equations (2.1)-(2.8)"
        .reconstructedStep]
  | .retainKuboFormula =>
      [journalPage "3373-3374, eqs. (2.1), (2.6), and (2.8)"
        "retain the selected fixed-twist Kubo formula package"]
  | .deriveKuboTwistResult =>
      [journalPage "3374" "obtain the fixed-twist curvature response"]
  | .stateThermodynamicAveragingSetup =>
      [journalPage "3374, 3377" "state correlation and limit assumptions"]
  | .calculateBoundaryInsensitivity =>
      [journalPage "3374, 3377" "justify boundary-phase averaging"
        .reconstructedStep]
  | .retainAveragingFormula =>
      [journalPage "3374, eq. (2.9)"
        "retain the selected thermodynamic twist-average formula package"]
  | .deriveThermodynamicAveragingResult =>
      [journalPage "3374" "obtain equation (2.9)"]
  | .stateIntegerQuantizationSetup =>
      [journalPage "3374" "state the nondegenerate gapped torus setup"]
  | .calculateIntegerTopology =>
      [journalPage "3374" "identify and normalize the first Chern class"
        .reconstructedStep]
  | .retainIntegerFormula =>
      [journalPage "3374, after eq. (2.9)"
        "retain the selected conductance-unit and integer-Chern package"]
  | .deriveIntegerQuantizedBulkHallResult =>
      [journalPage "3372, 3374" "derive integer bulk quantization"]
  | .stateDeformationStabilitySetup =>
      [journalPage "3372, 3374" "state a gap-preserving variation"]
  | .calculateDeformationStability =>
      [journalPage "3374" "transport the invariant along the variation"
        .reconstructedStep]
  | .deriveDeformationStabilityResult =>
      [journalPage "3372, 3374" "state stability and gap mechanisms"]
  | .stateFractionalDegenerateSetup =>
      [journalPage "3374-3375" "state the degenerate ground-space setup"]
  | .calculateDegenerateChernAverage =>
      [journalPage "3374-3375" "continue boundary averaging and calculate equation (3.1)"
        .reconstructedStep]
  | .retainFractionalFormula =>
      [journalPage "3374-3375, eq. (3.1)"
        "retain the selected d-fold degenerate fractional formula package"]
  | .deriveConditionalFractionalTopologicalResult =>
      [journalPage "3372, 3374-3375" "state the conditional fractional route"]
  | .stateParentStateSetup =>
      [journalPage "3375" "construct fractional parent states"]
  | .calculateParentStateScenario =>
      [journalPage "3375-3376" "count magnetic-translation sectors"
        .reconstructedStep]
  | .retainParentStateFormula =>
      [journalPage "3375, eqs. (3.11)-(3.12)"
        "retain the selected extended-zone c-over-p parent-state formula package"]
  | .recordParentStateNonrigorousStatus =>
      [journalPage "3376" "record the authors' nonrigorous qualification"]
  | .deriveParentStateScenarioAssessment =>
      [journalPage "3375-3376" "retain the scenario as unresolved"]
  | .calculateBulkTransportScope =>
      [journalPage "3373, 3376-3377" "analyze transport and edge scope"
        .reconstructedStep]
  | .deriveBulkTransportScopeResult =>
      [journalPage "3373, 3376-3377" "state the qualified bulk conclusion"]
  | .assembleCompleteScopedResult =>
      [journalPage "3372-3377" "collect the scoped paper result"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def twistedBoundaryKuboRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .twistedBoundaryKubo,
    kind := .manyBodyTwistDerivativeResponse,
    dependsOn := [],
    steps :=
      [.stateTwistedBoundarySetup, .calculateKuboTwistResponse,
        .retainKuboFormula, .deriveKuboTwistResult],
    outputs := [.KuboFormula, .KuboTwistResult] }

def thermodynamicAveragingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thermodynamicAveraging,
    kind := .boundaryConditionInsensitivity,
    dependsOn := [.twistedBoundaryKubo],
    steps :=
      [.stateThermodynamicAveragingSetup,
        .calculateBoundaryInsensitivity,
        .retainAveragingFormula, .deriveThermodynamicAveragingResult],
    outputs := [.averagingFormula, .thermodynamicAveragingResult] }

def integerQuantizationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .integerQuantization, kind := .nondegenerateChernQuantization,
    dependsOn := [.thermodynamicAveraging],
    steps :=
      [.stateIntegerQuantizationSetup, .calculateIntegerTopology,
        .retainIntegerFormula, .deriveIntegerQuantizedBulkHallResult],
    outputs := [.integerFormula, .integerQuantizedBulkHallResult] }

def deformationStabilityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .deformationStability,
    kind := .gapPreservingTopologicalStability,
    dependsOn := [.integerQuantization],
    steps :=
      [.stateDeformationStabilitySetup, .calculateDeformationStability,
        .deriveDeformationStabilityResult],
    outputs := [.deformationStabilityResult] }

def fractionalDegenerateRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fractionalDegenerateGroundSpace,
    kind := .degenerateGroundSpaceAverage,
    dependsOn := [],
    steps :=
      [.stateFractionalDegenerateSetup, .calculateDegenerateChernAverage,
        .retainFractionalFormula,
        .deriveConditionalFractionalTopologicalResult],
    outputs := [.fractionalFormula, .conditionalFractionalTopologicalResult] }

def parentStateScenarioRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .parentStateScenario,
    kind := .nonrigorousFractionalParentConstruction,
    dependsOn := [.fractionalDegenerateGroundSpace],
    steps :=
      [.stateParentStateSetup, .calculateParentStateScenario,
        .retainParentStateFormula,
        .recordParentStateNonrigorousStatus,
        .deriveParentStateScenarioAssessment],
    outputs := [.parentStateFormula, .parentStateScenarioAssessment] }

def bulkTransportScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .bulkTransportScope, kind := .transportAndEdgeQualification,
    dependsOn := [.integerQuantization],
    steps :=
      [.calculateBulkTransportScope, .deriveBulkTransportScopeResult],
    outputs := [.bulkTransportScopeResult] }

def completeScopedResultRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn :=
      [.deformationStability, .parentStateScenario, .bulkTransportScope],
    steps := [.assembleCompleteScopedResult],
    outputs := [.completeScopedResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [twistedBoundaryKuboRoute, thermodynamicAveragingRoute,
    integerQuantizationRoute, deformationStabilityRoute,
    fractionalDegenerateRoute, parentStateScenarioRoute,
    bulkTransportScopeRoute, completeScopedResultRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Niu-Thouless-Wu topological Hall argument (1985)"
    sources :=
      [originalPaper "complete original article, journal pp. 3372-3377"
        "primary source" .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .completeScopedResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  decide

theorem argument_auditable : argument.auditable = true := by
  decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  decide

theorem routes_have_exact_predecessor_graph :
    twistedBoundaryKuboRoute.dependsOn = [] ∧
      thermodynamicAveragingRoute.dependsOn =
        [.twistedBoundaryKubo] ∧
      integerQuantizationRoute.dependsOn =
        [.thermodynamicAveraging] ∧
      deformationStabilityRoute.dependsOn =
        [.integerQuantization] ∧
      fractionalDegenerateRoute.dependsOn = [] ∧
      parentStateScenarioRoute.dependsOn =
        [.fractionalDegenerateGroundSpace] ∧
      bulkTransportScopeRoute.dependsOn =
        [.integerQuantization] ∧
      completeScopedResultRoute.dependsOn =
        [.deformationStability, .parentStateScenario,
          .bulkTransportScope] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds twistedBoundaryKuboRoute = [] ∧
      routedArgument.routeDependencyIds thermodynamicAveragingRoute =
        [.twistedBoundaryKubo] ∧
      routedArgument.routeDependencyIds integerQuantizationRoute =
        [.thermodynamicAveraging, .twistedBoundaryKubo] ∧
      routedArgument.routeDependencyIds deformationStabilityRoute =
        [.integerQuantization, .thermodynamicAveraging,
          .twistedBoundaryKubo] ∧
      routedArgument.routeDependencyIds fractionalDegenerateRoute = [] ∧
      routedArgument.routeDependencyIds parentStateScenarioRoute =
        [.fractionalDegenerateGroundSpace] ∧
      routedArgument.routeDependencyIds bulkTransportScopeRoute =
        [.integerQuantization, .thermodynamicAveraging,
          .twistedBoundaryKubo] ∧
      routedArgument.routeDependencyIds completeScopedResultRoute =
        [.deformationStability, .parentStateScenario, .bulkTransportScope,
          .integerQuantization, .fractionalDegenerateGroundSpace,
          .thermodynamicAveraging, .twistedBoundaryKubo] := by
  decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateTwistedBoundarySetup =
        some ([], .twistedBoundarySetup) ∧
      argument.stepRule? .calculateKuboTwistResponse =
        some ([], .KuboTwistCalculation) ∧
      argument.stepRule? .stateThermodynamicAveragingSetup =
        some ([], .thermodynamicAveragingSetup) ∧
      argument.stepRule? .calculateBoundaryInsensitivity =
        some ([], .boundaryInsensitivityCalculation) ∧
      argument.stepRule? .stateIntegerQuantizationSetup =
        some ([], .integerQuantizationSetup) ∧
      argument.stepRule? .calculateIntegerTopology =
        some ([], .integerTopologicalCalculation) := by
  decide

theorem middle_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateDeformationStabilitySetup =
        some ([], .deformationStabilitySetup) ∧
      argument.stepRule? .calculateDeformationStability =
        some ([], .deformationStabilityCalculation) ∧
      argument.stepRule? .stateFractionalDegenerateSetup =
        some ([], .fractionalDegenerateSetup) ∧
      argument.stepRule? .calculateDegenerateChernAverage =
        some ([], .fractionalDegenerateCalculation) := by
  decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateParentStateSetup =
        some ([], .parentStateSetup) ∧
      argument.stepRule? .calculateParentStateScenario =
        some ([], .parentStateCalculation) ∧
      argument.stepRule? .recordParentStateNonrigorousStatus =
        some ([], .parentStateNonrigorousStatus) ∧
      argument.stepRule? .calculateBulkTransportScope =
        some ([], .bulkTransportScopeCalculation) := by
  decide

theorem formula_packages_are_retained_from_exact_stage_inputs :
    argument.stepRule? .retainKuboFormula =
        some ([.twistedBoundarySetup, .KuboTwistCalculation],
          .KuboFormula) /\
      argument.stepRule? .retainAveragingFormula =
        some ([.KuboTwistResult, .thermodynamicAveragingSetup,
          .boundaryInsensitivityCalculation], .averagingFormula) /\
      argument.stepRule? .retainIntegerFormula =
        some ([.thermodynamicAveragingResult, .integerQuantizationSetup,
          .integerTopologicalCalculation], .integerFormula) /\
      argument.stepRule? .retainFractionalFormula =
        some ([.fractionalDegenerateSetup, .fractionalDegenerateCalculation],
          .fractionalFormula) /\
      argument.stepRule? .retainParentStateFormula =
        some ([.conditionalFractionalTopologicalResult, .parentStateSetup,
          .parentStateCalculation], .parentStateFormula) := by
  decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveKuboTwistResult =
        some ([.twistedBoundarySetup, .KuboTwistCalculation,
          .KuboFormula],
          .KuboTwistResult) ∧
      argument.stepRule? .deriveThermodynamicAveragingResult =
        some ([.KuboTwistResult, .thermodynamicAveragingSetup,
          .boundaryInsensitivityCalculation, .averagingFormula],
          .thermodynamicAveragingResult) ∧
      argument.stepRule? .deriveIntegerQuantizedBulkHallResult =
        some ([.thermodynamicAveragingResult, .integerQuantizationSetup,
          .integerTopologicalCalculation, .integerFormula],
          .integerQuantizedBulkHallResult) ∧
      argument.stepRule? .deriveDeformationStabilityResult =
        some ([.integerQuantizedBulkHallResult, .deformationStabilitySetup,
          .deformationStabilityCalculation], .deformationStabilityResult) := by
  decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveConditionalFractionalTopologicalResult =
        some ([.fractionalDegenerateSetup, .fractionalDegenerateCalculation,
          .fractionalFormula],
          .conditionalFractionalTopologicalResult) ∧
      argument.stepRule? .deriveParentStateScenarioAssessment =
        some ([.conditionalFractionalTopologicalResult, .parentStateSetup,
          .parentStateCalculation, .parentStateFormula,
          .parentStateNonrigorousStatus],
          .parentStateScenarioAssessment) ∧
      argument.stepRule? .deriveBulkTransportScopeResult =
        some ([.integerQuantizedBulkHallResult, .bulkTransportScopeCalculation],
          .bulkTransportScopeResult) ∧
      argument.stepRule? .assembleCompleteScopedResult =
        some ([.KuboTwistResult, .thermodynamicAveragingResult,
          .integerQuantizedBulkHallResult, .deformationStabilityResult,
          .conditionalFractionalTopologicalResult,
          .parentStateScenarioAssessment, .bulkTransportScopeResult],
          .completeScopedResult) := by
  decide

theorem averaging_result_retains_imported_boundary_control :
    routedArgument.routeOutputDependsOnJustification
        .thermodynamicAveraging .importedResult = true := by
  decide

theorem fractional_result_retains_controlled_and_interpretive_status :
    routedArgument.routeOutputDependsOnJustification
        .fractionalDegenerateGroundSpace .controlledApproximation = true /\
      routedArgument.routeOutputDependsOnJustification
        .fractionalDegenerateGroundSpace .interpretiveInference = true := by
  decide

theorem fractional_route_does_not_inherit_nondegenerate_integer_route :
    fractionalDegenerateRoute.dependsOn = [] := by
  rfl

theorem parent_state_result_retains_expectational_and_open_status :
    routedArgument.routeOutputDependsOnJustification
        .parentStateScenario .authorExpectation = true /\
      routedArgument.routeOutputDependsOnJustification
        .parentStateScenario .openObligation = true := by
  decide

theorem integer_result_depends_on_Kubo_and_averaging_routes :
    argument.ClaimReliesOnStep
        .integerQuantizedBulkHallResult .deriveKuboTwistResult /\
      argument.ClaimReliesOnStep
        .integerQuantizedBulkHallResult .deriveThermodynamicAveragingResult := by
  decide

theorem complete_result_retains_fractional_open_scope :
    routedArgument.routeOutputDependsOnJustification
        .completeScopedResult .openObligation = true := by
  decide

theorem complete_result_depends_on_every_scoped_branch :
    argument.ClaimReliesOnStep
        .completeScopedResult .deriveKuboTwistResult /\
      argument.ClaimReliesOnStep
        .completeScopedResult .deriveThermodynamicAveragingResult /\
      argument.ClaimReliesOnStep
        .completeScopedResult .deriveIntegerQuantizedBulkHallResult /\
      argument.ClaimReliesOnStep
        .completeScopedResult .deriveDeformationStabilityResult /\
      argument.ClaimReliesOnStep
        .completeScopedResult
          .deriveConditionalFractionalTopologicalResult /\
      argument.ClaimReliesOnStep
        .completeScopedResult .deriveParentStateScenarioAssessment /\
      argument.ClaimReliesOnStep
        .completeScopedResult .deriveBulkTransportScopeResult := by
  decide

end PhysicsLogic.Papers.NiuThoulessWu1985
