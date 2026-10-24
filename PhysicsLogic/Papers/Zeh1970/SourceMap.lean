import PhysicsLogic.Logic.Route

/-!
# Zeh 1970 Source Map

This auxiliary module records primary-source provenance, paper order, and
epistemic status. The proposition-valued physics is in
`PhysicsLogic.Papers.Zeh1970`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Zeh1970

open PhysicsLogic.Logic

inductive Atom where
  | linearMeasurementSetup
  | linearMeasurementCalculation
  | coherentPointerSuperposition
  | densityMatrixSetup
  | densityMatrixCalculation
  | diagonalMatrixWithoutOutcome
  | universalCorrelationSetup
  | universalCorrelationCalculation
  | environmentallyCorrelatedUniverse
  | branchDecouplingSetup
  | branchDecouplingCalculation
  | operationalCoherenceSuppression
  | relativeRecordSetup
  | relativeRecordCalculation
  | relativeRecordsWithoutCollapse
  | eprBranchSetup
  | eprBranchCalculation
  | branchRelativeEprRecords
  | environmentalSuperselectionSetup
  | environmentalSuperselectionCalculation
  | observationalSuperselectionWithoutWorldAsymmetry
  | scopeAssessment
  | qualifiedInterpretiveScope
deriving DecidableEq, Repr

inductive ClaimId where
  | linearSetup
  | linearCalculation
  | linearResult
  | densitySetup
  | densityCalculation
  | densityResult
  | correlationSetup
  | correlationCalculation
  | correlationResult
  | decouplingSetup
  | decouplingCalculation
  | decouplingResult
  | relativeSetup
  | relativeCalculation
  | relativeResult
  | eprSetup
  | eprCalculation
  | eprResult
  | superselectionSetup
  | superselectionCalculation
  | superselectionResult
  | scopeAssessment
  | scopeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateLinearSetup
  | supplyLinearCalculation
  | derivePointerSuperposition
  | stateDensitySetup
  | supplyDensityCalculation
  | rejectDensityOutcomeInference
  | stateCorrelationSetup
  | supplyCorrelationCalculation
  | deriveUniversalCorrelation
  | stateDecouplingSetup
  | supplyDecouplingCalculation
  | deriveOperationalSuppression
  | stateRelativeSetup
  | supplyRelativeCalculation
  | deriveRelativeRecords
  | stateEprSetup
  | supplyEprCalculation
  | deriveBranchRelativeEpr
  | stateSuperselectionSetup
  | supplySuperselectionCalculation
  | deriveEnvironmentalSuperselection
  | stateScopeAssessment
  | retainQualifiedScope
deriving DecidableEq, Repr

inductive RouteId where
  | linearMeasurement
  | densityMatrixCritique
  | universalCorrelation
  | branchDecoupling
  | relativeRecords
  | eprApplication
  | environmentalSuperselection
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | linearMeasurementEvolution
  | densityMatrixCircularityCritique
  | universalEnvironmentalCorrelation
  | dynamicalBranchDecoupling
  | relativeStateRecordInterpretation
  | eprBranchApplication
  | environmentInducedSuperselection
  | interpretiveLimitations
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "H. D. Zeh, On the Interpretation of Measurement in Quantum Theory, Foundations of Physics 1, 69-76 (1970)"
    locator :=
      "Foundations of Physics p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .linearSetup .linearMeasurementSetup .setupPremise
      [originalPaper 70
        "equations (1)-(2), select the von Neumann interaction, measured basis, and corresponding pointer sectors"],
    paperClaim .linearCalculation .linearMeasurementCalculation .intermediate
      [originalPaper 70
        "equations (2)-(3), retain U_(alpha n)^(beta m) = delta_(n m) u_(alpha beta)^n and the coefficientwise c_n u_(alpha beta)^n correlated-state sum while linearity maps a general superposition to distinct pointer positions"
        .reconstructedStep],
    paperClaim .linearResult .coherentPointerSuperposition .mainConclusion
      [originalPaper 70
        "retain equations (2)-(3) together with the final total-state superposition of pointer positions rather than one selected pointer state"],

    paperClaim .densitySetup .densityMatrixSetup .setupPremise
      [originalPaper 71
        "equations (4)-(6), microscopic uncertainty in the apparatus and phase averaging are introduced"],
    paperClaim .densityCalculation .densityMatrixCalculation .intermediate
      [originalPaper 71
        "equation (7) gives a pointer-sector diagonal density matrix"
        .reconstructedStep,
       originalPaper 72
        "equation (8) gives w_n = tr(P_n rho) only after assuming the measurement postulate; equal x-spin and y-spin ensembles have distinct real versus imaginary projectors but both give rho = I/2"
        .reconstructedStep],
    paperClaim .densityResult .diagonalMatrixWithoutOutcome .mainConclusion
      [originalPaper 71
        "the density-matrix result cannot establish that microscopic apparatus uncertainty selected the outcome",
       originalPaper 72
        "the preparation ensemble cannot be reconstructed from the density matrix, and the density trace rule cannot independently derive its assumed measurement postulate"],

    paperClaim .correlationSetup .universalCorrelationSetup .setupPremise
      [originalPaper 73
        "macroscopic systems have extremely dense spectra and weak external interactions are effective on microscopic states"],
    paperClaim .correlationCalculation .universalCorrelationCalculation
      .intermediate
      [originalPaper 73
        "the printed rotator spacing 10^(-42) eV and dipole interaction 10^(-7)(cm/R)^3 eV give interaction/spacing = 10^35 at R = 1 cm"
        .reconstructedStep],
    paperClaim .correlationResult .environmentallyCorrelatedUniverse
      .mainConclusion
      [originalPaper 73
        "macroscopic subsystems have no independent microscopic state and only the universe as a whole can be treated as closed"],

    paperClaim .decouplingSetup .branchDecouplingSetup .setupPremise
      [originalPaper 73
        "equation (9), macroscopically distinct alternatives correlate with different environment states"],
    paperClaim .decouplingCalculation .branchDecouplingCalculation
      .intermediate
      [originalPaper 73
        "the intercomponent Hamiltonian matrix element decreases while both global branches remain; sugar tunneling exceeds the age of the universe while ammonia tunnels rapidly"
        .reconstructedStep],
    paperClaim .decouplingResult .operationalCoherenceSuppression
      .mainConclusion
      [originalPaper 73
        "the components behave practically independently after preparation",
       originalPaper 74
        "different pointer branches become completely decoupled and cannot communicate"],

    paperClaim .relativeSetup .relativeRecordSetup .setupPremise
      [originalPaper 74
        "each pointer component correlates with different retinal images, brain events, and observer reactions"],
    paperClaim .relativeCalculation .relativeRecordCalculation
      .intermediate
      [originalPaper 74
        "the retained components are interpreted through relative states and branch-relative observer records"
        .normalizedStatement],
    paperClaim .relativeResult .relativeRecordsWithoutCollapse .mainConclusion
      [originalPaper 74
        "omitting an unobservable component is pragmatic while the universal state retains it; literal deletion is not required"
        .normalizedStatement],

    paperClaim .eprSetup .eprBranchSetup .setupPremise
      [originalPaper 75
        "equation (10), the spin-singlet measurement is represented by two correlated observer branches"],
    paperClaim .eprCalculation .eprBranchCalculation .intermediate
      [originalPaper 75
        "equation (10) retains both (+,-) and (-,+) spin-record branches without a superluminal message"
        .reconstructedStep],
    paperClaim .eprResult .branchRelativeEprRecords .mainConclusion
      [originalPaper 75
        "each component contains the corresponding anticorrelated records and the components do not communicate"
        .normalizedStatement],

    paperClaim .superselectionSetup .environmentalSuperselectionSetup
      .setupPremise
      [originalPaper 75
        "charge sectors interact differently with the environment and invariant universal wave functions can be constructed"],
    paperClaim .superselectionCalculation
      .environmentalSuperselectionCalculation .intermediate
      [originalPaper 75
        "different environmental correlations make charge-sector superpositions observationally unstable"
        .reconstructedStep],
    paperClaim .superselectionResult
      .observationalSuperselectionWithoutWorldAsymmetry .mainConclusion
      [originalPaper 75
        "an asymmetric observed component and its symmetry-related component can sum to a symmetry-invariant universal state"
        .normalizedStatement],

    paperClaim .scopeAssessment .scopeAssessment .intermediate
      [originalPaper 69
        "the abstract rejects derivations of measurement from thermodynamic statistics",
       originalPaper 75
        "the objective wave-function interpretation is asserted compatible with probability while inverse branching cannot be estimated"],
    paperClaim .scopeResult .qualifiedInterpretiveScope .interpretation
      [originalPaper 75
        "probability compatibility is interpretive and no probability for accidental inverse branching is supplied"
        .normalizedStatement]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateLinearSetup, premises := [], conclusion := .linearSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyLinearCalculation, premises := [],
      conclusion := .linearCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePointerSuperposition,
      premises := [.linearSetup, .linearCalculation],
      conclusion := .linearResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateDensitySetup, premises := [.linearResult],
      conclusion := .densitySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyDensityCalculation, premises := [],
      conclusion := .densityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .rejectDensityOutcomeInference,
      premises := [.densitySetup, .densityCalculation],
      conclusion := .densityResult, inference := .obstruction,
      justification := .logicalRule },

    { id := .stateCorrelationSetup, premises := [],
      conclusion := .correlationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyCorrelationCalculation, premises := [],
      conclusion := .correlationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveUniversalCorrelation,
      premises := [.correlationSetup, .correlationCalculation],
      conclusion := .correlationResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateDecouplingSetup,
      premises := [.linearResult, .correlationResult],
      conclusion := .decouplingSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyDecouplingCalculation, premises := [],
      conclusion := .decouplingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveOperationalSuppression,
      premises := [.decouplingSetup, .decouplingCalculation],
      conclusion := .decouplingResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateRelativeSetup, premises := [.decouplingResult],
      conclusion := .relativeSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyRelativeCalculation, premises := [],
      conclusion := .relativeCalculation, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveRelativeRecords,
      premises := [.relativeSetup, .relativeCalculation],
      conclusion := .relativeResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateEprSetup, premises := [.decouplingResult],
      conclusion := .eprSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyEprCalculation, premises := [],
      conclusion := .eprCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveBranchRelativeEpr,
      premises := [.eprSetup, .eprCalculation],
      conclusion := .eprResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateSuperselectionSetup, premises := [.decouplingResult],
      conclusion := .superselectionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySuperselectionCalculation,
      premises := [],
      conclusion := .superselectionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEnvironmentalSuperselection,
      premises := [.superselectionSetup, .superselectionCalculation],
      conclusion := .superselectionResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateScopeAssessment,
      premises := [.densityResult, .relativeResult],
      conclusion := .scopeAssessment, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .retainQualifiedScope, premises := [.scopeAssessment],
      conclusion := .scopeResult, inference := .interpretation,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateLinearSetup =>
      [originalPaper 70
        "state the eigenstate-to-pointer measurement interaction in equations (1)-(2)"]
  | .supplyLinearCalculation =>
      [originalPaper 70
        "apply linearity in equation (3) to a general superposition"
        .reconstructedStep]
  | .derivePointerSuperposition =>
      [originalPaper 70
        "deduce a coherent sum of pointer positions rather than one selected pointer state"
        .reconstructedStep]
  | .stateDensitySetup =>
      [originalPaper 71
        "introduce microscopic apparatus uncertainty and phase averaging in equations (4)-(6)"]
  | .supplyDensityCalculation =>
      [originalPaper 71
        "calculate the pointer-diagonal density matrix in equation (7)",
       originalPaper 72
        "exhibit inequivalent preparation ensembles for one density matrix in equation (8)"]
  | .rejectDensityOutcomeInference =>
      [originalPaper 71
        "reject the inference from diagonalization to an actually selected outcome",
       originalPaper 72
        "use preparation nonuniqueness to block reconstruction of the selecting ensemble"]
  | .stateCorrelationSetup =>
      [originalPaper 73
        "combine dense macroscopic spectra with weak but effective environmental interactions"]
  | .supplyCorrelationCalculation =>
      [originalPaper 73
        "compare interaction strength with level spacing"
        .reconstructedStep]
  | .deriveUniversalCorrelation =>
      [originalPaper 73
        "infer that macroscopic subsystems generally lack independent microscopic states"
        .reconstructedStep]
  | .stateDecouplingSetup =>
      [originalPaper 73
        "correlate macroscopically distinct alternatives with different environment states in equation (9)"]
  | .supplyDecouplingCalculation =>
      [originalPaper 73
        "evaluate suppression of the intercomponent Hamiltonian matrix element"
        .reconstructedStep]
  | .deriveOperationalSuppression =>
      [originalPaper 73
        "deduce practical independent behavior of the correlated components",
       originalPaper 74
        "apply the suppression to communication between pointer branches"]
  | .stateRelativeSetup =>
      [originalPaper 74
        "correlate each pointer component with distinct retinal, brain, and observer records"]
  | .supplyRelativeCalculation =>
      [originalPaper 74
        "interpret the retained components using relative states and branch-relative records"
        .normalizedStatement]
  | .deriveRelativeRecords =>
      [originalPaper 74
        "distinguish pragmatic omission of an inaccessible component from literal collapse"
        .normalizedStatement]
  | .stateEprSetup =>
      [originalPaper 75
        "represent the spin-singlet observation by the two correlated branches of equation (10)"]
  | .supplyEprCalculation =>
      [originalPaper 75
        "apply rapid branch decoupling to the postmeasurement components"
        .reconstructedStep]
  | .deriveBranchRelativeEpr =>
      [originalPaper 75
        "identify the anticorrelated records relative to each noncommunicating branch"
        .normalizedStatement]
  | .stateSuperselectionSetup =>
      [originalPaper 75
        "select charge sectors with distinct environmental interactions and an invariant universal state"]
  | .supplySuperselectionCalculation =>
      [originalPaper 75
        "calculate observational instability from distinct environmental correlations"
        .reconstructedStep]
  | .deriveEnvironmentalSuperselection =>
      [originalPaper 75
        "infer observational superselection without inferring an asymmetric universal world"
        .normalizedStatement]
  | .stateScopeAssessment =>
      [originalPaper 69
        "retain the rejection of a thermodynamic derivation of measurement",
       originalPaper 75
        "assess probability compatibility and the unquantified inverse-branching problem"]
  | .retainQualifiedScope =>
      [originalPaper 75
        "retain probability compatibility as interpretation and inverse branching as an unresolved quantitative limit"
        .normalizedStatement]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Zeh measurement interpretation and branch decoupling (1970)"
    sources :=
      [originalPaper 69
        "original article scope and abstract"]
    claims := claims
    steps := steps
    mainConclusion := .relativeResult }

def linearMeasurementRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .linearMeasurement
    kind := .linearMeasurementEvolution
    dependsOn := []
    steps :=
      [.stateLinearSetup, .supplyLinearCalculation,
        .derivePointerSuperposition]
    outputs := [.linearResult] }

def densityMatrixCritiqueRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .densityMatrixCritique
    kind := .densityMatrixCircularityCritique
    dependsOn := [.linearMeasurement]
    steps :=
      [.stateDensitySetup, .supplyDensityCalculation,
        .rejectDensityOutcomeInference]
    outputs := [.densityResult] }

def universalCorrelationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .universalCorrelation
    kind := .universalEnvironmentalCorrelation
    dependsOn := []
    steps :=
      [.stateCorrelationSetup, .supplyCorrelationCalculation,
        .deriveUniversalCorrelation]
    outputs := [.correlationResult] }

def branchDecouplingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .branchDecoupling
    kind := .dynamicalBranchDecoupling
    dependsOn := [.linearMeasurement, .universalCorrelation]
    steps :=
      [.stateDecouplingSetup, .supplyDecouplingCalculation,
        .deriveOperationalSuppression]
    outputs := [.decouplingResult] }

def relativeRecordsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .relativeRecords
    kind := .relativeStateRecordInterpretation
    dependsOn := [.branchDecoupling]
    steps :=
      [.stateRelativeSetup, .supplyRelativeCalculation,
        .deriveRelativeRecords]
    outputs := [.relativeResult] }

def eprApplicationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .eprApplication
    kind := .eprBranchApplication
    dependsOn := [.branchDecoupling]
    steps :=
      [.stateEprSetup, .supplyEprCalculation,
        .deriveBranchRelativeEpr]
    outputs := [.eprResult] }

def environmentalSuperselectionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .environmentalSuperselection
    kind := .environmentInducedSuperselection
    dependsOn := [.branchDecoupling]
    steps :=
      [.stateSuperselectionSetup, .supplySuperselectionCalculation,
        .deriveEnvironmentalSuperselection]
    outputs := [.superselectionResult] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope
    kind := .interpretiveLimitations
    dependsOn := [.densityMatrixCritique, .relativeRecords]
    steps := [.stateScopeAssessment, .retainQualifiedScope]
    outputs := [.scopeResult] }

def routes :
    List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [linearMeasurementRoute, densityMatrixCritiqueRoute,
    universalCorrelationRoute, branchDecouplingRoute,
    relativeRecordsRoute, eprApplicationRoute,
    environmentalSuperselectionRoute, scopeRoute]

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
    linearMeasurementRoute.dependsOn = [] ∧
      densityMatrixCritiqueRoute.dependsOn = [.linearMeasurement] ∧
      universalCorrelationRoute.dependsOn = [] ∧
      branchDecouplingRoute.dependsOn =
        [.linearMeasurement, .universalCorrelation] ∧
      relativeRecordsRoute.dependsOn = [.branchDecoupling] ∧
      eprApplicationRoute.dependsOn = [.branchDecoupling] ∧
      environmentalSuperselectionRoute.dependsOn =
        [.branchDecoupling] ∧
      scopeRoute.dependsOn =
        [.densityMatrixCritique, .relativeRecords] := by
  native_decide

-- The paper's calculations and interpretation maps are implication-valued
-- source contracts. Later result steps apply them to route-local setups.
theorem calculation_and_interpretation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyLinearCalculation =
        some ([], .linearCalculation) ∧
      argument.stepRule? .supplyDensityCalculation =
        some ([], .densityCalculation) ∧
      argument.stepRule? .supplyCorrelationCalculation =
        some ([], .correlationCalculation) ∧
      argument.stepRule? .supplyDecouplingCalculation =
        some ([], .decouplingCalculation) ∧
      argument.stepRule? .supplyRelativeCalculation =
        some ([], .relativeCalculation) ∧
      argument.stepRule? .supplyEprCalculation =
        some ([], .eprCalculation) ∧
      argument.stepRule? .supplySuperselectionCalculation =
        some ([], .superselectionCalculation) := by
  native_decide

theorem dependent_route_setups_name_certified_outputs :
    argument.stepRule? .stateDensitySetup =
        some ([.linearResult], .densitySetup) ∧
      argument.stepRule? .stateDecouplingSetup =
        some ([.linearResult, .correlationResult],
          .decouplingSetup) ∧
      argument.stepRule? .stateRelativeSetup =
        some ([.decouplingResult], .relativeSetup) ∧
      argument.stepRule? .stateEprSetup =
        some ([.decouplingResult], .eprSetup) ∧
      argument.stepRule? .stateSuperselectionSetup =
        some ([.decouplingResult], .superselectionSetup) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([.densityResult, .relativeResult],
          .scopeAssessment) := by
  native_decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .derivePointerSuperposition =
        some ([.linearSetup, .linearCalculation], .linearResult) ∧
      argument.stepRule? .rejectDensityOutcomeInference =
        some ([.densitySetup, .densityCalculation], .densityResult) ∧
      argument.stepRule? .deriveUniversalCorrelation =
        some ([.correlationSetup, .correlationCalculation],
          .correlationResult) ∧
      argument.stepRule? .deriveOperationalSuppression =
        some ([.decouplingSetup, .decouplingCalculation],
          .decouplingResult) ∧
      argument.stepRule? .deriveRelativeRecords =
        some ([.relativeSetup, .relativeCalculation],
          .relativeResult) ∧
      argument.stepRule? .deriveBranchRelativeEpr =
        some ([.eprSetup, .eprCalculation], .eprResult) ∧
      argument.stepRule? .deriveEnvironmentalSuperselection =
        some ([.superselectionSetup, .superselectionCalculation],
          .superselectionResult) ∧
      argument.stepRule? .retainQualifiedScope =
        some ([.scopeAssessment], .scopeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .stateDensitySetup =
        some ([.linearResult], .densitySetup) ∧
      argument.stepRule? .stateDecouplingSetup =
        some ([.linearResult, .correlationResult],
          .decouplingSetup) ∧
      argument.stepRule? .stateRelativeSetup =
        some ([.decouplingResult], .relativeSetup) ∧
      argument.stepRule? .stateEprSetup =
        some ([.decouplingResult], .eprSetup) ∧
      argument.stepRule? .stateSuperselectionSetup =
        some ([.decouplingResult], .superselectionSetup) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([.densityResult, .relativeResult],
          .scopeAssessment) := by
  native_decide

theorem route_order_is_valid :
    routedArgument.routeOrderValid = true := by native_decide

theorem route_outputs_are_produced :
    routedArgument.routeOutputsProduced = true := by native_decide

theorem reductio_scopes_are_route_local :
    routedArgument.reductioScopesAreRouteLocal = true := by native_decide

theorem route_outputs_discharge_temporary_assumptions :
    routedArgument.routeOutputsDischargeTemporaryAssumptions = true := by
  native_decide

theorem relative_records_retain_interpretive_status :
    argument.claimDependsOnJustification
      .relativeResult .interpretiveInference = true := by
  native_decide

theorem density_matrix_critique_retains_physical_setup :
    argument.claimDependsOnJustification
      .densityResult .physicalPrinciple = true := by
  native_decide

end PhysicsLogic.Papers.Zeh1970
