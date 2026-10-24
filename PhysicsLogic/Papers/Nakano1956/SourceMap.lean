import PhysicsLogic.Logic.Route

/-!
# Nakano 1956 Source Map

This auxiliary module records provenance, paper order, and epistemic status
for Nakano's original conductivity letter.  Physical semantics and checked
deductions remain in `PhysicsLogic.Papers.Nakano1956`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Nakano1956

open PhysicsLogic.Logic

inductive Atom where
  | arbitraryFieldResponseSetup
  | responseKernelCalculation
  | equationsOneThroughFourFormula
  | establishedCurrentResponse
  | staticConductivityCalculation
  | equationFiveFormula
  | establishedStaticConductivity
  | sharedLinearResponseTransport
  | relaxationApproximationSetup
  | relaxationApproximationCalculation
  | establishedRelaxationApproximation
  | scopeAssessment
  | scopedConductivityConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | responseSetup
  | responseCalculation
  | responseFormula
  | responseResult
  | staticCalculation
  | staticFormula
  | staticResult
  | sharedTransport
  | approximationSetup
  | approximationCalculation
  | approximationResult
  | scopeAssessment
  | scopedConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateResponseSetup
  | supplyResponseCalculation
  | retainResponseFormula
  | deriveResponseResult
  | supplyStaticCalculation
  | retainStaticFormula
  | deriveStaticResult
  | realizeSharedTransport
  | stateApproximationSetup
  | supplyApproximationCalculation
  | deriveApproximationResult
  | stateScopeAssessment
  | deriveScopedConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | arbitraryTimeResponse
  | staticConductivity
  | relaxationApproximation
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | pulseResponseAndThermalKernel
  | kernelIntegralAndSpectralSum
  | perturbativeSubsystemRelaxation
  | exactApproximateScopeSeparation
deriving DecidableEq, Repr

def originalPaper
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "H. Nakano, A Method of Calculation of Electrical Conductivity, Progress of Theoretical Physics 15 (1956) 77-79"
    locator := "journal " ++ pages ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .responseSetup .arbitraryFieldResponseSetup .setupPremise
      [originalPaper "p. 77, equation (1)"
        "at a selected observation time, a current component responds to an arbitrarily time-dependent electric field through a convolution over pulse times no later than that time"],
    paperClaim .responseCalculation .responseKernelCalculation .intermediate
      [originalPaper "pp. 77-78, equations (2)-(4)"
        "supply the pulse-response identification, common Hamiltonian operator representation, and lower trace, imaginary-time interchange, and spectral summability domains"
        .reconstructedStep],
    paperClaim .responseFormula .equationsOneThroughFourFormula .intermediate
      [originalPaper "pp. 77-78, equations (1)-(4)"
        "derive the causal convolution, actual normalized thermal trace, and spectral current kernel, with the equal-energy term inherited from the imaginary-time integral"],
    paperClaim .responseResult .establishedCurrentResponse .mainConclusion
      [originalPaper "pp. 77-78, equations (1)-(4)"
        "a nonvacuous past-supported current response and its equilibrium current-correlation kernel are established"
        .normalizedStatement],

    paperClaim .staticCalculation .staticConductivityCalculation .intermediate
      [originalPaper "p. 78, equation (5)"
        "time integration of the kernel and diagonalization of the unperturbed Hamiltonian give the exact static conductivity formula"
        .reconstructedStep],
    paperClaim .staticFormula .equationFiveFormula .intermediate
      [originalPaper "p. 78, equation (5)"
        "retain the positive-time kernel integral and Boltzmann-weighted energy-delta spectral sum as typed value relations"],
    paperClaim .staticResult .establishedStaticConductivity .mainConclusion
      [originalPaper "p. 78, equation (5)"
        "the represented static conductivity is fixed both by the kernel integral and by the exact spectral sum"],
    paperClaim .sharedTransport .sharedLinearResponseTransport .mainConclusion
      [originalPaper "pp. 77-78, equations (1)-(5)"
        "on the inhabited time domain used by the integral, retarded response, equilibrium kernel representation, and transport extraction realize the shared linear-response-transport route"
        .normalizedStatement],

    paperClaim .approximationSetup .relaxationApproximationSetup .setupPremise
      [originalPaper "p. 78, text after equation (5)"
        "the Hamiltonian is decomposed as H=H0+H' into independently moving subsystems plus pair interactions; an interaction mode H'_omega has nonzero matrix elements only when Em=En+hbar omega"],
    paperClaim .approximationCalculation
      .relaxationApproximationCalculation .intermediate
      [originalPaper "p. 78, equations (7)-(9)"
        "equation (7) retains phi(t)=beta<j^2>[1-int_0^t(t-tau)f(tau)dtau] and the frequency-resolved double-commutator cosine memory; equation (8) separately assumes phi(t)~phi exp(-alpha t); equation (9) uses only the zero-frequency interaction channel"
        .reconstructedStep],
    paperClaim .approximationResult .establishedRelaxationApproximation
      .mainConclusion
      [originalPaper "p. 78, equation (9)"
        "the typical-case approximation satisfies sigma*pi*k*T*sum_omega(<[H'_omega,j][j,H'_-omega]> delta(omega))=(hbar<j^2>)^2; nonzero-frequency interaction alone supplies no static collision channel"],

    paperClaim .scopeAssessment .scopeAssessment .intermediate
      [originalPaper "p. 78, text before and after equations (5) and (9)"
        "the exact formula cannot presently be evaluated directly; the calculation is approximate for a typical case, while wider use is suggested rather than established"],
    paperClaim .scopedConclusion .scopedConductivityConclusion
      .mainConclusion
      [originalPaper "pp. 78-79"
        "the exact response result, approximate evaluation route, and explicit scope qualifications remain distinct"
        .normalizedStatement]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateResponseSetup, premises := [],
      conclusion := .responseSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyResponseCalculation, premises := [],
      conclusion := .responseCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainResponseFormula,
      premises := [.responseSetup, .responseCalculation],
      conclusion := .responseFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveResponseResult,
      premises := [.responseSetup, .responseCalculation],
      conclusion := .responseResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyStaticCalculation, premises := [],
      conclusion := .staticCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainStaticFormula,
      premises := [.responseResult, .staticCalculation],
      conclusion := .staticFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveStaticResult,
      premises := [.responseResult, .staticCalculation],
      conclusion := .staticResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .realizeSharedTransport,
      premises := [.responseResult, .staticResult],
      conclusion := .sharedTransport, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateApproximationSetup, premises := [],
      conclusion := .approximationSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyApproximationCalculation, premises := [],
      conclusion := .approximationCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveApproximationResult,
      premises := [.staticResult, .approximationSetup,
        .approximationCalculation],
      conclusion := .approximationResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .authorExpectation },
    { id := .deriveScopedConclusion,
      premises := [.staticResult, .approximationResult, .scopeAssessment],
      conclusion := .scopedConclusion, inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateResponseSetup =>
      [originalPaper "p. 77, equation (1)"
        "state the arbitrary-time electric-field response problem"
        .reconstructedStep]
  | .supplyResponseCalculation =>
      [originalPaper "pp. 77-78, equations (2)-(4)"
        "supply pulse-response identification and the operator, trace-domain, and interchange inputs for the canonical current kernel"
        .reconstructedStep]
  | .retainResponseFormula =>
      [originalPaper "pp. 77-78, equations (1)-(4)"
        "derive the typed thermal trace and full spectral kernel from common operators and analytic domains, retaining the separate pulse convolution"
        .reconstructedStep]
  | .deriveResponseResult =>
      [originalPaper "pp. 77-78, equations (1)-(4)"
        "compose the past-pulse convolution, response-kernel support, and thermal-kernel results"
        .reconstructedStep]
  | .supplyStaticCalculation =>
      [originalPaper "p. 78, equation (5)"
        "integrate the kernel and evaluate its spectral representation"
        .reconstructedStep]
  | .retainStaticFormula =>
      [originalPaper "p. 78, equation (5)"
        "project the typed kernel-integral and energy-delta spectral formula from the retained response result and static calculation"
        .reconstructedStep]
  | .deriveStaticResult =>
      [originalPaper "p. 78, equation (5)"
        "identify the exact represented static conductivity"
        .reconstructedStep]
  | .realizeSharedTransport =>
      [originalPaper "pp. 77-78, equations (1)-(5)"
        "identify the common retarded-response, equilibrium-kernel, and transport route"
        .reconstructedStep]
  | .stateApproximationSetup =>
      [originalPaper "p. 78, text after equation (5)"
        "introduce the subsystem decomposition"
        .reconstructedStep]
  | .supplyApproximationCalculation =>
      [originalPaper "p. 78, equations (7)-(9)"
        "apply perturbative interaction and one-time relaxation assumptions"
        .reconstructedStep]
  | .deriveApproximationResult =>
      [originalPaper "p. 78, equation (9)"
        "obtain the approximate conductivity expression"
        .reconstructedStep]
  | .stateScopeAssessment =>
      [originalPaper "p. 78"
        "retain present non-evaluability, typical-case scope, and suggested wider use"
        .reconstructedStep]
  | .deriveScopedConclusion =>
      [originalPaper "pp. 78-79"
        "separate the exact result, approximation, and interpretation"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def responseRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .arbitraryTimeResponse, kind := .pulseResponseAndThermalKernel
    dependsOn := []
    steps := [.stateResponseSetup, .supplyResponseCalculation,
      .retainResponseFormula, .deriveResponseResult]
    outputs := [.responseFormula, .responseResult] }

def staticRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .staticConductivity, kind := .kernelIntegralAndSpectralSum
    dependsOn := [.arbitraryTimeResponse]
    steps := [.supplyStaticCalculation, .retainStaticFormula,
      .deriveStaticResult, .realizeSharedTransport]
    outputs := [.staticFormula, .staticResult, .sharedTransport] }

def approximationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .relaxationApproximation,
    kind := .perturbativeSubsystemRelaxation
    dependsOn := [.staticConductivity]
    steps := [.stateApproximationSetup, .supplyApproximationCalculation,
      .deriveApproximationResult]
    outputs := [.approximationResult] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .exactApproximateScopeSeparation
    dependsOn := [.staticConductivity, .relaxationApproximation]
    steps := [.stateScopeAssessment, .deriveScopedConclusion]
    outputs := [.scopedConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [responseRoute, staticRoute, approximationRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Nakano's 1956 electrical-conductivity argument"
    sources :=
      [originalPaper "pp. 77-79" "complete letter" .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .scopedConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by rfl
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    responseRoute.dependsOn = [] ∧
      staticRoute.dependsOn = [.arbitraryTimeResponse] ∧
      approximationRoute.dependsOn = [.staticConductivity] ∧
      scopeRoute.dependsOn =
        [.staticConductivity, .relaxationApproximation] := by
  decide

theorem dependent_setups_are_local_to_their_routes :
    argument.stepRule? .stateResponseSetup =
        some ([], .responseSetup) ∧
      argument.stepRule? .stateApproximationSetup =
        some ([], .approximationSetup) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyResponseCalculation =
        some ([], .responseCalculation) ∧
      argument.stepRule? .supplyStaticCalculation =
        some ([], .staticCalculation) ∧
      argument.stepRule? .supplyApproximationCalculation =
        some ([], .approximationCalculation) := by
  decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .retainResponseFormula =
        some ([.responseSetup, .responseCalculation], .responseFormula) ∧
      argument.stepRule? .deriveResponseResult =
        some ([.responseSetup, .responseCalculation], .responseResult) ∧
      argument.stepRule? .retainStaticFormula =
        some ([.responseResult, .staticCalculation], .staticFormula) ∧
      argument.stepRule? .deriveStaticResult =
        some ([.responseResult, .staticCalculation], .staticResult) ∧
      argument.stepRule? .realizeSharedTransport =
        some ([.responseResult, .staticResult], .sharedTransport) ∧
      argument.stepRule? .deriveApproximationResult =
        some ([.staticResult, .approximationSetup,
          .approximationCalculation], .approximationResult) ∧
      argument.stepRule? .deriveScopedConclusion =
        some ([.staticResult, .approximationResult, .scopeAssessment],
          .scopedConclusion) := by
  decide

theorem formula_routes_expose_equations_one_through_five :
    argument.stepRule? .retainResponseFormula =
        some ([.responseSetup, .responseCalculation], .responseFormula) ∧
      argument.stepRule? .retainStaticFormula =
        some ([.responseResult, .staticCalculation], .staticFormula) ∧
      responseRoute.outputs = [.responseFormula, .responseResult] ∧
        staticRoute.outputs =
          [.staticFormula, .staticResult, .sharedTransport] := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .staticResult .deriveResponseResult ∧
      argument.ClaimReliesOnStep
        .approximationResult .deriveStaticResult ∧
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveStaticResult ∧
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveApproximationResult := by
  decide

theorem approximation_retains_controlled_status :
    argument.ClaimReliesOnJustification
      .approximationResult .controlledApproximation := by decide

theorem broad_application_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .scopeAssessment .authorExpectation := by decide

end PhysicsLogic.Papers.Nakano1956
