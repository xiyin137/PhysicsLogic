import PhysicsLogic.Logic.Route

/-!
# Jacobi 1837 Source Map

Auxiliary provenance and route order for Jacobi's reduction of first-order
partial differential equations. Physical semantics live in
`PhysicsLogic.Papers.JacobiPDEReduction1837`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.JacobiPDEReduction1837

open PhysicsLogic.Logic

inductive Atom where
  | principalSetup
  | principalCalculation
  | principalResult
  | completeIntegralLocalData
  | completeIntegralSetup
  | completeIntegralCalculation
  | completeIntegralResult
  | extensionLocalData
  | extensionSetup
  | extensionCalculation
  | extensionResult
  | autonomousSetup
  | autonomousCalculation
  | autonomousResult
  | hamiltonScopeLocalData
  | hamiltonScopeSetup
  | hamiltonScopeCalculation
  | hamiltonScopeResult
  | homogeneousLocalData
  | homogeneousSetup
  | homogeneousCalculation
  | homogeneousResult
  | keplerLocalData
  | keplerSetup
  | keplerCalculation
  | keplerResult
  | generalPdeSetup
  | generalPdeCalculation
  | generalPdeResult
  | converseLocalData
  | converseSetup
  | converseCalculation
  | converseResult
  | pfaffLocalData
  | pfaffSetup
  | pfaffCalculation
  | pfaffResult
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | principalSetup
  | principalCalculation
  | principalResult
  | completeIntegralLocalData
  | completeIntegralSetup
  | completeIntegralCalculation
  | completeIntegralResult
  | extensionLocalData
  | extensionSetup
  | extensionCalculation
  | extensionResult
  | autonomousSetup
  | autonomousCalculation
  | autonomousResult
  | hamiltonScopeLocalData
  | hamiltonScopeSetup
  | hamiltonScopeCalculation
  | hamiltonScopeResult
  | homogeneousLocalData
  | homogeneousSetup
  | homogeneousCalculation
  | homogeneousResult
  | keplerLocalData
  | keplerSetup
  | keplerCalculation
  | keplerResult
  | generalPdeSetup
  | generalPdeCalculation
  | generalPdeResult
  | converseLocalData
  | converseSetup
  | converseCalculation
  | converseResult
  | pfaffLocalData
  | pfaffSetup
  | pfaffCalculation
  | pfaffResult
  | completePaperResult
deriving DecidableEq, Repr

inductive StepId where
  | statePrincipalSetup
  | calculatePrincipalVariation
  | derivePrincipalResult
  | stateCompleteIntegralLocalData
  | deriveCompleteIntegralSetup
  | calculateCompleteIntegralRecovery
  | deriveCompleteIntegralResult
  | stateExtensionLocalData
  | deriveExtensionSetup
  | calculateExtension
  | deriveExtensionResult
  | stateAutonomousSetup
  | calculateAutonomousReduction
  | deriveAutonomousResult
  | stateHamiltonScopeLocalData
  | deriveHamiltonScopeSetup
  | calculateHamiltonScope
  | deriveHamiltonScopeResult
  | stateHomogeneousLocalData
  | deriveHomogeneousSetup
  | calculateHomogeneousConsequences
  | deriveHomogeneousResult
  | stateKeplerLocalData
  | deriveKeplerSetup
  | calculateKeplerFunction
  | deriveKeplerResult
  | stateGeneralPdeSetup
  | calculateGeneralCharacteristics
  | deriveGeneralPdeResult
  | stateConverseLocalData
  | deriveConverseSetup
  | calculateConverse
  | deriveConverseResult
  | statePfaffLocalData
  | derivePfaffSetup
  | calculatePfaffComparison
  | derivePfaffResult
  | assembleCompletePaper
deriving DecidableEq, Repr

inductive RouteId where
  | principalEquation
  | completeIntegralRecovery
  | constraintAndTimeExtension
  | autonomousReduction
  | hamiltonScopeAssessment
  | homogeneousStability
  | keplerExample
  | generalPdeReduction
  | characteristicConverse
  | pfaffComparison
  | completePaper
deriving DecidableEq, Repr

inductive RouteKind where
  | endpointPrincipalVariation
  | completeIntegralDynamics
  | constrainedTimeDependentExtension
  | autonomousEnergyReduction
  | methodologicalScopeAssessment
  | homogeneousForceConsequences
  | keplerLambertVerification
  | oneCharacteristicSystemReduction
  | completeIntegralConverse
  | generalPfaffReduction
  | completeAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "C. G. J. Jacobi, Ueber die Reduction der Integration der partiellen Differentialgleichungen erster Ordnung, Crelle Journal 17 (1837), 97-162"
    locator := locator, relation := relation }

def paperPages
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("printed pp. " ++ pages ++ ": " ++ description) relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (source : SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := [source] }

def paperStep
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (inference : InferenceKind) (justification : JustificationStatus)
    (source : SourceRef) : ArgumentStep StepId ClaimId :=
  { id := id, premises := premises, conclusion := conclusion,
    inference := inference, justification := justification,
    sources := [source] }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .principalSetup .principalSetup .setupPremise
      (paperPages "97-104, sections 1-2"
        "mechanical equations and endpoint-defined principal function"),
    paperClaim .principalCalculation .principalCalculation .intermediate
      (paperPages "99-104"
        "endpoint variation and printed p. 104 time-dependent Hamilton-Jacobi equation with the inverse-mass weighted coordinate-gradient square sum"
        .reconstructedStep),
    paperClaim .principalResult .principalResult .mainConclusion
      (paperPages "103-104" "principal function satisfies one first-order PDE"),
    paperClaim .completeIntegralLocalData .completeIntegralLocalData
      .setupPremise
      (paperPages "104-107, sections 2-3"
        "arbitrary complete integral, kept logically separate from the endpoint-defined principal function, with one parameter per independent variable"),
    paperClaim .completeIntegralSetup .completeIntegralSetup .intermediate
      (paperPages "104-107, sections 2-3"
        "combine the established principal equation with the separately selected arbitrary complete integral"
        .reconstructedStep),
    paperClaim .completeIntegralCalculation .completeIntegralCalculation .intermediate
      (paperPages "107-109, section 3"
        "differentiate the arbitrary complete integral, retain parameter-derivative constants, velocity and momentum readouts, and recover the Newton equations"
        .reconstructedStep),
    paperClaim .completeIntegralResult .completeIntegralResult .mainConclusion
      (paperPages "108-109, theorem"
        "any complete integral, not only the endpoint-defined principal function, yields momenta, selects the mechanical motion through new constants, satisfies the equations of motion, and supplies complete finite integrals"),
    paperClaim .extensionLocalData .extensionLocalData .setupPremise
      (paperPages "101-103 and 109-111"
        "constraints and explicitly time-dependent force function"),
    paperClaim .extensionSetup .extensionSetup .intermediate
      (paperPages "101-103 and 109-111"
        "combine complete-integral recovery with constraints and explicit time dependence"
        .reconstructedStep),
    paperClaim .extensionCalculation .extensionCalculation .intermediate
      (paperPages "101-103 and 109-111"
        "extend principal reconstruction while autonomous energy reduction fails"
        .reconstructedStep),
    paperClaim .extensionResult .extensionResult .mainConclusion
      (paperPages "109-111"
        "time-dependent principal route has broader scope than autonomous form"),
    paperClaim .autonomousSetup .autonomousSetup .setupPremise
      (paperPages "111-115, section 5"
        "time-independent force and conserved energy parameter"),
    paperClaim .autonomousCalculation .autonomousCalculation .intermediate
      (paperPages "112-117"
        "reduce principal function and differentiate with respect to energy"
        .reconstructedStep),
    paperClaim .autonomousResult .autonomousResult .mainConclusion
      (paperPages "114-117"
        "reduced complete integral recovers momenta, time, and motion"),
    paperClaim .hamiltonScopeLocalData .hamiltonScopeLocalData .setupPremise
      (paperPages "109-113"
        "Hamilton endpoint function and second endpoint equation"),
    paperClaim .hamiltonScopeSetup .hamiltonScopeSetup .intermediate
      (paperPages "109-113"
        "combine autonomous recovery with Hamilton's endpoint construction"
        .reconstructedStep),
    paperClaim .hamiltonScopeCalculation .hamiltonScopeCalculation .intermediate
      (paperPages "110-117"
        "compare Hamilton pair with one complete integral" .reconstructedStep),
    paperClaim .hamiltonScopeResult .hamiltonScopeResult .mainConclusion
      (paperPages "110-111 and 116-117"
        "second equation is sufficient but unnecessary and restrictive"),
    paperClaim .homogeneousLocalData .homogeneousLocalData .setupPremise
      (paperPages "117-120, section 6" "homogeneous force function"),
    paperClaim .homogeneousSetup .homogeneousSetup .intermediate
      (paperPages "117-120, section 6"
        "combine autonomous recovery with the homogeneous-force regime"
        .reconstructedStep),
    paperClaim .homogeneousCalculation .homogeneousCalculation .intermediate
      (paperPages "118-122"
        "homogeneity, action-time, virial, and stability calculations"
        .reconstructedStep),
    paperClaim .homogeneousResult .homogeneousResult .mainConclusion
      (paperPages "120-122"
        "necessary, not sufficient, Newtonian stability conditions"),
    paperClaim .keplerLocalData .keplerLocalData .setupPremise
      (paperPages "122-123, section 7" "Lambert time for elliptic motion"),
    paperClaim .keplerSetup .keplerSetup .intermediate
      (paperPages "122-123, section 7"
        "combine autonomous recovery with the imported Lambert relation"
        .reconstructedStep),
    paperClaim .keplerCalculation .keplerCalculation .intermediate
      (paperPages "123-128"
        "derive and verify characteristic function and endpoint velocities"
        .reconstructedStep),
    paperClaim .keplerResult .keplerResult .mainConclusion
      (paperPages "123-128"
        "Hamilton-matching Kepler function with parabolic and hyperbolic limits"),
    paperClaim .generalPdeSetup .generalPdeSetup .setupPremise
      (paperPages "128-137, sections 8-9"
        "general first-order PDE and characteristic ODE system"),
    paperClaim .generalPdeCalculation .generalPdeCalculation .intermediate
      (paperPages "137-146, section 9"
        "integrate one characteristic system and one quadrature"
        .reconstructedStep),
    paperClaim .generalPdeResult .generalPdeResult .mainConclusion
      (paperPages "137-146"
        "one completely integrated system suffices for a complete PDE integral"),
    paperClaim .converseLocalData .converseLocalData .setupPremise
      (paperPages "146-147, section 10" "given complete PDE integral"),
    paperClaim .converseSetup .converseSetup .intermediate
      (paperPages "146-147, section 10"
        "combine the general characteristic reduction with a complete PDE integral"
        .reconstructedStep),
    paperClaim .converseCalculation .converseCalculation .intermediate
      (paperPages "147-148"
        "differentiate complete integral and eliminate parameters"
        .reconstructedStep),
    paperClaim .converseResult .converseResult .mainConclusion
      (paperPages "147-148"
        "complete PDE integral supplies complete characteristic-system integrals"),
    paperClaim .pfaffLocalData .pfaffLocalData .setupPremise
      (paperPages "148-157, sections 11-12"
        "general Pfaff one-form and characteristic system"),
    paperClaim .pfaffSetup .pfaffSetup .intermediate
      (paperPages "148-157, sections 11-12"
        "combine general PDE reduction with the broader Pfaff problem"
        .reconstructedStep),
    paperClaim .pfaffCalculation .pfaffCalculation .intermediate
      (paperPages "149-161"
        "recover Pfaff characteristic integrals and construct reductions"
        .reconstructedStep),
    paperClaim .pfaffResult .pfaffResult .mainConclusion
      (paperPages "156-162"
        "general Pfaff problem retains a sequence of reduced systems"),
    paperClaim .completePaperResult .completePaperResult .mainConclusion
      (paperPages "97-162" "complete ordered paper result" .reconstructedStep)
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    paperStep .statePrincipalSetup [] .principalSetup .introduce .physicalPrinciple
      (paperPages "97-104" "state mechanical principal-function setup"),
    paperStep .calculatePrincipalVariation
      [] .principalCalculation .computation .deferredCalculation
      (paperPages "99-104"
        "calculate endpoint variation and retain the printed Hamilton-Jacobi PDE"),
    paperStep .derivePrincipalResult
      [.principalSetup, .principalCalculation] .principalResult
      .logicalComposition .paperDerivation
      (paperPages "103-104" "derive principal equation"),
    paperStep .stateCompleteIntegralLocalData
      [] .completeIntegralLocalData .introduce .definition
      (paperPages "104-107"
        "select an arbitrary first-order solution with a complete parameter family, separately from the endpoint principal function"),
    paperStep .deriveCompleteIntegralSetup
      [.principalResult, .completeIntegralLocalData]
      .completeIntegralSetup .logicalComposition .paperDerivation
      (paperPages "104-107"
        "combine principal equation with the arbitrary complete integral"
        .reconstructedStep),
    paperStep .calculateCompleteIntegralRecovery
      [] .completeIntegralCalculation
      .computation .deferredCalculation
      (paperPages "107-109"
        "differentiate the arbitrary complete integral and retain parameter, velocity, momentum, and Newton formulas"),
    paperStep .deriveCompleteIntegralResult
      [.completeIntegralSetup, .completeIntegralCalculation]
      .completeIntegralResult .logicalComposition .paperDerivation
      (paperPages "108-109" "prove mechanical reconstruction theorem"),
    paperStep .stateExtensionLocalData
      [] .extensionLocalData .introduce .physicalPrinciple
      (paperPages "101-103 and 109-111" "allow constraints and time dependence"),
    paperStep .deriveExtensionSetup
      [.completeIntegralResult, .extensionLocalData]
      .extensionSetup .logicalComposition .paperDerivation
      (paperPages "101-103 and 109-111"
        "combine recovery with constraints and time dependence"
        .reconstructedStep),
    paperStep .calculateExtension [] .extensionCalculation
      .transport .paperDerivation
      (paperPages "101-103 and 109-111" "compare principal and autonomous scope"),
    paperStep .deriveExtensionResult
      [.extensionSetup, .extensionCalculation] .extensionResult
      .logicalComposition .paperDerivation
      (paperPages "109-111" "derive broader time-dependent scope"),
    paperStep .stateAutonomousSetup [] .autonomousSetup
      .introduce .physicalPrinciple
      (paperPages "111-115" "assume time-independent force and energy conservation"),
    paperStep .calculateAutonomousReduction
      [] .autonomousCalculation .reduction .deferredCalculation
      (paperPages "112-117" "reduce by conserved energy"),
    paperStep .deriveAutonomousResult
      [.autonomousSetup, .autonomousCalculation] .autonomousResult
      .logicalComposition .paperDerivation
      (paperPages "114-117" "recover time and autonomous motion"),
    paperStep .stateHamiltonScopeLocalData
      [] .hamiltonScopeLocalData .introduce .definition
      (paperPages "109-113" "state Hamilton endpoint construction"),
    paperStep .deriveHamiltonScopeSetup
      [.autonomousResult, .hamiltonScopeLocalData]
      .hamiltonScopeSetup .logicalComposition .paperDerivation
      (paperPages "109-113"
        "combine autonomous recovery with Hamilton's endpoint pair"
        .reconstructedStep),
    paperStep .calculateHamiltonScope
      [] .hamiltonScopeCalculation .reduction .paperDerivation
      (paperPages "110-117" "compare sufficiency and necessity"),
    paperStep .deriveHamiltonScopeResult
      [.hamiltonScopeSetup, .hamiltonScopeCalculation] .hamiltonScopeResult
      .logicalComposition .paperDerivation
      (paperPages "110-117" "derive methodological scope assessment"),
    paperStep .stateHomogeneousLocalData
      [] .homogeneousLocalData .introduce .physicalPrinciple
      (paperPages "117-120" "select homogeneous potential"),
    paperStep .deriveHomogeneousSetup
      [.autonomousResult, .homogeneousLocalData]
      .homogeneousSetup .logicalComposition .paperDerivation
      (paperPages "117-120"
        "combine autonomous recovery with homogeneous-force data"
        .reconstructedStep),
    paperStep .calculateHomogeneousConsequences
      [] .homogeneousCalculation .computation .deferredCalculation
      (paperPages "118-122" "calculate homogeneity and stability consequences"),
    paperStep .deriveHomogeneousResult
      [.homogeneousSetup, .homogeneousCalculation] .homogeneousResult
      .logicalComposition .paperDerivation
      (paperPages "120-122" "derive necessary stability tests"),
    paperStep .stateKeplerLocalData [] .keplerLocalData
      .introduce .importedResult
      (paperPages "122-123" "import Lambert time relation"),
    paperStep .deriveKeplerSetup
      [.autonomousResult, .keplerLocalData]
      .keplerSetup .logicalComposition .paperDerivation
      (paperPages "122-123"
        "combine autonomous recovery with Lambert time"
        .reconstructedStep),
    paperStep .calculateKeplerFunction
      [] .keplerCalculation .computation .deferredCalculation
      (paperPages "123-128" "calculate and verify Kepler function"),
    paperStep .deriveKeplerResult
      [.keplerSetup, .keplerCalculation] .keplerResult
      .logicalComposition .paperDerivation
      (paperPages "123-128" "derive Kepler result and limits"),
    paperStep .stateGeneralPdeSetup [] .generalPdeSetup .introduce .definition
      (paperPages "128-137" "state general PDE and characteristic system"),
    paperStep .calculateGeneralCharacteristics
      [] .generalPdeCalculation .computation .deferredCalculation
      (paperPages "137-146" "integrate characteristic system and quadrature"),
    paperStep .deriveGeneralPdeResult
      [.generalPdeSetup, .generalPdeCalculation] .generalPdeResult
      .logicalComposition .paperDerivation
      (paperPages "137-146" "derive one-system reduction"),
    paperStep .stateConverseLocalData [] .converseLocalData
      .introduce .definition
      (paperPages "146-147" "assume a complete PDE integral"),
    paperStep .deriveConverseSetup
      [.generalPdeResult, .converseLocalData]
      .converseSetup .logicalComposition .paperDerivation
      (paperPages "146-147"
        "combine reduction with the complete PDE integral"
        .reconstructedStep),
    paperStep .calculateConverse [] .converseCalculation
      .computation .deferredCalculation
      (paperPages "147-148" "recover characteristic invariants"),
    paperStep .deriveConverseResult
      [.converseSetup, .converseCalculation] .converseResult
      .logicalComposition .paperDerivation
      (paperPages "147-148" "derive converse"),
    paperStep .statePfaffLocalData [] .pfaffLocalData
      .introduce .definition
      (paperPages "148-157" "state broader Pfaff problem"),
    paperStep .derivePfaffSetup
      [.generalPdeResult, .pfaffLocalData]
      .pfaffSetup .logicalComposition .paperDerivation
      (paperPages "148-157"
        "combine reduction with the broader Pfaff problem"
        .reconstructedStep),
    paperStep .calculatePfaffComparison
      [] .pfaffCalculation .computation .deferredCalculation
      (paperPages "149-161" "calculate Pfaff reduction sequence"),
    paperStep .derivePfaffResult
      [.pfaffSetup, .pfaffCalculation] .pfaffResult
      .logicalComposition .paperDerivation
      (paperPages "156-162" "separate general Pfaff and PDE cases"),
    paperStep .assembleCompletePaper
      [.principalResult, .completeIntegralResult, .extensionResult,
        .autonomousResult, .hamiltonScopeResult, .homogeneousResult,
        .keplerResult, .generalPdeResult, .converseResult, .pfaffResult]
      .completePaperResult .logicalComposition .logicalRule
      (paperPages "97-162" "assemble distinct routes" .reconstructedStep)
  ]

def principalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .principalEquation, kind := .endpointPrincipalVariation,
    dependsOn := [],
    steps := [.statePrincipalSetup, .calculatePrincipalVariation,
      .derivePrincipalResult], outputs := [.principalResult] }

def completeIntegralRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeIntegralRecovery, kind := .completeIntegralDynamics,
    dependsOn := [.principalEquation],
    steps := [.stateCompleteIntegralLocalData,
      .deriveCompleteIntegralSetup, .calculateCompleteIntegralRecovery,
      .deriveCompleteIntegralResult], outputs := [.completeIntegralResult] }

def extensionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .constraintAndTimeExtension,
    kind := .constrainedTimeDependentExtension,
    dependsOn := [.completeIntegralRecovery],
    steps := [.stateExtensionLocalData, .deriveExtensionSetup,
      .calculateExtension,
      .deriveExtensionResult], outputs := [.extensionResult] }

def autonomousRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .autonomousReduction, kind := .autonomousEnergyReduction,
    dependsOn := [],
    steps := [.stateAutonomousSetup, .calculateAutonomousReduction,
      .deriveAutonomousResult], outputs := [.autonomousResult] }

def hamiltonScopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .hamiltonScopeAssessment, kind := .methodologicalScopeAssessment,
    dependsOn := [.autonomousReduction],
    steps := [.stateHamiltonScopeLocalData, .deriveHamiltonScopeSetup,
      .calculateHamiltonScope,
      .deriveHamiltonScopeResult], outputs := [.hamiltonScopeResult] }

def homogeneousRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .homogeneousStability, kind := .homogeneousForceConsequences,
    dependsOn := [.autonomousReduction],
    steps := [.stateHomogeneousLocalData, .deriveHomogeneousSetup,
      .calculateHomogeneousConsequences,
      .deriveHomogeneousResult], outputs := [.homogeneousResult] }

def keplerRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .keplerExample, kind := .keplerLambertVerification,
    dependsOn := [.autonomousReduction],
    steps := [.stateKeplerLocalData, .deriveKeplerSetup,
      .calculateKeplerFunction,
      .deriveKeplerResult], outputs := [.keplerResult] }

def generalPdeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .generalPdeReduction, kind := .oneCharacteristicSystemReduction,
    dependsOn := [],
    steps := [.stateGeneralPdeSetup, .calculateGeneralCharacteristics,
      .deriveGeneralPdeResult], outputs := [.generalPdeResult] }

def converseRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .characteristicConverse, kind := .completeIntegralConverse,
    dependsOn := [.generalPdeReduction],
    steps := [.stateConverseLocalData, .deriveConverseSetup,
      .calculateConverse,
      .deriveConverseResult], outputs := [.converseResult] }

def pfaffRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .pfaffComparison, kind := .generalPfaffReduction,
    dependsOn := [.generalPdeReduction],
    steps := [.statePfaffLocalData, .derivePfaffSetup,
      .calculatePfaffComparison,
      .derivePfaffResult], outputs := [.pfaffResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePaper, kind := .completeAssessment,
    dependsOn := [.principalEquation, .completeIntegralRecovery,
      .constraintAndTimeExtension, .autonomousReduction,
      .hamiltonScopeAssessment, .homogeneousStability, .keplerExample,
      .generalPdeReduction, .characteristicConverse, .pfaffComparison],
    steps := [.assembleCompletePaper], outputs := [.completePaperResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [principalRoute, completeIntegralRoute, extensionRoute, autonomousRoute,
    hamiltonScopeRoute, homogeneousRoute, keplerRoute, generalPdeRoute,
    converseRoute, pfaffRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Jacobi 1837: Reduction of First-Order Partial Differential Equations",
    sources := [paperPages "97-162" "original article"],
    claims := claims, steps := rawSteps,
    mainConclusion := .completePaperResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by decide

theorem argument_auditable : argument.auditable = true := by decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by decide

theorem principal_and_recovery_routes_expose_printed_formula_packages :
    principalRoute.steps.contains .calculatePrincipalVariation = true ∧
      principalRoute.outputs.contains .principalResult = true ∧
        completeIntegralRoute.steps.contains
            .calculateCompleteIntegralRecovery = true ∧
          completeIntegralRoute.outputs.contains .completeIntegralResult = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    principalRoute.dependsOn = [] ∧
      completeIntegralRoute.dependsOn = [.principalEquation] ∧
      extensionRoute.dependsOn = [.completeIntegralRecovery] ∧
      autonomousRoute.dependsOn = [] ∧
      hamiltonScopeRoute.dependsOn = [.autonomousReduction] ∧
      homogeneousRoute.dependsOn = [.autonomousReduction] ∧
      keplerRoute.dependsOn = [.autonomousReduction] ∧
      generalPdeRoute.dependsOn = [] ∧
      converseRoute.dependsOn = [.generalPdeReduction] ∧
      pfaffRoute.dependsOn = [.generalPdeReduction] ∧
      completeRoute.dependsOn =
        [.principalEquation, .completeIntegralRecovery,
          .constraintAndTimeExtension, .autonomousReduction,
          .hamiltonScopeAssessment, .homogeneousStability,
          .keplerExample, .generalPdeReduction,
          .characteristicConverse, .pfaffComparison] := by
  native_decide

theorem mechanical_source_inputs_are_independent_hypotheses :
    argument.stepRule? .statePrincipalSetup =
        some ([], .principalSetup) ∧
      argument.stepRule? .calculatePrincipalVariation =
        some ([], .principalCalculation) ∧
      argument.stepRule? .stateCompleteIntegralLocalData =
        some ([], .completeIntegralLocalData) ∧
      argument.stepRule? .calculateCompleteIntegralRecovery =
        some ([], .completeIntegralCalculation) ∧
      argument.stepRule? .stateExtensionLocalData =
        some ([], .extensionLocalData) ∧
      argument.stepRule? .calculateExtension =
        some ([], .extensionCalculation) ∧
      argument.stepRule? .stateAutonomousSetup =
        some ([], .autonomousSetup) ∧
      argument.stepRule? .calculateAutonomousReduction =
        some ([], .autonomousCalculation) ∧
      argument.stepRule? .stateHamiltonScopeLocalData =
        some ([], .hamiltonScopeLocalData) ∧
      argument.stepRule? .calculateHamiltonScope =
        some ([], .hamiltonScopeCalculation) ∧
      argument.stepRule? .stateHomogeneousLocalData =
        some ([], .homogeneousLocalData) ∧
      argument.stepRule? .calculateHomogeneousConsequences =
        some ([], .homogeneousCalculation) ∧
      argument.stepRule? .stateKeplerLocalData =
        some ([], .keplerLocalData) ∧
      argument.stepRule? .calculateKeplerFunction =
        some ([], .keplerCalculation) := by
  constructor
  · native_decide
  constructor
  · native_decide
  constructor
  · native_decide
  constructor
  · native_decide
  constructor
  · native_decide
  constructor
  · native_decide
  constructor
  · native_decide
  constructor
  · native_decide
  constructor
  · native_decide
  constructor
  · native_decide
  constructor
  · native_decide
  constructor
  · native_decide
  constructor
  · native_decide
  · native_decide

theorem pde_source_inputs_are_independent_hypotheses :
    argument.stepRule? .stateGeneralPdeSetup =
        some ([], .generalPdeSetup) ∧
      argument.stepRule? .calculateGeneralCharacteristics =
        some ([], .generalPdeCalculation) ∧
      argument.stepRule? .stateConverseLocalData =
        some ([], .converseLocalData) ∧
      argument.stepRule? .calculateConverse =
        some ([], .converseCalculation) ∧
      argument.stepRule? .statePfaffLocalData =
        some ([], .pfaffLocalData) ∧
      argument.stepRule? .calculatePfaffComparison =
        some ([], .pfaffCalculation) := by
  native_decide

theorem mechanical_result_steps_apply_exact_inputs :
    argument.stepRule? .derivePrincipalResult =
        some ([.principalSetup, .principalCalculation],
          .principalResult) ∧
      argument.stepRule? .deriveCompleteIntegralSetup =
        some ([.principalResult, .completeIntegralLocalData],
          .completeIntegralSetup) ∧
      argument.stepRule? .deriveCompleteIntegralResult =
        some ([.completeIntegralSetup, .completeIntegralCalculation],
          .completeIntegralResult) ∧
      argument.stepRule? .deriveExtensionSetup =
        some ([.completeIntegralResult, .extensionLocalData],
          .extensionSetup) ∧
      argument.stepRule? .deriveExtensionResult =
        some ([.extensionSetup, .extensionCalculation],
          .extensionResult) ∧
      argument.stepRule? .deriveAutonomousResult =
        some ([.autonomousSetup, .autonomousCalculation],
          .autonomousResult) ∧
      argument.stepRule? .deriveHamiltonScopeSetup =
        some ([.autonomousResult, .hamiltonScopeLocalData],
          .hamiltonScopeSetup) ∧
      argument.stepRule? .deriveHamiltonScopeResult =
        some ([.hamiltonScopeSetup, .hamiltonScopeCalculation],
          .hamiltonScopeResult) ∧
      argument.stepRule? .deriveHomogeneousSetup =
        some ([.autonomousResult, .homogeneousLocalData],
          .homogeneousSetup) ∧
      argument.stepRule? .deriveHomogeneousResult =
        some ([.homogeneousSetup, .homogeneousCalculation],
          .homogeneousResult) ∧
      argument.stepRule? .deriveKeplerSetup =
        some ([.autonomousResult, .keplerLocalData],
          .keplerSetup) ∧
      argument.stepRule? .deriveKeplerResult =
        some ([.keplerSetup, .keplerCalculation],
          .keplerResult) := by
  native_decide

theorem pde_and_complete_result_steps_apply_exact_inputs :
    argument.stepRule? .deriveGeneralPdeResult =
        some ([.generalPdeSetup, .generalPdeCalculation],
          .generalPdeResult) ∧
      argument.stepRule? .deriveConverseSetup =
        some ([.generalPdeResult, .converseLocalData],
          .converseSetup) ∧
      argument.stepRule? .deriveConverseResult =
        some ([.converseSetup, .converseCalculation],
          .converseResult) ∧
      argument.stepRule? .derivePfaffSetup =
        some ([.generalPdeResult, .pfaffLocalData],
          .pfaffSetup) ∧
      argument.stepRule? .derivePfaffResult =
        some ([.pfaffSetup, .pfaffCalculation],
          .pfaffResult) ∧
      argument.stepRule? .assembleCompletePaper =
        some ([.principalResult, .completeIntegralResult,
          .extensionResult, .autonomousResult, .hamiltonScopeResult,
          .homogeneousResult, .keplerResult, .generalPdeResult,
          .converseResult, .pfaffResult], .completePaperResult) := by
  native_decide

theorem kepler_result_retains_imported_lambert_dependency :
    argument.ClaimReliesOnJustification .keplerResult .importedResult := by
  decide

theorem complete_result_retains_deferred_calculations :
    argument.ClaimReliesOnJustification
      .completePaperResult .deferredCalculation := by
  decide

end PhysicsLogic.Papers.JacobiPDEReduction1837
