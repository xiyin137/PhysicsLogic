import PhysicsLogic.Logic.Route

/-!
# Hamilton 1834 Source Map

Auxiliary provenance and route order for Hamilton's first essay on the
characteristic function of motion. Physical semantics live in
`PhysicsLogic.Papers.HamiltonGeneralMethod1834`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HamiltonGeneralMethod1834

open PhysicsLogic.Logic

inductive Atom where
  | generalSetup
  | stationaryActionComparisonScope
  | varyingActionCalculation
  | varyingActionResult
  | endpointDerivativeCalculation
  | endpointDerivativeResult
  | recoverySetup
  | completeRecoveryCalculation
  | recoveryResult
  | equationSetup
  | equationVerification
  | equationResult
  | methodApplicabilityScope
  | relativeSetup
  | relativeCalculation
  | relativeResult
  | ternarySetup
  | ternaryCalculation
  | ternaryResult
  | multipleGeometrySetup
  | multipleGeometryCalculation
  | multipleGeometryResult
  | binarySetup
  | binaryCalculation
  | binaryResult
  | keplerSetup
  | keplerCalculation
  | keplerResult
  | perturbationSetup
  | exactCorrection
  | relativeCorrectionSourceFormula
  | approximateCorrection
  | perturbationResult
  | principalSetup
  | principalCalculation
  | principalResult
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | generalSetup
  | stationaryActionComparisonScope
  | varyingActionCalculation
  | varyingActionResult
  | endpointDerivativeCalculation
  | endpointDerivativeResult
  | recoverySetup
  | completeRecoveryCalculation
  | recoveryResult
  | equationSetup
  | equationVerification
  | equationResult
  | methodApplicabilityScope
  | relativeSetup
  | relativeCalculation
  | relativeResult
  | ternarySetup
  | ternaryCalculation
  | ternaryResult
  | multipleGeometrySetup
  | multipleGeometryCalculation
  | multipleGeometryResult
  | binarySetup
  | binaryCalculation
  | binaryResult
  | keplerSetup
  | keplerCalculation
  | keplerResult
  | perturbationSetup
  | exactCorrection
  | relativeCorrectionSourceFormula
  | approximateCorrection
  | perturbationResult
  | principalSetup
  | principalCalculation
  | principalResult
  | completePaperResult
deriving DecidableEq, Repr

inductive StepId where
  | stateGeneralSetup
  | stateStationaryActionComparison
  | supplyVaryingActionCalculation
  | deriveVaryingAction
  | supplyEndpointDerivativeCalculation
  | deriveEndpointDerivatives
  | stateRecoverySetup
  | supplyCompleteRecoveryCalculation
  | deriveCompleteRecovery
  | stateEquationSetup
  | supplyCharacteristicEquationCalculation
  | deriveEquationResult
  | stateMethodApplicabilityScope
  | stateRelativeSetup
  | supplyRelativeReductionCalculation
  | deriveRelativeResult
  | stateTernarySetup
  | supplyTernaryCharacteristicCalculation
  | deriveTernaryResult
  | stateMultipleGeometrySetup
  | supplyMultipleGeometryCalculation
  | deriveMultipleGeometryResult
  | stateBinarySetup
  | supplyBinaryReductionCalculation
  | deriveBinaryResult
  | stateKeplerSetup
  | supplyKeplerSpecializationCalculation
  | deriveKeplerResult
  | statePerturbationSetup
  | supplyExactCorrectionCalculation
  | retainRelativeCorrectionSourceFormula
  | supplyFirstOrderPerturbationCalculation
  | derivePerturbationResult
  | statePrincipalSetup
  | supplyPrincipalFunctionCalculation
  | derivePrincipalResult
  | assembleCompletePaper
deriving DecidableEq, Repr

inductive RouteId where
  | varyingAction
  | endpointDerivatives
  | characteristicRecovery
  | characteristicEquations
  | methodApplicabilityScope
  | relativeReduction
  | ternaryCharacteristicRecovery
  | multipleSystemGeometry
  | binaryMotion
  | keplerSpecialization
  | perturbationScheme
  | principalFunction
  | completePaper
deriving DecidableEq, Repr

inductive RouteKind where
  | endpointVariation
  | signedEndpointDerivatives
  | completeIntegralRecovery
  | characteristicEquationVerification
  | conservationLimitedApplicability
  | centreRelativeReduction
  | ternaryCharacteristicReconstruction
  | multipleSystemRelativeGeometry
  | binaryQuadrature
  | newtonianConicSpecialization
  | controlledPerturbation
  | timePrincipalTransformation
  | completeAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "W. R. Hamilton, On a General Method in Dynamics, Philosophical Transactions 124 (1834), 247-308"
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
    paperClaim .generalSetup .generalSetup .setupPremise
      (paperPages "249-251, sections 1-2"
        "force-function equations, living force, and action integral"),
    paperClaim .stationaryActionComparisonScope
      .stationaryActionComparisonScope .setupPremise
      (paperPages "252-253, section 3"
        "fixed-endpoint stationary variation is geometrically admissible but dynamically impossible, unlike the distinct dynamically possible varying-action neighbor"),
    paperClaim .varyingActionCalculation .varyingActionCalculation .intermediate
      (paperPages "250-253, equations (8)-(A)"
        "equation (A): action variation equals final endpoint momentum pairing minus initial endpoint momentum pairing plus elapsed time times energy variation"
        .reconstructedStep),
    paperClaim .varyingActionResult .varyingActionResult .mainConclusion
      (paperPages "251-253, sections 2-3"
        "retain equation (A) as a signed endpoint-and-energy value relation distinguished from stationary action"),
    paperClaim .endpointDerivativeCalculation .endpointDerivativeCalculation
      .intermediate
      (paperPages "251-253, equations (C)-(D)"
        "groups (C)-(D): final endpoint derivatives equal positive momenta and initial endpoint derivatives equal negative momenta"
        .reconstructedStep),
    paperClaim .endpointDerivativeResult .endpointDerivativeResult
      .mainConclusion
      (paperPages "251-253, equations (C)-(D)"
        "retain the +1 final and -1 initial derivative equalities before parameter-family recovery"),
    paperClaim .recoverySetup .recoverySetup .setupPremise
      (paperPages "251-252, equations (C)-(E)"
        "characteristic action with complete endpoint parameter family"),
    paperClaim .completeRecoveryCalculation .completeRecoveryCalculation
      .intermediate
      (paperPages "251-256, equations (E), (K)-(N)"
        "equation (E), partial V over partial H equals elapsed time, while parameter derivatives select motion and the derivative relations give complete motion integrals"
        .reconstructedStep),
    paperClaim .recoveryResult .recoveryResult .mainConclusion
      (paperPages "251-256, sections 2-5"
        "for the selected characteristic action and complete endpoint parameter family, oppositely signed endpoint derivatives supply momentum, elapsed time, the selected motion, and complete intermediate and final integrals"),
    paperClaim .equationSetup .equationSetup .setupPremise
      (paperPages "253, equations (F)-(G)"
        "initial and final characteristic equations with endpoint potentials"),
    paperClaim .equationVerification .equationVerification .intermediate
      (paperPages "253-257, sections 4-6"
        "retain the value-level equations (F)-(G), then differentiate and eliminate to recover dynamics and known integrals"
        .reconstructedStep),
    paperClaim .equationResult .equationResult .mainConclusion
      (paperPages "253-257" "reciprocal verification of the characteristic method"),
    paperClaim .methodApplicabilityScope .methodApplicabilityScope
      .intermediate
      (paperPages "262, sections 8-9"
        "constrained systems and foreign agencies remain inside the method only when consistent with living-force conservation; nonconservative cases are excluded, and application combines living force with varying action"),
    paperClaim .relativeSetup .relativeSetup .setupPremise
      (paperPages "258-266, sections 7-10"
        "general coordinates, constraints, centre coordinates, and the selected-to-relative system reduction"),
    paperClaim .relativeCalculation .relativeCalculation .intermediate
      (paperPages "258-273, sections 7-12"
        "transform variation and separate centre and relative action"
        .reconstructedStep),
    paperClaim .relativeResult .relativeResult .mainConclusion
      (paperPages "266-273" "reduced relative characteristic problem"),
    paperClaim .ternarySetup .ternarySetup .setupPremise
      (paperPages "286-289, section 17"
        "three-point pairwise-distance force system, conserved living force, and centre-relative specialization"),
    paperClaim .ternaryCalculation .ternaryCalculation .intermediate
      (paperPages "286-290, section 17, equations (B4)-(O4)"
        "paired characteristic equations recover nine full-system and six relative intermediate and final integrals, with time from the energy derivative"
        .reconstructedStep),
    paperClaim .ternaryResult .ternaryResult .mainConclusion
      (paperPages "286-290, section 17"
        "ternary characteristic action reconstructs full and relative motion"),
    paperClaim .multipleGeometrySetup .multipleGeometrySetup .setupPremise
      (paperPages "290-293, section 18"
        "identify the selected three- and four-point systems with their relative actions and endpoint geometries"),
    paperClaim .multipleGeometryCalculation .multipleGeometryCalculation
      .intermediate
      (paperPages "290-293, section 18, equations (N4)-(131)"
        "split centre and relative action and energy, impose translation and rotation derivative constraints, reduce the ternary action to nine independent pentagon quantities, count the four-point heptagon data, and extend the rule to multiple systems"
        .reconstructedStep),
    paperClaim .multipleGeometryResult .multipleGeometryResult
      .mainConclusion
      (paperPages "290-293, section 18"
        "relative characteristic functions depend only on invariant endpoint geometry, with explicit pentagon and heptagon counts and a general multiple-system extension"),
    paperClaim .binarySetup .binarySetup .setupPremise
      (paperPages "273-275, section 13"
        "specialize the relative-motion problem to two masses with arbitrary central attraction or repulsion"),
    paperClaim .binaryCalculation .binaryCalculation .intermediate
      (paperPages "275-280, sections 13-14"
        "binary quadrature and endpoint differentiation" .reconstructedStep),
    paperClaim .binaryResult .binaryResult .mainConclusion
      (paperPages "278-280"
        "centre motion, planar orbit, area law, orbit equation, and time law"),
    paperClaim .keplerSetup .keplerSetup .setupPremise
      (paperPages "280-281, section 15"
        "particularize the selected binary system further to Newtonian attraction"),
    paperClaim .keplerCalculation .keplerCalculation .intermediate
      (paperPages "281-286, sections 15-16"
        "conic and chord-plus-sum-of-radii calculation" .reconstructedStep),
    paperClaim .keplerResult .keplerResult .mainConclusion
      (paperPages "283-286"
        "Lambert time dependence and parabolic/hyperbolic limits"),
    paperClaim .perturbationSetup .perturbationSetup .setupPremise
      (paperPages "293-297, sections 19-20"
        "split action and one-predominant-mass regime"),
    paperClaim .exactCorrection .exactCorrection .intermediate
      (paperPages "294-301, equations (A5)-(G6)"
        "exact correction identity" .reconstructedStep),
    paperClaim .relativeCorrectionSourceFormula
      .relativeCorrectionSourceFormula .intermediate
      (paperPages "296, equations (O5) and (P5)"
        "rigorous relative correction and approximate first-order expression"
        .directStatement),
    paperClaim .approximateCorrection .approximateCorrection .intermediate
      (paperPages "295-306, sections 19-22"
        "drop higher-order correction and calculate perturbations"
        .reconstructedStep),
    paperClaim .perturbationResult .perturbationResult .mainConclusion
      (paperPages "301-306, sections 21-22"
        "corrected binary relations yield predominant-mass perturbations"),
    paperClaim .principalSetup .principalSetup .setupPremise
      (paperPages "307, section 23" "introduce time principal function"),
    paperClaim .principalCalculation .principalCalculation .intermediate
      (paperPages "307-308, sections 23-24"
        "principal variation, first-order equations, and correction rule"
        .reconstructedStep),
    paperClaim .principalResult .principalResult .mainConclusion
      (paperPages "248-249 and 307-308"
        "time principal form retained with the essay's explicit sketch scope"),
    paperClaim .completePaperResult .completePaperResult .mainConclusion
      (paperPages "247-308" "complete ordered paper result" .reconstructedStep)
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    paperStep .stateGeneralSetup [] .generalSetup .introduce .physicalPrinciple
      (paperPages "249-251" "state force dynamics and living-force setup"),
    paperStep .stateStationaryActionComparison []
      .stationaryActionComparisonScope .introduce .physicalPrinciple
      (paperPages "252-253"
        "retain fixed-endpoint stationary action as a distinct dynamically impossible comparison"),
    paperStep .supplyVaryingActionCalculation
      []
      .varyingActionCalculation
      .computation .deferredCalculation
      (paperPages "250-253"
        "calculate equation (A) with final-minus-initial endpoint pairings and the time-energy-variation term"),
    paperStep .deriveVaryingAction
      [.generalSetup, .stationaryActionComparisonScope,
        .varyingActionCalculation] .varyingActionResult
      .logicalComposition .paperDerivation
      (paperPages "251-253" "derive law of varying action"),
    paperStep .supplyEndpointDerivativeCalculation
      [] .endpointDerivativeCalculation
      .computation .deferredCalculation
      (paperPages "251-253"
        "differentiate action as groups (C)-(D) with +1 final and -1 initial endpoint coefficients"),
    paperStep .deriveEndpointDerivatives
      [.varyingActionResult, .endpointDerivativeCalculation]
      .endpointDerivativeResult .logicalComposition .paperDerivation
      (paperPages "251-253"
        "retain the two oppositely signed endpoint momentum readouts"),
    paperStep .stateRecoverySetup [] .recoverySetup
      .introduce .definition
      (paperPages "251-252"
        "state the complete endpoint parameter family"),
    paperStep .supplyCompleteRecoveryCalculation
      [] .completeRecoveryCalculation
      .computation .deferredCalculation
      (paperPages "251-256"
        "use equation (E), partial V over partial H equals time, with parameter derivatives to recover complete motion integrals"),
    paperStep .deriveCompleteRecovery
      [.endpointDerivativeResult, .recoverySetup,
        .completeRecoveryCalculation] .recoveryResult
      .logicalComposition .paperDerivation
      (paperPages "251-256" "recover complete motion integrals"),
    paperStep .stateEquationSetup [] .equationSetup
      .introduce .definition
      (paperPages "253" "state initial and final first-order equations"),
    paperStep .supplyCharacteristicEquationCalculation
      [] .equationVerification
      .computation .deferredCalculation
      (paperPages "253-257"
        "retain equations (F)-(G), then differentiate and eliminate"),
    paperStep .deriveEquationResult
      [.endpointDerivativeResult, .equationSetup, .equationVerification]
      .equationResult
      .logicalComposition .paperDerivation
      (paperPages "253-257" "recover motion and known first integrals"),
    paperStep .stateMethodApplicabilityScope []
      .methodApplicabilityScope .introduce .physicalPrinciple
      (paperPages "262, sections 8-9"
        "retain the conservation-limited scope of the characteristic method"),
    paperStep .stateRelativeSetup [] .relativeSetup
      .introduce .definition
      (paperPages "258-266"
        "introduce transformed coordinates and the selected-to-relative reduction"),
    paperStep .supplyRelativeReductionCalculation
      [] .relativeCalculation
      .reduction .deferredCalculation
      (paperPages "258-273" "separate centre and relative action"),
    paperStep .deriveRelativeResult
      [.varyingActionResult, .relativeSetup, .relativeCalculation]
      .relativeResult
      .logicalComposition .paperDerivation
      (paperPages "266-273" "derive relative characteristic problem"),
    paperStep .stateTernarySetup [] .ternarySetup
      .introduce .physicalPrinciple
      (paperPages "286-289, section 17"
        "select the three-point pairwise-force specialization and its relative system"),
    paperStep .supplyTernaryCharacteristicCalculation
      []
      .ternaryCalculation .computation .deferredCalculation
      (paperPages "286-290, section 17"
        "calculate paired characteristic equations and full and relative endpoint integrals"),
    paperStep .deriveTernaryResult
      [.varyingActionResult, .relativeResult, .ternarySetup,
        .ternaryCalculation]
      .ternaryResult .logicalComposition .paperDerivation
      (paperPages "286-290, section 17"
        "reconstruct the ternary full and relative motion"),
    paperStep .stateMultipleGeometrySetup [] .multipleGeometrySetup
      .introduce .definition
      (paperPages "290-293, section 18"
        "select the ternary pentagon, four-point heptagon, and multiple-system families"),
    paperStep .supplyMultipleGeometryCalculation
      []
      .multipleGeometryCalculation .reduction .deferredCalculation
      (paperPages "290-293, section 18"
        "derive centre-relative splitting, translation and rotation constraints, invariant geometry, and distance counts"),
    paperStep .deriveMultipleGeometryResult
      [.ternaryResult, .multipleGeometrySetup,
        .multipleGeometryCalculation]
      .multipleGeometryResult .logicalComposition .paperDerivation
      (paperPages "290-293, section 18"
        "establish the pentagon, heptagon, and general multiple-system geometric reduction"),
    paperStep .stateBinarySetup [] .binarySetup
      .introduce .physicalPrinciple
      (paperPages "273-275"
        "specialize the relative-motion problem to two points"),
    paperStep .supplyBinaryReductionCalculation
      [] .binaryCalculation
      .computation .deferredCalculation
      (paperPages "275-280" "evaluate binary characteristic quadrature"),
    paperStep .deriveBinaryResult
      [.relativeResult, .binarySetup, .binaryCalculation] .binaryResult
      .logicalComposition .paperDerivation
      (paperPages "278-280" "recover binary orbit and time laws"),
    paperStep .stateKeplerSetup [] .keplerSetup
      .introduce .physicalPrinciple
      (paperPages "280-281"
        "particularize the binary problem to inverse-distance attraction"),
    paperStep .supplyKeplerSpecializationCalculation
      [] .keplerCalculation
      .computation .deferredCalculation
      (paperPages "281-286" "calculate conic characteristic function"),
    paperStep .deriveKeplerResult
      [.binaryResult, .keplerSetup, .keplerCalculation] .keplerResult
      .logicalComposition .paperDerivation
      (paperPages "283-286" "derive Lambert dependence and limiting branches"),
    paperStep .statePerturbationSetup [] .perturbationSetup
      .introduce .physicalPrinciple
      (paperPages "293-297" "split action in predominant-mass regime"),
    paperStep .supplyExactCorrectionCalculation
      [] .exactCorrection
      .computation .deferredCalculation
      (paperPages "294-301" "derive exact correction identity"),
    paperStep .retainRelativeCorrectionSourceFormula
      [.varyingActionResult, .perturbationSetup, .exactCorrection]
      .relativeCorrectionSourceFormula
      .computation .paperDerivation
      (paperPages "296, equations (O5) and (P5)"
        "retain the rigorous correction and approximate first-order formula"
        .directStatement),
    paperStep .supplyFirstOrderPerturbationCalculation
      []
      .approximateCorrection
      .approximation .controlledApproximation
      (paperPages "295-306" "neglect higher-order correction terms"),
    paperStep .derivePerturbationResult
      [.varyingActionResult, .multipleGeometryResult,
        .perturbationSetup, .exactCorrection,
        .relativeCorrectionSourceFormula, .approximateCorrection]
      .perturbationResult .logicalComposition .paperDerivation
      (paperPages "301-306" "recover selected perturbations"),
    paperStep .statePrincipalSetup [] .principalSetup
      .introduce .definition
      (paperPages "307" "transform to time principal function"),
    paperStep .supplyPrincipalFunctionCalculation
      [] .principalCalculation
      .computation .deferredCalculation
      (paperPages "307-308" "derive principal equations and correction rule"),
    paperStep .derivePrincipalResult
      [.varyingActionResult, .principalSetup, .principalCalculation]
      .principalResult
      .logicalComposition .openObligation
      (paperPages "248-249 and 307-308"
        "retain the explicitly incomplete sketch scope"),
    paperStep .assembleCompletePaper
      [.varyingActionResult, .endpointDerivativeResult, .recoveryResult,
        .equationResult, .methodApplicabilityScope,
        .relativeResult, .ternaryResult, .multipleGeometryResult,
        .binaryResult, .keplerResult, .perturbationResult, .principalResult]
      .completePaperResult .logicalComposition .logicalRule
      (paperPages "247-308" "assemble distinct routes" .reconstructedStep)
  ]

def varyingActionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .varyingAction, kind := .endpointVariation, dependsOn := [],
    steps := [.stateGeneralSetup, .stateStationaryActionComparison,
      .supplyVaryingActionCalculation, .deriveVaryingAction],
    outputs := [.varyingActionResult] }

def endpointDerivativeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .endpointDerivatives, kind := .signedEndpointDerivatives,
    dependsOn := [.varyingAction],
    steps := [.supplyEndpointDerivativeCalculation, .deriveEndpointDerivatives],
    outputs := [.endpointDerivativeResult] }

def recoveryRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .characteristicRecovery, kind := .completeIntegralRecovery,
    dependsOn := [.endpointDerivatives],
    steps := [.stateRecoverySetup, .supplyCompleteRecoveryCalculation,
      .deriveCompleteRecovery], outputs := [.recoveryResult] }

def equationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .characteristicEquations,
    kind := .characteristicEquationVerification,
    dependsOn := [.endpointDerivatives],
    steps := [.stateEquationSetup, .supplyCharacteristicEquationCalculation,
      .deriveEquationResult], outputs := [.equationResult] }

def methodApplicabilityScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .methodApplicabilityScope,
    kind := .conservationLimitedApplicability,
    dependsOn := [],
    steps := [.stateMethodApplicabilityScope],
    outputs := [.methodApplicabilityScope] }

def relativeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .relativeReduction, kind := .centreRelativeReduction,
    dependsOn := [.varyingAction],
    steps := [.stateRelativeSetup, .supplyRelativeReductionCalculation,
      .deriveRelativeResult], outputs := [.relativeResult] }

def ternaryRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .ternaryCharacteristicRecovery,
    kind := .ternaryCharacteristicReconstruction,
    dependsOn := [.varyingAction, .relativeReduction],
    steps := [.stateTernarySetup, .supplyTernaryCharacteristicCalculation,
      .deriveTernaryResult], outputs := [.ternaryResult] }

def multipleGeometryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .multipleSystemGeometry,
    kind := .multipleSystemRelativeGeometry,
    dependsOn := [.ternaryCharacteristicRecovery],
    steps := [.stateMultipleGeometrySetup, .supplyMultipleGeometryCalculation,
      .deriveMultipleGeometryResult], outputs := [.multipleGeometryResult] }

def binaryRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .binaryMotion, kind := .binaryQuadrature,
    dependsOn := [.relativeReduction],
    steps := [.stateBinarySetup, .supplyBinaryReductionCalculation,
      .deriveBinaryResult], outputs := [.binaryResult] }

def keplerRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .keplerSpecialization, kind := .newtonianConicSpecialization,
    dependsOn := [.binaryMotion],
    steps := [.stateKeplerSetup, .supplyKeplerSpecializationCalculation,
      .deriveKeplerResult], outputs := [.keplerResult] }

def perturbationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .perturbationScheme, kind := .controlledPerturbation,
    dependsOn := [.varyingAction, .multipleSystemGeometry],
    steps := [.statePerturbationSetup, .supplyExactCorrectionCalculation,
      .retainRelativeCorrectionSourceFormula,
      .supplyFirstOrderPerturbationCalculation, .derivePerturbationResult],
    outputs := [.relativeCorrectionSourceFormula, .perturbationResult] }

def principalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .principalFunction, kind := .timePrincipalTransformation,
    dependsOn := [.varyingAction],
    steps := [.statePrincipalSetup, .supplyPrincipalFunctionCalculation,
      .derivePrincipalResult], outputs := [.principalResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePaper, kind := .completeAssessment,
    dependsOn := [.varyingAction, .endpointDerivatives,
      .characteristicRecovery,
      .characteristicEquations, .methodApplicabilityScope,
      .relativeReduction, .ternaryCharacteristicRecovery,
      .multipleSystemGeometry, .binaryMotion,
      .keplerSpecialization, .perturbationScheme, .principalFunction],
    steps := [.assembleCompletePaper], outputs := [.completePaperResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [varyingActionRoute, endpointDerivativeRoute, recoveryRoute,
    equationRoute, methodApplicabilityScopeRoute, relativeRoute,
    ternaryRoute, multipleGeometryRoute, binaryRoute, keplerRoute,
    perturbationRoute, principalRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Hamilton 1834: On a General Method in Dynamics",
    sources := [paperPages "247-308" "original article"],
    claims := claims, steps := rawSteps,
    mainConclusion := .completePaperResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by decide

theorem argument_auditable : argument.auditable = true := by decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by decide

theorem routes_have_exact_predecessor_graph :
    varyingActionRoute.dependsOn = [] ∧
      endpointDerivativeRoute.dependsOn = [.varyingAction] ∧
      recoveryRoute.dependsOn = [.endpointDerivatives] ∧
      equationRoute.dependsOn = [.endpointDerivatives] ∧
      methodApplicabilityScopeRoute.dependsOn = [] ∧
      relativeRoute.dependsOn = [.varyingAction] ∧
      ternaryRoute.dependsOn = [.varyingAction, .relativeReduction] ∧
      multipleGeometryRoute.dependsOn = [.ternaryCharacteristicRecovery] ∧
      binaryRoute.dependsOn = [.relativeReduction] ∧
      keplerRoute.dependsOn = [.binaryMotion] ∧
      perturbationRoute.dependsOn =
        [.varyingAction, .multipleSystemGeometry] ∧
      principalRoute.dependsOn = [.varyingAction] ∧
      completeRoute.dependsOn =
        [.varyingAction, .endpointDerivatives, .characteristicRecovery,
          .characteristicEquations, .methodApplicabilityScope,
          .relativeReduction, .ternaryCharacteristicRecovery,
          .multipleSystemGeometry, .binaryMotion, .keplerSpecialization,
          .perturbationScheme, .principalFunction] := by
  native_decide

theorem endpoint_derivatives_have_no_redundant_setup_step :
    endpointDerivativeRoute.steps =
      [.supplyEndpointDerivativeCalculation, .deriveEndpointDerivatives] := by
  rfl

theorem downstream_setups_are_local_to_their_routes :
    argument.stepRule? .stateStationaryActionComparison =
        some ([], .stationaryActionComparisonScope) ∧
      argument.stepRule? .stateMethodApplicabilityScope =
        some ([], .methodApplicabilityScope) ∧
      argument.stepRule? .stateRecoverySetup =
        some ([], .recoverySetup) ∧
      argument.stepRule? .stateEquationSetup =
        some ([], .equationSetup) ∧
      argument.stepRule? .stateRelativeSetup =
        some ([], .relativeSetup) ∧
      argument.stepRule? .stateTernarySetup =
        some ([], .ternarySetup) ∧
      argument.stepRule? .stateMultipleGeometrySetup =
        some ([], .multipleGeometrySetup) ∧
      argument.stepRule? .stateBinarySetup =
        some ([], .binarySetup) ∧
      argument.stepRule? .stateKeplerSetup =
        some ([], .keplerSetup) ∧
      argument.stepRule? .statePerturbationSetup =
        some ([], .perturbationSetup) ∧
      argument.stepRule? .statePrincipalSetup =
        some ([], .principalSetup) := by
  native_decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyVaryingActionCalculation =
        some ([], .varyingActionCalculation) ∧
      argument.stepRule? .supplyEndpointDerivativeCalculation =
        some ([], .endpointDerivativeCalculation) ∧
      argument.stepRule? .supplyCompleteRecoveryCalculation =
        some ([], .completeRecoveryCalculation) ∧
      argument.stepRule? .supplyCharacteristicEquationCalculation =
        some ([], .equationVerification) := by
  native_decide

theorem middle_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyRelativeReductionCalculation =
        some ([], .relativeCalculation) ∧
      argument.stepRule? .supplyTernaryCharacteristicCalculation =
        some ([], .ternaryCalculation) ∧
      argument.stepRule? .supplyMultipleGeometryCalculation =
        some ([], .multipleGeometryCalculation) ∧
      argument.stepRule? .supplyBinaryReductionCalculation =
        some ([], .binaryCalculation) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyKeplerSpecializationCalculation =
        some ([], .keplerCalculation) ∧
      argument.stepRule? .supplyExactCorrectionCalculation =
        some ([], .exactCorrection) ∧
      argument.stepRule? .supplyFirstOrderPerturbationCalculation =
        some ([], .approximateCorrection) ∧
      argument.stepRule? .supplyPrincipalFunctionCalculation =
        some ([], .principalCalculation) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveVaryingAction =
        some
          ([.generalSetup, .stationaryActionComparisonScope,
            .varyingActionCalculation], .varyingActionResult) ∧
      argument.stepRule? .deriveEndpointDerivatives =
        some
          ([.varyingActionResult, .endpointDerivativeCalculation],
            .endpointDerivativeResult) ∧
      argument.stepRule? .deriveCompleteRecovery =
        some
          ([.endpointDerivativeResult, .recoverySetup,
            .completeRecoveryCalculation], .recoveryResult) ∧
      argument.stepRule? .deriveEquationResult =
        some
          ([.endpointDerivativeResult, .equationSetup,
            .equationVerification], .equationResult) := by
  native_decide

theorem middle_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveRelativeResult =
        some
          ([.varyingActionResult, .relativeSetup, .relativeCalculation],
            .relativeResult) ∧
      argument.stepRule? .deriveTernaryResult =
        some
          ([.varyingActionResult, .relativeResult, .ternarySetup,
            .ternaryCalculation], .ternaryResult) ∧
      argument.stepRule? .deriveMultipleGeometryResult =
        some
          ([.ternaryResult, .multipleGeometrySetup,
            .multipleGeometryCalculation], .multipleGeometryResult) ∧
      argument.stepRule? .deriveBinaryResult =
        some
          ([.relativeResult, .binarySetup, .binaryCalculation],
            .binaryResult) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveKeplerResult =
        some
          ([.binaryResult, .keplerSetup, .keplerCalculation],
            .keplerResult) ∧
      argument.stepRule? .derivePerturbationResult =
        some
          ([.varyingActionResult, .multipleGeometryResult,
            .perturbationSetup, .exactCorrection,
            .relativeCorrectionSourceFormula,
            .approximateCorrection], .perturbationResult) ∧
      argument.stepRule? .retainRelativeCorrectionSourceFormula =
        some
          ([.varyingActionResult, .perturbationSetup, .exactCorrection],
            .relativeCorrectionSourceFormula) ∧
      argument.stepRule? .derivePrincipalResult =
        some
          ([.varyingActionResult, .principalSetup,
            .principalCalculation], .principalResult) := by
  native_decide

theorem
    varying_action_route_keeps_stationary_and_varying_comparisons_distinct :
    argument.stepRule? .stateStationaryActionComparison =
        some ([], .stationaryActionComparisonScope) ∧
      argument.stepRule? .supplyVaryingActionCalculation =
        some ([], .varyingActionCalculation) ∧
      argument.stepRule? .deriveVaryingAction =
        some ([.generalSetup, .stationaryActionComparisonScope,
          .varyingActionCalculation], .varyingActionResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .endpointDerivativeResult .deriveVaryingAction ∧
      argument.ClaimReliesOnStep
        .recoveryResult .deriveEndpointDerivatives ∧
      argument.ClaimReliesOnStep
        .equationResult .deriveEndpointDerivatives ∧
      argument.ClaimReliesOnStep
        .relativeResult .deriveVaryingAction ∧
      argument.ClaimReliesOnStep
        .ternaryResult .deriveVaryingAction ∧
      argument.ClaimReliesOnStep
        .ternaryResult .deriveRelativeResult ∧
      argument.ClaimReliesOnStep
        .multipleGeometryResult .deriveTernaryResult ∧
      argument.ClaimReliesOnStep
        .binaryResult .deriveRelativeResult ∧
      argument.ClaimReliesOnStep
        .keplerResult .deriveBinaryResult ∧
      argument.ClaimReliesOnStep
        .perturbationResult .deriveVaryingAction ∧
      argument.ClaimReliesOnStep
        .perturbationResult .deriveMultipleGeometryResult ∧
      argument.ClaimReliesOnStep
        .perturbationResult .retainRelativeCorrectionSourceFormula ∧
      argument.ClaimReliesOnStep
        .principalResult .deriveVaryingAction ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveVaryingAction ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveEndpointDerivatives ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveCompleteRecovery ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveEquationResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .stateMethodApplicabilityScope ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveRelativeResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveTernaryResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveMultipleGeometryResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveBinaryResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveKeplerResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .derivePerturbationResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .derivePrincipalResult := by
  native_decide

theorem perturbation_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .perturbationResult .controlledApproximation := by
  decide

theorem perturbation_route_exposes_relative_correction_source_formula :
    perturbationRoute.outputs.contains .relativeCorrectionSourceFormula = true ∧
      argument.stepRule? .retainRelativeCorrectionSourceFormula =
        some
          ([.varyingActionResult, .perturbationSetup, .exactCorrection],
            .relativeCorrectionSourceFormula) ∧
      argument.stepRule? .derivePerturbationResult =
        some
          ([.varyingActionResult, .multipleGeometryResult,
            .perturbationSetup, .exactCorrection,
            .relativeCorrectionSourceFormula, .approximateCorrection],
            .perturbationResult) := by
  native_decide

theorem multiple_system_geometry_result_retains_deferred_calculation :
    argument.ClaimReliesOnJustification
      .multipleGeometryResult .deferredCalculation := by
  decide

theorem perturbation_application_consumes_multiple_system_geometry :
    argument.ClaimReliesOnStep
        .perturbationResult .deriveMultipleGeometryResult ∧
      .multipleSystemGeometry ∈ perturbationRoute.dependsOn := by
  decide

theorem characteristic_equation_route_uses_endpoint_derivatives_without_complete_recovery :
    equationRoute.dependsOn = [.endpointDerivatives] ∧
      .characteristicRecovery ∉ equationRoute.dependsOn := by
  decide

theorem complete_result_retains_open_sketch_scope :
    argument.ClaimReliesOnJustification
      .completePaperResult .openObligation := by
  decide

theorem method_applicability_scope_retains_physical_principle :
    argument.ClaimReliesOnJustification
      .methodApplicabilityScope .physicalPrinciple := by
  decide

theorem complete_result_retains_method_applicability_scope :
    argument.ClaimReliesOnStep
      .completePaperResult .stateMethodApplicabilityScope := by
  decide

end PhysicsLogic.Papers.HamiltonGeneralMethod1834
