import PhysicsLogic.Logic.Route

/-!
# Raychaudhuri 1955 Source Map

This auxiliary module records the source order and epistemic status of
Raychaudhuri's original paper *Relativistic Cosmology. I*. The physical
semantics live in `PhysicsLogic.Papers.Raychaudhuri1955`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Raychaudhuri1955

open PhysicsLogic.Logic

inductive Atom where
  | generalCongruenceSetup
  | generalExpansionEquationCalculation
  | sourceTermInterpretation
  | generalEvolutionScope
  | establishedExpansionDynamics
  | nonspinningComparisonSetup
  | timeScaleComparisonCalculation
  | nonspinningTimeScaleSourceFormula
  | maximalTimeScaleInterpretation
  | nonspinningTimeScaleResult
  | lambdaFreedomSetup
  | lambdaFreedomCalculation
  | lambdaFreedomInterpretation
  | lambdaFreedomAssessment
  | zeroLambdaNonspinningSetup
  | nonpositiveEvolutionCalculation
  | finitePastVolumeCollapseCalculation
  | volumeCollapseFocusingInterpretation
  | initialSingularityInterpretation
  | finitePastVolumeSingularity
  | sharedCongruenceFocusing
  | staticNonspinningSetup
  | staticBalanceCalculation
  | globalStaticClassification
  | staticAssessment
  | isotropicExpansionSetup
  | spatialCurvatureCalculation
  | spatialIsotropyInterpretation
  | localSpatialIsotropy
  | paperScope
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | generalSetup
  | expansionEquation
  | sourceTerms
  | evolutionScope
  | expansionResult
  | comparisonSetup
  | timeScaleCalculation
  | timeScaleSourceFormula
  | maximalInterpretation
  | comparisonResult
  | lambdaSetup
  | lambdaCalculation
  | lambdaInterpretation
  | lambdaResult
  | focusingSetup
  | nonpositiveEvolution
  | finitePastCollapse
  | focusingInterpretation
  | singularityInterpretation
  | focusingResult
  | sharedFocusingResult
  | staticSetup
  | staticBalance
  | staticClassification
  | staticResult
  | isotropySetup
  | spatialCurvature
  | spatialInterpretation
  | isotropyResult
  | scope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateGeneralSetup
  | supplyExpansionEquation
  | interpretSourceTerms
  | stateGeneralEvolutionScope
  | deriveExpansionDynamics
  | stateComparisonSetup
  | supplyTimeScaleCalculation
  | retainTimeScaleSourceFormula
  | interpretMaximalTimeScale
  | deriveComparisonResult
  | stateLambdaFreedomSetup
  | supplyLambdaFreedomCalculation
  | supplyLambdaFreedomInterpretation
  | deriveLambdaFreedomAssessment
  | stateFocusingSetup
  | supplyNonpositiveEvolution
  | supplyFinitePastCollapse
  | interpretVolumeCollapse
  | interpretInitialSingularity
  | deriveFinitePastSingularity
  | realizeSharedFocusing
  | stateStaticSetup
  | supplyStaticBalance
  | supplyGlobalClassification
  | deriveStaticAssessment
  | stateIsotropicExpansion
  | supplySpatialCurvature
  | interpretSpatialIsotropy
  | deriveLocalSpatialIsotropy
  | statePaperScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | expansionDynamics
  | nonspinningTimeScale
  | lambdaFreedomAssessment
  | zeroLambdaFocusing
  | staticAssessment
  | localSpatialIsotropy
  | scope
  | completeResult
deriving DecidableEq, Repr

inductive RouteKind where
  | localCongruenceEvolution
  | anisotropicIsotropicTimeComparison
  | observationalLambdaFreedom
  | finitePastVolumeCollapse
  | nonspinningStaticClassification
  | localSpatialGeometry
  | qualifiedCosmologicalAssessment
  | independentRouteComposition
deriving DecidableEq, Repr

def originalPaper
    (page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "A. K. Raychaudhuri, Relativistic Cosmology. I, Physical Review 98, 1123-1126 (1955)"
    locator := "journal p. " ++ page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .generalSetup .generalCongruenceSetup .setupPremise
      [originalPaper "1123-1124, Secs. I-II"
        "use Einstein gravity, a dust stress tensor, timelike geodesic matter worldlines, proper time, and no homogeneity or spatial-symmetry postulate"],
    paperClaim .expansionEquation .generalExpansionEquationCalculation
      .intermediate
      [originalPaper "1124, Eqs. (5)-(11)"
        "calculate (1/G)(d^2 G/dt^2) = (Lambda - 4 pi rho - phi^2 + 2 omega^2)/3, density conservation, and the anisotropy and rotation criteria"
        .reconstructedStep],
    paperClaim .sourceTerms .sourceTermInterpretation .intermediate
      [originalPaper "1124, following Eq. (11)"
        "identify the rotation tensor with spin, interpret spin as centrifugal repulsion, and interpret anisotropy as increased gravitational attraction"],
    paperClaim .evolutionScope .generalEvolutionScope .intermediate
      [originalPaper "1124, following Eq. (13)"
        "state that the general equation cannot be integrated without further assumptions because the density, anisotropy, and rotation dependence remains arbitrary"],
    paperClaim .expansionResult .establishedExpansionDynamics
      .mainConclusion
      [originalPaper "1124, Eq. (11)"
        "retain the explicit Lambda, density, anisotropy, and rotation sign structure in the local expansion dynamics without homogeneity or spatial symmetry"],

    paperClaim .comparisonSetup .nonspinningComparisonSetup .setupPremise
      [originalPaper "1124-1125, Eqs. (13)-(15)"
        "set spin to zero and compare states of assigned density, expansion, and G ratio"],
    paperClaim .timeScaleCalculation .timeScaleComparisonCalculation
      .intermediate
      [originalPaper "1125, Eqs. (15)-(16)"
        "integrate the nonspinning equation, compare the anisotropic and isotropic time intervals, and retain the equality condition"
        .reconstructedStep],
    paperClaim .timeScaleSourceFormula
      .nonspinningTimeScaleSourceFormula .intermediate
      [originalPaper "1124, Eqs. (13)-(14)"
        "rho G cubed conservation and the zero-spin normalized-G equation"
        .directStatement,
       originalPaper "1125, Eqs. (15)-(16)"
        "first integral, Q ratio, anisotropy accumulation, and elapsed-time integral"
        .directStatement],
    paperClaim .maximalInterpretation .maximalTimeScaleInterpretation
      .intermediate
      [originalPaper "1125, following Eq. (16)"
        "read the inequality as maximality of the isotropic time scale"],
    paperClaim .comparisonResult .nonspinningTimeScaleResult
      .mainConclusion
      [originalPaper "1125, following Eq. (16)"
        "for fixed comparison data and no intermediate zero, anisotropy cannot lengthen the nonspinning time interval"],

    paperClaim .lambdaSetup .lambdaFreedomSetup .setupPremise
      [originalPaper "1125, following Eq. (16)"
        "contrast the observational upper bound on the cosmological constant in isotropic models with the additional parameters of anisotropic models"],
    paperClaim .lambdaCalculation .lambdaFreedomCalculation .intermediate
      [originalPaper "1125, following Eq. (16)"
        "allow a less precisely bounded and larger cosmological constant to produce a longer time scale in the anisotropic family"
        .reconstructedStep],
    paperClaim .lambdaInterpretation .lambdaFreedomInterpretation .intermediate
      [originalPaper "1125, following Eq. (16)"
        "attribute the longer time scale to freedom in the cosmological constant rather than anisotropy, retain the loss of appeal from the free parameter, and specialize the comparison to zero cosmological constant"],
    paperClaim .lambdaResult .lambdaFreedomAssessment .mainConclusion
      [originalPaper "1125, following Eq. (16)"
        "separate anisotropy from cosmological-constant freedom in the time-scale assessment"],

    paperClaim .focusingSetup .zeroLambdaNonspinningSetup .setupPremise
      [originalPaper "1124-1125, Eqs. (11) and (14)"
        "set the equation-(11) rotation and cosmological-constant values to zero, require nonnegative density and anisotropy-squared values, and add past-directed contraction"],
    paperClaim .nonpositiveEvolution .nonpositiveEvolutionCalculation
      .intermediate
      [originalPaper "1125, Eq. (14)"
        "use the zero-Lambda nonspinning specialization of the explicit equation-(11) signs to make the local volume profile concave toward the past"
        .reconstructedStep],
    paperClaim .finitePastCollapse .finitePastVolumeCollapseCalculation
      .intermediate
      [originalPaper "1125, following Eq. (16)"
        "integrate the nonpositive evolution to a zero of the volume at finite past proper time"
        .reconstructedStep],
    paperClaim .focusingInterpretation .volumeCollapseFocusingInterpretation
      .intermediate
      [originalPaper "1125, following Eq. (16)"
        "interpret vanishing local volume as focusing of the matter congruence"
        .normalizedStatement],
    paperClaim .singularityInterpretation .initialSingularityInterpretation
      .intermediate
      [originalPaper "1125, following Eq. (16)"
        "identify the finite-past zero as the paper's initial singularity"],
    paperClaim .focusingResult .finitePastVolumeSingularity .mainConclusion
      [originalPaper "1125, following Eq. (16)"
        "at zero cosmological constant the nonspinning model has no minimum and starts from a finite-past singularity"],
    paperClaim .sharedFocusingResult .sharedCongruenceFocusing
      .mainConclusion
      [originalPaper "1125, following Eq. (16)"
        "realize the finite-parameter contraction, collapse, and focusing pattern"
        .normalizedStatement],

    paperClaim .staticSetup .staticNonspinningSetup .setupPremise
      [originalPaper "1124, following Eq. (14)"
        "specialize the nonspinning congruence to locally static behavior"],
    paperClaim .staticBalance .staticBalanceCalculation .intermediate
      [originalPaper "1124, following Eq. (14)"
        "derive the necessary local density-cosmological-constant balance"
        .reconstructedStep],
    paperClaim .staticClassification .globalStaticClassification
      .intermediate
      [originalPaper "1124, following Eq. (14) and footnote 11"
        "classify a globally static nonspinning matter universe as Einstein static, while retaining the empty de Sitter qualification"],
    paperClaim .staticResult .staticAssessment .mainConclusion
      [originalPaper "1124, following Eq. (14)"
        "combine the local balance and qualified global-static classification"],

    paperClaim .isotropySetup .isotropicExpansionSetup .setupPremise
      [originalPaper "1126, Sec. IV"
        "assume vanishing spin and locally isotropic expansion"],
    paperClaim .spatialCurvature .spatialCurvatureCalculation .intermediate
      [originalPaper "1126, Eqs. (17)-(20)"
        "calculate the contracted spatial-curvature relation and obtain isotropic spatial Ricci curvature"
        .reconstructedStep],
    paperClaim .spatialInterpretation .spatialIsotropyInterpretation
      .intermediate
      [originalPaper "1126, following Eq. (20)"
        "use the three-dimensional curvature criterion to infer local spatial isotropy"
        .reconstructedStep],
    paperClaim .isotropyResult .localSpatialIsotropy .mainConclusion
      [originalPaper "1126, final paragraph"
        "vanishing spin and locally isotropic expansion imply local spatial isotropy"],

    paperClaim .scope .paperScope .setupPremise
      [originalPaper "1123 abstract and 1125, following Eq. (16)"
        "conclude only that anisotropy without spin does not solve the cited cosmological difficulties; no rotating solution or curvature-divergence theorem is supplied"],
    paperClaim .completeResult .completePaperResult .mainConclusion
      [originalPaper "1123-1126"
        "collect the paper's independent expansion, time-scale, cosmological-constant, finite-past, static, spatial-isotropy, and scoped conclusions"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateGeneralSetup, premises := [],
      conclusion := .generalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyExpansionEquation, premises := [],
      conclusion := .expansionEquation, inference := .computation,
      justification := .paperDerivation },
    { id := .interpretSourceTerms, premises := [],
      conclusion := .sourceTerms, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateGeneralEvolutionScope, premises := [],
      conclusion := .evolutionScope, inference := .introduce,
      justification := .openObligation },
    { id := .deriveExpansionDynamics,
      premises := [.generalSetup, .expansionEquation, .sourceTerms,
        .evolutionScope],
      conclusion := .expansionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateComparisonSetup, premises := [],
      conclusion := .comparisonSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTimeScaleCalculation,
      premises := [],
      conclusion := .timeScaleCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainTimeScaleSourceFormula,
      premises := [.expansionResult, .comparisonSetup,
        .timeScaleCalculation],
      conclusion := .timeScaleSourceFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .interpretMaximalTimeScale,
      premises := [],
      conclusion := .maximalInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveComparisonResult,
      premises := [.expansionResult, .comparisonSetup,
        .timeScaleCalculation, .maximalInterpretation],
      conclusion := .comparisonResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateLambdaFreedomSetup, premises := [],
      conclusion := .lambdaSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyLambdaFreedomCalculation, premises := [],
      conclusion := .lambdaCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyLambdaFreedomInterpretation, premises := [],
      conclusion := .lambdaInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveLambdaFreedomAssessment,
      premises := [.comparisonResult, .lambdaSetup,
        .lambdaCalculation, .lambdaInterpretation],
      conclusion := .lambdaResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateFocusingSetup, premises := [],
      conclusion := .focusingSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyNonpositiveEvolution,
      premises := [],
      conclusion := .nonpositiveEvolution, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyFinitePastCollapse,
      premises := [],
      conclusion := .finitePastCollapse, inference := .computation,
      justification := .paperDerivation },
    { id := .interpretVolumeCollapse, premises := [],
      conclusion := .focusingInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .interpretInitialSingularity,
      premises := [],
      conclusion := .singularityInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveFinitePastSingularity,
      premises := [.expansionResult, .focusingSetup,
        .nonpositiveEvolution, .finitePastCollapse,
        .focusingInterpretation, .singularityInterpretation],
      conclusion := .focusingResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .realizeSharedFocusing, premises := [.focusingResult],
      conclusion := .sharedFocusingResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateStaticSetup, premises := [],
      conclusion := .staticSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyStaticBalance,
      premises := [],
      conclusion := .staticBalance, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyGlobalClassification, premises := [],
      conclusion := .staticClassification,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveStaticAssessment,
      premises := [.expansionResult, .staticSetup, .staticBalance,
        .staticClassification],
      conclusion := .staticResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateIsotropicExpansion, premises := [],
      conclusion := .isotropySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySpatialCurvature,
      premises := [],
      conclusion := .spatialCurvature, inference := .computation,
      justification := .paperDerivation },
    { id := .interpretSpatialIsotropy, premises := [],
      conclusion := .spatialInterpretation,
      inference := .logicalComposition,
      justification := .importedResult },
    { id := .deriveLocalSpatialIsotropy,
      premises := [.expansionResult, .isotropySetup,
        .spatialCurvature, .spatialInterpretation],
      conclusion := .isotropyResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePaperScope, premises := [],
      conclusion := .scope, inference := .introduce,
      justification := .openObligation },
    { id := .assembleCompleteResult,
      premises := [.expansionResult, .comparisonResult, .lambdaResult,
        .focusingResult, .staticResult, .isotropyResult, .scope],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId → List SourceRef
  | .stateGeneralSetup =>
      [originalPaper "1123-1124" "state the general matter-congruence assumptions"]
  | .supplyExpansionEquation =>
      [originalPaper "1124, Eqs. (5)-(11)"
        "derive the explicit (Lambda - 4 pi rho - phi^2 + 2 omega^2)/3 volume-expansion equation"]
  | .interpretSourceTerms =>
      [originalPaper "1124, after Eq. (11)" "interpret anisotropy and spin"]
  | .stateGeneralEvolutionScope =>
      [originalPaper "1124, after Eq. (13)"
        "retain the need for additional assumptions before integration"]
  | .deriveExpansionDynamics =>
      [originalPaper "1124, Eq. (11)" "retain the general local evolution result"]
  | .stateComparisonSetup =>
      [originalPaper "1124-1125" "specialize to a nonspinning state comparison"]
  | .supplyTimeScaleCalculation =>
      [originalPaper "1125, Eqs. (15)-(16)" "integrate and compare time intervals"]
  | .retainTimeScaleSourceFormula =>
      [originalPaper "1124, Eqs. (13)-(14)"
        "retain rho G cubed conservation and zero-spin evolution",
       originalPaper "1125, Eqs. (15)-(16)"
        "retain first-integral and elapsed-time formulas"]
  | .interpretMaximalTimeScale =>
      [originalPaper "1125, after Eq. (16)" "interpret the comparison as maximality"]
  | .deriveComparisonResult =>
      [originalPaper "1125, after Eq. (16)" "state the time-scale theorem"]
  | .stateLambdaFreedomSetup =>
      [originalPaper "1125, after Eq. (16)"
        "contrast isotropic observational bounds with anisotropic parameters"]
  | .supplyLambdaFreedomCalculation =>
      [originalPaper "1125, after Eq. (16)"
        "allow a larger cosmological constant and longer time scale"]
  | .supplyLambdaFreedomInterpretation =>
      [originalPaper "1125, after Eq. (16)"
        "separate cosmological-constant freedom from anisotropy"]
  | .deriveLambdaFreedomAssessment =>
      [originalPaper "1125, after Eq. (16)"
        "retain the qualified cosmological-constant assessment"]
  | .stateFocusingSetup =>
      [originalPaper "1124-1125, Eqs. (11) and (14)"
        "specialize to zero spin and zero cosmological constant"]
  | .supplyNonpositiveEvolution =>
      [originalPaper "1125, Eq. (14)" "obtain nonpositive volume evolution"]
  | .supplyFinitePastCollapse =>
      [originalPaper "1125, after Eq. (16)" "reach zero volume at finite past time"]
  | .interpretVolumeCollapse =>
      [originalPaper "1125, after Eq. (16)" "read zero volume as congruence focusing"]
  | .interpretInitialSingularity =>
      [originalPaper "1125, after Eq. (16)" "identify the initial singularity"]
  | .deriveFinitePastSingularity =>
      [originalPaper "1125, after Eq. (16)" "state the finite-past conclusion"]
  | .realizeSharedFocusing =>
      [originalPaper "1125, after Eq. (16)"
        "normalize the route as finite-parameter congruence focusing"]
  | .stateStaticSetup =>
      [originalPaper "1124, after Eq. (14)" "specialize to static behavior"]
  | .supplyStaticBalance =>
      [originalPaper "1124, after Eq. (14)" "derive the local density-lambda balance"]
  | .supplyGlobalClassification =>
      [originalPaper "1124, after Eq. (14) and footnote 11"
        "classify the globally static case"]
  | .deriveStaticAssessment =>
      [originalPaper "1124, after Eq. (14)" "combine local and global static claims"]
  | .stateIsotropicExpansion =>
      [originalPaper "1126" "assume zero spin and locally isotropic expansion"]
  | .supplySpatialCurvature =>
      [originalPaper "1126, Eqs. (17)-(20)" "calculate the spatial curvature relation"]
  | .interpretSpatialIsotropy =>
      [originalPaper "1126, after Eq. (20)" "apply the three-dimensional criterion"]
  | .deriveLocalSpatialIsotropy =>
      [originalPaper "1126, final paragraph" "state local spatial isotropy"]
  | .statePaperScope =>
      [originalPaper "1123 abstract and 1125" "retain the qualified negative conclusion"]
  | .assembleCompleteResult =>
      [originalPaper "1123-1126" "collect the independent paper routes"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def expansionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .expansionDynamics, kind := .localCongruenceEvolution,
    dependsOn := [],
    steps := [.stateGeneralSetup, .supplyExpansionEquation,
      .interpretSourceTerms, .stateGeneralEvolutionScope,
      .deriveExpansionDynamics],
    outputs := [.expansionResult] }

def comparisonRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nonspinningTimeScale,
    kind := .anisotropicIsotropicTimeComparison,
    dependsOn := [.expansionDynamics],
    steps := [.stateComparisonSetup, .supplyTimeScaleCalculation,
      .retainTimeScaleSourceFormula, .interpretMaximalTimeScale,
      .deriveComparisonResult],
    outputs := [.timeScaleSourceFormula, .comparisonResult] }

def lambdaRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .lambdaFreedomAssessment, kind := .observationalLambdaFreedom,
    dependsOn := [.nonspinningTimeScale],
    steps := [.stateLambdaFreedomSetup, .supplyLambdaFreedomCalculation,
      .supplyLambdaFreedomInterpretation,
      .deriveLambdaFreedomAssessment],
    outputs := [.lambdaResult] }

def focusingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .zeroLambdaFocusing, kind := .finitePastVolumeCollapse,
    dependsOn := [.expansionDynamics],
    steps := [.stateFocusingSetup, .supplyNonpositiveEvolution,
      .supplyFinitePastCollapse, .interpretVolumeCollapse,
      .interpretInitialSingularity, .deriveFinitePastSingularity,
      .realizeSharedFocusing],
    outputs := [.focusingResult, .sharedFocusingResult] }

def staticRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .staticAssessment, kind := .nonspinningStaticClassification,
    dependsOn := [.expansionDynamics],
    steps := [.stateStaticSetup, .supplyStaticBalance,
      .supplyGlobalClassification, .deriveStaticAssessment],
    outputs := [.staticResult] }

def isotropyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .localSpatialIsotropy, kind := .localSpatialGeometry,
    dependsOn := [.expansionDynamics],
    steps := [.stateIsotropicExpansion, .supplySpatialCurvature,
      .interpretSpatialIsotropy, .deriveLocalSpatialIsotropy],
    outputs := [.isotropyResult] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .qualifiedCosmologicalAssessment,
    dependsOn := [],
    steps := [.statePaperScope], outputs := [.scope] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeResult, kind := .independentRouteComposition,
    dependsOn := [.expansionDynamics, .nonspinningTimeScale,
      .lambdaFreedomAssessment, .zeroLambdaFocusing, .staticAssessment,
      .localSpatialIsotropy, .scope],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [expansionRoute, comparisonRoute, lambdaRoute, focusingRoute,
    staticRoute, isotropyRoute, scopeRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Raychaudhuri relativistic cosmology (1955)"
    sources :=
      [originalPaper "1123-1126" "complete original Physical Review article"]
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
    expansionRoute.dependsOn = [] ∧
      comparisonRoute.dependsOn = [.expansionDynamics] ∧
        lambdaRoute.dependsOn = [.nonspinningTimeScale] ∧
          focusingRoute.dependsOn = [.expansionDynamics] ∧
            staticRoute.dependsOn = [.expansionDynamics] ∧
              isotropyRoute.dependsOn = [.expansionDynamics] ∧
                scopeRoute.dependsOn = [] ∧
                  completeRoute.dependsOn =
                    [.expansionDynamics, .nonspinningTimeScale,
                      .lambdaFreedomAssessment, .zeroLambdaFocusing,
                      .staticAssessment, .localSpatialIsotropy,
                      .scope] := by
  native_decide

theorem dependent_setups_are_local_to_their_routes :
    argument.stepRule? .stateComparisonSetup =
        some ([], .comparisonSetup) ∧
      argument.stepRule? .stateFocusingSetup =
        some ([], .focusingSetup) ∧
        argument.stepRule? .stateLambdaFreedomSetup =
          some ([], .lambdaSetup) ∧
          argument.stepRule? .stateStaticSetup =
            some ([], .staticSetup) ∧
            argument.stepRule? .stateIsotropicExpansion =
              some ([], .isotropySetup) := by
  native_decide

def calculationAndInterpretationContractSteps : List (StepId × ClaimId) :=
  [(.supplyExpansionEquation, .expansionEquation),
   (.interpretSourceTerms, .sourceTerms),
   (.stateGeneralEvolutionScope, .evolutionScope),
   (.supplyTimeScaleCalculation, .timeScaleCalculation),
   (.interpretMaximalTimeScale, .maximalInterpretation),
   (.supplyLambdaFreedomCalculation, .lambdaCalculation),
   (.supplyLambdaFreedomInterpretation, .lambdaInterpretation),
   (.supplyNonpositiveEvolution, .nonpositiveEvolution),
   (.supplyFinitePastCollapse, .finitePastCollapse),
   (.interpretVolumeCollapse, .focusingInterpretation),
   (.interpretInitialSingularity, .singularityInterpretation),
   (.supplyStaticBalance, .staticBalance),
   (.supplyGlobalClassification, .staticClassification),
   (.supplySpatialCurvature, .spatialCurvature),
   (.interpretSpatialIsotropy, .spatialInterpretation)]

def isIndependentContract : StepId × ClaimId → Bool
  | (stepId, claimId) =>
      match argument.stepRule? stepId with
      | some ([], conclusion) => decide (conclusion = claimId)
      | _ => false

theorem calculation_and_interpretation_contracts_are_independent_hypotheses :
    calculationAndInterpretationContractSteps.all
      isIndependentContract = true := by
  native_decide

theorem result_steps_apply_selected_setups_and_contracts :
    argument.stepRule? .deriveExpansionDynamics =
        some ([.generalSetup, .expansionEquation, .sourceTerms,
          .evolutionScope], .expansionResult) ∧
      argument.stepRule? .deriveComparisonResult =
        some ([.expansionResult, .comparisonSetup,
          .timeScaleCalculation, .maximalInterpretation],
          .comparisonResult) ∧
        argument.stepRule? .retainTimeScaleSourceFormula =
          some ([.expansionResult, .comparisonSetup,
            .timeScaleCalculation], .timeScaleSourceFormula) ∧
        argument.stepRule? .deriveLambdaFreedomAssessment =
          some ([.comparisonResult, .lambdaSetup, .lambdaCalculation,
            .lambdaInterpretation], .lambdaResult) ∧
          argument.stepRule? .deriveFinitePastSingularity =
            some ([.expansionResult, .focusingSetup,
              .nonpositiveEvolution, .finitePastCollapse,
              .focusingInterpretation, .singularityInterpretation],
              .focusingResult) ∧
            argument.stepRule? .deriveStaticAssessment =
              some ([.expansionResult, .staticSetup, .staticBalance,
                .staticClassification], .staticResult) ∧
              argument.stepRule? .deriveLocalSpatialIsotropy =
                some ([.expansionResult, .isotropySetup,
                  .spatialCurvature, .spatialInterpretation],
                  .isotropyResult) := by
  native_decide

theorem comparison_and_focusing_are_siblings_before_lambda_assessment :
    comparisonRoute.dependsOn = [.expansionDynamics] ∧
      focusingRoute.dependsOn = [.expansionDynamics] ∧
        lambdaRoute.dependsOn = [.nonspinningTimeScale] ∧
          .nonspinningTimeScale ∉ focusingRoute.dependsOn := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .comparisonResult .deriveExpansionDynamics ∧
      argument.ClaimReliesOnStep
        .lambdaResult .deriveComparisonResult ∧
      argument.ClaimReliesOnStep
        .focusingResult .deriveExpansionDynamics ∧
      argument.ClaimReliesOnStep
        .staticResult .deriveExpansionDynamics ∧
      argument.ClaimReliesOnStep
        .isotropyResult .deriveExpansionDynamics ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveComparisonResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveLambdaFreedomAssessment ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveFinitePastSingularity ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveStaticAssessment ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveLocalSpatialIsotropy := by
  decide

theorem comparison_retains_calculational_and_interpretive_inputs :
    argument.ClaimReliesOnStep
        .timeScaleSourceFormula .supplyTimeScaleCalculation ∧
      argument.ClaimReliesOnJustification
        .comparisonResult .paperDerivation ∧
      argument.ClaimReliesOnJustification
        .comparisonResult .interpretiveInference := by
  decide

theorem comparison_route_exposes_time_scale_source_formula :
    comparisonRoute.outputs.contains .timeScaleSourceFormula = true ∧
      argument.stepRule? .retainTimeScaleSourceFormula =
        some
          ([.expansionResult, .comparisonSetup, .timeScaleCalculation],
            .timeScaleSourceFormula) := by
  native_decide

theorem lambda_assessment_retains_observational_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .lambdaResult .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
        .lambdaResult .interpretiveInference := by
  decide

theorem expansion_result_retains_nonintegrability_scope :
    argument.ClaimReliesOnJustification
      .expansionResult .openObligation := by
  decide

theorem focusing_retains_calculation_and_singularity_interpretation :
    argument.ClaimReliesOnJustification
        .focusingResult .paperDerivation ∧
      argument.ClaimReliesOnJustification
        .focusingResult .interpretiveInference := by
  decide

theorem local_isotropy_retains_imported_spatial_criterion :
    argument.ClaimReliesOnJustification
      .isotropyResult .importedResult := by
  decide

theorem complete_result_has_no_reductio_dependency :
    argument.ClaimIndependentOfJustification
      .completeResult .reductioHypothesis := by
  native_decide

theorem complete_result_relies_on_every_substantive_route :
    argument.ClaimReliesOnStep
        .completeResult .deriveExpansionDynamics ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveComparisonResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveLambdaFreedomAssessment ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveFinitePastSingularity ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveStaticAssessment ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveLocalSpatialIsotropy ∧
      argument.ClaimReliesOnStep
        .completeResult .statePaperScope := by
  native_decide

end PhysicsLogic.Papers.Raychaudhuri1955
