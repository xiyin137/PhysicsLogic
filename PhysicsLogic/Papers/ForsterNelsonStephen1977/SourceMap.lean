import PhysicsLogic.Logic.Route

/-!
# Forster-Nelson-Stephen 1977 Source Map
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ForsterNelsonStephen1977

open PhysicsLogic.Logic

inductive Atom where
  | modelAInfraredSetup
  | modelAShellCalculation
  | modelAVelocityScaling
  | modelACalculation
  | modelAInfraredResults
  | modelBForcing
  | modelBCalculation
  | modelBInfraredResults
  | modelCFiniteBand
  | modelCFlowCalculation
  | infraredClassBridge
  | modelCUniversality
  | hydrodynamicReduction
  | broadFiniteBandExpectation
  | modelAGalileanInvariance
  | modelASymmetryCalculation
  | modelAAllOrderResult
  | scopeAssessment
  | qualifiedScope
deriving DecidableEq, Repr

inductive ClaimId where
  | modelASetup
  | shellCalculation
  | velocityScaling
  | modelACalculation
  | modelAResults
  | modelBForcing
  | modelBCalculation
  | modelBResults
  | modelCFiniteBand
  | modelCFlowCalculation
  | classBridge
  | modelCUniversality
  | hydrodynamicReduction
  | broadFiniteBandExpectation
  | galileanInvariance
  | symmetryCalculation
  | allOrderResult
  | scopeAssessment
  | qualifiedScope
deriving DecidableEq, Repr

inductive StepId where
  | stateModelASetup
  | supplyShellCalculation
  | establishVelocityScaling
  | supplyModelACalculation
  | deriveModelAResults
  | stateModelBForcing
  | supplyModelBCalculation
  | deriveModelBResults
  | stateModelCFiniteBand
  | supplyModelCFlowCalculation
  | stateClassBridge
  | deriveModelCUniversality
  | deriveHydrodynamicReduction
  | retainBroadFiniteBandExpectation
  | stateGalileanInvariance
  | supplySymmetryCalculation
  | deriveAllOrderResult
  | stateScopeAssessment
  | retainQualifiedScope
deriving DecidableEq, Repr

inductive RouteId where
  | dynamicRGConstruction
  | modelAInfrared
  | modelBInfrared
  | modelCUniversality
  | hydrodynamicSlowModes
  | galileanWardIdentity
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | momentumShellReduction
  | equilibriumFluidFlow
  | largeScaleForcedFlow
  | infraredUniversality
  | conservedSlowModeReduction
  | symmetryProtectedScaling
  | perturbativeLimitation
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "D. Forster, D. R. Nelson, and M. J. Stephen, Large-distance and long-time properties of a randomly stirred fluid, Physical Review A 16 (1977) 732-749"
    locator := locator, relation := relation }

def page
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("Physical Review A p. " ++ toString number ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .modelASetup .modelAInfraredSetup .setupPremise
      [page 735
        "retain the microscopically slow products of conserved amplitudes in the coarse-grained model",
       page 734
        "infrared, long-distance and long-time regime with cutoff forcing and model A",
       page 736
        "equation (3.5) retains the actual transverse projector P_ij(k)=delta_ij-k_i k_j/k^2 and its nonzero-wave-number velocity-correlation tensor",
       page 736
        "P_12=-12/25 and C_12=-12 at k=(3,4,0)"
        .reconstructedStep],
    paperClaim .shellCalculation .modelAShellCalculation .intermediate
      [page 736
        "section IIIA eliminates a momentum shell and averages the eliminated force"
        .reconstructedStep,
       page 737
        "the second dynamic-RG step rescales space, time, velocity, and force"
        .reconstructedStep,
       page 737
        "equation (3.9) retains the exp(alpha(l)) velocity-correlation homogeneity formula",
       page 737
        "exp(l) and exp(alpha(l)) remain distinct"
        .reconstructedStep],
    paperClaim .velocityScaling .modelAVelocityScaling .intermediate
      [page 737
        "equation (3.9) identifies original and reduced velocity correlations after reexpression and remains a value-level output"],
    paperClaim .modelACalculation .modelACalculation .intermediate
      [page 737 "equations (3.21)-(3.32) give recursion relations, flows, and homogeneity" .reconstructedStep,
       page 734 "D_A(k)=D_0 k^2, D_B(k)=D_0" .normalizedStatement],
    paperClaim .modelAResults .modelAInfraredResults .mainConclusion
      [page 738 "Gaussian, logarithmic, and nontrivial fixed-point regimes and long-time-tail corrections",
       page 738 "model-A critical dimension d_c=2" .normalizedStatement],
    paperClaim .modelBForcing .modelBForcing .setupPremise
      [page 734 "model B force remains nonzero at zero wave number"],
    paperClaim .modelBCalculation .modelBCalculation .intermediate
      [page 741 "section IIIE derives the model B recursion equations and homogeneity law" .reconstructedStep],
    paperClaim .modelBResults .modelBInfraredResults .mainConclusion
      [page 742 "nontrivial fixed point and hydrodynamic breakdown below four dimensions",
       page 742 "model-B critical dimension d_c=4" .normalizedStatement,
       page 742 "at d=3, z_A=2 and z_B=5/3" .reconstructedStep],
    paperClaim .modelCFiniteBand .modelCFiniteBand .setupPremise
      [page 734
        "select model C's finite-band forcing as distinct from the model A forcing specification",
       page 734 "D_C(k)=D_0 only for lambda<|k|<Lambda"
         .normalizedStatement],
    paperClaim .modelCFlowCalculation .modelCFlowCalculation .intermediate
      [page 743 "repeated shell elimination removes the constant force part" .reconstructedStep,
       page 743 "finite elimination depth log(Lambda/lambda)" .reconstructedStep,
       page 743 "generated model-C infrared forcing scales as k^2"
         .reconstructedStep],
    paperClaim .classBridge .infraredClassBridge .intermediate
      [page 743 "the resulting model resembles model A in the infrared" .reconstructedStep],
    paperClaim .modelCUniversality .modelCUniversality .mainConclusion
      [page 743
        "the distinct model C has model A infrared behavior after the selected shell-elimination argument"],
    paperClaim .hydrodynamicReduction .hydrodynamicReduction .intermediate
      [page 735
        "the reduced hydrodynamic description retains conserved modes that remain slow at small wave number",
       page 743
        "model C flows into the model A infrared description"
        .reconstructedStep],
    paperClaim .broadFiniteBandExpectation .broadFiniteBandExpectation
      .intermediate
      [page 743
        "the authors expect any force autocorrelation cut off above and below to fall into the model A universality class",
       page 743
        "selected model-C flow does not prove universality for every finite-band force"
        .reconstructedStep],
    paperClaim .galileanInvariance .modelAGalileanInvariance .setupPremise
      [page 743 "Galilean invariance is preserved by shell integration"],
    paperClaim .symmetryCalculation .modelASymmetryCalculation .intermediate
      [page 744 "Ward identity and vanishing infrared vertex corrections" .reconstructedStep],
    paperClaim .allOrderResult .modelAAllOrderResult .mainConclusion
      [page 743 "model A exponent result is asserted correct to all orders"],
    paperClaim .scopeAssessment .scopeAssessment .setupPremise
      [page 743 "analysis is local to the selected fixed point; another finite-coupling fixed point is not excluded"],
    paperClaim .qualifiedScope .qualifiedScope .intermediate
      [page 745 "model B all-order proof was not obtained and infrared weak coupling does not control ultraviolet turbulence",
       page 745 "model-A Ward identity does not prove model-B exponents to all orders"
         .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateModelASetup, premises := [], conclusion := .modelASetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyShellCalculation, premises := [],
      conclusion := .shellCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .establishVelocityScaling,
      premises := [.modelASetup, .shellCalculation],
      conclusion := .velocityScaling, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyModelACalculation, premises := [],
      conclusion := .modelACalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveModelAResults,
      premises := [.velocityScaling, .modelACalculation],
      conclusion := .modelAResults, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateModelBForcing, premises := [],
      conclusion := .modelBForcing, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyModelBCalculation, premises := [],
      conclusion := .modelBCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveModelBResults,
      premises := [.modelBForcing, .modelBCalculation],
      conclusion := .modelBResults, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .stateModelCFiniteBand, premises := [],
      conclusion := .modelCFiniteBand, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyModelCFlowCalculation, premises := [],
      conclusion := .modelCFlowCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateClassBridge, premises := [],
      conclusion := .classBridge, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveModelCUniversality,
      premises := [.modelCFiniteBand, .modelCFlowCalculation, .classBridge],
      conclusion := .modelCUniversality,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveHydrodynamicReduction,
      premises := [.modelASetup, .modelCUniversality],
      conclusion := .hydrodynamicReduction,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .retainBroadFiniteBandExpectation,
      premises := [],
      conclusion := .broadFiniteBandExpectation,
      inference := .introduce, justification := .authorExpectation },
    { id := .stateGalileanInvariance, premises := [],
      conclusion := .galileanInvariance, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySymmetryCalculation, premises := [],
      conclusion := .symmetryCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveAllOrderResult,
      premises := [.galileanInvariance, .symmetryCalculation],
      conclusion := .allOrderResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .retainQualifiedScope, premises := [.scopeAssessment],
      conclusion := .qualifiedScope, inference := .logicalComposition,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateModelASetup =>
      [page 734 "select model A and its forcing cutoff" .reconstructedStep,
       page 735
        "select the long-distance, long-time conserved-mode regime"
        .reconstructedStep]
  | .supplyShellCalculation =>
      [page 736 "eliminate and average the selected shell" .reconstructedStep,
       page 737 "perform the second, rescaling step" .reconstructedStep,
       page 737
        "retain equation (3.9)'s exponential wave-number, frequency, coupling, and correlation rescalings"]
  | .establishVelocityScaling =>
      [page 737
        "derive shared velocity scaling while retaining equation (3.9)"
        .reconstructedStep]
  | .supplyModelACalculation => [page 737 "derive equations (3.21)-(3.32)" .reconstructedStep]
  | .deriveModelAResults => [page 738 "extract scaling and long-time tails" .reconstructedStep]
  | .stateModelBForcing => [page 734 "define model B" .reconstructedStep]
  | .supplyModelBCalculation => [page 741 "derive equations (3.71)-(3.77)" .reconstructedStep]
  | .deriveModelBResults => [page 742 "classify the four-dimensional threshold" .reconstructedStep]
  | .stateModelCFiniteBand => [page 734 "define model C" .reconstructedStep]
  | .supplyModelCFlowCalculation => [page 743 "integrate out the forcing pulse" .reconstructedStep]
  | .stateClassBridge => [page 743 "identify the model A infrared form" .reconstructedStep]
  | .deriveModelCUniversality => [page 743 "conclude common infrared behavior" .reconstructedStep]
  | .deriveHydrodynamicReduction =>
      [page 735
        "retain conserved slow modes in the long-distance, long-time description"
        .reconstructedStep,
       page 743 "identify model A as the Model C infrared description"
        .reconstructedStep]
  | .retainBroadFiniteBandExpectation =>
      [page 743 "retain the broader finite-band statement as an expectation"
        .reconstructedStep]
  | .stateGalileanInvariance => [page 743 "retain Galilean symmetry" .reconstructedStep]
  | .supplySymmetryCalculation => [page 744 "apply the Ward identity" .reconstructedStep]
  | .deriveAllOrderResult => [page 743 "state the model A all-order exponent" .reconstructedStep]
  | .stateScopeAssessment => [page 743 "retain the unexamined fixed-point possibility" .reconstructedStep]
  | .retainQualifiedScope => [page 745 "separate infrared control from ultraviolet behavior" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def constructionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dynamicRGConstruction, kind := .momentumShellReduction,
    dependsOn := [],
    steps := [.stateModelASetup, .supplyShellCalculation,
      .establishVelocityScaling],
    outputs := [.modelASetup, .velocityScaling] }

def modelARoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .modelAInfrared, kind := .equilibriumFluidFlow,
    dependsOn := [.dynamicRGConstruction],
    steps := [.supplyModelACalculation, .deriveModelAResults],
    outputs := [.modelAResults] }

def modelBRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .modelBInfrared, kind := .largeScaleForcedFlow,
    dependsOn := [],
    steps := [.stateModelBForcing, .supplyModelBCalculation,
      .deriveModelBResults],
    outputs := [.modelBResults] }

def modelCRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .modelCUniversality, kind := .infraredUniversality,
    dependsOn := [],
    steps := [.stateModelCFiniteBand, .supplyModelCFlowCalculation,
      .stateClassBridge, .deriveModelCUniversality,
      .retainBroadFiniteBandExpectation],
    outputs := [.modelCUniversality, .broadFiniteBandExpectation] }

def hydrodynamicSlowModeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .hydrodynamicSlowModes, kind := .conservedSlowModeReduction,
    dependsOn := [.dynamicRGConstruction, .modelCUniversality],
    steps := [.deriveHydrodynamicReduction],
    outputs := [.hydrodynamicReduction] }

def symmetryRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .galileanWardIdentity, kind := .symmetryProtectedScaling,
    dependsOn := [],
    steps := [.stateGalileanInvariance, .supplySymmetryCalculation,
      .deriveAllOrderResult],
    outputs := [.allOrderResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .perturbativeLimitation,
    dependsOn := [],
    steps := [.stateScopeAssessment, .retainQualifiedScope],
    outputs := [.qualifiedScope] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [constructionRoute, modelARoute, modelBRoute, modelCRoute,
    hydrodynamicSlowModeRoute, symmetryRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Forster-Nelson-Stephen dynamic RG argument",
    sources := [originalPaper "complete article, pp. 732-749" .directStatement],
    claims := claims, steps := steps, mainConclusion := .modelAResults }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by rfl
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    constructionRoute.dependsOn = [] ∧
      modelARoute.dependsOn = [.dynamicRGConstruction] ∧
      modelBRoute.dependsOn = [] ∧
      modelCRoute.dependsOn = [] ∧
      hydrodynamicSlowModeRoute.dependsOn =
        [.dynamicRGConstruction, .modelCUniversality] ∧
      symmetryRoute.dependsOn = [] ∧
      scopeRoute.dependsOn = [] := by
  native_decide

theorem source_contracts_and_expectations_are_independent_hypotheses :
    argument.stepRule? .stateModelASetup =
        some ([], .modelASetup) ∧
      argument.stepRule? .supplyShellCalculation =
        some ([], .shellCalculation) ∧
      argument.stepRule? .supplyModelACalculation =
        some ([], .modelACalculation) ∧
      argument.stepRule? .stateModelBForcing =
        some ([], .modelBForcing) ∧
      argument.stepRule? .supplyModelBCalculation =
        some ([], .modelBCalculation) ∧
      argument.stepRule? .stateModelCFiniteBand =
        some ([], .modelCFiniteBand) ∧
      argument.stepRule? .supplyModelCFlowCalculation =
        some ([], .modelCFlowCalculation) ∧
      argument.stepRule? .stateClassBridge =
        some ([], .classBridge) ∧
      argument.stepRule? .retainBroadFiniteBandExpectation =
        some ([], .broadFiniteBandExpectation) ∧
      argument.stepRule? .stateGalileanInvariance =
        some ([], .galileanInvariance) ∧
      argument.stepRule? .supplySymmetryCalculation =
        some ([], .symmetryCalculation) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .establishVelocityScaling =
        some ([.modelASetup, .shellCalculation], .velocityScaling) ∧
      argument.stepRule? .deriveModelAResults =
        some ([.velocityScaling, .modelACalculation], .modelAResults) ∧
      argument.stepRule? .deriveModelBResults =
        some ([.modelBForcing, .modelBCalculation], .modelBResults) ∧
      argument.stepRule? .deriveModelCUniversality =
        some ([.modelCFiniteBand, .modelCFlowCalculation, .classBridge],
          .modelCUniversality) ∧
      argument.stepRule? .deriveHydrodynamicReduction =
        some ([.modelASetup, .modelCUniversality],
          .hydrodynamicReduction) ∧
      argument.stepRule? .deriveAllOrderResult =
        some ([.galileanInvariance, .symmetryCalculation],
          .allOrderResult) ∧
      argument.stepRule? .retainQualifiedScope =
        some ([.scopeAssessment], .qualifiedScope) := by
  native_decide

theorem model_b_results_retain_controlled_approximation :
    argument.ClaimReliesOnJustification
      .modelBResults .controlledApproximation := by decide

theorem unresolved_all_order_and_ultraviolet_scope_remains_open :
    argument.ClaimReliesOnJustification
      .qualifiedScope .openObligation := by decide

theorem broad_finite_band_extension_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .broadFiniteBandExpectation .authorExpectation := by decide

end PhysicsLogic.Papers.ForsterNelsonStephen1977
