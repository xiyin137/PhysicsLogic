import PhysicsLogic.Logic.Route

/-!
# de la Ossa-Quevedo 1992 Source Map

Auxiliary provenance and paper order for the non-abelian duality argument.
The physical semantics live in `PhysicsLogic.Papers.DeLaOssaQuevedo1992`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.DeLaOssaQuevedo1992

open PhysicsLogic.Logic

inductive Atom where
  | abelianSetup
  | abelianCalculation
  | abelianResult
  | nonAbelianLocalSetup
  | nonAbelianSetup
  | parentConstruction
  | parentPathIntegral
  | parentCalculation
  | originalRecovery
  | dualConstruction
  | nonAbelianResult
  | measureLocalSetup
  | measureSetup
  | determinantCalculation
  | measureResult
  | exampleLocalSetup
  | exampleSetup
  | exampleCalculation
  | exampleResult
  | blackHoleLocalSetup
  | blackHoleSetup
  | blackHoleCalculation
  | blackHoleResult
  | globalLocalSetup
  | globalSetup
  | globalOpen
  | orbifoldAssessment
  | globalResult
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | abelianSetup
  | abelianCalculation
  | abelianResult
  | nonAbelianLocalSetup
  | nonAbelianSetup
  | parentConstruction
  | parentPathIntegral
  | parentCalculation
  | originalRecovery
  | dualConstruction
  | nonAbelianResult
  | measureLocalSetup
  | measureSetup
  | determinantCalculation
  | measureResult
  | exampleLocalSetup
  | exampleSetup
  | exampleCalculation
  | exampleResult
  | blackHoleLocalSetup
  | blackHoleSetup
  | blackHoleCalculation
  | blackHoleResult
  | globalLocalSetup
  | globalSetup
  | globalOpen
  | orbifoldAssessment
  | globalResult
  | completePaperResult
deriving DecidableEq, Repr

inductive StepId where
  | stateAbelianSetup
  | calculateAbelianReduction
  | deriveAbelianResult
  | stateNonAbelianLocalSetup
  | stateNonAbelianSetup
  | supplyParentConstruction
  | constructParentPathIntegral
  | supplyParentCalculation
  | recoverOriginal
  | constructDual
  | deriveNonAbelianResult
  | stateMeasureLocalSetup
  | stateMeasureSetup
  | calculateDeterminants
  | deriveMeasureResult
  | stateExampleLocalSetup
  | stateExampleSetup
  | calculateExamples
  | deriveExampleResult
  | stateBlackHoleLocalSetup
  | stateBlackHoleSetup
  | calculateBlackHoleDuals
  | deriveBlackHoleResult
  | stateGlobalLocalSetup
  | stateGlobalSetup
  | recordGlobalOpenProblem
  | assessOrbifoldRelation
  | deriveGlobalResult
  | assembleCompletePaper
deriving DecidableEq, Repr

inductive RouteId where
  | abelianReview
  | nonAbelianParentReduction
  | measureAndDilaton
  | soNExamples
  | blackHoleApplications
  | globalEquivalenceCaveat
  | completePaper
deriving DecidableEq, Repr

inductive RouteKind where
  | abelianFirstOrderReview
  | nonAbelianParentPathIntegral
  | determinantAndDilatonCorrection
  | explicitSymmetryExamples
  | leadingOrderBlackHoleDuals
  | unresolvedGlobalEquivalence
  | completeAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "X. C. de la Ossa and F. Quevedo, Duality Symmetries from Non-Abelian Isometries in String Theory, hep-th/9210021v2"
    locator := locator, relation := relation }

def paperPages
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("v2 PDF pp. " ++ pages ++ ": " ++ description) relation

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
    paperClaim .abelianSetup .abelianSetup .setupPremise
      (paperPages "4-5, section 2"
        "commuting isometries and first-order variables"),
    paperClaim .abelianCalculation .abelianCalculation .intermediate
      (paperPages "4-5, equations (2.1)-(2.2)"
        "opposite eliminations return original and dual actions"
        .reconstructedStep),
    paperClaim .abelianResult .abelianResult .mainConclusion
      (paperPages "5, section 2" "abelian gauged-parent review"),
    paperClaim .nonAbelianLocalSetup .nonAbelianLocalSetup .setupPremise
      (paperPages "5-6, section 3"
        "select local non-abelian isometry, subgroup, gauging, flatness multiplier, and admissible gauge fixing"),
    paperClaim .nonAbelianSetup .nonAbelianSetup .setupPremise
      (paperPages "5-6, section 3"
        "combine the abelian review with the selected local non-abelian data"),
    paperClaim .parentConstruction .parentConstruction .intermediate
      (paperPages "5-6, equations (3.1)-(3.5)"
        "supply the parent path-integral construction together with the componentwise non-abelian curvature (3.3) and selected multiplier-curvature integral (3.2)"
        .reconstructedStep),
    paperClaim .parentPathIntegral .parentPathIntegral .intermediate
      (paperPages "5-6, equations (3.1)-(3.5)"
        "parent path integral retains the selected curvature and multiplier-flatness action formulas"),
    paperClaim .parentCalculation .parentCalculation .intermediate
      (paperPages "6-7, equations (3.6)-(3.12)"
        "supply the multiplier and gauge-field elimination contract with the selected predual action formula (3.10)"
        .reconstructedStep),
    paperClaim .originalRecovery .originalRecovery .intermediate
      (paperPages "6, equation (3.6)"
        "multiplier elimination and gauge fixing recover original locally"),
    paperClaim .dualConstruction .dualConstruction .intermediate
      (paperPages "6-7, equations (3.7)-(3.12)"
        "gauge-field elimination retains the selected bar-h f-inverse h action integral (3.10), determinant, and gauge-fixed dual action"
        .reconstructedStep),
    paperClaim .nonAbelianResult .nonAbelianResult .mainConclusion
      (paperPages "6-7, section 3"
        "non-abelian parent action realizes local original and dual reductions"),
    paperClaim .measureLocalSetup .measureLocalSetup .setupPremise
      (paperPages "6-7, section 3"
        "select the one-loop validity regime for the dual description"),
    paperClaim .measureSetup .measureSetup .setupPremise
      (paperPages "6-7, section 3"
        "combine local one-loop validity with the parent reduction"),
    paperClaim .determinantCalculation .determinantCalculation .intermediate
      (paperPages "7, equations (3.10)-(3.15)"
        "determinants fix dual measure and retain Phi-prime = Phi - log det f from equation (3.15)"
        .reconstructedStep),
    paperClaim .measureResult .measureResult .mainConclusion
      (paperPages "7, section 3"
        "shifted dilaton retains leading conformal invariance"),
    paperClaim .exampleLocalSetup .exampleLocalSetup .setupPremise
      (paperPages "8-9, section 3"
        "select the SO(N) maximally symmetric geometry"),
    paperClaim .exampleSetup .exampleSetup .setupPremise
      (paperPages "8-9, section 3"
        "combine the parent reduction with the SO(N) sector"),
    paperClaim .exampleCalculation .exampleCalculation .intermediate
      (paperPages "9-13, equations (3.20)-(3.40)"
        "SO(2) and SO(3) gauge-fixed dual geometry calculations"
        .reconstructedStep),
    paperClaim .exampleResult .exampleResult .mainConclusion
      (paperPages "10-13, section 3"
        "abelian radius inversion is recovered while non-abelian isometries may disappear"),
    paperClaim .blackHoleLocalSetup .blackHoleLocalSetup .setupPremise
      (paperPages "14, section 4"
        "select leading small-curvature black-hole backgrounds"),
    paperClaim .blackHoleSetup .blackHoleSetup .setupPremise
      (paperPages "14, section 4"
        "combine the measure result with the local black-hole regime"),
    paperClaim .blackHoleCalculation .blackHoleCalculation .intermediate
      (paperPages "14-16, equations (4.4)-(4.12)"
        "dual black-hole background and equation check" .reconstructedStep),
    paperClaim .blackHoleResult .blackHoleResult .mainConclusion
      (paperPages "15-16, section 4"
        "new leading-order non-asymptotically-flat singular backgrounds"),
    paperClaim .globalLocalSetup .globalLocalSetup .setupPremise
      (paperPages "17, section 5"
        "select nontrivial worldsheet sectors for the global question"),
    paperClaim .globalSetup .globalSetup .setupPremise
      (paperPages "17, section 5"
        "combine local global-sector data with the parent reduction"),
    paperClaim .globalOpen .globalOpen .setupPremise
      (paperPages "17, section 5"
        "multiplier range, full duality group, and CFT equivalence remain unknown"),
    paperClaim .orbifoldAssessment .orbifoldAssessment .intermediate
      (paperPages "17, section 5"
        "qualified orbifold relation without necessary equivalence"),
    paperClaim .globalResult .globalResult .mainConclusion
      (paperPages "17, section 5"
        "local dual construction does not close global equivalence"),
    paperClaim .completePaperResult .completePaperResult .mainConclusion
      (paperPages "1-19" "complete ordered paper result" .reconstructedStep)
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    paperStep .stateAbelianSetup [] .abelianSetup .introduce .definition
      (paperPages "4-5" "state abelian review setup"),
    paperStep .calculateAbelianReduction []
      .abelianCalculation .computation .deferredCalculation
      (paperPages "4-5" "supply first-order elimination calculation"),
    paperStep .deriveAbelianResult [.abelianSetup, .abelianCalculation]
      .abelianResult .logicalComposition .paperDerivation
      (paperPages "5" "derive abelian review result"),
    paperStep .stateNonAbelianLocalSetup []
      .nonAbelianLocalSetup .introduce .physicalPrinciple
      (paperPages "5-6" "state local non-abelian subgroup data"),
    paperStep .stateNonAbelianSetup
      [.abelianResult, .nonAbelianLocalSetup]
      .nonAbelianSetup .introduce .physicalPrinciple
      (paperPages "5-6" "combine abelian review with local data"),
    paperStep .supplyParentConstruction []
      .parentConstruction .computation .deferredCalculation
      (paperPages "5-6" "supply parent path-integral construction"),
    paperStep .constructParentPathIntegral
      [.nonAbelianSetup, .parentConstruction]
      .parentPathIntegral .computation .deferredCalculation
      (paperPages "5-6" "construct gauged path integral"),
    paperStep .supplyParentCalculation []
      .parentCalculation .computation .deferredCalculation
      (paperPages "6-7" "supply elimination calculation"),
    paperStep .recoverOriginal
      [.nonAbelianSetup, .parentPathIntegral, .parentCalculation]
      .originalRecovery .reduction .deferredCalculation
      (paperPages "6" "integrate multiplier and fix gauge"),
    paperStep .constructDual
      [.nonAbelianSetup, .parentPathIntegral, .parentCalculation]
      .dualConstruction .reduction .deferredCalculation
      (paperPages "6-7" "integrate gauge fields and fix gauge"),
    paperStep .deriveNonAbelianResult
      [.nonAbelianSetup, .parentPathIntegral, .originalRecovery,
        .dualConstruction]
      .nonAbelianResult .logicalComposition .paperDerivation
      (paperPages "6-7" "derive local two-reduction result"),
    paperStep .stateMeasureLocalSetup []
      .measureLocalSetup .introduce .controlledApproximation
      (paperPages "6-7" "state one-loop validity regime"),
    paperStep .stateMeasureSetup
      [.nonAbelianResult, .measureLocalSetup]
      .measureSetup .introduce .controlledApproximation
      (paperPages "6-7" "combine parent result with one-loop regime"),
    paperStep .calculateDeterminants []
      .determinantCalculation .computation .deferredCalculation
      (paperPages "7" "supply measure and dilaton calculation"),
    paperStep .deriveMeasureResult [.measureSetup, .determinantCalculation]
      .measureResult .logicalComposition .paperDerivation
      (paperPages "7" "derive leading conformal result"),
    paperStep .stateExampleLocalSetup []
      .exampleLocalSetup .introduce .definition
      (paperPages "8-9" "state SO(N) geometry"),
    paperStep .stateExampleSetup
      [.nonAbelianResult, .exampleLocalSetup]
      .exampleSetup .introduce .definition
      (paperPages "8-9" "combine parent result with SO(N) geometry"),
    paperStep .calculateExamples []
      .exampleCalculation .computation .deferredCalculation
      (paperPages "9-13" "supply SO(2) and SO(3) calculation"),
    paperStep .deriveExampleResult [.exampleSetup, .exampleCalculation]
      .exampleResult .logicalComposition .paperDerivation
      (paperPages "10-13" "derive radius limit and isometry loss"),
    paperStep .stateBlackHoleLocalSetup []
      .blackHoleLocalSetup .introduce .controlledApproximation
      (paperPages "14" "state leading black-hole regime"),
    paperStep .stateBlackHoleSetup
      [.measureResult, .blackHoleLocalSetup]
      .blackHoleSetup .introduce .controlledApproximation
      (paperPages "14" "combine measure result with local regime"),
    paperStep .calculateBlackHoleDuals []
      .blackHoleCalculation .computation .deferredCalculation
      (paperPages "14-16" "supply black-hole dual calculation"),
    paperStep .deriveBlackHoleResult
      [.blackHoleSetup, .blackHoleCalculation]
      .blackHoleResult .logicalComposition .paperDerivation
      (paperPages "15-16" "derive scoped background properties"),
    paperStep .stateGlobalLocalSetup []
      .globalLocalSetup .introduce .physicalPrinciple
      (paperPages "17" "state nontrivial global sectors"),
    paperStep .stateGlobalSetup
      [.nonAbelianResult, .globalLocalSetup]
      .globalSetup .introduce .physicalPrinciple
      (paperPages "17" "combine parent result with global sectors"),
    paperStep .recordGlobalOpenProblem []
      .globalOpen .introduce .openObligation
      (paperPages "17" "retain unknown multiplier range and equivalence"),
    paperStep .assessOrbifoldRelation []
      .orbifoldAssessment .logicalComposition .interpretiveInference
      (paperPages "17" "state qualified orbifold relation"),
    paperStep .deriveGlobalResult
      [.globalSetup, .globalOpen, .orbifoldAssessment]
      .globalResult .logicalComposition .paperDerivation
      (paperPages "17" "derive unresolved global assessment"),
    paperStep .assembleCompletePaper
      [.abelianResult, .nonAbelianResult, .measureResult, .exampleResult,
        .blackHoleResult, .globalResult]
      .completePaperResult .logicalComposition .logicalRule
      (paperPages "1-19" "assemble distinct routes" .reconstructedStep)
  ]

def abelianRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .abelianReview, kind := .abelianFirstOrderReview,
    dependsOn := [],
    steps := [.stateAbelianSetup, .calculateAbelianReduction,
      .deriveAbelianResult], outputs := [.abelianResult] }

def nonAbelianRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nonAbelianParentReduction, kind := .nonAbelianParentPathIntegral,
    dependsOn := [.abelianReview],
    steps := [.stateNonAbelianLocalSetup, .stateNonAbelianSetup,
      .supplyParentConstruction, .constructParentPathIntegral,
      .supplyParentCalculation, .recoverOriginal, .constructDual,
      .deriveNonAbelianResult],
    outputs := [.nonAbelianResult] }

def measureRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .measureAndDilaton, kind := .determinantAndDilatonCorrection,
    dependsOn := [.nonAbelianParentReduction],
    steps := [.stateMeasureLocalSetup, .stateMeasureSetup,
      .calculateDeterminants, .deriveMeasureResult],
    outputs := [.measureResult] }

def exampleRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .soNExamples, kind := .explicitSymmetryExamples,
    dependsOn := [.nonAbelianParentReduction],
    steps := [.stateExampleLocalSetup, .stateExampleSetup,
      .calculateExamples, .deriveExampleResult],
    outputs := [.exampleResult] }

def blackHoleRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .blackHoleApplications, kind := .leadingOrderBlackHoleDuals,
    dependsOn := [.measureAndDilaton],
    steps := [.stateBlackHoleLocalSetup, .stateBlackHoleSetup,
      .calculateBlackHoleDuals, .deriveBlackHoleResult],
    outputs := [.blackHoleResult] }

def globalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .globalEquivalenceCaveat, kind := .unresolvedGlobalEquivalence,
    dependsOn := [.nonAbelianParentReduction],
    steps := [.stateGlobalLocalSetup, .stateGlobalSetup,
      .recordGlobalOpenProblem, .assessOrbifoldRelation,
      .deriveGlobalResult],
    outputs := [.globalResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePaper, kind := .completeAssessment,
    dependsOn := [.abelianReview, .nonAbelianParentReduction,
      .measureAndDilaton, .soNExamples, .blackHoleApplications,
      .globalEquivalenceCaveat],
    steps := [.assembleCompletePaper], outputs := [.completePaperResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [abelianRoute, nonAbelianRoute, measureRoute, exampleRoute,
    blackHoleRoute, globalRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "de la Ossa-Quevedo 1992: Non-Abelian Duality",
    sources := [paperPages "1-19" "available original-author v2"],
    claims := claims, steps := rawSteps,
    mainConclusion := .completePaperResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by decide

theorem argument_auditable : argument.auditable = true := by decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by decide

theorem routes_have_exact_predecessor_graph :
    abelianRoute.dependsOn = [] ∧
      nonAbelianRoute.dependsOn = [.abelianReview] ∧
      measureRoute.dependsOn = [.nonAbelianParentReduction] ∧
      exampleRoute.dependsOn = [.nonAbelianParentReduction] ∧
      blackHoleRoute.dependsOn = [.measureAndDilaton] ∧
      globalRoute.dependsOn = [.nonAbelianParentReduction] ∧
      completeRoute.dependsOn =
        [.abelianReview, .nonAbelianParentReduction,
          .measureAndDilaton, .soNExamples, .blackHoleApplications,
          .globalEquivalenceCaveat] := by
  decide

theorem local_setups_are_independent_hypotheses :
    argument.stepRule? .stateAbelianSetup =
        some ([], .abelianSetup) ∧
      argument.stepRule? .stateNonAbelianLocalSetup =
        some ([], .nonAbelianLocalSetup) ∧
      argument.stepRule? .stateMeasureLocalSetup =
        some ([], .measureLocalSetup) ∧
      argument.stepRule? .stateExampleLocalSetup =
        some ([], .exampleLocalSetup) ∧
      argument.stepRule? .stateBlackHoleLocalSetup =
        some ([], .blackHoleLocalSetup) ∧
      argument.stepRule? .stateGlobalLocalSetup =
        some ([], .globalLocalSetup) := by
  decide

theorem calculation_and_scope_contracts_are_independent_hypotheses :
    argument.stepRule? .calculateAbelianReduction =
        some ([], .abelianCalculation) ∧
      argument.stepRule? .supplyParentConstruction =
        some ([], .parentConstruction) ∧
      argument.stepRule? .supplyParentCalculation =
        some ([], .parentCalculation) ∧
      argument.stepRule? .calculateDeterminants =
        some ([], .determinantCalculation) ∧
      argument.stepRule? .calculateExamples =
        some ([], .exampleCalculation) ∧
      argument.stepRule? .calculateBlackHoleDuals =
        some ([], .blackHoleCalculation) ∧
      argument.stepRule? .recordGlobalOpenProblem =
        some ([], .globalOpen) ∧
      argument.stepRule? .assessOrbifoldRelation =
        some ([], .orbifoldAssessment) := by
  decide

theorem parent_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveAbelianResult =
        some ([.abelianSetup, .abelianCalculation], .abelianResult) ∧
      argument.stepRule? .stateNonAbelianSetup =
        some ([.abelianResult, .nonAbelianLocalSetup],
          .nonAbelianSetup) ∧
      argument.stepRule? .constructParentPathIntegral =
        some ([.nonAbelianSetup, .parentConstruction],
          .parentPathIntegral) ∧
      argument.stepRule? .recoverOriginal =
        some ([.nonAbelianSetup, .parentPathIntegral,
          .parentCalculation], .originalRecovery) ∧
      argument.stepRule? .constructDual =
        some ([.nonAbelianSetup, .parentPathIntegral,
          .parentCalculation], .dualConstruction) ∧
      argument.stepRule? .deriveNonAbelianResult =
        some ([.nonAbelianSetup, .parentPathIntegral,
          .originalRecovery, .dualConstruction], .nonAbelianResult) := by
  decide

theorem application_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .stateMeasureSetup =
        some ([.nonAbelianResult, .measureLocalSetup], .measureSetup) ∧
      argument.stepRule? .deriveMeasureResult =
        some ([.measureSetup, .determinantCalculation], .measureResult) ∧
      argument.stepRule? .stateExampleSetup =
        some ([.nonAbelianResult, .exampleLocalSetup], .exampleSetup) ∧
      argument.stepRule? .deriveExampleResult =
        some ([.exampleSetup, .exampleCalculation], .exampleResult) ∧
      argument.stepRule? .stateBlackHoleSetup =
        some ([.measureResult, .blackHoleLocalSetup], .blackHoleSetup) ∧
      argument.stepRule? .deriveBlackHoleResult =
        some ([.blackHoleSetup, .blackHoleCalculation],
          .blackHoleResult) := by
  decide

theorem global_and_complete_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .stateGlobalSetup =
        some ([.nonAbelianResult, .globalLocalSetup], .globalSetup) ∧
      argument.stepRule? .deriveGlobalResult =
        some ([.globalSetup, .globalOpen, .orbifoldAssessment],
          .globalResult) ∧
      argument.stepRule? .assembleCompletePaper =
        some ([.abelianResult, .nonAbelianResult, .measureResult,
          .exampleResult, .blackHoleResult, .globalResult],
          .completePaperResult) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .nonAbelianResult .deriveAbelianResult ∧
      argument.ClaimReliesOnStep
        .measureResult .deriveNonAbelianResult ∧
      argument.ClaimReliesOnStep
        .exampleResult .deriveNonAbelianResult ∧
      argument.ClaimReliesOnStep
        .blackHoleResult .deriveMeasureResult ∧
      argument.ClaimReliesOnStep
        .globalResult .deriveNonAbelianResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveAbelianResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveNonAbelianResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveMeasureResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveExampleResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveBlackHoleResult ∧
      argument.ClaimReliesOnStep
        .completePaperResult .deriveGlobalResult := by
  decide

theorem black_hole_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .blackHoleResult .controlledApproximation := by
  decide

theorem global_result_retains_open_and_interpretive_status :
    argument.ClaimReliesOnJustification .globalResult .openObligation ∧
      argument.ClaimReliesOnJustification
        .globalResult .interpretiveInference := by
  decide

end PhysicsLogic.Papers.DeLaOssaQuevedo1992
