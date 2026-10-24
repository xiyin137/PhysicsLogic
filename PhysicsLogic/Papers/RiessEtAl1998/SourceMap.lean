import PhysicsLogic.Logic.Route

/-!
# Riess et al. 1998 Source Map

Auxiliary provenance, route order, and epistemic status for the primary Lean
formalization. Physical semantics live in `PhysicsLogic.Papers.RiessEtAl1998`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.RiessEtAl1998

open PhysicsLogic.Logic

inductive Atom where
  | observationalSampleSetup
  | distanceReductionCalculation
  | printedLuminosityDistanceDefinitionOne
  | establishedDistanceData
  | cosmologicalModelSetup
  | printedFRWLuminosityDistanceEquationTwo
  | printedPredictedDistanceModulusEquationThree
  | printedChiSquareEquationFour
  | cosmologicalFitCalculation
  | accelerationPosteriorCalculation
  | accelerationInterpretationBridge
  | twoComponentDecelerationRelation
  | printedTwoComponentDecelerationEquation
  | establishedCosmologicalInference
  | robustnessAssessmentCalculation
  | establishedRobustnessAssessment
  | consequenceCalculation
  | establishedCosmologicalConsequences
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | observationalSample
  | distanceCalculation
  | distanceDefinition
  | distanceData
  | modelSetup
  | frwDistanceFormula
  | distanceModulusFormula
  | chiSquareFormula
  | fitCalculation
  | posteriorCalculation
  | accelerationBridge
  | decelerationRelation
  | decelerationFormula
  | cosmologicalInference
  | robustnessCalculation
  | robustnessAssessment
  | consequenceCalculation
  | cosmologicalConsequences
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | constructObservationalSample
  | calculateDistanceData
  | stateLuminosityDistanceDefinition
  | deriveDistanceData
  | stateCosmologicalModelSetup
  | statePrintedFRWLuminosityDistanceEquation
  | statePrintedPredictedDistanceModulusEquation
  | statePrintedChiSquareEquation
  | calculateCosmologicalFit
  | calculateAccelerationPosterior
  | interpretAcceleration
  | stateDecelerationRelation
  | statePrintedDecelerationEquation
  | deriveCosmologicalInference
  | assessSystematics
  | deriveRobustnessAssessment
  | calculateAgeAndFate
  | deriveCosmologicalConsequences
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | observationalSample
  | calibratedDistances
  | cosmologicalInference
  | robustnessAssessment
  | ageAndFateConsequences
  | completePaper
deriving DecidableEq, Repr

inductive RouteKind where
  | classifiedCalibratedSample
  | lightCurveDistanceReduction
  | scopedFrwFitAndAccelerationInterpretation
  | assessedSystematicsWithResidualConcern
  | fittedAgeAndEternalExpansion
  | completeAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "A. G. Riess et al., Observational Evidence from Supernovae for an Accelerating Universe and a Cosmological Constant, astro-ph/9805201v1 / Astronomical Journal 116 (1998) 1009-1038"
    locator := locator ++ ": " ++ description
    relation := relation }

def texLines
    (lines description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("author TeX lines " ++ lines) description relation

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
    paperClaim .observationalSample .observationalSampleSetup .setupPremise
      (texLines "322-546, section 2"
        "discover candidates, classify the 15-object spectroscopic Type Ia sample, assign redshifts, calibrate photometry, subtract host light, and exclude the unclassified highest-redshift object from the primary sample"),
    paperClaim .distanceCalculation .distanceReductionCalculation .intermediate
      (texLines "547-721, section 3"
        "calculate color- and phase-aware cross-band corrections and MLCS, template, and separately qualified snapshot distances" .reconstructedStep),
    paperClaim .distanceDefinition
      .printedLuminosityDistanceDefinitionOne .setupPremise
      (texLines "727-730, equation 1"
        "retain luminosity distance as the square root of intrinsic luminosity divided by four pi times observed flux"),
    paperClaim .distanceData .establishedDistanceData .evidence
      (texLines "611-721, section 3.2"
        "derive luminosity distances with assigned uncertainties and a 0.25-0.28 magnitude excess over the low-density Lambda-zero prediction through two principal fitting methods and the auxiliary snapshot route"),
    paperClaim .modelSetup .cosmologicalModelSetup .setupPremise
      (texLines "722-837, section 4"
        "select the FRW luminosity-distance family, retain nonnegative matter, exclude bouncing non-big-bang models, and state the distance likelihood, priors, and peculiar-velocity treatment"),
    paperClaim .frwDistanceFormula
      .printedFRWLuminosityDistanceEquationTwo .setupPremise
      (texLines "739-777, equation 2 and physical parameter domain"
        "retain the curvature-dependent FRW luminosity-distance integral, curvature identity, sinh/sin convention away from zero curvature, and flat-limit reading on the selected posterior domain"),
    paperClaim .distanceModulusFormula
      .printedPredictedDistanceModulusEquationThree .setupPremise
      (texLines "745-777, equations 3-4 and physical parameter domain"
        "retain the predicted distance modulus as five times the base-ten logarithm of the positive Mpc luminosity distance plus 25 at every selected model and fitted observation, with actual Mpc units rather than an unrealized unit guard"),
    paperClaim .chiSquareFormula
      .printedChiSquareEquationFour .setupPremise
      (texLines "757-763, equation 4"
        "retain chi-square as the finite sum of squared predicted-minus-observed distance-modulus residuals divided by distance-modulus and peculiar-velocity variance"),
    paperClaim .fitCalculation .cosmologicalFitCalculation .intermediate
      (texLines "838-1003, equations 5-15"
        "calculate the marginalized parameter probability, 3-4 sigma positive-Lambda preference, and the two flat-universe Lambda estimates" .reconstructedStep),
    paperClaim .posteriorCalculation .accelerationPosteriorCalculation .intermediate
      (texLines "757-841 and 1019-1047, equations 4-10 and acceleration integral"
        "retain separate MLCS and template chi-square likelihoods, their proper normalizers and H0 marginals, and the 99.5-percent and greater-than-99.9-percent acceleration-region calculations" .reconstructedStep),
    paperClaim .accelerationBridge .accelerationInterpretationBridge .intermediate
      (texLines "1004-1050, section 4.1"
        "within the two-component nonnegative-matter model, interpret the fitted region as current acceleration at 2.8-3.9 sigma and retain q0 = -1.0 +/- 0.4" .reconstructedStep),
    paperClaim .decelerationRelation .twoComponentDecelerationRelation
      .setupPremise
      (texLines "1004-1050, section 4.1"
        "state the two-component deceleration relation used to interpret the fitted region"),
    paperClaim .decelerationFormula
      .printedTwoComponentDecelerationEquation .setupPremise
      (texLines "1019-1024, section 4.1"
        "retain q0 as one half Omega_M minus Omega_Lambda in the selected two-component model"),
    paperClaim .cosmologicalInference .establishedCosmologicalInference
      .mainConclusion
      (texLines "939-1050, Table 8 and Figures 6-7"
        "establish the scoped preference for positive Lambda and negative q0"),
    paperClaim .robustnessCalculation .robustnessAssessmentCalculation
      .intermediate
      (texLines "1148-1778, section 5"
        "test evolution, extinction, selection, local-void, lensing, fitting-method, and contamination alternatives while retaining unresolved evolution" .reconstructedStep),
    paperClaim .robustnessAssessment .establishedRobustnessAssessment .evidence
      (texLines "1589-1721 and 1779-1819"
        "the two methods and sample cuts preserve the conclusion; assessed effects do not reconcile the reference model, but all possible systematics are not excluded"),
    paperClaim .consequenceCalculation .consequenceCalculation .intermediate
      (texLines "1051-1147 and 939-1003"
        "calculate the 14.2 +/- 1.5 Gyr dynamical age and 3-4 sigma eternal-expansion fate from the fitted parameters" .reconstructedStep),
    paperClaim .cosmologicalConsequences .establishedCosmologicalConsequences
      .mainConclusion
      (texLines "1051-1147 and 1779-1810"
        "retain age and fate as consequences distinct from current acceleration"),
    paperClaim .completeResult .completePaperResult .mainConclusion
      (originalPaper "complete author manuscript"
        "assemble observational, distance, fit, robustness, and consequence routes without turning statistical preference into unconditional truth"
        .reconstructedStep)
  ]

def steps : List (ArgumentStep StepId ClaimId) :=
  [
    paperStep .constructObservationalSample [] .observationalSample
      .introduce .physicalPrinciple
      (texLines "322-546" "construct the primary observational sample"),
    paperStep .calculateDistanceData []
      .distanceCalculation .computation .deferredCalculation
      (texLines "547-721" "perform cross-band and light-curve reductions"),
    paperStep .stateLuminosityDistanceDefinition []
      .distanceDefinition .introduce .physicalPrinciple
      (texLines "727-730, equation 1"
        "state the luminosity-distance definition"),
    paperStep .deriveDistanceData
      [.observationalSample, .distanceCalculation, .distanceDefinition]
      .distanceData
      .evidentialSupport .paperDerivation
      (texLines "611-721" "derive calibrated luminosity-distance data"),
    paperStep .stateCosmologicalModelSetup [] .modelSetup
      .introduce .physicalPrinciple
      (texLines "722-837"
        "state the scoped FRW statistical model with nonnegative-matter and nonbouncing domain restrictions"),
    paperStep .statePrintedFRWLuminosityDistanceEquation []
      .frwDistanceFormula .introduce .physicalPrinciple
      (texLines "739-746, equation 2"
        "state the curvature-dependent FRW luminosity-distance equation"),
    paperStep .statePrintedPredictedDistanceModulusEquation []
      .distanceModulusFormula .introduce .physicalPrinciple
      (texLines "745-747, equation 3"
        "state the positive-Mpc predicted distance-modulus equation"),
    paperStep .statePrintedChiSquareEquation []
      .chiSquareFormula .introduce .physicalPrinciple
      (texLines "757-763, equation 4"
        "state the finite weighted-residual chi-square equation"),
    paperStep .calculateCosmologicalFit []
      .fitCalculation
      .computation .deferredCalculation
      (texLines "838-1003" "calculate parameter likelihood and reference-model comparison"),
    paperStep .calculateAccelerationPosterior [] .posteriorCalculation
      .computation .deferredCalculation
      (texLines "757-841 and 1019-1047"
        "normalize each method's joint likelihood and calculate its distinct Lambda-greater-than-half-matter probability" .reconstructedStep),
    paperStep .interpretAcceleration []
      .accelerationBridge .logicalComposition .interpretiveInference
      (texLines "1004-1050" "apply the two-component q0 interpretation"),
    paperStep .stateDecelerationRelation []
      .decelerationRelation .introduce .physicalPrinciple
      (texLines "1004-1050"
        "state the two-component deceleration relation"),
    paperStep .statePrintedDecelerationEquation []
      .decelerationFormula .introduce .physicalPrinciple
      (texLines "1019-1024"
        "state q0 equals one half Omega_M minus Omega_Lambda"),
    paperStep .deriveCosmologicalInference
      [.distanceData, .modelSetup, .frwDistanceFormula,
        .distanceModulusFormula, .chiSquareFormula, .fitCalculation,
        .posteriorCalculation,
        .accelerationBridge, .decelerationRelation, .decelerationFormula]
      .cosmologicalInference .logicalComposition .paperDerivation
      (texLines "939-1050" "derive the scoped acceleration preference"),
    paperStep .assessSystematics []
      .robustnessCalculation .computation .openObligation
      (texLines "1148-1778" "assess named systematics and retain residual concerns"),
    paperStep .deriveRobustnessAssessment
      [.cosmologicalInference, .robustnessCalculation]
      .robustnessAssessment .evidentialSupport .paperDerivation
      (texLines "1589-1819" "derive qualified robustness"),
    paperStep .calculateAgeAndFate []
      .consequenceCalculation .computation .deferredCalculation
      (texLines "939-1147" "calculate age and eternal-expansion consequences"),
    paperStep .deriveCosmologicalConsequences
      [.cosmologicalInference, .consequenceCalculation]
      .cosmologicalConsequences .logicalComposition .paperDerivation
      (texLines "1051-1147 and 1779-1810" "derive separate age and fate results"),
    paperStep .assembleCompleteResult
      [.distanceData, .cosmologicalInference, .robustnessAssessment,
        .cosmologicalConsequences]
      .completeResult .logicalComposition .logicalRule
      (originalPaper "complete manuscript" "assemble all routes" .reconstructedStep)
  ]

def observationalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .observationalSample, kind := .classifiedCalibratedSample,
    dependsOn := [], steps := [.constructObservationalSample],
    outputs := [.observationalSample] }

def distanceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .calibratedDistances, kind := .lightCurveDistanceReduction,
    dependsOn := [.observationalSample],
    steps := [.calculateDistanceData, .stateLuminosityDistanceDefinition,
      .deriveDistanceData],
    outputs := [.distanceCalculation, .distanceDefinition, .distanceData] }

def fitRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .cosmologicalInference,
    kind := .scopedFrwFitAndAccelerationInterpretation,
    dependsOn := [.calibratedDistances],
    steps := [.stateCosmologicalModelSetup,
      .statePrintedFRWLuminosityDistanceEquation,
      .statePrintedPredictedDistanceModulusEquation,
      .statePrintedChiSquareEquation, .calculateCosmologicalFit,
      .calculateAccelerationPosterior,
      .interpretAcceleration, .stateDecelerationRelation,
      .statePrintedDecelerationEquation,
      .deriveCosmologicalInference],
    outputs := [.modelSetup, .frwDistanceFormula, .distanceModulusFormula,
      .chiSquareFormula, .fitCalculation, .posteriorCalculation, .accelerationBridge,
      .decelerationRelation, .decelerationFormula,
      .cosmologicalInference] }

def robustnessRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .robustnessAssessment,
    kind := .assessedSystematicsWithResidualConcern,
    dependsOn := [.cosmologicalInference],
    steps := [.assessSystematics, .deriveRobustnessAssessment],
    outputs := [.robustnessCalculation, .robustnessAssessment] }

def consequenceRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .ageAndFateConsequences, kind := .fittedAgeAndEternalExpansion,
    dependsOn := [.cosmologicalInference],
    steps := [.calculateAgeAndFate, .deriveCosmologicalConsequences],
    outputs := [.consequenceCalculation, .cosmologicalConsequences] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePaper, kind := .completeAssessment,
    dependsOn := [.observationalSample, .calibratedDistances,
      .cosmologicalInference, .robustnessAssessment,
      .ageAndFateConsequences],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [observationalRoute, distanceRoute, fitRoute, robustnessRoute,
    consequenceRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Riess et al. supernova acceleration inference (1998)"
    sources :=
      [originalPaper "astro-ph/9805201v1"
        "original author manuscript and stable PDF"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl

theorem argument_auditable : argument.auditable = true := by native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    observationalRoute.dependsOn = [] ∧
      distanceRoute.dependsOn = [.observationalSample] ∧
      fitRoute.dependsOn = [.calibratedDistances] ∧
      robustnessRoute.dependsOn = [.cosmologicalInference] ∧
      consequenceRoute.dependsOn = [.cosmologicalInference] ∧
      completeRoute.dependsOn =
        [.observationalSample, .calibratedDistances,
          .cosmologicalInference, .robustnessAssessment,
          .ageAndFateConsequences] := by
  decide

theorem dependent_setups_are_local_to_their_routes :
    argument.stepRule? .constructObservationalSample =
        some ([], .observationalSample) ∧
      argument.stepRule? .stateLuminosityDistanceDefinition =
        some ([], .distanceDefinition) ∧
      argument.stepRule? .stateCosmologicalModelSetup =
        some ([], .modelSetup) ∧
      argument.stepRule? .statePrintedFRWLuminosityDistanceEquation =
        some ([], .frwDistanceFormula) ∧
      argument.stepRule? .statePrintedPredictedDistanceModulusEquation =
        some ([], .distanceModulusFormula) ∧
      argument.stepRule? .statePrintedChiSquareEquation =
        some ([], .chiSquareFormula) ∧
      argument.stepRule? .stateDecelerationRelation =
        some ([], .decelerationRelation) ∧
      argument.stepRule? .statePrintedDecelerationEquation =
        some ([], .decelerationFormula) := by
  decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .calculateDistanceData =
        some ([], .distanceCalculation) ∧
      argument.stepRule? .calculateCosmologicalFit =
          some ([], .fitCalculation) ∧
        argument.stepRule? .calculateAccelerationPosterior =
          some ([], .posteriorCalculation) ∧
        argument.stepRule? .interpretAcceleration =
            some ([], .accelerationBridge) ∧
          argument.stepRule? .assessSystematics =
              some ([], .robustnessCalculation) ∧
            argument.stepRule? .calculateAgeAndFate =
              some ([], .consequenceCalculation) := by
  decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveDistanceData =
        some ([.observationalSample, .distanceCalculation,
          .distanceDefinition],
          .distanceData) ∧
      argument.stepRule? .deriveCosmologicalInference =
        some ([.distanceData, .modelSetup, .frwDistanceFormula,
          .distanceModulusFormula, .chiSquareFormula, .fitCalculation,
          .posteriorCalculation,
          .accelerationBridge, .decelerationRelation,
          .decelerationFormula],
          .cosmologicalInference) ∧
      argument.stepRule? .deriveRobustnessAssessment =
        some ([.cosmologicalInference, .robustnessCalculation],
          .robustnessAssessment) ∧
      argument.stepRule? .deriveCosmologicalConsequences =
        some ([.cosmologicalInference, .consequenceCalculation],
          .cosmologicalConsequences) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.distanceData, .cosmologicalInference,
          .robustnessAssessment, .cosmologicalConsequences],
          .completeResult) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .cosmologicalInference .deriveDistanceData ∧
      argument.ClaimReliesOnStep
        .robustnessAssessment .deriveCosmologicalInference ∧
      argument.ClaimReliesOnStep
        .cosmologicalConsequences .deriveCosmologicalInference ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveDistanceData ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveCosmologicalInference ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveRobustnessAssessment ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveCosmologicalConsequences := by
  decide

theorem robustness_retains_open_systematic_obligation :
    argument.ClaimReliesOnJustification
      .robustnessAssessment .openObligation := by
  decide

theorem acceleration_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .cosmologicalInference .interpretiveInference := by
  decide

theorem complete_result_retains_deferred_interpretive_and_open_status :
    argument.ClaimReliesOnJustification
        .completeResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
          .completeResult .interpretiveInference ∧
        argument.ClaimReliesOnJustification
          .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.RiessEtAl1998
