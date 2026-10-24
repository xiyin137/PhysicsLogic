import PhysicsLogic.Logic.Route

/-!
# Perlmutter et al. 1999 Source Map

Auxiliary provenance, paper order, and epistemic status for the primary Lean
formalization. Physical semantics live in
`PhysicsLogic.Papers.PerlmutterEtAl1999`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PerlmutterEtAl1999

open PhysicsLogic.Logic

inductive Atom where
  | observationalSampleSetup
  | standardizationCalculation
  | establishedStandardizedMagnitudeData
  | fitModelSetup
  | simultaneousFitSetup
  | printedMagnitudeRelations
  | printedNuisanceMarginalizationFormulae
  | fitProgressionCalculation
  | primaryPosteriorCalculation
  | cosmologicalInterpretationCalculation
  | establishedPrimaryCosmologicalFit
  | systematicAssessmentCalculation
  | establishedSystematicAssessment
  | consequenceAndComparisonCalculation
  | establishedConsequencesAndComparison
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | observationalSample
  | standardizationCalculation
  | standardizedData
  | fitModelSetup
  | fitSetup
  | magnitudeFormulae
  | nuisanceMarginalizationFormulae
  | fitProgression
  | posteriorCalculation
  | interpretationCalculation
  | primaryFit
  | systematicCalculation
  | systematicAssessment
  | consequenceCalculation
  | consequencesAndComparison
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | constructObservationalSamples
  | calculateStandardization
  | deriveStandardizedData
  | stateFitModelSetup
  | stateFitSetup
  | retainPrintedMagnitudeFormulae
  | retainPrintedNuisanceMarginalizationFormulae
  | calculateFitProgression
  | calculatePrimaryPosterior
  | interpretCosmologicalFit
  | derivePrimaryFit
  | calculateSystematicAssessment
  | deriveSystematicAssessment
  | calculateConsequencesAndComparison
  | deriveConsequencesAndComparison
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | observationalSamples
  | standardizedMagnitudeData
  | primaryCosmologicalFit
  | systematicAssessment
  | consequencesAndComparison
  | completePaper
deriving DecidableEq, Repr

inductive RouteKind where
  | matchedLowHighSamples
  | correctedStandardCandleData
  | simultaneousFrwFitAndInterpretation
  | identifiedBudgetWithResidualLoopholes
  | ageOntologyAndQualifiedComparison
  | completeAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "S. Perlmutter et al., Measurements of Omega and Lambda from 42 High-Redshift Supernovae, astro-ph/9812133v1 / Astrophysical Journal 517 (1999) 565-586"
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
      (texLines "224-431, section 2"
        "construct the 42-object high-redshift and 18-object low-redshift samples with spectral classifications, redshifts, calibrated photometry, and matched procedures"),
    paperClaim .standardizationCalculation .standardizationCalculation
      .intermediate
      (texLines "252-431, section 2"
        "calculate cross-filter, Galactic-extinction, time-dilation, and stretch-width corrections" .reconstructedStep),
    paperClaim .standardizedData .establishedStandardizedMagnitudeData .evidence
      (texLines "367-431 and equations 1-3"
        "construct corrected effective magnitudes with correlated, measurement, and intrinsic uncertainties"),
    paperClaim .fitModelSetup .fitModelSetup .setupPremise
      (texLines "432-520, section 3"
        "select the Hubble-constant-free FRW relation, nuisance parameters, and Bayesian, frequentist, magnitude, and flux fitting procedures"),
    paperClaim .fitSetup .simultaneousFitSetup .setupPremise
      (texLines "432-520, section 3"
        "select the Hubble-constant-free FRW relation, nuisance parameters, and Bayesian, frequentist, magnitude, and flux fitting procedures"),
    paperClaim .magnitudeFormulae .printedMagnitudeRelations .intermediate
      (texLines "398-458, equation 1 and labeled FRW relation"
        "retain the corrected magnitude, FRW prediction, residual, and the defining Hubble-free calibration relations for every positive H0 normalization"),
    paperClaim .nuisanceMarginalizationFormulae
      .printedNuisanceMarginalizationFormulae .intermediate
      (texLines "461-474, printed nuisance-parameter integral"
        "retain the two-dimensional cosmology probability as the joint four-parameter density integrated over the Hubble-free absolute magnitude and width-luminosity slope"),
    paperClaim .fitProgression .fitProgressionCalculation .intermediate
      (texLines "521-585 and 586-671"
        "calculate inclusive Fit A, outlier-controlled Fit B, and the 54-object reddening-robust primary Fit C, including the joint density constraint and flat-universe matter estimate" .reconstructedStep),
    paperClaim .posteriorCalculation .primaryPosteriorCalculation .intermediate
      (texLines "461-502 and 1344-1378"
        "retain the normalized Fit C joint density and uniform nonnegative-matter prior, the printed cal M_B then alpha integrals, the 99.8-percent positive-Lambda probability, and a separate acceleration-region calculation with no invented numerical confidence" .reconstructedStep),
    paperClaim .interpretationCalculation
      .cosmologicalInterpretationCalculation .intermediate
      (texLines "1298-1415 and 1485-1569"
        "compare Lambda-zero models, identify positive Lambda at at least 99 percent confidence, and interpret the predominantly accelerating fit region" .reconstructedStep),
    paperClaim .primaryFit .establishedPrimaryCosmologicalFit .mainConclusion
      (texLines "1298-1415, Table 2 and Figures 5-7"
        "establish the primary scoped positive-Lambda and acceleration result"),
    paperClaim .systematicCalculation .systematicAssessmentCalculation
      .intermediate
      (texLines "586-1297, section 4 and 1416-1484"
        "bound identified extinction, Malmquist, cross-filter, and metallicity effects, show that a Lambda-zero alternative requires about 0.15 magnitude or 15 percent flux dimming, refit the shifted data, and retain grey-dust and evolution loopholes"
        .reconstructedStep),
    paperClaim .systematicAssessment .establishedSystematicAssessment .evidence
      (texLines "1416-1569"
        "identified systematics preserve positive Lambda above 99 percent while unquantified alternatives remain open"),
    paperClaim .consequenceCalculation .consequenceAndComparisonCalculation
      .intermediate
      (texLines "1485-1736"
        "calculate H0 t0 = 0.93 +/- 0.06 and the flat-universe value 0.96 +0.09/-0.07, distinguish flatness from zero Lambda, and qualify comparison with the Riess analysis" .reconstructedStep),
    paperClaim .consequencesAndComparison
      .establishedConsequencesAndComparison .mainConclusion
      (texLines "1485-1736"
        "retain age, nonunique ontology, and only partially independent cross-check conclusions"),
    paperClaim .completeResult .completePaperResult .mainConclusion
      (originalPaper "complete author manuscript"
        "assemble sample, standardization, fit, systematic, and qualified comparison routes"
        .reconstructedStep)
  ]

def steps : List (ArgumentStep StepId ClaimId) :=
  [
    paperStep .constructObservationalSamples [] .observationalSample
      .introduce .physicalPrinciple
      (texLines "224-431" "construct matched low- and high-redshift samples"),
    paperStep .calculateStandardization []
      .standardizationCalculation .computation .deferredCalculation
      (texLines "252-431" "calculate all standardization corrections"),
    paperStep .deriveStandardizedData
      [.observationalSample, .standardizationCalculation]
      .standardizedData .evidentialSupport .paperDerivation
      (texLines "367-431" "derive corrected magnitude-redshift evidence"),
    paperStep .stateFitModelSetup [] .fitModelSetup
      .introduce .physicalPrinciple
      (texLines "432-520" "state the selected FRW and nuisance fit model"),
    paperStep .stateFitSetup [.standardizedData, .fitModelSetup] .fitSetup
      .introduce .physicalPrinciple
      (texLines "432-520" "state the simultaneous scoped FRW fit"),
    paperStep .retainPrintedMagnitudeFormulae
      [.standardizedData, .fitModelSetup] .magnitudeFormulae
      .logicalComposition .paperDerivation
      (texLines "398-458"
        "retain equation (1), the FRW prediction and residual, and reconstruct the same fitted quantities for every positive H0 using the definitions following the equation"),
    paperStep .retainPrintedNuisanceMarginalizationFormulae
      [.fitModelSetup] .nuisanceMarginalizationFormulae
      .logicalComposition .paperDerivation
      (texLines "461-474"
        "retain the printed double integral over cal M_B and alpha"),
    paperStep .calculateFitProgression [] .fitProgression
      .computation .deferredCalculation
      (texLines "521-671" "progress from Fits A and B to primary Fit C"),
    paperStep .calculatePrimaryPosterior [] .posteriorCalculation
      .computation .deferredCalculation
      (texLines "461-502 and 1344-1378"
        "normalize the selected joint density and calculate the distinct positive-Lambda and acceleration regions" .reconstructedStep),
    paperStep .interpretCosmologicalFit []
      .interpretationCalculation .logicalComposition .interpretiveInference
      (texLines "1298-1415" "interpret the fitted region"),
    paperStep .derivePrimaryFit
      [.fitSetup, .magnitudeFormulae, .nuisanceMarginalizationFormulae,
        .fitProgression, .posteriorCalculation, .interpretationCalculation]
      .primaryFit .logicalComposition .paperDerivation
      (texLines "1298-1415" "derive the primary cosmological result"),
    paperStep .calculateSystematicAssessment []
      .systematicCalculation .computation .openObligation
      (texLines "586-1297 and 1416-1484"
        "calculate identified error budget while preserving unquantified loopholes"),
    paperStep .deriveSystematicAssessment
      [.primaryFit, .systematicCalculation] .systematicAssessment
      .evidentialSupport .paperDerivation
      (texLines "1416-1569" "derive qualified systematic robustness"),
    paperStep .calculateConsequencesAndComparison []
      .consequenceCalculation .computation .deferredCalculation
      (texLines "1485-1736" "calculate age and qualify cross-paper comparison"),
    paperStep .deriveConsequencesAndComparison
      [.primaryFit, .consequenceCalculation] .consequencesAndComparison
      .logicalComposition .paperDerivation
      (texLines "1485-1736" "derive the scoped consequence and comparison result"),
    paperStep .assembleCompleteResult
      [.standardizedData, .primaryFit, .systematicAssessment,
        .consequencesAndComparison]
      .completeResult .logicalComposition .logicalRule
      (originalPaper "complete manuscript" "assemble all routes" .reconstructedStep)
  ]

def observationalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .observationalSamples, kind := .matchedLowHighSamples,
    dependsOn := [], steps := [.constructObservationalSamples],
    outputs := [.observationalSample] }

def standardizationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .standardizedMagnitudeData, kind := .correctedStandardCandleData,
    dependsOn := [.observationalSamples],
    steps := [.calculateStandardization, .deriveStandardizedData],
    outputs := [.standardizationCalculation, .standardizedData] }

def fitRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .primaryCosmologicalFit,
    kind := .simultaneousFrwFitAndInterpretation,
    dependsOn := [.standardizedMagnitudeData],
    steps := [.stateFitModelSetup, .stateFitSetup,
      .retainPrintedMagnitudeFormulae,
      .retainPrintedNuisanceMarginalizationFormulae,
      .calculateFitProgression, .calculatePrimaryPosterior, .interpretCosmologicalFit,
      .derivePrimaryFit],
    outputs := [.fitSetup, .magnitudeFormulae,
      .nuisanceMarginalizationFormulae, .fitProgression, .posteriorCalculation,
      .interpretationCalculation, .primaryFit] }

def systematicRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .systematicAssessment,
    kind := .identifiedBudgetWithResidualLoopholes,
    dependsOn := [.primaryCosmologicalFit],
    steps := [.calculateSystematicAssessment, .deriveSystematicAssessment],
    outputs := [.systematicCalculation, .systematicAssessment] }

def consequenceRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .consequencesAndComparison,
    kind := .ageOntologyAndQualifiedComparison,
    dependsOn := [.primaryCosmologicalFit],
    steps := [.calculateConsequencesAndComparison,
      .deriveConsequencesAndComparison],
    outputs := [.consequenceCalculation, .consequencesAndComparison] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePaper, kind := .completeAssessment,
    dependsOn := [.observationalSamples, .standardizedMagnitudeData,
      .primaryCosmologicalFit, .systematicAssessment,
      .consequencesAndComparison],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [observationalRoute, standardizationRoute, fitRoute, systematicRoute,
    consequenceRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Perlmutter et al. supernova cosmology inference (1999)"
    sources :=
      [originalPaper "astro-ph/9812133v1"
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
      standardizationRoute.dependsOn = [.observationalSamples] ∧
      fitRoute.dependsOn = [.standardizedMagnitudeData] ∧
      systematicRoute.dependsOn = [.primaryCosmologicalFit] ∧
      consequenceRoute.dependsOn = [.primaryCosmologicalFit] ∧
      completeRoute.dependsOn =
        [.observationalSamples, .standardizedMagnitudeData,
          .primaryCosmologicalFit, .systematicAssessment,
          .consequencesAndComparison] := by
  native_decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .calculateStandardization =
        some ([], .standardizationCalculation) ∧
      argument.stepRule? .calculateFitProgression =
          some ([], .fitProgression) ∧
        argument.stepRule? .calculatePrimaryPosterior =
          some ([], .posteriorCalculation) ∧
        argument.stepRule? .interpretCosmologicalFit =
            some ([], .interpretationCalculation) ∧
          argument.stepRule? .calculateSystematicAssessment =
              some ([], .systematicCalculation) ∧
            argument.stepRule? .calculateConsequencesAndComparison =
              some ([], .consequenceCalculation) := by
  decide

theorem fit_model_setup_is_an_independent_hypothesis :
    argument.stepRule? .stateFitModelSetup =
      some ([], .fitModelSetup) := by
  decide

theorem printed_magnitude_formulae_are_retained_from_exact_data_and_model :
    argument.stepRule? .retainPrintedMagnitudeFormulae =
      some ([.standardizedData, .fitModelSetup],
        .magnitudeFormulae) := by
  decide

theorem printed_nuisance_marginalization_formulae_are_retained_from_fit_model_setup :
    argument.stepRule? .retainPrintedNuisanceMarginalizationFormulae =
      some ([.fitModelSetup], .nuisanceMarginalizationFormulae) := by
  decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveStandardizedData =
        some ([.observationalSample, .standardizationCalculation],
          .standardizedData) ∧
      argument.stepRule? .stateFitSetup =
        some ([.standardizedData, .fitModelSetup], .fitSetup) ∧
      argument.stepRule? .derivePrimaryFit =
        some ([.fitSetup, .magnitudeFormulae,
          .nuisanceMarginalizationFormulae, .fitProgression,
          .posteriorCalculation, .interpretationCalculation],
          .primaryFit) ∧
      argument.stepRule? .deriveSystematicAssessment =
        some ([.primaryFit, .systematicCalculation],
          .systematicAssessment) ∧
      argument.stepRule? .deriveConsequencesAndComparison =
        some ([.primaryFit, .consequenceCalculation],
          .consequencesAndComparison) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.standardizedData, .primaryFit, .systematicAssessment,
          .consequencesAndComparison], .completeResult) := by
  native_decide

theorem primary_fit_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .primaryFit .interpretiveInference := by
  decide

theorem systematic_assessment_retains_open_loopholes :
    argument.ClaimReliesOnJustification
      .systematicAssessment .openObligation := by
  decide

theorem complete_result_retains_deferred_interpretive_and_open_status :
    argument.ClaimReliesOnJustification
        .completeResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
          .completeResult .interpretiveInference ∧
        argument.ClaimReliesOnJustification
          .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.PerlmutterEtAl1999
