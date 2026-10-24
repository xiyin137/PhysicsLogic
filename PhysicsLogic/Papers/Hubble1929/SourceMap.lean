import PhysicsLogic.Logic.Route

/-!
# Hubble 1929 Source Map

Auxiliary provenance, epistemic classification, and paper order for the
primary proposition-valued formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Hubble1929

open PhysicsLogic.Logic

inductive Atom where
  | observationalDataSetup
  | proportionalModelSelectionCalculation
  | establishedProportionalModel
  | equationOfConditionFormula
  | individualAndGroupedFitCalculation
  | establishedIndividualAndGroupedFit
  | reportedFitBandCompatibility
  | adoptedCoefficientCalculation
  | establishedProportionalFit
  | independentValidationCalculation
  | establishedIndependentValidation
  | openCoefficientUncertaintyScope
  | qualifiedConclusionAssessment
  | establishedQualifiedConclusion
  | distantObjectConsistencyCalculation
  | establishedDistantObjectConsistency
  | cosmologicalInterpretationScope
  | qualifiedCosmologicalInterpretationScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | observationalData
  | modelSelectionCalculation
  | proportionalModelResult
  | equationFormula
  | individualAndGroupedFitCalculation
  | individualAndGroupedFitResult
  | reportedFitBandCompatibility
  | adoptedCoefficientCalculation
  | fitResult
  | validationCalculation
  | validationResult
  | coefficientUncertaintyScope
  | conclusionAssessment
  | qualifiedConclusion
  | distantCheckCalculation
  | distantCheckResult
  | interpretationScope
  | qualifiedInterpretation
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateObservationalData
  | supplyProportionalModelSelectionCalculation
  | deriveProportionalModel
  | retainEquationOfConditionFormula
  | supplyIndividualAndGroupedFitCalculation
  | deriveIndividualAndGroupedFit
  | deriveReportedFitBandCompatibility
  | supplyAdoptedCoefficientCalculation
  | deriveProportionalFit
  | calculateIndependentValidation
  | deriveIndependentValidation
  | deriveOpenCoefficientUncertaintyScope
  | assessQualifiedConclusion
  | deriveQualifiedConclusion
  | calculateDistantObjectConsistency
  | deriveDistantObjectConsistency
  | stateInterpretationScope
  | retainInterpretationScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | observationalData
  | proportionalFit
  | independentValidation
  | qualifiedConclusion
  | distantObjectConsistency
  | cosmologicalInterpretation
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | qualifiedDistanceConstruction
  | individualAndGroupedLinearFit
  | residualAndIndependentChecks
  | restrictedRoughLinearConclusion
  | postConclusionDistantObjectCheck
  | possibleDeSitterInterpretation
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "Edwin Hubble, A Relation between Distance and Radial Velocity among Extra-Galactic Nebulae, Proceedings of the National Academy of Sciences 15 (1929) 168-173"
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
    paperClaim .observationalData .observationalDataSetup .setupPremise
      [journalPage "168-170 and Table 1"
        "select the 24 nebulae with estimated individual distances from 46 available radial velocities; construct distances from Cepheids, novae, brightest resolved stars, and cluster luminosities; assigned positive distances and radial velocities do not themselves calculate a proportional fit; retain the roughness and considerable probable errors of the estimates"],

    paperClaim .modelSelectionCalculation
      .proportionalModelSelectionCalculation .intermediate
      [journalPage "170-171"
        "use the indicated distance-velocity correlation to introduce distance as the coefficient of the K term in a new solar-motion equation, retaining the residual-aware rK + X cos(alpha) cos(delta) + Y sin(alpha) cos(delta) + Z sin(delta) + epsilon = v schema"],
    paperClaim .proportionalModelResult
      .establishedProportionalModel .intermediate
      [journalPage "170"
        "select the proportional velocity-distance model and retain its explicit residual-aware equation of condition before solving either numerical system"],
    paperClaim .equationFormula .equationOfConditionFormula .intermediate
      [journalPage "170"
        "retain the residual-aware rK + X cos(alpha) cos(delta) + Y sin(alpha) cos(delta) + Z sin(delta) + epsilon = v equation of condition as a separate formula claim"],
    paperClaim .individualAndGroupedFitCalculation
      .individualAndGroupedFitCalculation .intermediate
      [journalPage "170"
        "solve separately for 24 individual nebulae and 9 directional-distance groups, obtaining K = 465 plus or minus 50 with Cartesian solar reflex (-65, 226, -195), and K = 513 plus or minus 60 with (3, 230, -133); retain the separate grouped equation and inhabited samples without inventing group memberships or a fitting algorithm; selecting the distance-weighted model does not supply these two calculated solutions"],
    paperClaim .individualAndGroupedFitResult
      .establishedIndividualAndGroupedFit .intermediate
      [journalPage "170"
        "retain both central coefficient values and quoted uncertainties, their own Cartesian solar corrections, and the printed apex reports (286 degrees, 40 degrees, 306 km/s) and (269 degrees, 33 degrees, 247 km/s); the Cartesian and polar reports are not asserted to be jointly exact"],
    paperClaim .reportedFitBandCompatibility
      .reportedFitBandCompatibility .intermediate
      [journalPage "170"
        "derive that the 465 +/- 50 and 513 +/- 60 quoted probable-error bands contain each other's central values and at least the two distinct common candidates 475 and 500; the two fits reuse the same underlying observations and do not uniquely select the adopted round value"
        .reconstructedStep],
    paperClaim .adoptedCoefficientCalculation
      .adoptedCoefficientCalculation .intermediate
      [journalPage "170-171"
        "after comparing the two solutions, adopt 500 km/s per million parsecs without a quoted uncertainty and the distinct apex report (277 degrees, 36 degrees, 280 km/s); the reported 465 and 513 fits do not themselves choose 500 or the adopted solar apex"],
    paperClaim .fitResult .establishedProportionalFit .mainConclusion
      [journalPage "170-171"
        "retain the selected proportional model, 465 < 500 < 513, membership of 500 in both quoted probable-error bands, the absence of a quoted uncertainty on 500, the distinct individual, grouped, and adopted solar reports, and residuals formed with the corresponding corrections",
       journalPage "168, 170"
        "derive that common positive distance rescaling and reciprocal K changes preserve the actual individual, grouped, and adopted radial readouts; this fit-only degeneracy does not declare every rescaling admissible after supplying the independent Cepheid distance calibration" .reconstructedStep,
       journalPage "170, equation of condition"
        "the sharedRadialData adapter retains the actual angular solar-reflex correction and prescribed coefficient; the common radial product and fixed-weight residual identities are reused without exporting a fitting procedure, grouping rule, stellar calibration, or cosmological interpretation; a finite physical fit supplies the nonempty positive-distance comparison" .reconstructedStep],

    paperClaim .validationCalculation .independentValidationCalculation
      .intermediate
      [journalPage "170-173, Tables 1-2 and Figure 1"
        "calculate the distinct 150 and 110 km/s residual means, assign every inhabited Virgo-subset member the printed distance of two million parsecs, verify membership in and maximal distance within the 24-nebula parent sample, retain shared cluster-motion influence, and check the mean of all 22 additional nebulae at 1.4 million parsecs and 745 km/s; NGC 404 has observed velocity -25 km/s and solar reflex -65 km/s and is excluded only from the velocity-derived luminosity comparison",
       journalPage "171-172, Table 2 and Figure 1"
        "interpret relative smallness using v-v_s and an independently assigned positive coefficient-times-distance effect; the numerical tolerance and assigned NGC 404 distance remain explicit inputs, not tabulated data"
        .reconstructedStep],
    paperClaim .validationResult .establishedIndependentValidation .evidence
      [journalPage "171-173"
        "use the separately interpreted residuals, the inhabited four-object Virgo subset with actual two-million-parsec assignments and universal parent-sample distance maximality, distinct all-22 mean and velocity-derived checks, and the excluded-but-not-exception qualification while retaining the need for more distant data",
       journalPage "171-172, Table 2 and Figure 1"
        "derive NGC 404's corrected central velocity +40 km/s and the conditional two-sided relative peculiar-motion bound from v-v_s-K*r; do not strengthen large in comparison into a residual larger than K*r"
        .reconstructedStep],
    paperClaim .coefficientUncertaintyScope
      .openCoefficientUncertaintyScope .intermediate
      [journalPage "168-171"
        "assign only the quoted individual-fit probable error, retain both the unresolved shared Virgo motion and the considerable distance-estimation errors, and derive neither exhaustive error assessment nor statistical coverage from the overlapping same-data fits"
        .reconstructedStep],

    paperClaim .conclusionAssessment .qualifiedConclusionAssessment
      .intermediate
      [journalPage "173"
        "assess the result as roughly linear and dominant over the selected velocity distribution, but only as a first approximation over a restricted range; its nonzero residuals do not establish a zero-residual law at every positive distance and future confirmation remains needed"],
    paperClaim .qualifiedConclusion .establishedQualifiedConclusion
      .mainConclusion
      [journalPage "173"
        "establish the paper's qualified rough linear distance-velocity relation without promoting it to an exact universal law"],

    paperClaim .distantCheckCalculation
      .distantObjectConsistencyCalculation .intermediate
      [journalPage "173"
        "after stating the rough relation, apply the adopted coefficient to NGC 7619 and compare its inferred 7.8-million-parsec distance and magnitude with the independent roughly 7-million-parsec cluster estimate; this consistency check does not itself establish the rough relation"
        .reconstructedStep],
    paperClaim .distantCheckResult
      .establishedDistantObjectConsistency .evidence
      [journalPage "173"
        "call the first definite NGC 7619 result thoroughly consistent with the present conclusions"],

    paperClaim .interpretationScope .cosmologicalInterpretationScope
      .intermediate
      [journalPage "173"
        "record the possibility that the relation represents the de Sitter effect, retain its atomic-vibration and material-scattering spectral-displacement sources, and leave the predictive identification and detailed consequences unestablished"],
    paperClaim .qualifiedInterpretation
      .qualifiedCosmologicalInterpretationScope .intermediate
      [journalPage "173"
        "combine the established qualified relation with the tentative de Sitter scope without promoting it to an explanation"
        .reconstructedStep],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "complete article"
        "assemble the observational data, individual and grouped fit, pre-conclusion checks, restricted rough-linear conclusion, downstream NGC 7619 consistency check, and possible de Sitter interpretation"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateObservationalData, premises := [],
      conclusion := .observationalData, inference := .introduce,
      justification := .physicalPrinciple },

    { id := .supplyProportionalModelSelectionCalculation,
      premises := [],
      conclusion := .modelSelectionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveProportionalModel,
      premises := [.observationalData, .modelSelectionCalculation],
      conclusion := .proportionalModelResult,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .retainEquationOfConditionFormula,
      premises := [.proportionalModelResult],
      conclusion := .equationFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyIndividualAndGroupedFitCalculation,
      premises := [],
      conclusion := .individualAndGroupedFitCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveIndividualAndGroupedFit,
      premises := [.proportionalModelResult,
        .individualAndGroupedFitCalculation],
      conclusion := .individualAndGroupedFitResult,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveReportedFitBandCompatibility,
      premises := [.individualAndGroupedFitResult],
      conclusion := .reportedFitBandCompatibility,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyAdoptedCoefficientCalculation,
      premises := [],
      conclusion := .adoptedCoefficientCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveProportionalFit,
      premises := [.individualAndGroupedFitResult,
        .reportedFitBandCompatibility,
        .adoptedCoefficientCalculation],
      conclusion := .fitResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateIndependentValidation,
      premises := [],
      conclusion := .validationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveIndependentValidation,
      premises := [.fitResult, .validationCalculation],
      conclusion := .validationResult, inference := .evidentialSupport,
      justification := .paperDerivation },
    { id := .deriveOpenCoefficientUncertaintyScope,
      premises := [.validationResult],
      conclusion := .coefficientUncertaintyScope,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .assessQualifiedConclusion,
      premises := [],
      conclusion := .conclusionAssessment, inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveQualifiedConclusion,
      premises := [.validationResult, .conclusionAssessment],
      conclusion := .qualifiedConclusion,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateDistantObjectConsistency,
      premises := [],
      conclusion := .distantCheckCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDistantObjectConsistency,
      premises := [.qualifiedConclusion, .distantCheckCalculation],
      conclusion := .distantCheckResult, inference := .evidentialSupport,
      justification := .paperDerivation },

    { id := .stateInterpretationScope, premises := [],
      conclusion := .interpretationScope, inference := .introduce,
      justification := .authorExpectation },
    { id := .retainInterpretationScope,
      premises := [.qualifiedConclusion, .interpretationScope],
      conclusion := .qualifiedInterpretation,
      inference := .logicalComposition,
      justification := .authorExpectation },

    { id := .assembleCompleteResult,
      premises := [.observationalData, .fitResult, .validationResult,
        .coefficientUncertaintyScope, .qualifiedConclusion,
        .distantCheckResult, .qualifiedInterpretation],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId → List SourceRef
  | .stateObservationalData =>
      [journalPage "168-170"
        "construct the selected distance and velocity data"]
  | .supplyProportionalModelSelectionCalculation =>
      [journalPage "170"
        "select the distance-weighted K-term solar-motion equation"]
  | .deriveProportionalModel =>
      [journalPage "170"
        "turn the indicated correlation into the selected proportional model"
        .reconstructedStep]
  | .retainEquationOfConditionFormula =>
      [journalPage "170"
        "retain the residual-aware equation of condition before solving either numerical system"
        .reconstructedStep]
  | .supplyIndividualAndGroupedFitCalculation =>
      [journalPage "170"
        "retain the 24-object and 9-group systems with their own solar reflex corrections, 465 +/- 50 and 513 +/- 60, grouped residual equations, and inhabited samples"]
  | .deriveIndividualAndGroupedFit =>
      [journalPage "170"
        "retain both reported K central values and uncertainties together with separately selected Cartesian and polar solar reports"
        .reconstructedStep]
  | .deriveReportedFitBandCompatibility =>
      [journalPage "170"
        "derive overlapping non-singleton probable-error bands from the quoted 465 +/- 50 and 513 +/- 60 reports without assigning independence or uniquely adopting 500"
        .reconstructedStep]
  | .supplyAdoptedCoefficientCalculation =>
      [journalPage "170-171"
        "adopt K=500 without a quoted uncertainty and A=277 degrees, D=36 degrees, V0=280 km/s after comparing the solutions"]
  | .deriveProportionalFit =>
      [journalPage "170-171"
        "calibrate the selected relation with the adopted coefficient, derive distinct solar selections from their reported speeds, and identify each residual after its own solar correction"
        .reconstructedStep,
       journalPage "168, 170"
        "retain the actual dependence on the independently determined distance scale: r rescales while K changes reciprocally and every solar-corrected fit residual is preserved" .reconstructedStep]
  | .calculateIndependentValidation =>
      [journalPage "170-173"
        "perform explicit 150 and 110 km/s residual, additional-sample, and magnitude-distribution checks, retaining both Table 2 velocity contributions and the chosen-distance comparison inputs"]
  | .deriveIndependentValidation =>
      [journalPage "171-173"
        "derive the relative peculiar-motion comparison from solar-corrected smallness, then retain the independent agreement as qualified support for the relation"
        .reconstructedStep]
  | .deriveOpenCoefficientUncertaintyScope =>
      [journalPage "168-171"
        "retain quoted fit uncertainty together with unquantified Virgo motion and uncertain distance estimates, without inventing exhaustive assessment or statistical coverage"
        .reconstructedStep]
  | .assessQualifiedConclusion =>
      [journalPage "173"
        "restrict the roughly linear first approximation to the sampled distance range"]
  | .deriveQualifiedConclusion =>
      [journalPage "173"
        "state the qualified distance-velocity conclusion"
        .reconstructedStep]
  | .calculateDistantObjectConsistency =>
      [journalPage "173"
        "apply the established relation to NGC 7619"]
  | .deriveDistantObjectConsistency =>
      [journalPage "173"
        "retain NGC 7619 as consistent with the present conclusions"]
  | .stateInterpretationScope =>
      [journalPage "173"
        "retain only the possibility of a de Sitter effect and postpone detailed consequences"]
  | .retainInterpretationScope =>
      [journalPage "173"
        "combine the qualified relation with the tentative interpretation scope"
        .reconstructedStep]
  | .assembleCompleteResult =>
      [originalPaper "complete article"
        "assemble all paper routes" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def observationalDataRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .observationalData, kind := .qualifiedDistanceConstruction,
    dependsOn := [],
    steps := [.stateObservationalData],
    outputs := [.observationalData] }

def proportionalFitRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .proportionalFit, kind := .individualAndGroupedLinearFit,
    dependsOn := [.observationalData],
    steps := [.supplyProportionalModelSelectionCalculation,
      .deriveProportionalModel,
      .retainEquationOfConditionFormula,
      .supplyIndividualAndGroupedFitCalculation,
      .deriveIndividualAndGroupedFit,
      .deriveReportedFitBandCompatibility,
      .supplyAdoptedCoefficientCalculation, .deriveProportionalFit],
    outputs := [.equationFormula, .fitResult] }

def validationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .independentValidation, kind := .residualAndIndependentChecks,
    dependsOn := [.proportionalFit],
    steps := [.calculateIndependentValidation,
      .deriveIndependentValidation, .deriveOpenCoefficientUncertaintyScope],
    outputs := [.validationCalculation, .validationResult,
      .coefficientUncertaintyScope] }

def conclusionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedConclusion, kind := .restrictedRoughLinearConclusion,
    dependsOn := [.independentValidation],
    steps := [.assessQualifiedConclusion, .deriveQualifiedConclusion],
    outputs := [.conclusionAssessment, .qualifiedConclusion] }

def distantCheckRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .distantObjectConsistency,
    kind := .postConclusionDistantObjectCheck,
    dependsOn := [.qualifiedConclusion],
    steps := [.calculateDistantObjectConsistency,
      .deriveDistantObjectConsistency],
    outputs := [.distantCheckCalculation, .distantCheckResult] }

def interpretationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .cosmologicalInterpretation,
    kind := .possibleDeSitterInterpretation,
    dependsOn := [.qualifiedConclusion],
    steps := [.stateInterpretationScope, .retainInterpretationScope],
    outputs := [.interpretationScope, .qualifiedInterpretation] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.observationalData, .proportionalFit,
      .independentValidation, .qualifiedConclusion,
      .distantObjectConsistency, .cosmologicalInterpretation],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [observationalDataRoute, proportionalFitRoute, validationRoute,
    conclusionRoute, distantCheckRoute, interpretationRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Hubble nebular distance-velocity relation (1929)"
    sources :=
      [originalPaper "complete original article"
        "original PNAS article"]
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
    observationalDataRoute.dependsOn = [] ∧
      proportionalFitRoute.dependsOn = [.observationalData] ∧
      validationRoute.dependsOn = [.proportionalFit] ∧
      conclusionRoute.dependsOn = [.independentValidation] ∧
      distantCheckRoute.dependsOn = [.qualifiedConclusion] ∧
      interpretationRoute.dependsOn = [.qualifiedConclusion] ∧
      completeRoute.dependsOn =
        [.observationalData, .proportionalFit, .independentValidation,
          .qualifiedConclusion, .distantObjectConsistency,
          .cosmologicalInterpretation] := by
  native_decide

theorem local_setup_steps_do_not_claim_unearned_predecessors :
    argument.stepRule? .stateObservationalData =
      some ([], .observationalData) := by
  decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyProportionalModelSelectionCalculation =
        some ([], .modelSelectionCalculation) ∧
      argument.stepRule? .supplyIndividualAndGroupedFitCalculation =
        some ([], .individualAndGroupedFitCalculation) ∧
      argument.stepRule? .supplyAdoptedCoefficientCalculation =
        some ([], .adoptedCoefficientCalculation) ∧
      argument.stepRule? .calculateIndependentValidation =
        some ([], .validationCalculation) ∧
      argument.stepRule? .assessQualifiedConclusion =
        some ([], .conclusionAssessment) ∧
      argument.stepRule? .calculateDistantObjectConsistency =
        some ([], .distantCheckCalculation) := by
  decide

theorem interpretation_scope_is_independent_author_hypothesis :
    argument.stepRule? .stateInterpretationScope =
      some ([], .interpretationScope) := by
  decide

theorem
    proportional_fit_route_consumes_source_ordered_intermediates_without_setup_wrappers :
    proportionalFitRoute.steps =
        [.supplyProportionalModelSelectionCalculation,
          .deriveProportionalModel,
          .retainEquationOfConditionFormula,
          .supplyIndividualAndGroupedFitCalculation,
          .deriveIndividualAndGroupedFit,
          .deriveReportedFitBandCompatibility,
          .supplyAdoptedCoefficientCalculation,
          .deriveProportionalFit] ∧
      argument.stepRule? .deriveProportionalModel =
        some ([.observationalData, .modelSelectionCalculation],
          .proportionalModelResult) ∧
      argument.stepRule? .retainEquationOfConditionFormula =
        some ([.proportionalModelResult], .equationFormula) ∧
      argument.stepRule? .deriveIndividualAndGroupedFit =
        some ([.proportionalModelResult,
          .individualAndGroupedFitCalculation],
          .individualAndGroupedFitResult) ∧
      argument.stepRule? .deriveReportedFitBandCompatibility =
        some ([.individualAndGroupedFitResult],
          .reportedFitBandCompatibility) ∧
      argument.stepRule? .deriveProportionalFit =
        some ([.individualAndGroupedFitResult,
          .reportedFitBandCompatibility,
          .adoptedCoefficientCalculation], .fitResult) := by
  decide

theorem proportional_fit_route_exposes_equation_of_condition_formula :
    proportionalFitRoute.outputs = [.equationFormula, .fitResult] ∧
      argument.stepRule? .retainEquationOfConditionFormula =
        some ([.proportionalModelResult], .equationFormula) := by
  decide

theorem downstream_result_steps_apply_selected_inputs :
    argument.stepRule? .deriveIndependentValidation =
        some ([.fitResult, .validationCalculation],
          .validationResult) ∧
      argument.stepRule? .deriveOpenCoefficientUncertaintyScope =
        some ([.validationResult], .coefficientUncertaintyScope) ∧
      argument.stepRule? .deriveQualifiedConclusion =
        some ([.validationResult, .conclusionAssessment],
          .qualifiedConclusion) ∧
      argument.stepRule? .deriveDistantObjectConsistency =
        some ([.qualifiedConclusion, .distantCheckCalculation],
          .distantCheckResult) ∧
      argument.stepRule? .retainInterpretationScope =
        some ([.qualifiedConclusion, .interpretationScope],
          .qualifiedInterpretation) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.observationalData, .fitResult, .validationResult,
          .coefficientUncertaintyScope, .qualifiedConclusion,
          .distantCheckResult,
          .qualifiedInterpretation],
          .completeResult) := by
  decide

theorem rough_relation_precedes_distant_object_consistency_check :
    argument.ClaimIndependentOfStep
        .qualifiedConclusion .calculateDistantObjectConsistency ∧
      argument.ClaimReliesOnStep
        .distantCheckResult .deriveQualifiedConclusion ∧
      argument.ClaimReliesOnStep
        .distantCheckResult .calculateDistantObjectConsistency := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .fitResult .stateObservationalData ∧
      argument.ClaimReliesOnStep
        .validationResult .deriveProportionalFit ∧
      argument.ClaimReliesOnStep
        .qualifiedConclusion .deriveIndependentValidation ∧
      argument.ClaimReliesOnStep
        .distantCheckResult .deriveQualifiedConclusion ∧
      argument.ClaimReliesOnStep
        .qualifiedInterpretation .deriveQualifiedConclusion ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveDistantObjectConsistency ∧
      argument.ClaimReliesOnStep
        .completeResult .retainInterpretationScope := by
  decide

theorem qualified_conclusion_retains_controlled_approximation_status :
    argument.ClaimReliesOnJustification
      .qualifiedConclusion .controlledApproximation := by
  decide

theorem interpretation_scope_retains_author_expectation_status :
    argument.ClaimReliesOnJustification
        .interpretationScope .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .qualifiedInterpretation .authorExpectation := by
  decide

theorem complete_result_retains_approximation_and_expectation_scope :
    argument.ClaimReliesOnJustification
        .completeResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .completeResult .authorExpectation := by
  decide

end PhysicsLogic.Papers.Hubble1929
