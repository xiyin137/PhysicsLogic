import PhysicsLogic.Logic.Route

/-!
# Lemaitre 1927 Source Map

Auxiliary provenance, epistemic classification, and route order for the
primary semantic formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Lemaitre1927

open PhysicsLogic.Logic

inductive Atom where
  | homogeneousMatterGeometryPremises
  | homogeneityPreservingCoordinateArgument
  | variableRadiusSetup
  | generalFieldEquationCalculation
  | astronomyPressureApproximation
  | fieldEquationAndConservationCalculation
  | establishedFieldEquationsAndConservation
  | constantMassExpansionCalculation
  | establishedConstantMassExpansion
  | exactRadiusRatioRedshiftCalculation
  | nearSourceVelocityDistanceApproximation
  | redshiftAndVelocityDistanceCalculation
  | establishedRedshiftAndVelocityDistance
  | observationalCalibrationCalculation
  | establishedQualifiedCalibration
  | radiationPressureWork
  | expansionCauseOpen
  | radiationOriginSuggestion
  | radiationOriginNotDerived
  | causalScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | homogeneousPremises
  | coordinateArgument
  | variableRadiusSetup
  | generalFieldCalculation
  | pressureApproximation
  | fieldCalculation
  | fieldResult
  | constantMassCalculation
  | expansionResult
  | exactRedshiftCalculation
  | velocityDistanceApproximation
  | redshiftCalculation
  | redshiftResult
  | calibrationCalculation
  | calibrationResult
  | radiationWork
  | causeOpen
  | radiationSuggestion
  | radiationNotDerived
  | qualifiedCausalScope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateHomogeneousPremises
  | deriveCoordinateArgument
  | assembleVariableRadiusSetup
  | calculateGeneralFieldEquations
  | adoptAstronomyPressureApproximation
  | assembleFieldCalculation
  | deriveFieldResult
  | calculateConstantMassExpansion
  | deriveExpansionResult
  | calculateExactRedshift
  | approximateNearSourceVelocityDistance
  | assembleRedshiftCalculation
  | deriveRedshiftResult
  | calculateObservationalCalibration
  | deriveQualifiedCalibration
  | calculateRadiationPressureWork
  | retainOpenExpansionCause
  | suggestRadiationOrigin
  | retainRadiationOriginNotDerived
  | assembleCausalScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | variableRadiusSetup
  | fieldEquationsAndConservation
  | constantMassExpansion
  | redshiftAndVelocityDistance
  | observationalCalibration
  | causalScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | homogeneityPreservingVariableRadius
  | relativisticFieldEquationsAndEnergyConservation
  | constantMassExpandingSolution
  | radiusRatioRedshiftAndLocalApproximation
  | qualifiedNebularCalibration
  | suggestedExpansionCause
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "G. Lemaitre, Un Univers homogene de masse constante et de rayon croissant, Annales de la Societe Scientifique de Bruxelles A47, 49-59 (1927)"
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
    paperClaim .homogeneousPremises .homogeneousMatterGeometryPremises
      .setupPremise
      [journalPage "49-51"
        "select a homogeneous positively curved universe with no distinguished center, uniformly distributed nebular matter, and a radius representing spatial scale"],
    paperClaim .coordinateArgument .homogeneityPreservingCoordinateArgument
      .intermediate
      [journalPage "50-51"
        "diagnose the spurious center introduced by the static de Sitter slicing and require a homogeneity-preserving slicing with variable radius"],
    paperClaim .variableRadiusSetup .variableRadiusSetup .intermediate
      [journalPage "49-51"
        "assemble the homogeneous variable-radius cosmological setup"
        .reconstructedStep],

    paperClaim .generalFieldCalculation .generalFieldEquationCalculation
      .intermediate
      [journalPage "51-52, eqs. (1)-(5)"
        "reduce the variable-radius field equations on one regular open time domain, retain general radiation pressure, and derive the actual density conservation equation from differential compatibility"
        .reconstructedStep],
    paperClaim .pressureApproximation .astronomyPressureApproximation
      .intermediate
      [journalPage "51"
        "neglect material pressure in the astronomical application while retaining radiation pressure in the general equations"],
    paperClaim .fieldCalculation .fieldEquationAndConservationCalculation
      .intermediate
      [journalPage "51-52"
        "combine the general field-equation derivation with the astronomical pressure approximation"
        .reconstructedStep],
    paperClaim .fieldResult .establishedFieldEquationsAndConservation
      .mainConclusion
      [journalPage "51-52"
        "establish the variable-radius field equations and conservation law"
        .reconstructedStep],

    paperClaim .constantMassCalculation .constantMassExpansionCalculation
      .intermediate
      [journalPage "53-54, eqs. (6)-(18); 57-58"
        "retain separate matter and radiation scaling, select beta=0 and alpha=2R0 with lambda=1/R0^2, impose the actual asymptotic radius limits and positive radius derivative, derive increasing finite-time radius values, and keep the expansion interpretation separate"
        .reconstructedStep],
    paperClaim .expansionResult .establishedConstantMassExpansion
      .mainConclusion
      [journalPage "53-54 and 57-58"
        "establish one nonstationary radius history with strictly increasing positive numerical radius values at the selected points, increasing without limit from an asymptotic initial value, together with a source-anchored bridge from that history and increase to homogeneous expansion"],

    paperClaim .exactRedshiftCalculation
      .exactRadiusRatioRedshiftCalculation .intermediate
      [journalPage "54-55, eqs. (20)-(22)"
        "derive the light-ray equation and retain the exact v/c = observed-period/emitted-period - 1 = later-radius/earlier-radius - 1 chain"
        .reconstructedStep],
    paperClaim .velocityDistanceApproximation
      .nearSourceVelocityDistanceApproximation .intermediate
      [journalPage "55, eq. (23)"
        "approximate the nearby-source redshift by R'/R = v/(c r), separately from the exact period/radius relation"],
    paperClaim .redshiftCalculation
      .redshiftAndVelocityDistanceCalculation .intermediate
      [journalPage "54-55"
        "combine the exact redshift and near-source approximation"
        .reconstructedStep],
    paperClaim .redshiftResult
      .establishedRedshiftAndVelocityDistance .mainConclusion
      [journalPage "54-55 and 58"
        "derive positive spectral redshift and positive apparent recession velocity from the strictly increasing cosmic radius and exact period/radius equation, retain the separate nearby-source formula, and interpret nebular recession as a cosmical effect of universal expansion"],

    paperClaim .calibrationCalculation
      .observationalCalibrationCalculation .intermediate
      [journalPage "55"
        "begin with Stromberg's 43 radial velocities, assume absolute magnitude -15.2, assign log_10(r/parsec) = 0.2m + 4.04, retain the reported maximum distance 3.3 million parsecs, +/-2-magnitude scatter, rounded distance factors 0.4 to 2.5, and 300 km/s peculiar motion, and weight million-parsec distances proportionally to 1/sqrt(1+r^2)",
       journalPage "56"
        "exclude NGC 5194 because associated with NGC 5195, retain 42 common nebulae, correct solar motion 300 km/s toward right ascension 315 degrees and declination 62 degrees, and fit the weighted 0.95-Mpc/600-km/s means with the separately rounded reported 625 km/s/Mpc",
       journalPage "56, footnote"
        "retain the distinct unweighted 1.16-Mpc/670-km/s means and separately rounded 575 km/s/Mpc estimate",
       journalPage "55-56"
        "represent the selected finite catalog, apparent magnitudes, angular solar correction, and actual weighted and unweighted sums; data-to-report controls are explicit reconstruction hypotheses, not newly certified empirical uncertainties"
        .reconstructedStep,
       journalPage "55"
        "derive a common distance factor from a hypothetical shift of the assumed standard magnitude; this sensitivity of the written prescription is distinct from individual luminosity scatter and does not replace the historical calibration or its error and regime qualifications"
        .reconstructedStep],
    paperClaim .calibrationResult .establishedQualifiedCalibration
      .evidence
      [journalPage "55-56"
        "retain the complete 43-to-42 catalog selection, magnitude-distance law, declining distance weight, directed solar correction, asymmetric distance uncertainty, and distinct 625 versus 575 km/s/Mpc fits with their nonzero 6.25 and 3 km/s rounded-mean residuals",
       journalPage "55-56"
        "derive actual positive mean distances, mean-ratio coefficients, and zero weighted mean residual from the same finite data; explicit data-to-report controls bound the coefficient differences while retaining the nonzero rounding terms, without replacing the weighted-mean inference by least squares"
        .reconstructedStep,
       journalPage "55-56"
        "distinguish inverse scaling of the unweighted coefficient and fixed-weight residual identities from recomputing distance-dependent weights; common weight transport is a sufficient condition for weighted inverse scaling, not a necessary condition or an established property of the source data"
        .reconstructedStep,
       journalPage "55-56"
        "the sharedRadialData adapter retains corrected velocities and takes a prescribed coefficient; the established photometric data realize a nonempty positive-distance scale comparison, while an actual finite control rejects confusing that shared coefficient transport with recomputation of the distance-weighted mean; source weights, error bounds, and cosmological interpretation remain separate"
        .reconstructedStep,
       journalPage "56, eqs. (19), (24)-(28)"
        "distinguish the 2.7e10-parsec Einstein static radius, 6e9-parsec current radius, 2.7e8-parsec asymptotic initial radius, and separately rounded y = 0.0465",
       journalPage "55-57"
        "retain the numerical calibration only as a roughly linear relation for the selected sample together with considerable distance and velocity errors; proportionality is assumed rather than established as an exact universal law"],

    paperClaim .radiationWork .radiationPressureWork .intermediate
      [journalPage "51-52 and 59"
        "radiation pressure performs work during expansion"],
    paperClaim .causeOpen .expansionCauseOpen .intermediate
      [journalPage "59"
        "state that the cause of expansion remains to be found"],
    paperClaim .radiationSuggestion .radiationOriginSuggestion
      .intermediate
      [journalPage "59"
        "suggest that accumulated radiation may have initiated expansion"],
    paperClaim .radiationNotDerived .radiationOriginNotDerived
      .intermediate
      [journalPage "59"
        "leave the radiation-origin mechanism without a derivation"],
    paperClaim .qualifiedCausalScope .causalScope .intermediate
      [journalPage "59"
        "combine the work calculation, open cause, and radiation suggestion"
        .reconstructedStep],
    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "complete article"
        "assemble the variable-radius, field-equation, expansion, redshift, observational, and causal-scope routes"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateHomogeneousPremises, premises := [],
      conclusion := .homogeneousPremises, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveCoordinateArgument,
      premises := [],
      conclusion := .coordinateArgument, inference := .reduction,
      justification := .paperDerivation },
    { id := .assembleVariableRadiusSetup,
      premises := [.homogeneousPremises, .coordinateArgument],
      conclusion := .variableRadiusSetup,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .calculateGeneralFieldEquations,
      premises := [],
      conclusion := .generalFieldCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .adoptAstronomyPressureApproximation,
      premises := [],
      conclusion := .pressureApproximation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .assembleFieldCalculation,
      premises := [.generalFieldCalculation, .pressureApproximation],
      conclusion := .fieldCalculation, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .deriveFieldResult,
      premises := [.variableRadiusSetup, .fieldCalculation],
      conclusion := .fieldResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateConstantMassExpansion,
      premises := [],
      conclusion := .constantMassCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveExpansionResult,
      premises := [.fieldResult, .constantMassCalculation],
      conclusion := .expansionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateExactRedshift,
      premises := [],
      conclusion := .exactRedshiftCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .approximateNearSourceVelocityDistance,
      premises := [],
      conclusion := .velocityDistanceApproximation,
      inference := .approximation,
      justification := .controlledApproximation },
    { id := .assembleRedshiftCalculation,
      premises := [.exactRedshiftCalculation,
        .velocityDistanceApproximation],
      conclusion := .redshiftCalculation,
      inference := .logicalComposition, justification := .logicalRule },
    { id := .deriveRedshiftResult,
      premises := [.expansionResult, .redshiftCalculation],
      conclusion := .redshiftResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .calculateObservationalCalibration,
      premises := [],
      conclusion := .calibrationCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveQualifiedCalibration,
      premises := [.redshiftResult, .calibrationCalculation],
      conclusion := .calibrationResult, inference := .evidentialSupport,
      justification := .interpretiveInference },

    { id := .calculateRadiationPressureWork, premises := [],
      conclusion := .radiationWork, inference := .computation,
      justification := .paperDerivation },
    { id := .retainOpenExpansionCause, premises := [],
      conclusion := .causeOpen, inference := .obstruction,
      justification := .openObligation },
    { id := .suggestRadiationOrigin, premises := [],
      conclusion := .radiationSuggestion, inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .retainRadiationOriginNotDerived,
      premises := [],
      conclusion := .radiationNotDerived, inference := .obstruction,
      justification := .openObligation },
    { id := .assembleCausalScope,
      premises := [.radiationWork, .causeOpen,
        .radiationSuggestion, .radiationNotDerived],
      conclusion := .qualifiedCausalScope,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .assembleCompleteResult,
      premises := [.variableRadiusSetup, .fieldResult, .expansionResult,
        .redshiftResult, .calibrationResult, .qualifiedCausalScope],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateHomogeneousPremises =>
      [journalPage "49-51" "state homogeneous geometry and matter premises"]
  | .deriveCoordinateArgument =>
      [journalPage "50-51" "replace the spurious-center slicing"]
  | .assembleVariableRadiusSetup =>
      [journalPage "49-51" "assemble the variable-radius model"
        .reconstructedStep]
  | .calculateGeneralFieldEquations =>
      [journalPage "51-52, eqs. (1)-(5)"
        "derive field equations and energy conservation"]
  | .adoptAstronomyPressureApproximation =>
      [journalPage "51" "set material pressure to zero for astronomy"]
  | .assembleFieldCalculation =>
      [journalPage "51-52" "combine exact equations and approximation"
        .reconstructedStep]
  | .deriveFieldResult =>
      [journalPage "51-52" "establish the variable-radius equations"
        .reconstructedStep]
  | .calculateConstantMassExpansion =>
      [journalPage "53-54, eqs. (6)-(18); 57-58"
        "integrate the constant-mass expanding solution"]
  | .deriveExpansionResult =>
      [journalPage "54 and 57-58" "derive the unbounded increasing branch"]
  | .calculateExactRedshift =>
      [journalPage "54-55, eqs. (20)-(22)"
        "derive the exact radius-ratio redshift"]
  | .approximateNearSourceVelocityDistance =>
      [journalPage "55, eq. (23)"
        "take the near-source velocity-distance approximation"]
  | .assembleRedshiftCalculation =>
      [journalPage "54-55" "combine exact and approximate redshift routes"
        .reconstructedStep]
  | .deriveRedshiftResult =>
      [journalPage "55 and 58" "interpret recession as cosmic expansion"]
  | .calculateObservationalCalibration =>
      [journalPage "55-56"
        "calibrate from actual photometric distances and solar-corrected radial data for the finite 42-nebula sample; retain the prescribed distance weights and distinct rounded mean reports",
       journalPage "55-56"
        "retain explicit controls relating the computed means to the reports; no independently known statistical coverage or fitting optimizer is supplied"
        .reconstructedStep,
       journalPage "55"
        "the hypothetical magnitude-calibration transport acts on the same selected identifiers, apparent magnitudes, and observer correction; it establishes no new data-to-report bounds or astronomical-regime validity"
        .reconstructedStep]
  | .deriveQualifiedCalibration =>
      [journalPage "54-57"
        "retain the rough selected-sample calibration, observational errors, and absence of an exact empirical law",
       journalPage "55-56"
        "derive the actual mean-ratio calibration and conditional coefficient bounds from the selected data and report controls, keeping the weighted and unweighted rounding residuals separate"
        .reconstructedStep,
       journalPage "55-56"
        "the actual-data sensitivity lemmas preserve the distinction between fixed-weight fit invariance and the reweighted mean equation; finite controls test the logical scope without recalculating the forty-two historical observations"
        .reconstructedStep]
  | .calculateRadiationPressureWork =>
      [journalPage "51-52 and 59" "identify radiation-pressure work"]
  | .retainOpenExpansionCause =>
      [journalPage "59" "state that the cause remains open"]
  | .suggestRadiationOrigin =>
      [journalPage "59" "suggest radiation as the origin"]
  | .retainRadiationOriginNotDerived =>
      [journalPage "59" "retain the absence of a causal derivation"]
  | .assembleCausalScope =>
      [journalPage "59" "assemble the qualified causal assessment"
        .reconstructedStep]
  | .assembleCompleteResult =>
      [originalPaper "complete article" "assemble all paper routes"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def setupRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .variableRadiusSetup,
    kind := .homogeneityPreservingVariableRadius,
    dependsOn := [],
    steps := [.stateHomogeneousPremises, .deriveCoordinateArgument,
      .assembleVariableRadiusSetup],
    outputs := [.homogeneousPremises, .coordinateArgument,
      .variableRadiusSetup] }

def fieldRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fieldEquationsAndConservation,
    kind := .relativisticFieldEquationsAndEnergyConservation,
    dependsOn := [.variableRadiusSetup],
    steps := [.calculateGeneralFieldEquations,
      .adoptAstronomyPressureApproximation,
      .assembleFieldCalculation, .deriveFieldResult],
    outputs := [.generalFieldCalculation, .pressureApproximation,
      .fieldCalculation, .fieldResult] }

def expansionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .constantMassExpansion,
    kind := .constantMassExpandingSolution,
    dependsOn := [.fieldEquationsAndConservation],
    steps := [.calculateConstantMassExpansion, .deriveExpansionResult],
    outputs := [.constantMassCalculation, .expansionResult] }

def redshiftRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .redshiftAndVelocityDistance,
    kind := .radiusRatioRedshiftAndLocalApproximation,
    dependsOn := [.constantMassExpansion],
    steps := [.calculateExactRedshift,
      .approximateNearSourceVelocityDistance,
      .assembleRedshiftCalculation, .deriveRedshiftResult],
    outputs := [.exactRedshiftCalculation,
      .velocityDistanceApproximation, .redshiftCalculation,
      .redshiftResult] }

def calibrationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .observationalCalibration,
    kind := .qualifiedNebularCalibration,
    dependsOn := [.redshiftAndVelocityDistance],
    steps := [.calculateObservationalCalibration,
      .deriveQualifiedCalibration],
    outputs := [.calibrationCalculation, .calibrationResult] }

def causalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .causalScope, kind := .suggestedExpansionCause,
    dependsOn := [],
    steps := [.calculateRadiationPressureWork,
      .retainOpenExpansionCause, .suggestRadiationOrigin,
      .retainRadiationOriginNotDerived, .assembleCausalScope],
    outputs := [.radiationWork, .causeOpen, .radiationSuggestion,
      .radiationNotDerived, .qualifiedCausalScope] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.variableRadiusSetup, .fieldEquationsAndConservation,
      .constantMassExpansion, .redshiftAndVelocityDistance,
      .observationalCalibration, .causalScope],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [setupRoute, fieldRoute, expansionRoute, redshiftRoute,
    calibrationRoute, causalRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Lemaitre homogeneous expanding universe (1927)"
    sources :=
      [originalPaper "complete original article"
        "original Annales de la Societe Scientifique de Bruxelles article"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by decide

theorem argument_auditable : argument.auditable = true := by decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by decide

theorem routes_have_exact_predecessor_graph :
    setupRoute.dependsOn = [] ∧
      fieldRoute.dependsOn = [.variableRadiusSetup] ∧
      expansionRoute.dependsOn = [.fieldEquationsAndConservation] ∧
      redshiftRoute.dependsOn = [.constantMassExpansion] ∧
      calibrationRoute.dependsOn = [.redshiftAndVelocityDistance] ∧
      causalRoute.dependsOn = [] ∧
      completeRoute.dependsOn =
        [.variableRadiusSetup, .fieldEquationsAndConservation,
          .constantMassExpansion, .redshiftAndVelocityDistance,
          .observationalCalibration, .causalScope] := by
  native_decide

theorem local_premises_are_premise_free :
    argument.stepRule? .stateHomogeneousPremises =
      some ([], .homogeneousPremises) := by
  native_decide

-- Implication-valued calculations and the paper's tentative causal claims
-- are source contracts. Result steps below apply them to checked selected
-- outputs; the contracts themselves are not outputs of those routes.
theorem source_contracts_are_independent_hypotheses :
    argument.stepRule? .deriveCoordinateArgument =
        some ([], .coordinateArgument) ∧
      argument.stepRule? .calculateGeneralFieldEquations =
        some ([], .generalFieldCalculation) ∧
      argument.stepRule? .adoptAstronomyPressureApproximation =
        some ([], .pressureApproximation) ∧
      argument.stepRule? .calculateConstantMassExpansion =
        some ([], .constantMassCalculation) ∧
      argument.stepRule? .calculateExactRedshift =
        some ([], .exactRedshiftCalculation) ∧
      argument.stepRule? .approximateNearSourceVelocityDistance =
        some ([], .velocityDistanceApproximation) ∧
      argument.stepRule? .calculateObservationalCalibration =
        some ([], .calibrationCalculation) ∧
      argument.stepRule? .calculateRadiationPressureWork =
        some ([], .radiationWork) ∧
      argument.stepRule? .retainOpenExpansionCause =
        some ([], .causeOpen) ∧
      argument.stepRule? .suggestRadiationOrigin =
        some ([], .radiationSuggestion) ∧
      argument.stepRule? .retainRadiationOriginNotDerived =
        some ([], .radiationNotDerived) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .assembleVariableRadiusSetup =
        some ([.homogeneousPremises, .coordinateArgument],
          .variableRadiusSetup) ∧
      argument.stepRule? .assembleFieldCalculation =
        some ([.generalFieldCalculation, .pressureApproximation],
          .fieldCalculation) ∧
      argument.stepRule? .deriveFieldResult =
        some ([.variableRadiusSetup, .fieldCalculation], .fieldResult) ∧
      argument.stepRule? .deriveExpansionResult =
        some ([.fieldResult, .constantMassCalculation],
          .expansionResult) ∧
      argument.stepRule? .assembleRedshiftCalculation =
        some ([.exactRedshiftCalculation, .velocityDistanceApproximation],
          .redshiftCalculation) ∧
      argument.stepRule? .deriveRedshiftResult =
        some ([.expansionResult, .redshiftCalculation], .redshiftResult) ∧
      argument.stepRule? .deriveQualifiedCalibration =
        some ([.redshiftResult, .calibrationCalculation],
          .calibrationResult) ∧
      argument.stepRule? .assembleCausalScope =
        some ([.radiationWork, .causeOpen, .radiationSuggestion,
          .radiationNotDerived], .qualifiedCausalScope) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.variableRadiusSetup, .fieldResult, .expansionResult,
          .redshiftResult, .calibrationResult, .qualifiedCausalScope],
          .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .fieldResult .assembleVariableRadiusSetup ∧
      argument.ClaimReliesOnStep .expansionResult .deriveFieldResult ∧
      argument.ClaimReliesOnStep
        .redshiftResult .deriveExpansionResult ∧
      argument.ClaimReliesOnStep
        .calibrationResult .deriveRedshiftResult ∧
      argument.ClaimReliesOnStep
        .completeResult .assembleVariableRadiusSetup ∧
      argument.ClaimReliesOnStep .completeResult .deriveFieldResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveExpansionResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveRedshiftResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveQualifiedCalibration ∧
      argument.ClaimReliesOnStep
        .completeResult .assembleCausalScope := by
  native_decide

theorem field_result_retains_astronomy_approximation_status :
    argument.ClaimReliesOnJustification
      .fieldResult .controlledApproximation := by
  decide

theorem redshift_result_retains_near_source_approximation_status :
    argument.ClaimReliesOnJustification
      .redshiftResult .controlledApproximation := by
  decide

theorem causal_scope_retains_expectation_and_open_obligation :
    argument.ClaimReliesOnJustification
        .qualifiedCausalScope .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .qualifiedCausalScope .openObligation := by
  decide

end PhysicsLogic.Papers.Lemaitre1927
