import PhysicsLogic.Logic.Route

/-!
# Einstein 1911 Source Map

This auxiliary module records the provenance and order of the original
paper's argument. Physical semantics are defined in
`PhysicsLogic.Papers.Einstein1911`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Einstein1911

open PhysicsLogic.Logic

inductive Atom where
  | equivalenceSetup
  | mechanicalEquivalenceCalculation
  | fullProcessEquivalenceHypothesis
  | equivalenceScopeLimitation
  | scopedEquivalence
  | energyTransferSetup
  | energyWeightCalculation
  | energyHasEqualGravitationalMass
  | frequencyComparisonSetup
  | frequencyShiftCalculation
  | frequencyFormulaPackage
  | fractionalGravitationalRedshiftIdentity
  | frequencyClockAndSpectrumResult
  | spectralTestConfounded
  | coordinateLightSpeedCalculation
  | coordinateLightSpeedFormulaPackage
  | coordinateLightSpeedVaries
  | lightDeflectionSetup
  | lightDeflectionCalculation
  | lightDeflectionFormulaPackage
  | solarDeflectionPrediction
  | firstOrderTheoryScope
deriving DecidableEq, Repr

inductive ClaimId where
  | equivalenceSetup
  | mechanicalCalculation
  | processHypothesis
  | equivalenceLimitation
  | equivalenceResult
  | energySetup
  | energyCalculation
  | energyResult
  | frequencySetup
  | frequencyCalculation
  | frequencyFormula
  | fractionalRedshiftIdentity
  | frequencyResult
  | redshiftStatus
  | lightSpeedCalculation
  | lightSpeedFormula
  | lightSpeedResult
  | deflectionSetup
  | deflectionCalculation
  | deflectionFormula
  | deflectionResult
  | theoryScope
deriving DecidableEq, Repr

inductive StepId where
  | stateEquivalenceSetup
  | supplyMechanicalCalculation
  | stateProcessHypothesis
  | retainEquivalenceLimitation
  | deriveScopedEquivalence
  | stateEnergySetup
  | supplyEnergyCalculation
  | deriveEnergyWeight
  | stateFrequencySetup
  | supplyFrequencyCalculation
  | deriveFrequencyResult
  | retainRedshiftStatus
  | retainFrequencyFormula
  | deriveFractionalRedshiftIdentity
  | supplyLightSpeedCalculation
  | deriveVariableLightSpeed
  | retainLightSpeedFormula
  | stateDeflectionSetup
  | supplyDeflectionCalculation
  | deriveSolarDeflection
  | retainDeflectionFormula
  | retainFirstOrderScope
deriving DecidableEq, Repr

inductive RouteId where
  | equivalence
  | energyWeight
  | frequencyShift
  | solarSpectralAssessment
  | coordinateLightSpeed
  | lightDeflection
deriving DecidableEq, Repr

inductive RouteKind where
  | equivalenceHypothesis
  | cyclicEnergyArgument
  | acceleratedFrameFrequencyComparison
  | independentSpectralAssessment
  | coordinateClockInterpretation
  | firstOrderHuygensDeflection
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "A. Einstein, Über den Einfluß der Schwerkraft auf die Ausbreitung des Lichtes, Annalen der Physik 35, 898-908 (1911)"
    locator := locator
    relation := relation }

def journalPage
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("journal p. " ++ toString number ++ ": " ++ description)
    relation

def pageRange
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("journal " ++ locator ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .equivalenceSetup .equivalenceSetup .setupPremise
      [pageRange "pp. 898-900, §1"
        "homogeneous gravitational frame, uniformly accelerated gravity-free frame, and a distinct-body universal-free-fall comparison"],
    paperClaim .mechanicalCalculation .mechanicalEquivalenceCalculation
      .intermediate
      [journalPage 899
        "free bodies obey the same mechanical equations in the two frames"
        .reconstructedStep],
    paperClaim .processHypothesis .fullProcessEquivalenceHypothesis
      .setupPremise
      [journalPage 900
        "extend equivalence from mechanics to all physical processes"],
    paperClaim .equivalenceLimitation .equivalenceScopeLimitation
      .intermediate
      [journalPage 899
        "one accelerated frame cannot replace an arbitrary gravitational field"],
    paperClaim .equivalenceResult .scopedEquivalence .mainConclusion
      [journalPage 900
        "use accelerated-frame processes to infer homogeneous-field processes"],
    paperClaim .energySetup .energyTransferSetup .setupPremise
      [journalPage 901
        "transfer radiation between two stationary systems at different potentials"],
    paperClaim .energyCalculation .energyWeightCalculation .intermediate
      [pageRange "pp. 901-903, eqs. (1)-(1b)"
        "Doppler and cyclic energy-balance calculations"
        .reconstructedStep],
    paperClaim .energyResult .energyHasEqualGravitationalMass
      .mainConclusion
      [journalPage 903
        "energy has gravitational mass equal to its inertial mass"],
    paperClaim .frequencySetup .frequencyComparisonSetup .setupPremise
      [pageRange "pp. 903-904, §3"
        "transfer light between two distinct locations using equal local clocks at different potentials"],
    paperClaim .frequencyCalculation .frequencyShiftCalculation
      .intermediate
      [pageRange "pp. 903-904, eqs. (2)-(2a)"
        "accelerated-frame Doppler calculation transferred by equivalence"
        .reconstructedStep],
    paperClaim .frequencyFormula .frequencyFormulaPackage
      .intermediate
      [pageRange "pp. 903-905, eqs. (2)-(2a) and solar estimate"
        "retain the printed frequency relations and reported relative redshift"],
    paperClaim .fractionalRedshiftIdentity
      .fractionalGravitationalRedshiftIdentity .intermediate
      [pageRange "pp. 904-905, eq. (2a) and solar estimate"
        "derive (nu_emitted-nu_received)/nu_emitted = -Phi/c^2 from the printed frequency equation and nonzero emitted frequency"
        .reconstructedStep],
    paperClaim .frequencyResult .frequencyClockAndSpectrumResult
      .mainConclusion
      [pageRange "pp. 904-906"
        "local-clock frequency shift, unequal clock rates, and solar redshift"],
    paperClaim .redshiftStatus .spectralTestConfounded .evidence
      [journalPage 905
        "pressure and temperature shifts prevent a decisive solar-line test"],
    paperClaim .lightSpeedCalculation .coordinateLightSpeedCalculation
      .intermediate
      [journalPage 906
        "define one stationary coordinate time using unequal local clock rates"
        .reconstructedStep],
    paperClaim .lightSpeedFormula .coordinateLightSpeedFormulaPackage
      .intermediate
      [journalPage 906
        "retain the printed first-order coordinate-light-speed equation (3)"],
    paperClaim .lightSpeedResult .coordinateLightSpeedVaries
      .mainConclusion
      [journalPage 906
        "coordinate light speed depends on gravitational potential, equation (3)"],
    paperClaim .deflectionSetup .lightDeflectionSetup .setupPremise
      [pageRange "pp. 906-907, §4"
        "transverse ray in a field with position-dependent coordinate light speed"],
    paperClaim .deflectionCalculation .lightDeflectionCalculation
      .intermediate
      [pageRange "pp. 907-908, eqs. (4)-(5)"
        "Huygens construction and solar integral"
        .reconstructedStep],
    paperClaim .deflectionFormula .lightDeflectionFormulaPackage
      .intermediate
      [pageRange "pp. 907-908, eq. (4) and solar reduction"
        "retain local curvature, path integral, point-mass reduction, and reported solar angle"],
    paperClaim .deflectionResult .solarDeflectionPrediction
      .mainConclusion
      [journalPage 908
        "solar deflection of 0.83 arcseconds and eclipse testability"],
    paperClaim .theoryScope .firstOrderTheoryScope .mainConclusion
      [pageRange "pp. 898 and 908"
        "relations are first-order and the theoretical basis may remain insufficient"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateEquivalenceSetup, premises := [],
      conclusion := .equivalenceSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyMechanicalCalculation,
      premises := [],
      conclusion := .mechanicalCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateProcessHypothesis,
      premises := [],
      conclusion := .processHypothesis, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .retainEquivalenceLimitation,
      premises := [],
      conclusion := .equivalenceLimitation, inference := .obstruction,
      justification := .physicalPrinciple },
    { id := .deriveScopedEquivalence,
      premises := [.equivalenceSetup, .mechanicalCalculation, .processHypothesis,
        .equivalenceLimitation],
      conclusion := .equivalenceResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateEnergySetup,
      premises := [],
      conclusion := .energySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyEnergyCalculation,
      premises := [],
      conclusion := .energyCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveEnergyWeight,
      premises := [.equivalenceResult, .energySetup, .energyCalculation],
      conclusion := .energyResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateFrequencySetup,
      premises := [],
      conclusion := .frequencySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyFrequencyCalculation,
      premises := [],
      conclusion := .frequencyCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveFrequencyResult,
      premises := [.equivalenceResult, .frequencySetup, .frequencyCalculation],
      conclusion := .frequencyResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .retainRedshiftStatus,
      premises := [],
      conclusion := .redshiftStatus, inference := .evidentialSupport,
      justification := .openObligation },
    { id := .retainFrequencyFormula,
      premises := [.equivalenceResult, .frequencySetup, .frequencyCalculation],
      conclusion := .frequencyFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveFractionalRedshiftIdentity,
      premises := [.frequencyFormula],
      conclusion := .fractionalRedshiftIdentity,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyLightSpeedCalculation,
      premises := [],
      conclusion := .lightSpeedCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveVariableLightSpeed,
      premises := [.frequencyResult, .lightSpeedCalculation],
      conclusion := .lightSpeedResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .retainLightSpeedFormula,
      premises := [.frequencyResult, .lightSpeedCalculation],
      conclusion := .lightSpeedFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateDeflectionSetup,
      premises := [],
      conclusion := .deflectionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyDeflectionCalculation,
      premises := [],
      conclusion := .deflectionCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveSolarDeflection,
      premises := [.frequencySetup, .lightSpeedResult, .deflectionSetup,
        .deflectionCalculation],
      conclusion := .deflectionResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainDeflectionFormula,
      premises := [.frequencySetup, .lightSpeedResult, .deflectionSetup,
        .deflectionCalculation],
      conclusion := .deflectionFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainFirstOrderScope,
      premises := [.frequencySetup, .lightSpeedResult, .deflectionSetup,
        .deflectionCalculation],
      conclusion := .theoryScope, inference := .obstruction,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateEquivalenceSetup =>
      [pageRange "pp. 898-900" "state the two-frame comparison"]
  | .supplyMechanicalCalculation =>
      [journalPage 899 "compare free-body equations" .reconstructedStep]
  | .stateProcessHypothesis =>
      [journalPage 900 "extend equivalence to all physical processes"]
  | .retainEquivalenceLimitation =>
      [journalPage 899 "retain the arbitrary-field limitation"]
  | .deriveScopedEquivalence =>
      [journalPage 900 "form the heuristic equivalence principle"]
  | .stateEnergySetup =>
      [journalPage 901 "set up radiation transfer between S1 and S2"]
  | .supplyEnergyCalculation =>
      [pageRange "pp. 901-903" "perform Doppler and cyclic balance calculations"
        .reconstructedStep]
  | .deriveEnergyWeight =>
      [journalPage 903 "identify equal inertial and gravitational energy mass"]
  | .stateFrequencySetup =>
      [journalPage 903 "set up local-clock frequency comparison"]
  | .supplyFrequencyCalculation =>
      [pageRange "pp. 903-904" "derive equations (2) and (2a)"
        .reconstructedStep]
  | .deriveFrequencyResult =>
      [pageRange "pp. 904-906" "interpret frequency, clocks, and solar spectrum"]
  | .retainRedshiftStatus =>
      [journalPage 905 "retain pressure and temperature confounds"]
  | .retainFrequencyFormula =>
      [pageRange "pp. 903-905"
        "retain equations (2), (2a), and the solar redshift number"]
  | .deriveFractionalRedshiftIdentity =>
      [pageRange "pp. 904-905"
        "derive the fractional redshift -Phi/c^2 from equation (2a) and the nonzero emitted frequency"]
  | .supplyLightSpeedCalculation =>
      [journalPage 906 "derive equation (3)" .reconstructedStep]
  | .deriveVariableLightSpeed =>
      [journalPage 906 "state position-dependent coordinate light speed"]
  | .retainLightSpeedFormula =>
      [journalPage 906 "retain the printed equation (3)"]
  | .stateDeflectionSetup =>
      [journalPage 906 "select a transverse light ray"]
  | .supplyDeflectionCalculation =>
      [pageRange "pp. 907-908" "apply Huygens construction and solar integral"
        .reconstructedStep]
  | .deriveSolarDeflection =>
      [journalPage 908 "obtain 0.83 arcseconds and eclipse test"]
  | .retainDeflectionFormula =>
      [pageRange "pp. 907-908"
        "retain equation (4), solar reduction, and reported angle"]
  | .retainFirstOrderScope =>
      [pageRange "pp. 898 and 908" "retain first-order and foundational scope"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def equivalenceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .equivalence, kind := .equivalenceHypothesis,
    dependsOn := [],
    steps := [.stateEquivalenceSetup, .supplyMechanicalCalculation,
      .stateProcessHypothesis, .retainEquivalenceLimitation,
      .deriveScopedEquivalence],
    outputs := [.equivalenceResult] }

def energyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .energyWeight, kind := .cyclicEnergyArgument,
    dependsOn := [.equivalence],
    steps := [.stateEnergySetup, .supplyEnergyCalculation,
      .deriveEnergyWeight],
    outputs := [.energyResult] }

def frequencyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .frequencyShift,
    kind := .acceleratedFrameFrequencyComparison,
    dependsOn := [.equivalence],
    steps := [.stateFrequencySetup, .supplyFrequencyCalculation,
      .deriveFrequencyResult, .retainFrequencyFormula,
      .deriveFractionalRedshiftIdentity],
    outputs := [.frequencySetup, .frequencyFormula, .fractionalRedshiftIdentity,
      .frequencyResult] }

def spectralEvidenceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .solarSpectralAssessment, kind := .independentSpectralAssessment,
    dependsOn := [], steps := [.retainRedshiftStatus], outputs := [.redshiftStatus] }

def lightSpeedRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .coordinateLightSpeed,
    kind := .coordinateClockInterpretation,
    dependsOn := [.frequencyShift],
    steps := [.supplyLightSpeedCalculation, .deriveVariableLightSpeed,
      .retainLightSpeedFormula],
    outputs := [.lightSpeedFormula, .lightSpeedResult] }

def deflectionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .lightDeflection, kind := .firstOrderHuygensDeflection,
    dependsOn := [.frequencyShift, .coordinateLightSpeed],
    steps := [.stateDeflectionSetup, .supplyDeflectionCalculation,
      .deriveSolarDeflection, .retainDeflectionFormula,
      .retainFirstOrderScope],
    outputs := [.deflectionFormula, .deflectionResult, .theoryScope] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [equivalenceRoute, energyRoute, frequencyRoute,
    spectralEvidenceRoute, lightSpeedRoute, deflectionRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Einstein gravitational influence on light (1911)"
    sources :=
      [originalPaper "complete original article, journal pp. 898-908"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .deflectionResult }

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
    equivalenceRoute.dependsOn = [] ∧
      energyRoute.dependsOn = [.equivalence] ∧
      frequencyRoute.dependsOn = [.equivalence] ∧
      spectralEvidenceRoute.dependsOn = [] ∧
      lightSpeedRoute.dependsOn = [.frequencyShift] ∧
      deflectionRoute.dependsOn =
        [.frequencyShift, .coordinateLightSpeed] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds equivalenceRoute = [] ∧
      routedArgument.routeDependencyIds energyRoute = [.equivalence] ∧
      routedArgument.routeDependencyIds frequencyRoute = [.equivalence] ∧
      routedArgument.routeDependencyIds spectralEvidenceRoute = [] ∧
      routedArgument.routeDependencyIds lightSpeedRoute =
        [.frequencyShift, .equivalence] ∧
      routedArgument.routeDependencyIds deflectionRoute =
        [.frequencyShift, .coordinateLightSpeed, .equivalence] := by
  decide

-- These implication-shaped paper contracts are applied by later result
-- steps; declaring them is not a consequence of their antecedents.
theorem calculation_and_hypothesis_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyMechanicalCalculation =
        some ([], .mechanicalCalculation) ∧
      argument.stepRule? .stateProcessHypothesis =
        some ([], .processHypothesis) ∧
      argument.stepRule? .supplyEnergyCalculation =
        some ([], .energyCalculation) ∧
      argument.stepRule? .supplyFrequencyCalculation =
        some ([], .frequencyCalculation) ∧
      argument.stepRule? .supplyLightSpeedCalculation =
        some ([], .lightSpeedCalculation) ∧
      argument.stepRule? .supplyDeflectionCalculation =
        some ([], .deflectionCalculation) := by
  decide

theorem local_setup_and_scope_inputs_are_independent_hypotheses :
    argument.stepRule? .stateEquivalenceSetup =
        some ([], .equivalenceSetup) ∧
      argument.stepRule? .retainEquivalenceLimitation =
        some ([], .equivalenceLimitation) ∧
      argument.stepRule? .stateEnergySetup =
        some ([], .energySetup) ∧
      argument.stepRule? .stateFrequencySetup =
        some ([], .frequencySetup) ∧
      argument.stepRule? .stateDeflectionSetup =
        some ([], .deflectionSetup) := by
  decide

theorem equivalence_energy_and_frequency_results_apply_selected_inputs :
    argument.stepRule? .deriveScopedEquivalence =
        some ([.equivalenceSetup, .mechanicalCalculation,
          .processHypothesis, .equivalenceLimitation],
          .equivalenceResult) ∧
      argument.stepRule? .deriveEnergyWeight =
        some ([.equivalenceResult, .energySetup, .energyCalculation],
          .energyResult) ∧
      argument.stepRule? .deriveFrequencyResult =
        some ([.equivalenceResult, .frequencySetup,
          .frequencyCalculation], .frequencyResult) ∧
      argument.stepRule? .retainRedshiftStatus =
        some ([], .redshiftStatus) ∧
      argument.stepRule? .retainFrequencyFormula =
        some ([.equivalenceResult, .frequencySetup,
          .frequencyCalculation], .frequencyFormula) := by
  decide

theorem light_speed_and_deflection_results_apply_selected_inputs :
    argument.stepRule? .deriveVariableLightSpeed =
        some ([.frequencyResult, .lightSpeedCalculation],
          .lightSpeedResult) ∧
      argument.stepRule? .retainLightSpeedFormula =
        some ([.frequencyResult, .lightSpeedCalculation],
          .lightSpeedFormula) ∧
      argument.stepRule? .deriveSolarDeflection =
        some ([.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation], .deflectionResult) ∧
      argument.stepRule? .retainDeflectionFormula =
        some ([.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation], .deflectionFormula) ∧
      argument.stepRule? .retainFirstOrderScope =
        some ([.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation], .theoryScope) := by
  decide

theorem result_steps_apply_exact_semantic_inputs :
    (argument.stepRule? .deriveScopedEquivalence =
        some ([.equivalenceSetup, .mechanicalCalculation,
          .processHypothesis, .equivalenceLimitation],
          .equivalenceResult) ∧
      argument.stepRule? .deriveEnergyWeight =
        some ([.equivalenceResult, .energySetup, .energyCalculation],
          .energyResult) ∧
      argument.stepRule? .deriveFrequencyResult =
        some ([.equivalenceResult, .frequencySetup,
          .frequencyCalculation], .frequencyResult) ∧
      argument.stepRule? .retainRedshiftStatus =
        some ([], .redshiftStatus) ∧
      argument.stepRule? .retainFrequencyFormula =
        some ([.equivalenceResult, .frequencySetup,
          .frequencyCalculation], .frequencyFormula) ∧
      argument.stepRule? .deriveFractionalRedshiftIdentity =
        some ([.frequencyFormula], .fractionalRedshiftIdentity)) ∧
      (argument.stepRule? .deriveVariableLightSpeed =
          some ([.frequencyResult, .lightSpeedCalculation],
            .lightSpeedResult) ∧
        argument.stepRule? .retainLightSpeedFormula =
          some ([.frequencyResult, .lightSpeedCalculation],
            .lightSpeedFormula) ∧
        argument.stepRule? .deriveSolarDeflection =
          some ([.frequencySetup, .lightSpeedResult, .deflectionSetup,
            .deflectionCalculation], .deflectionResult) ∧
        argument.stepRule? .retainDeflectionFormula =
          some ([.frequencySetup, .lightSpeedResult, .deflectionSetup,
            .deflectionCalculation], .deflectionFormula) ∧
        argument.stepRule? .retainFirstOrderScope =
          some ([.frequencySetup, .lightSpeedResult, .deflectionSetup,
            .deflectionCalculation], .theoryScope)) := by
  decide

def downstream_routes_consume_certified_outputs : Prop :=
  argument.ClaimReliesOnStep .energyResult .deriveScopedEquivalence ∧
    argument.ClaimReliesOnStep .frequencyResult .deriveScopedEquivalence ∧
    Not (argument.ClaimReliesOnStep .redshiftStatus .deriveScopedEquivalence) ∧
    argument.ClaimReliesOnStep .frequencyFormula .deriveScopedEquivalence ∧
    argument.ClaimReliesOnStep .lightSpeedResult .deriveFrequencyResult ∧
    argument.ClaimReliesOnStep .lightSpeedFormula .deriveFrequencyResult ∧
    argument.ClaimReliesOnStep .deflectionResult .deriveVariableLightSpeed ∧
    argument.ClaimReliesOnStep .deflectionResult .stateFrequencySetup ∧
    argument.ClaimReliesOnStep .deflectionFormula .deriveVariableLightSpeed ∧
    argument.ClaimReliesOnStep .deflectionFormula .stateFrequencySetup ∧
    argument.ClaimReliesOnStep .theoryScope .deriveVariableLightSpeed ∧
    argument.ClaimReliesOnStep .theoryScope .stateFrequencySetup

private theorem downstream_routes_consume_certified_outputs_hold :
    downstream_routes_consume_certified_outputs := by
  unfold downstream_routes_consume_certified_outputs
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    downstream_routes_consume_certified_outputs :=
  downstream_routes_consume_certified_outputs_hold

theorem full_process_equivalence_retains_physical_principle_status :
    argument.ClaimReliesOnJustification
      .processHypothesis .physicalPrinciple := by
  decide

theorem frequency_shift_retains_first_order_calculation :
    argument.ClaimReliesOnJustification
      .frequencyResult .controlledApproximation := by
  decide

theorem frequency_formula_retains_printed_source_status :
    argument.ClaimReliesOnJustification
      .frequencyFormula .paperDerivation := by
  decide

theorem solar_redshift_test_retains_open_evidential_status :
    argument.ClaimReliesOnJustification
      .redshiftStatus .openObligation := by
  decide

theorem solar_evidence_and_optical_derivation_have_independent_premises :
    argument.stepRule? .retainRedshiftStatus = some ([], .redshiftStatus) ∧
      spectralEvidenceRoute.dependsOn = [] ∧
      Not (argument.ClaimReliesOnStep .redshiftStatus .supplyFrequencyCalculation) ∧
      Not (argument.ClaimReliesOnStep .lightSpeedResult .retainRedshiftStatus) ∧
      Not (argument.ClaimReliesOnStep .deflectionResult .retainRedshiftStatus) := by
  decide

theorem coordinate_light_speed_formula_retains_printed_source_status :
    argument.ClaimReliesOnJustification
      .lightSpeedFormula .paperDerivation := by
  decide

theorem deflection_retains_first_order_approximation :
    argument.ClaimReliesOnJustification
      .deflectionResult .controlledApproximation := by
  decide

theorem deflection_formula_retains_printed_source_status :
    argument.ClaimReliesOnJustification
      .deflectionFormula .paperDerivation := by
  decide

theorem final_scope_retains_foundational_open_obligation :
    argument.ClaimReliesOnJustification
      .theoryScope .openObligation := by
  decide

end PhysicsLogic.Papers.Einstein1911
