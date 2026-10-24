import PhysicsLogic.Logic.Route

/-!
# Eardley 1975 Source Map

This auxiliary module records the provenance and logical order of Eardley's
original binary-pulsar argument.  Physical semantics are defined in
`PhysicsLogic.Papers.Eardley1975`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Eardley1975

open PhysicsLogic.Logic

inductive Atom where
  | generalizedEIHSetup
  | fieldDependentMassCalculation
  | sensitivityDependentNongeodeticMotion
  | compactSensitivitySetup
  | neutronStarSensitivityCalculation
  | blackHoleAndOrdinarySensitivityCalculation
  | distinctCompactSensitivities
  | dipoleRadiationSetup
  | dipoleRadiationCalculation
  | psrObservedParameters
  | psrDipoleAssessment
  | dipoleDecayResult
  | varyingGClockSetup
  | varyingGClockCalculation
  | ordinarySpinDownTimescaleCondition
  | timingInterpretation
  | localGravitationalClockInterpretation
  | varyingGClockResult
  | complementaryAssessment
  | nongravitationalMaskingExcluded
  | complementaryObservationResult
deriving DecidableEq, Repr

inductive ClaimId where
  | eihSetup
  | massCalculation
  | nongeodeticResult
  | sensitivitySetup
  | neutronCalculation
  | blackHoleCalculation
  | sensitivityResult
  | dipoleSetup
  | dipoleCalculation
  | observedParameters
  | psrAssessment
  | dipoleResult
  | clockSetup
  | clockCalculation
  | spinDownTimescale
  | timingInterpretation
  | equivalenceInterpretation
  | clockResult
  | complementaryAssessment
  | maskingScope
  | complementaryResult
deriving DecidableEq, Repr

inductive StepId where
  | stateEIHSetup
  | supplyMassCalculation
  | deriveNongeodeticResult
  | stateSensitivitySetup
  | supplyNeutronCalculation
  | supplyBlackHoleCalculation
  | deriveSensitivityResult
  | stateDipoleSetup
  | supplyDipoleCalculation
  | stateObservedParameters
  | supplyPsrAssessment
  | deriveDipoleResult
  | stateClockSetup
  | supplyClockCalculation
  | stateSpinDownTimescale
  | stateTimingInterpretation
  | interpretLocalGravitationalClockVariation
  | deriveClockResult
  | stateComplementaryAssessment
  | retainMaskingScope
  | deriveComplementaryResult
deriving DecidableEq, Repr

inductive RouteId where
  | generalizedEIH
  | compactSensitivities
  | dipoleRadiation
  | varyingGClock
  | observationalComplementarity
deriving DecidableEq, Repr

inductive RouteKind where
  | fieldDependentCompactMass
  | compactObjectSensitivityEvaluation
  | sensitivityDependentDipoleRadiation
  | varyingGravitationalClock
  | complementaryBinaryPulsarTest
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "D. M. Eardley, Observable Effects of a Scalar Gravitational Field in a Binary Pulsar, Astrophysical Journal 196, L59-L62 (1975)"
    locator := locator
    relation := relation }

def journalPage
    (page : String) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("journal p. " ++ page ++ ": " ++ description)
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
    paperClaim .eihSetup .generalizedEIHSetup .setupPremise
      [journalPage "L59"
        "combine a fully relativistic quasi-static compact object with a slow-motion weak-field orbit"],
    paperClaim .massCalculation .fieldDependentMassCalculation .intermediate
      [pageRange "pp. L59-L60, eqs. (1)-(8)"
        "represent each compact object by M(phi), derive the field equations and weak-orbit force, and retain equation (8) as the logarithmic mass-response definition of sensitivity"
        .reconstructedStep],
    paperClaim .nongeodeticResult .sensitivityDependentNongeodeticMotion
      .mainConclusion
      [journalPage "L59"
        "the mass derivative produces nongeodetic motion identified as the Nordtvedt effect"],
    paperClaim .sensitivitySetup .compactSensitivitySetup .setupPremise
      [journalPage "L60"
        "select ordinary matter, cold nonrotating neutron stars, and reversible black holes"],
    paperClaim .neutronCalculation .neutronStarSensitivityCalculation
      .intermediate
      [journalPage "L60"
        "use TOV scaling at fixed baryon number to retain the value-level equations (8)-(9) sensitivity chain and obtain tabulated neutron-star sensitivities"
        .reconstructedStep,
       journalPage "L60"
        "Table 1: (M/M_sun,s) = (0.132,0.01), (0.167,0.02), (0.244,0.05), (0.424,0.10), (0.516,0.13), (1.25,0.49), and maximum-mass (1.41,0.78)"],
    paperClaim .blackHoleCalculation
      .blackHoleAndOrdinarySensitivityCalculation .intermediate
      [journalPage "L60"
        "ordinary-star and white-dwarf sensitivities track their small binding energies, while reversible black holes have unit sensitivity for every omega"
        .reconstructedStep],
    paperClaim .sensitivityResult .distinctCompactSensitivities
      .mainConclusion
      [journalPage "L60"
        "adopt general-relativistic neutron-star sensitivities at finite omega with an explicit equation-of-state uncertainty qualification while retaining equations (8)-(9)"],
    paperClaim .dipoleSetup .dipoleRadiationSetup .setupPremise
      [journalPage "L60" "select a close binary containing compact objects"],
    paperClaim .dipoleCalculation .dipoleRadiationCalculation .intermediate
      [pageRange "pp. L60-L61, eqs. (10)-(11)"
        "derive the anomalous scalar dipole, lower-order radiation, luminosity, and orbital-period decay"
        .reconstructedStep,
       journalPage "L60"
        "equation (7): force factor = 1 - (s_A + s_B - s_A*s_B)/(2*omega + 4)",
       journalPage "L60"
        "scalar mass M_s = (1-s)*M/(2*omega + 4)",
       journalPage "L60"
        "equation (10): -(s_1-s_2)^2/(34000 yr) * 16/(2*omega+4) * (mu/M_sun) * (P/1h)^(-2) * (1+e^2/2)/(1-e^2)^(5/2)",
       journalPage "L61"
        "equation (11): separately rounded 520000-yr PSR estimate uses reduced mass mu, not the observed mass function"],
    paperClaim .observedParameters .psrObservedParameters .evidence
      [journalPage "L61"
        "PSR 1913+16 observations: P = 7.75 h, mass function f_M = 0.13 M_sun, eccentricity e = 0.615"],
    paperClaim .psrAssessment .psrDipoleAssessment .evidence
      [journalPage "L61"
        "insert PSR 1913+16 parameters and retain the identical-component exception, black-hole guarantee, and need for mass estimates"],
    paperClaim .dipoleResult .dipoleDecayResult .mainConclusion
      [pageRange "pp. L60-L61"
        "unequal sensitivities produce a potentially observable dipole-decay effect"],
    paperClaim .clockSetup .varyingGClockSetup .setupPremise
      [journalPage "L61"
        "select the pulsar and companion over the eccentric binary orbit"],
    paperClaim .clockCalculation .varyingGClockCalculation .intermediate
      [journalPage "L61"
        "calculate orbital variation of G, stellar size and inertia response, and true pulse-period variation in equations (12)-(14)"
        .reconstructedStep,
       journalPage "L61"
        "equation (12): Delta G/G = 1.3e-7 * 16/(2*omega+4) * (1-s_2)/sin(i) * ((M_1+M_2)/M_sun)^(1/3)",
       journalPage "L61"
        "equation (13): -Delta p/p = -(Delta G/G)*dlnI/dlnG = (Delta G/G)*(5/2 - (3/2)*(dlnI/dlnN)_G)",
       journalPage "L61"
        "equation (14): -Delta p/p >= (Delta G/G)/2 when (dlnI/dlnN)_G <= 1.3"],
    paperClaim .spinDownTimescale
      .ordinarySpinDownTimescaleCondition .setupPremise
      [journalPage "L61"
        "retain the conditional ordinary spin-down timescale required for the orbital-phase-correlated residual"],
    paperClaim .timingInterpretation .timingInterpretation .intermediate
      [journalPage "L61"
        "the true clock variation is directly degenerate with standard timing but may drive an orbital-phase-correlated residual"],
    paperClaim .equivalenceInterpretation
      .localGravitationalClockInterpretation .intermediate
      [journalPage "L61"
        "the pulsar's true pulse period changes cyclically between orbital positions",
       journalPage "L61"
        "interpret the unequal local gravitational-clock results as a witnessed failure of local gravitational-experiment invariance"
        .reconstructedStep],
    paperClaim .clockResult .varyingGClockResult .mainConclusion
      [journalPage "L61"
        "derive a true but directly hidden clock effect and its conditional indirect signature",
       journalPage "L61"
        "the position-dependent true gravitational-clock result refutes the universal and nonvacuous local-gravitational clauses; a separate generic theorem excludes any supplied strong-equivalence completion"
        .reconstructedStep],
    paperClaim .complementaryAssessment .complementaryAssessment
      .evidence
      [journalPage "L61"
        "dipole decay is strong for a black-hole companion while the varying-G effect is strong unless the companion is a black hole"],
    paperClaim .maskingScope .nongravitationalMaskingExcluded
      .setupPremise
      [journalPage "L61"
        "exclude nongravitational processes that could mask the relativistic effects"],
    paperClaim .complementaryResult .complementaryObservationResult
      .mainConclusion
      [journalPage "L61"
        "at least one effect should test the theory and, if present, probe neutron-star structure"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateEIHSetup, premises := [], conclusion := .eihSetup,
      inference := .introduce, justification := .controlledApproximation },
    { id := .supplyMassCalculation, premises := [],
      conclusion := .massCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveNongeodeticResult,
      premises := [.eihSetup, .massCalculation],
      conclusion := .nongeodeticResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateSensitivitySetup, premises := [],
      conclusion := .sensitivitySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyNeutronCalculation, premises := [],
      conclusion := .neutronCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .supplyBlackHoleCalculation, premises := [],
      conclusion := .blackHoleCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSensitivityResult,
      premises := [.sensitivitySetup, .neutronCalculation,
        .blackHoleCalculation],
      conclusion := .sensitivityResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .stateDipoleSetup, premises := [],
      conclusion := .dipoleSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyDipoleCalculation, premises := [],
      conclusion := .dipoleCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateObservedParameters, premises := [],
      conclusion := .observedParameters, inference := .evidentialSupport,
      justification := .controlledApproximation },
    { id := .supplyPsrAssessment, premises := [],
      conclusion := .psrAssessment, inference := .evidentialSupport,
      justification := .controlledApproximation },
    { id := .deriveDipoleResult,
      premises := [.eihSetup, .massCalculation, .sensitivityResult,
        .dipoleSetup, .dipoleCalculation, .observedParameters,
        .psrAssessment],
      conclusion := .dipoleResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateClockSetup, premises := [],
      conclusion := .clockSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyClockCalculation, premises := [],
      conclusion := .clockCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .stateSpinDownTimescale, premises := [],
      conclusion := .spinDownTimescale, inference := .introduce,
      justification := .openObligation },
    { id := .stateTimingInterpretation, premises := [],
      conclusion := .timingInterpretation, inference := .introduce,
      justification := .interpretiveInference },
    { id := .interpretLocalGravitationalClockVariation, premises := [],
      conclusion := .equivalenceInterpretation,
      inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveClockResult,
      premises := [.eihSetup, .massCalculation, .clockSetup,
        .clockCalculation, .spinDownTimescale, .timingInterpretation,
        .equivalenceInterpretation],
      conclusion := .clockResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateComplementaryAssessment, premises := [],
      conclusion := .complementaryAssessment,
      inference := .evidentialSupport,
      justification := .authorExpectation },
    { id := .retainMaskingScope, premises := [],
      conclusion := .maskingScope, inference := .introduce,
      justification := .openObligation },
    { id := .deriveComplementaryResult,
      premises := [.dipoleResult, .clockResult,
        .complementaryAssessment, .maskingScope],
      conclusion := .complementaryResult,
      inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateEIHSetup =>
      [journalPage "L59" "state the generalized EIH scale separation"]
  | .supplyMassCalculation =>
      [pageRange "pp. L59-L60"
        "derive equations (2)-(8), including the logarithmic mass-response sensitivity definition"
        .reconstructedStep]
  | .deriveNongeodeticResult =>
      [journalPage "L59" "identify the mass-gradient nongeodetic term"]
  | .stateSensitivitySetup =>
      [journalPage "L60" "select ordinary, neutron-star, and black-hole cases"]
  | .supplyNeutronCalculation =>
      [journalPage "L60"
        "retain equations (8)-(9) and derive the fixed-baryon-number formula and Table 1"
        .reconstructedStep,
       journalPage "L60"
        "Table 1 retains seven positive subunit sensitivities through the maximum-mass row (1.41,0.78)"]
  | .supplyBlackHoleCalculation =>
      [journalPage "L60" "apply the reversible black-hole scaling argument"
        .reconstructedStep]
  | .deriveSensitivityResult =>
      [journalPage "L60"
        "state the finite-omega approximation and uncertainty while retaining the value-level equations (8)-(9) formula"]
  | .stateDipoleSetup =>
      [journalPage "L60" "select the close compact binary"]
  | .supplyDipoleCalculation =>
      [pageRange "pp. L60-L61" "derive equations (10)-(11)"
        .reconstructedStep,
       journalPage "L60"
        "retain the equation-(7) sensitivity cross term, scalar mass (1-s)*M/(2*omega+4), and equation-(10) eccentricity enhancement",
       journalPage "L61"
        "equation (11) uses the separately rounded 520000-yr coefficient and reduced mass mu"]
  | .stateObservedParameters =>
      [journalPage "L61"
        "insert PSR 1913+16 observations P = 7.75 h, f_M = 0.13 M_sun, e = 0.615"]
  | .supplyPsrAssessment =>
      [journalPage "L61" "assess PSR 1913+16 and component uncertainty"]
  | .deriveDipoleResult =>
      [pageRange "pp. L60-L61" "interpret unequal sensitivity as dipole decay"]
  | .stateClockSetup =>
      [journalPage "L61" "select the varying-G pulsar clock"]
  | .supplyClockCalculation =>
      [journalPage "L61" "derive equations (12)-(14)"
        .reconstructedStep,
       journalPage "L61"
        "equation (12) contains 1.3e-7, the factor (1-s_2)/sin(i), and the positive total-mass cube root",
       journalPage "L61"
        "equations (13)-(14) use the stellar bound (dlnI/dlnN)_G <= 1.3 to infer -Delta p/p >= (Delta G/G)/2"]
  | .stateSpinDownTimescale =>
      [journalPage "L61"
        "retain the conditional ordinary spin-down timescale"]
  | .stateTimingInterpretation =>
      [journalPage "L61" "separate direct degeneracy from indirect correlation"]
  | .interpretLocalGravitationalClockVariation =>
      [journalPage "L61"
        "interpret the true cyclic pulse-period change at two orbital positions"
        .reconstructedStep]
  | .deriveClockResult =>
      [journalPage "L61"
        "state the qualified timing signature and its local gravitational-invariance consequence"
        .reconstructedStep]
  | .stateComplementaryAssessment =>
      [journalPage "L61" "compare black-hole and non-black-hole companions"]
  | .retainMaskingScope =>
      [journalPage "L61" "retain the nongravitational masking qualification"]
  | .deriveComplementaryResult =>
      [journalPage "L61" "state the test and structure-probe conclusion"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def generalizedEIHRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .generalizedEIH, kind := .fieldDependentCompactMass,
    dependsOn := [],
    steps := [.stateEIHSetup, .supplyMassCalculation,
      .deriveNongeodeticResult],
    outputs := [.eihSetup, .massCalculation, .nongeodeticResult] }

def compactSensitivityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .compactSensitivities,
    kind := .compactObjectSensitivityEvaluation,
    dependsOn := [],
    steps := [.stateSensitivitySetup, .supplyNeutronCalculation,
      .supplyBlackHoleCalculation, .deriveSensitivityResult],
    outputs := [.sensitivitySetup, .neutronCalculation,
      .blackHoleCalculation, .sensitivityResult] }

def dipoleRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dipoleRadiation,
    kind := .sensitivityDependentDipoleRadiation,
    dependsOn := [.generalizedEIH, .compactSensitivities],
    steps := [.stateDipoleSetup, .supplyDipoleCalculation,
      .stateObservedParameters, .supplyPsrAssessment,
      .deriveDipoleResult],
    outputs := [.dipoleSetup, .dipoleCalculation,
      .observedParameters, .psrAssessment, .dipoleResult] }

def clockRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .varyingGClock, kind := .varyingGravitationalClock,
    dependsOn := [.generalizedEIH],
    steps := [.stateClockSetup, .supplyClockCalculation,
      .stateSpinDownTimescale, .stateTimingInterpretation,
      .interpretLocalGravitationalClockVariation, .deriveClockResult],
    outputs := [.clockSetup, .clockCalculation,
      .spinDownTimescale, .timingInterpretation,
      .equivalenceInterpretation, .clockResult] }

def complementaryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .observationalComplementarity,
    kind := .complementaryBinaryPulsarTest,
    dependsOn := [.dipoleRadiation, .varyingGClock],
    steps := [.stateComplementaryAssessment, .retainMaskingScope,
      .deriveComplementaryResult],
    outputs := [.complementaryAssessment, .maskingScope,
      .complementaryResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [generalizedEIHRoute, compactSensitivityRoute,
    dipoleRoute, clockRoute, complementaryRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Eardley compact-binary scalar-gravity effects (1975)"
    sources :=
      [originalPaper "complete original article, journal pp. L59-L62"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .complementaryResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  decide

theorem argument_auditable : argument.auditable = true := by
  decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  decide

theorem routes_have_exact_predecessor_graph :
    generalizedEIHRoute.dependsOn = [] ∧
      compactSensitivityRoute.dependsOn = [] ∧
      dipoleRoute.dependsOn =
        [.generalizedEIH, .compactSensitivities] ∧
      clockRoute.dependsOn = [.generalizedEIH] ∧
      complementaryRoute.dependsOn =
        [.dipoleRadiation, .varyingGClock] := by
  native_decide

theorem eih_sensitivity_and_dipole_contracts_are_independent_hypotheses :
    argument.stepRule? .stateEIHSetup =
        some ([], .eihSetup) ∧
      argument.stepRule? .supplyMassCalculation =
        some ([], .massCalculation) ∧
      argument.stepRule? .stateSensitivitySetup =
        some ([], .sensitivitySetup) ∧
      argument.stepRule? .supplyNeutronCalculation =
        some ([], .neutronCalculation) ∧
      argument.stepRule? .supplyBlackHoleCalculation =
        some ([], .blackHoleCalculation) ∧
      argument.stepRule? .stateDipoleSetup =
        some ([], .dipoleSetup) ∧
      argument.stepRule? .supplyDipoleCalculation =
        some ([], .dipoleCalculation) ∧
      argument.stepRule? .stateObservedParameters =
        some ([], .observedParameters) ∧
      argument.stepRule? .supplyPsrAssessment =
        some ([], .psrAssessment) := by
  native_decide

theorem clock_and_complementary_contracts_are_independent_hypotheses :
    argument.stepRule? .stateClockSetup =
        some ([], .clockSetup) ∧
      argument.stepRule? .supplyClockCalculation =
        some ([], .clockCalculation) ∧
      argument.stepRule? .stateSpinDownTimescale =
        some ([], .spinDownTimescale) ∧
      argument.stepRule? .stateTimingInterpretation =
        some ([], .timingInterpretation) ∧
      argument.stepRule? .interpretLocalGravitationalClockVariation =
        some ([], .equivalenceInterpretation) ∧
      argument.stepRule? .stateComplementaryAssessment =
        some ([], .complementaryAssessment) ∧
      argument.stepRule? .retainMaskingScope =
        some ([], .maskingScope) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveNongeodeticResult =
        some ([.eihSetup, .massCalculation], .nongeodeticResult) ∧
      argument.stepRule? .deriveSensitivityResult =
        some ([.sensitivitySetup, .neutronCalculation,
          .blackHoleCalculation], .sensitivityResult) ∧
      argument.stepRule? .deriveDipoleResult =
        some ([.eihSetup, .massCalculation, .sensitivityResult,
          .dipoleSetup, .dipoleCalculation, .observedParameters,
          .psrAssessment], .dipoleResult) ∧
      argument.stepRule? .deriveClockResult =
        some ([.eihSetup, .massCalculation, .clockSetup,
          .clockCalculation, .spinDownTimescale, .timingInterpretation,
          .equivalenceInterpretation], .clockResult) ∧
      argument.stepRule? .deriveComplementaryResult =
        some ([.dipoleResult, .clockResult, .complementaryAssessment,
          .maskingScope], .complementaryResult) := by
  native_decide

theorem generalized_EIH_scope_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .nongeodeticResult .controlledApproximation := by
  decide

theorem neutron_star_sensitivity_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .sensitivityResult .controlledApproximation := by
  decide

theorem complementary_strength_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .complementaryAssessment .authorExpectation := by
  decide

theorem masking_qualification_retains_open_obligation :
    argument.ClaimReliesOnJustification
      .maskingScope .openObligation := by
  decide

end PhysicsLogic.Papers.Eardley1975
