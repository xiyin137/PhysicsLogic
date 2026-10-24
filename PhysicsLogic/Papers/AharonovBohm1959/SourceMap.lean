import PhysicsLogic.Logic.Route

/-!
# Aharonov-Bohm 1959 Source Map

This auxiliary module records primary-source provenance, paper order, route
dependencies, and epistemic status. Proposition-valued physics lives in
`PhysicsLogic.Papers.AharonovBohm1959`. The scalar result retains the printed
two-tube action and relative-phase formula, while the magnetic route retains
its printed shielded-flux formula.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AharonovBohm1959

open PhysicsLogic.Logic

inductive Atom where
  | scalarPotentialSetup
  | scalarPotentialCalculation
  | scalarObservationBridge
  | scalarPotentialInterference
  | covariantPhaseSetup
  | covariantPhaseCalculation
  | covariantPhaseOrganization
  | magneticInterferenceSetup
  | magneticPhaseCalculation
  | printedShieldedFluxPhaseFormula
  | magneticObservationCalculation
  | magneticInterpretationBridge
  | fieldFreeMagneticInterference
  | shieldingSetup
  | shieldingAssessment
  | shieldingPreservesPhase
  | gratingSetup
  | gratingCalculation
  | diffractionMomentumShift
  | practicalTestSetup
  | practicalTestAssessment
  | predictedControlledFluxDependence
  | exactScatteringSetup
  | exactScatteringCalculation
  | exactScatteringConfirmation
  | interpretationSetup
  | interpretationAssessment
  | unresolvedInterpretationChoice
deriving DecidableEq, Repr

inductive ClaimId where
  | scalarSetup
  | scalarCalculation
  | scalarBridge
  | scalarResult
  | covariantSetup
  | covariantCalculation
  | covariantResult
  | magneticSetup
  | magneticCalculation
  | magneticPhaseFormula
  | magneticObservation
  | magneticBridge
  | magneticResult
  | shieldingSetup
  | shieldingAssessment
  | shieldingResult
  | gratingSetup
  | gratingCalculation
  | gratingResult
  | practicalSetup
  | practicalAssessment
  | practicalResult
  | exactSetup
  | exactCalculation
  | exactResult
  | interpretationSetup
  | interpretationAssessment
  | interpretationResult
deriving DecidableEq, Repr

inductive StepId where
  | stateScalarSetup
  | supplyScalarCalculation
  | stateScalarBridge
  | deriveScalarResult
  | stateCovariantSetup
  | supplyCovariantCalculation
  | deriveCovariantResult
  | stateMagneticSetup
  | supplyMagneticCalculation
  | retainPrintedShieldedFluxPhaseFormula
  | supplyMagneticObservation
  | stateMagneticBridge
  | deriveMagneticResult
  | stateShieldingSetup
  | supplyShieldingAssessment
  | deriveShieldingResult
  | stateGratingSetup
  | supplyGratingCalculation
  | deriveGratingResult
  | statePracticalSetup
  | supplyPracticalAssessment
  | derivePracticalResult
  | stateExactSetup
  | supplyExactCalculation
  | deriveExactResult
  | stateInterpretationSetup
  | supplyInterpretationAssessment
  | retainInterpretationScope
deriving DecidableEq, Repr

inductive RouteId where
  | scalarPotential
  | covariantPhase
  | magneticInterference
  | shielding
  | grating
  | practicalTest
  | exactScattering
  | interpretation
deriving DecidableEq, Repr

inductive RouteKind where
  | timeDependentScalarPhase
  | relativisticClosedLoop
  | fieldFreeMagneticPhase
  | excludedFieldRobustness
  | fluxGratingDiffraction
  | experimentalFeasibility
  | exactFixedFluxScattering
  | interpretiveAlternatives
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "Y. Aharonov and D. Bohm, Significance of Electromagnetic Potentials in the Quantum Theory, Physical Review 115, 485-491 (1959)"
    locator := "Physical Review p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .scalarSetup .scalarPotentialSetup .setupPremise
      [originalPaper 485
        "split one coherent electron beam into packets inside two long Faraday tubes; vary spatially uniform scalar potentials only while the packets are deep inside"],
    paperClaim .scalarCalculation .scalarPotentialCalculation .intermediate
      [originalPaper 485
        "solve the Hamiltonian with a time-dependent scalar term by multiplying the field-free solution by the integrated phase"
        .reconstructedStep,
       originalPaper 486
        "retain S_1 = e integral phi_1 dt, S_2 = e integral phi_2 dt, and the interference phase (S_1 - S_2) over hbar"],
    paperClaim .scalarBridge .scalarObservationBridge .intermediate
      [originalPaper 486
        "recombine the packets and interpret their relative phase through coherent interference"],
    paperClaim .scalarResult .scalarPotentialInterference .mainConclusion
      [originalPaper 486
        "the recombined beams retain the printed two-tube relative phase and have potential-dependent interference although no field or force acts on either packet"],

    paperClaim .covariantSetup .covariantPhaseSetup .setupPremise
      [originalPaper 486
        "start from the scalar relative phase and require a relativistically covariant organization"],
    paperClaim .covariantCalculation .covariantPhaseCalculation .intermediate
      [originalPaper 486
        "rewrite the phase as the closed spacetime integral of scalar and vector potentials"
        .reconstructedStep],
    paperClaim .covariantResult .covariantPhaseOrganization .intermediate
      [originalPaper 486
        "identify the scalar and magnetic arrangements as special cases of the closed spacetime potential integral"],

    paperClaim .magneticSetup .magneticInterferenceSetup .setupPremise
      [originalPaper 486
        "split a coherent electron beam around a shielded solenoid whose magnetic field is confined to an inaccessible region"],
    paperClaim .magneticCalculation .magneticPhaseCalculation .intermediate
      [originalPaper 486
        "calculate branch phases from the vector potential and obtain the closed-loop phase e Phi over hbar c, retaining gauge invariance and the multiply connected obstruction to global gauge removal"
        .reconstructedStep],
    paperClaim .magneticPhaseFormula .printedShieldedFluxPhaseFormula
      .intermediate
      [originalPaper 486
        "retain Delta S over hbar equals e over hbar c times the vector-potential circulation, equal to e Phi over hbar c"],
    paperClaim .magneticObservation .magneticObservationCalculation
      .intermediate
      [originalPaper 487
        "recombine the branches and calculate that the interference pattern depends on their relative phase"
        .reconstructedStep],
    paperClaim .magneticBridge .magneticInterpretationBridge .intermediate
      [originalPaper 487
        "use the flux-coupled relative phase to interpret the interference shift as dependence on enclosed flux"],
    paperClaim .magneticResult .fieldFreeMagneticInterference .mainConclusion
      [originalPaper 487
        "the interference depends on enclosed flux even though no magnetic force acts where the beams pass"],

    paperClaim .shieldingSetup .shieldingSetup .setupPremise
      [originalPaper 487
        "surround the solenoid with a perfectly reflecting barrier to exclude electron contact with the field"],
    paperClaim .shieldingAssessment .shieldingAssessment .intermediate
      [originalPaper 487
        "assess the phase calculation after perfect exclusion and later verify the limit in the exact solution"],
    paperClaim .shieldingResult .shieldingPreservesPhase .mainConclusion
      [originalPaper 487
        "the magnetic phase is unchanged by perfect exclusion of the electron from the field region"],

    paperClaim .gratingSetup .gratingSetup .setupPremise
      [originalPaper 487
        "form a periodic grating from individually shielded flux lines"],
    paperClaim .gratingCalculation .gratingCalculation .intermediate
      [originalPaper 487
        "assign flux-dependent phases to the grating elements and calculate shifted constructive-interference directions"
        .reconstructedStep],
    paperClaim .gratingResult .diffractionMomentumShift .mainConclusion
      [originalPaper 487
        "the shielded flux array can shift the directions and momentum of the diffracted beam"],

    paperClaim .practicalSetup .practicalTestSetup .setupPremise
      [originalPaper 487
        "use then-available coherent electron-beam separation with a sufficiently small solenoid or magnetized whisker"],
    paperClaim .practicalAssessment .practicalTestAssessment .intermediate
      [originalPaper 488
        "vary the flux within one exposure, predict altered band sharpness and form, and bound the transient induced-electric-field contamination"
        .reconstructedStep],
    paperClaim .practicalResult .predictedControlledFluxDependence
      .mainConclusion
      [originalPaper 487
        "the magnetic calculation predicts that the interference pattern depends on enclosed flux",
       originalPaper 488
        "the proposed within-exposure flux variation would test that dependence while the transient induced-electric-field contribution can be made negligible; no completed direct observation is claimed"
        .reconstructedStep],

    paperClaim .exactSetup .exactScatteringSetup .setupPremise
      [originalPaper 488
        "take the magnetic-field radius to zero while holding total flux fixed"],
    paperClaim .exactCalculation .exactScatteringCalculation .intermediate
      [originalPaper 488
        "solve the exterior cylindrical wave equation by fractional-order Bessel functions, impose the incident-current condition, and derive the asymptotic cross section"
        .reconstructedStep],
    paperClaim .exactResult .exactScatteringConfirmation .mainConclusion
      [originalPaper 490
        "the exact single-valued solution has flux-periodic scattering, vanishing integer-flux cross section, maximal half-integer response, and confirms the opposite-side phase difference"],

    paperClaim .interpretationSetup .interpretationSetup .setupPremise
      [originalPaper 490
        "combine the field-free multiply connected effect with gauge invariance and the local canonical quantum equation"],
    paperClaim .interpretationAssessment .interpretationAssessment
      .intermediate
      [originalPaper 490
        "contrast a nonlocal field account with retaining local quantum dynamics while treating potentials as physically effective"],
    paperClaim .interpretationResult .unresolvedInterpretationChoice
      .mainConclusion
      [originalPaper 491
        "leave the interpretive choice unresolved and defer the indefinite-charge gauge observable and superconductivity connection to future work"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateScalarSetup, premises := [], conclusion := .scalarSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyScalarCalculation, premises := [],
      conclusion := .scalarCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateScalarBridge, premises := [],
      conclusion := .scalarBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveScalarResult,
      premises := [.scalarSetup, .scalarCalculation, .scalarBridge],
      conclusion := .scalarResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateCovariantSetup, premises := [.scalarResult],
      conclusion := .covariantSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyCovariantCalculation, premises := [],
      conclusion := .covariantCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCovariantResult,
      premises := [.covariantSetup, .covariantCalculation],
      conclusion := .covariantResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateMagneticSetup, premises := [], conclusion := .magneticSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyMagneticCalculation, premises := [],
      conclusion := .magneticCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPrintedShieldedFluxPhaseFormula,
      premises := [.magneticSetup, .magneticCalculation],
      conclusion := .magneticPhaseFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyMagneticObservation, premises := [],
      conclusion := .magneticObservation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateMagneticBridge, premises := [],
      conclusion := .magneticBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveMagneticResult,
      premises := [.magneticSetup, .magneticCalculation,
        .magneticObservation, .magneticBridge],
      conclusion := .magneticResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateShieldingSetup, premises := [],
      conclusion := .shieldingSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyShieldingAssessment, premises := [],
      conclusion := .shieldingAssessment, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveShieldingResult,
      premises := [.shieldingSetup, .shieldingAssessment],
      conclusion := .shieldingResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateGratingSetup, premises := [],
      conclusion := .gratingSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyGratingCalculation, premises := [],
      conclusion := .gratingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveGratingResult,
      premises := [.gratingSetup, .gratingCalculation],
      conclusion := .gratingResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePracticalSetup, premises := [],
      conclusion := .practicalSetup, inference := .introduce,
      justification := .importedResult },
    { id := .supplyPracticalAssessment, premises := [],
      conclusion := .practicalAssessment, inference := .computation,
      justification := .controlledApproximation },
    { id := .derivePracticalResult,
      premises := [.magneticResult, .practicalSetup, .practicalAssessment],
      conclusion := .practicalResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateExactSetup,
      premises := [],
      conclusion := .exactSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyExactCalculation, premises := [],
      conclusion := .exactCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveExactResult,
      premises := [.exactSetup, .exactCalculation],
      conclusion := .exactResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateInterpretationSetup,
      premises := [.magneticResult, .exactResult],
      conclusion := .interpretationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyInterpretationAssessment,
      premises := [],
      conclusion := .interpretationAssessment,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .retainInterpretationScope,
      premises := [.interpretationSetup, .interpretationAssessment],
      conclusion := .interpretationResult,
      inference := .logicalComposition,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateScalarSetup =>
      [originalPaper 485 "state the two-Faraday-tube packet experiment"]
  | .supplyScalarCalculation =>
      [originalPaper 485 "derive the integrated scalar-potential phase"
        .reconstructedStep]
  | .stateScalarBridge =>
      [originalPaper 486 "connect the relative phase to coherent recombination"]
  | .deriveScalarResult =>
      [originalPaper 486 "connect the phase difference to force-free interference"]
  | .stateCovariantSetup =>
      [originalPaper 486 "require the relativistic generalization"]
  | .supplyCovariantCalculation =>
      [originalPaper 486 "derive the closed spacetime potential integral"
        .reconstructedStep]
  | .deriveCovariantResult =>
      [originalPaper 486 "identify scalar and vector specializations"]
  | .stateMagneticSetup =>
      [originalPaper 486 "state the split-beam shielded-solenoid setup"]
  | .supplyMagneticCalculation =>
      [originalPaper 486 "derive branch phases and the flux-dependent relative phase"
        .reconstructedStep]
  | .retainPrintedShieldedFluxPhaseFormula =>
      [originalPaper 486 "retain the printed closed-loop e Phi over hbar c phase"]
  | .supplyMagneticObservation =>
      [originalPaper 487
        "calculate coherent recombination and phase-dependent interference"
        .reconstructedStep]
  | .stateMagneticBridge =>
      [originalPaper 487
        "interpret phase-dependent interference as enclosed-flux dependence"]
  | .deriveMagneticResult =>
      [originalPaper 487 "conclude that field-free interference depends on flux"]
  | .stateShieldingSetup =>
      [originalPaper 487 "add a perfectly reflecting field-exclusion barrier"]
  | .supplyShieldingAssessment =>
      [originalPaper 487 "assert and later verify phase preservation"]
  | .deriveShieldingResult =>
      [originalPaper 487 "retain the phase under perfect field exclusion"]
  | .stateGratingSetup =>
      [originalPaper 487 "introduce the periodic shielded-solenoid array"]
  | .supplyGratingCalculation =>
      [originalPaper 487 "calculate shifted grating phases and directions"
        .reconstructedStep]
  | .deriveGratingResult =>
      [originalPaper 487 "deduce the diffracted momentum shift"]
  | .statePracticalSetup =>
      [originalPaper 487 "assemble the feasible electron-optics arrangement"]
  | .supplyPracticalAssessment =>
      [originalPaper 488 "estimate the signal and induced-field limitation"
        .reconstructedStep]
  | .derivePracticalResult =>
      [originalPaper 488
        "combine the predicted flux dependence, feasible within-exposure variation, and negligible induced-field contribution into a controlled proposed test rather than an observed result"
        .reconstructedStep]
  | .stateExactSetup =>
      [originalPaper 488 "take the zero-radius fixed-flux limit"]
  | .supplyExactCalculation =>
      [originalPaper 488 "carry out equations (2)-(23) and asymptotics"
        .reconstructedStep]
  | .deriveExactResult =>
      [originalPaper 490 "collect cross-section and phase confirmation"]
  | .stateInterpretationSetup =>
      [originalPaper 490 "state the gauge-invariant field-free result"]
  | .supplyInterpretationAssessment =>
      [originalPaper 490 "compare nonlocal-field and local-potential accounts"]
  | .retainInterpretationScope =>
      [originalPaper 491 "defer the interpretive developments and related applications"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def scalarRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scalarPotential, kind := .timeDependentScalarPhase,
    dependsOn := [],
    steps :=
      [.stateScalarSetup, .supplyScalarCalculation, .stateScalarBridge,
        .deriveScalarResult],
    outputs :=
      [.scalarSetup, .scalarCalculation, .scalarBridge, .scalarResult] }

def covariantRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .covariantPhase, kind := .relativisticClosedLoop,
    dependsOn := [.scalarPotential],
    steps :=
      [.stateCovariantSetup, .supplyCovariantCalculation,
        .deriveCovariantResult],
    outputs := [.covariantSetup, .covariantCalculation, .covariantResult] }

def magneticRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .magneticInterference, kind := .fieldFreeMagneticPhase,
    dependsOn := [],
    steps :=
      [.stateMagneticSetup, .supplyMagneticCalculation,
        .retainPrintedShieldedFluxPhaseFormula,
        .supplyMagneticObservation, .stateMagneticBridge,
        .deriveMagneticResult],
    outputs :=
      [.magneticSetup, .magneticCalculation, .magneticPhaseFormula,
        .magneticObservation,
        .magneticBridge, .magneticResult] }

def shieldingRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .shielding, kind := .excludedFieldRobustness,
    dependsOn := [],
    steps :=
      [.stateShieldingSetup, .supplyShieldingAssessment,
        .deriveShieldingResult],
    outputs := [.shieldingSetup, .shieldingAssessment, .shieldingResult] }

def gratingRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .grating, kind := .fluxGratingDiffraction,
    dependsOn := [],
    steps := [.stateGratingSetup, .supplyGratingCalculation, .deriveGratingResult],
    outputs := [.gratingSetup, .gratingCalculation, .gratingResult] }

def practicalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .practicalTest, kind := .experimentalFeasibility,
    dependsOn := [.magneticInterference],
    steps :=
      [.statePracticalSetup, .supplyPracticalAssessment,
        .derivePracticalResult],
    outputs := [.practicalSetup, .practicalAssessment, .practicalResult] }

def exactRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactScattering, kind := .exactFixedFluxScattering,
    dependsOn := [],
    steps := [.stateExactSetup, .supplyExactCalculation, .deriveExactResult],
    outputs := [.exactSetup, .exactCalculation, .exactResult] }

def interpretationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .interpretation, kind := .interpretiveAlternatives,
    dependsOn := [.magneticInterference, .exactScattering],
    steps :=
      [.stateInterpretationSetup, .supplyInterpretationAssessment,
        .retainInterpretationScope],
    outputs :=
      [.interpretationSetup, .interpretationAssessment,
        .interpretationResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [scalarRoute, covariantRoute, magneticRoute, shieldingRoute, gratingRoute,
    practicalRoute, exactRoute, interpretationRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Aharonov-Bohm electromagnetic-potential argument (1959)"
    sources :=
      [originalPaper 485 "complete original article, Physical Review pp. 485-491"]
    claims := claims
    steps := steps
    mainConclusion := .interpretationResult }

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
    scalarRoute.dependsOn = [] ∧
      covariantRoute.dependsOn = [.scalarPotential] ∧
      magneticRoute.dependsOn = [] ∧
      shieldingRoute.dependsOn = [] ∧
      gratingRoute.dependsOn = [] ∧
      practicalRoute.dependsOn = [.magneticInterference] ∧
      exactRoute.dependsOn = [] ∧
      interpretationRoute.dependsOn =
        [.magneticInterference, .exactScattering] := by
  decide

theorem independent_setup_steps_are_premise_free :
    argument.stepRule? .stateScalarSetup =
        some ([], .scalarSetup) ∧
      argument.stepRule? .stateMagneticSetup =
        some ([], .magneticSetup) ∧
      argument.stepRule? .stateShieldingSetup =
        some ([], .shieldingSetup) ∧
      argument.stepRule? .stateGratingSetup =
        some ([], .gratingSetup) ∧
      argument.stepRule? .statePracticalSetup =
        some ([], .practicalSetup) ∧
      argument.stepRule? .stateExactSetup =
        some ([], .exactSetup) := by
  decide

theorem dependent_setup_steps_consume_predecessor_semantics :
    argument.stepRule? .stateCovariantSetup =
        some ([.scalarResult], .covariantSetup) ∧
      argument.stepRule? .stateInterpretationSetup =
        some ([.magneticResult, .exactResult], .interpretationSetup) := by
  decide

theorem calculation_and_assessment_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyScalarCalculation =
        some ([], .scalarCalculation) ∧
      argument.stepRule? .supplyCovariantCalculation =
        some ([], .covariantCalculation) ∧
      argument.stepRule? .supplyMagneticCalculation =
        some ([], .magneticCalculation) ∧
      argument.stepRule? .supplyMagneticObservation =
        some ([], .magneticObservation) ∧
      argument.stepRule? .supplyShieldingAssessment =
        some ([], .shieldingAssessment) ∧
      argument.stepRule? .supplyGratingCalculation =
        some ([], .gratingCalculation) ∧
      argument.stepRule? .supplyPracticalAssessment =
        some ([], .practicalAssessment) ∧
      argument.stepRule? .supplyExactCalculation =
        some ([], .exactCalculation) ∧
      argument.stepRule? .supplyInterpretationAssessment =
        some ([], .interpretationAssessment) := by
  decide

theorem observation_and_interpretation_bridges_are_independent_hypotheses :
    argument.stepRule? .stateScalarBridge =
        some ([], .scalarBridge) ∧
      argument.stepRule? .stateMagneticBridge =
        some ([], .magneticBridge) := by
  decide

theorem magnetic_result_consumes_phase_observation_and_interpretation :
    argument.stepRule? .deriveMagneticResult =
      some ([.magneticSetup, .magneticCalculation, .magneticObservation,
        .magneticBridge], .magneticResult) := by
  decide

theorem magnetic_formula_is_retained_from_exact_phase_inputs :
    argument.stepRule? .retainPrintedShieldedFluxPhaseFormula =
      some ([.magneticSetup, .magneticCalculation],
        .magneticPhaseFormula) ∧
      argument.ClaimReliesOnStep
        .magneticPhaseFormula .retainPrintedShieldedFluxPhaseFormula := by
  decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveScalarResult =
        some ([.scalarSetup, .scalarCalculation, .scalarBridge],
          .scalarResult) ∧
      argument.stepRule? .deriveCovariantResult =
        some ([.covariantSetup, .covariantCalculation],
          .covariantResult) ∧
      argument.stepRule? .retainPrintedShieldedFluxPhaseFormula =
        some ([.magneticSetup, .magneticCalculation],
          .magneticPhaseFormula) ∧
      argument.stepRule? .deriveShieldingResult =
        some ([.shieldingSetup, .shieldingAssessment],
          .shieldingResult) ∧
      argument.stepRule? .deriveGratingResult =
        some ([.gratingSetup, .gratingCalculation], .gratingResult) ∧
      argument.stepRule? .derivePracticalResult =
        some ([.magneticResult, .practicalSetup, .practicalAssessment],
          .practicalResult) ∧
      argument.stepRule? .deriveExactResult =
        some ([.exactSetup, .exactCalculation], .exactResult) ∧
      argument.stepRule? .retainInterpretationScope =
        some ([.interpretationSetup, .interpretationAssessment],
          .interpretationResult) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep .covariantSetup .deriveScalarResult ∧
      argument.ClaimReliesOnStep .practicalResult .deriveMagneticResult ∧
      argument.ClaimReliesOnStep
        .interpretationSetup .deriveMagneticResult ∧
      argument.ClaimReliesOnStep
        .interpretationSetup .deriveExactResult := by
  decide

theorem magnetic_result_retains_observation_interpretation :
    argument.ClaimReliesOnJustification
      .magneticResult .interpretiveInference := by
  decide

theorem practical_result_retains_controlled_assessment :
    argument.ClaimReliesOnJustification
      .practicalResult .controlledApproximation := by
  decide

theorem interpretation_result_retains_open_status :
    argument.ClaimReliesOnJustification
      .interpretationResult .openObligation := by
  decide

end PhysicsLogic.Papers.AharonovBohm1959
