import PhysicsLogic.Logic.Route

/-!
# Nyquist 1928 Source Map

This auxiliary module records provenance and paper order for *Thermal
Agitation of Electric Charge in Conductors*. Proposition-valued physics
remains in `PhysicsLogic.Papers.Nyquist1928`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Nyquist1928

open PhysicsLogic.Logic

inductive Atom where
  | equalTemperatureSetup
  | frequencyBalanceCalculation
  | frequencyLocalEquilibrium
  | pureResistance
  | linearDissipation
  | thermalVoltageFluctuation
  | matchedLineSetup
  | modeCountingCalculation
  | resistanceReadoutCalculation
  | circuitNoiseReadoutCalculation
  | classicalRelationCalculation
  | printedEquationOneClassicalVoltageNoiseFormula
  | classicalVoltageNoiseLaw
  | sharedNoiseDissipation
  | equilibriumNetworkSetup
  | generalImpedanceCalculation
  | generalImpedanceAndCurrentResult
  | carrierScopeAssessment
  | carrierScopeResult
  | gasReceiverAnalogySetup
  | gasReceiverEquilibriumCalculation
  | kineticTheoryAlternativeAssessment
  | qualifiedGasReceiverAnalogy
  | planckReplacementCalculation
  | printedEquationsSevenAndEightPlanckNoiseFormula
  | planckReplacementResult
deriving DecidableEq, Repr

inductive ClaimId where
  | temperatureSetup
  | frequencyCalculation
  | frequencyResult
  | pureResistance
  | linearDissipation
  | voltageFluctuation
  | lineSetup
  | modeCalculation
  | resistanceReadout
  | noiseReadout
  | classicalCalculation
  | equationOneFormula
  | classicalResult
  | sharedResult
  | networkSetup
  | networkCalculation
  | networkResult
  | carrierAssessment
  | carrierResult
  | gasReceiverSetup
  | gasReceiverEquilibrium
  | kineticTheoryAssessment
  | gasReceiverResult
  | planckCalculation
  | equationsSevenAndEightFormula
  | planckResult
deriving DecidableEq, Repr

inductive StepId where
  | stateTemperatureSetup
  | supplyFrequencyCalculation
  | deriveFrequencyResult
  | statePureResistance
  | stateLinearDissipation
  | stateVoltageFluctuation
  | stateLineSetup
  | supplyModeCalculation
  | supplyResistanceReadout
  | supplyNoiseReadout
  | supplyClassicalCalculation
  | retainEquationOneFormula
  | deriveClassicalResult
  | realizeSharedResult
  | stateNetworkSetup
  | supplyNetworkCalculation
  | deriveNetworkResult
  | stateCarrierAssessment
  | deriveCarrierResult
  | stateGasReceiverSetup
  | supplyGasReceiverEquilibrium
  | stateKineticTheoryAssessment
  | deriveGasReceiverResult
  | supplyPlanckCalculation
  | retainEquationsSevenAndEightFormula
  | derivePlanckResult
deriving DecidableEq, Repr

inductive RouteId where
  | frequencyBalance
  | classicalVoltageNoise
  | generalImpedance
  | carrierScope
  | gasReceiverAnalogy
  | planckReplacement
deriving DecidableEq, Repr

inductive RouteKind where
  | secondLawFrequencyBalance
  | transmissionLineModeCalculation
  | equilibriumNetworkExtension
  | microscopicCarrierQualification
  | qualifiedKineticTheoryAnalogy
  | quantumEnergyReplacement
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "H. Nyquist, Thermal Agitation of Electric Charge in Conductors, Physical Review 32 (1928) 110-113"
    locator :=
      "Physical Review p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .temperatureSetup .equalTemperatureSetup .setupPremise
      [originalPaper 110
        "two conductors of equal temperature exchange thermal power without net transfer"],
    paperClaim .frequencyCalculation .frequencyBalanceCalculation
      .intermediate
      [originalPaper 110
        "a nondissipative selective circuit would violate the second law if exchange failed to balance in any frequency interval"
        .reconstructedStep],
    paperClaim .frequencyResult .frequencyLocalEquilibrium
      .mainConclusion
      [originalPaper 110
        "the exchanged power is equal in every frequency interval and the law is universal in temperature and resistance"],

    paperClaim .pureResistance .pureResistance .setupPremise
      [originalPaper 111
        "the calculation first selects a pure resistance termination"],
    paperClaim .linearDissipation .linearDissipation .setupPremise
      [originalPaper 111
        "the selected conductor dissipates circuit power through its resistance"
        .normalizedStatement],
    paperClaim .voltageFluctuation .thermalVoltageFluctuation
      .setupPremise
      [originalPaper 110
        "thermal agitation is represented as a fluctuating electromotive force"],
    paperClaim .lineSetup .matchedLineSetup .setupPremise
      [originalPaper 111
        "positive lossless-line parameters and both matched resistor terminations select a physical voltage band; subsequent shorting has different reflection conditions"],
    paperClaim .modeCalculation .modeCountingCalculation .intermediate
      [originalPaper 112
        "each counted natural mode has mean magnetic and electric energies kT/2; finite counting and the long-line directional power are then derived"
        .reconstructedStep],
    paperClaim .resistanceReadout .resistanceReadoutCalculation
      .intermediate
      [originalPaper 112
        "the resistance is the dissipative circuit value in the selected interval"
        .normalizedStatement],
    paperClaim .noiseReadout .circuitNoiseReadoutCalculation
      .intermediate
      [originalPaper 112
        "the circuit readout identifies mean-square electromotive-force noise"
        .reconstructedStep],
    paperClaim .classicalCalculation .classicalRelationCalculation
      .intermediate
      [originalPaper 112
        "equilibrium trapping identifies the long-line power with the source power, and the band readout identifies the measured voltage mean square"
        .reconstructedStep],
    paperClaim .equationOneFormula
      .printedEquationOneClassicalVoltageNoiseFormula .intermediate
      [originalPaper 112
        "equation (1) states E squared dnu equals four times resistance, Boltzmann constant, temperature, and dnu"],
    paperClaim .classicalResult .classicalVoltageNoiseLaw
      .mainConclusion
      [originalPaper 112
        "the matched-line mode calculation establishes the classical one-sided positive-frequency mean-square thermal voltage spectrum"],
    paperClaim .sharedResult .sharedNoiseDissipation .mainConclusion
      [originalPaper 112
        "represented one-sided positive-frequency equilibrium voltage noise is quantitatively fixed by represented dissipation"
        .normalizedStatement],

    paperClaim .networkSetup .equilibriumNetworkSetup .setupPremise
      [originalPaper 112
        "an arbitrary passive impedance network is placed in thermal equilibrium"],
    paperClaim .networkCalculation .generalImpedanceCalculation
      .intermediate
      [originalPaper 112
        "local spectral representation, bidirectional circuit power balance, and a finite linear-response readout supply the inputs for equations (4)-(6)"
        .reconstructedStep],
    paperClaim .networkResult .generalImpedanceAndCurrentResult
      .mainConclusion
      [originalPaper 112
        "the network noise uses the real impedance, the angular current density uses the modulus-squared admittance and frequency Jacobian, and the total requires integrability"],

    paperClaim .carrierAssessment .carrierScopeAssessment .intermediate
      [originalPaper 112
        "charge, carrier number, and mass do not appear explicitly in the universal formula but influence resistance"],
    paperClaim .carrierResult .carrierScopeResult .mainConclusion
      [originalPaper 112
        "microscopic carrier properties enter the universal law only indirectly through resistance"],

    paperClaim .gasReceiverSetup .gasReceiverAnalogySetup .setupPremise
      [originalPaper 113
        "select a gas-filled semi-infinite tube, weightless inflexible piston, and ideal nondissipative receiver"],
    paperClaim .gasReceiverEquilibrium
      .gasReceiverEquilibriumCalculation .intermediate
      [originalPaper 113
        "gas bombardment produces a receiver electromotive force in statistical equilibrium with the conductor noise"
        .reconstructedStep],
    paperClaim .kineticTheoryAssessment
      .kineticTheoryAlternativeAssessment .intermediate
      [originalPaper 113
        "a kinetic-theory calculation should be possible but is not performed and would not be as direct as the transmission-line calculation"],
    paperClaim .gasReceiverResult .qualifiedGasReceiverAnalogy
      .mainConclusion
      [originalPaper 113
        "retain the gas-receiver equilibrium analogy and its expected but unperformed kinetic-theory alternative"
        .reconstructedStep],

    paperClaim .planckCalculation .planckReplacementCalculation
      .intermediate
      [originalPaper 113
        "replace classical equipartition energy by the Planck oscillator mean energy"
        .reconstructedStep],
    paperClaim .equationsSevenAndEightFormula
      .printedEquationsSevenAndEightPlanckNoiseFormula .intermediate
      [originalPaper 113
        "equation (7) gives h nu/(exp(h nu/kT)-1); literal equation (8) has 4 R_nu h dnu in its numerator, while substitution of (7) supplies an additional nu; the two readouts are distinct"
        .reconstructedStep],
    paperClaim .planckResult .planckReplacementResult .mainConclusion
      [originalPaper 113
        "the replacement gives the qualified quantum formula without a zero-point term and without then-accessible experimental distinction"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateTemperatureSetup, premises := [],
      conclusion := .temperatureSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyFrequencyCalculation,
      premises := [],
      conclusion := .frequencyCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFrequencyResult,
      premises := [.temperatureSetup, .frequencyCalculation],
      conclusion := .frequencyResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePureResistance, premises := [],
      conclusion := .pureResistance, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateLinearDissipation, premises := [],
      conclusion := .linearDissipation, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateVoltageFluctuation, premises := [],
      conclusion := .voltageFluctuation, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateLineSetup, premises := [],
      conclusion := .lineSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyModeCalculation,
      premises := [],
      conclusion := .modeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyResistanceReadout,
      premises := [],
      conclusion := .resistanceReadout, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyNoiseReadout,
      premises := [],
      conclusion := .noiseReadout, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyClassicalCalculation,
      premises := [],
      conclusion := .classicalCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainEquationOneFormula,
      premises := [.frequencyResult, .lineSetup, .modeCalculation,
        .classicalCalculation],
      conclusion := .equationOneFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveClassicalResult,
      premises := [.pureResistance, .linearDissipation,
        .voltageFluctuation, .frequencyResult, .lineSetup,
        .modeCalculation, .resistanceReadout, .noiseReadout,
        .classicalCalculation, .equationOneFormula],
      conclusion := .classicalResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .realizeSharedResult,
      premises := [.pureResistance, .linearDissipation,
        .voltageFluctuation, .frequencyResult, .lineSetup,
        .modeCalculation, .resistanceReadout, .noiseReadout,
        .classicalCalculation],
      conclusion := .sharedResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateNetworkSetup, premises := [],
      conclusion := .networkSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyNetworkCalculation,
      premises := [],
      conclusion := .networkCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveNetworkResult,
      premises := [.classicalResult, .networkSetup, .networkCalculation],
      conclusion := .networkResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCarrierAssessment, premises := [],
      conclusion := .carrierAssessment, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveCarrierResult, premises := [.carrierAssessment],
      conclusion := .carrierResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateGasReceiverSetup, premises := [],
      conclusion := .gasReceiverSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyGasReceiverEquilibrium,
      premises := [],
      conclusion := .gasReceiverEquilibrium, inference := .computation,
      justification := .interpretiveInference },
    { id := .stateKineticTheoryAssessment,
      premises := [],
      conclusion := .kineticTheoryAssessment, inference := .introduce,
      justification := .authorExpectation },
    { id := .deriveGasReceiverResult,
      premises := [.gasReceiverSetup, .gasReceiverEquilibrium,
        .kineticTheoryAssessment],
      conclusion := .gasReceiverResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .supplyPlanckCalculation, premises := [],
      conclusion := .planckCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .retainEquationsSevenAndEightFormula,
      premises := [.classicalResult, .planckCalculation],
      conclusion := .equationsSevenAndEightFormula,
      inference := .computation, justification := .paperDerivation },
    { id := .derivePlanckResult,
      premises := [.classicalResult, .equationsSevenAndEightFormula,
        .planckCalculation],
      conclusion := .planckResult,
      inference := .logicalComposition,
      justification := .controlledApproximation }
  ]

def stepSources : StepId → List SourceRef
  | .stateTemperatureSetup =>
      [originalPaper 110 "state equal-temperature equilibrium exchange"]
  | .supplyFrequencyCalculation =>
      [originalPaper 110 "apply the nondissipative frequency-selective filter"]
  | .deriveFrequencyResult =>
      [originalPaper 110 "conclude frequency-local balance and universality"]
  | .statePureResistance =>
      [originalPaper 111 "select a pure resistance"]
  | .stateLinearDissipation =>
      [originalPaper 111 "interpret resistance as dissipation"]
  | .stateVoltageFluctuation =>
      [originalPaper 110 "identify fluctuating electromotive force"]
  | .stateLineSetup =>
      [originalPaper 111
        "construct and isolate the matched line for a selected frequency interval"]
  | .supplyModeCalculation =>
      [originalPaper 112 "count modes and assign equipartition energy"]
  | .supplyResistanceReadout =>
      [originalPaper 112 "read the dissipative resistance"]
  | .supplyNoiseReadout =>
      [originalPaper 112 "read one-sided positive-frequency mean-square voltage noise"]
  | .supplyClassicalCalculation =>
      [originalPaper 112 "derive equation (1)"]
  | .retainEquationOneFormula =>
      [originalPaper 112 "retain the printed equation (1) value equality"]
  | .deriveClassicalResult =>
      [originalPaper 112 "establish the classical voltage-noise law"]
  | .realizeSharedResult =>
      [originalPaper 112 "relate equilibrium noise to resistance"]
  | .stateNetworkSetup =>
      [originalPaper 112 "select a general equilibrium impedance network"]
  | .supplyNetworkCalculation =>
      [originalPaper 112 "perform power-balance and transfer-admittance calculation"]
  | .deriveNetworkResult =>
      [originalPaper 112 "state network voltage and current noise"]
  | .stateCarrierAssessment =>
      [originalPaper 112 "assess explicit microscopic dependence"]
  | .deriveCarrierResult =>
      [originalPaper 112 "retain only indirect dependence through resistance"]
  | .stateGasReceiverSetup =>
      [originalPaper 113
        "state the gas, piston, and ideal receiver analogy"]
  | .supplyGasReceiverEquilibrium =>
      [originalPaper 113
        "retain receiver electromotive force and statistical equilibrium"
        .reconstructedStep]
  | .stateKineticTheoryAssessment =>
      [originalPaper 113
        "retain the expected but less direct kinetic-theory calculation"]
  | .deriveGasReceiverResult =>
      [originalPaper 113
        "assemble the qualified gas-receiver analogy"
        .reconstructedStep]
  | .supplyPlanckCalculation =>
      [originalPaper 113 "replace equipartition by Planck mean energy"]
  | .retainEquationsSevenAndEightFormula =>
      [originalPaper 113
        "retain equation (7), literal equation (8), and the separately reconstructed substitution, without identifying the two voltage expressions"
        .reconstructedStep]
  | .derivePlanckResult =>
      [originalPaper 113 "state the qualified alternative formula"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def frequencyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .frequencyBalance,
    kind := .secondLawFrequencyBalance,
    dependsOn := [],
    steps := [.stateTemperatureSetup, .supplyFrequencyCalculation,
      .deriveFrequencyResult],
    outputs := [.frequencyResult] }

def classicalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .classicalVoltageNoise,
    kind := .transmissionLineModeCalculation,
    dependsOn := [.frequencyBalance],
    steps := [.statePureResistance, .stateLinearDissipation,
      .stateVoltageFluctuation, .stateLineSetup, .supplyModeCalculation,
      .supplyResistanceReadout, .supplyNoiseReadout,
      .supplyClassicalCalculation, .retainEquationOneFormula,
      .deriveClassicalResult,
      .realizeSharedResult],
    outputs := [.classicalResult, .sharedResult] }

def networkRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .generalImpedance,
    kind := .equilibriumNetworkExtension,
    dependsOn := [.classicalVoltageNoise],
    steps := [.stateNetworkSetup, .supplyNetworkCalculation,
      .deriveNetworkResult],
    outputs := [.networkResult] }

def carrierRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .carrierScope,
    kind := .microscopicCarrierQualification,
    dependsOn := [],
    steps := [.stateCarrierAssessment, .deriveCarrierResult],
    outputs := [.carrierResult] }

def gasReceiverRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .gasReceiverAnalogy,
    kind := .qualifiedKineticTheoryAnalogy,
    dependsOn := [],
    steps := [.stateGasReceiverSetup, .supplyGasReceiverEquilibrium,
      .stateKineticTheoryAssessment, .deriveGasReceiverResult],
    outputs := [.gasReceiverResult] }

def planckRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .planckReplacement,
    kind := .quantumEnergyReplacement,
    dependsOn := [.classicalVoltageNoise],
    steps := [.supplyPlanckCalculation, .retainEquationsSevenAndEightFormula,
      .derivePlanckResult],
    outputs := [.planckResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [frequencyRoute, classicalRoute, networkRoute, carrierRoute,
    gasReceiverRoute, planckRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Nyquist thermal agitation argument (1928)"
    sources :=
      [originalPaper 110 "complete original paper, pp. 110-113"]
    claims := claims
    steps := steps
    mainConclusion := .classicalResult }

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
    frequencyRoute.dependsOn = [] ∧
      classicalRoute.dependsOn = [.frequencyBalance] ∧
      networkRoute.dependsOn = [.classicalVoltageNoise] ∧
      carrierRoute.dependsOn = [] ∧
      gasReceiverRoute.dependsOn = [] ∧
      planckRoute.dependsOn = [.classicalVoltageNoise] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds frequencyRoute = [] ∧
      routedArgument.routeDependencyIds classicalRoute =
        [.frequencyBalance] ∧
      routedArgument.routeDependencyIds networkRoute =
        [.classicalVoltageNoise, .frequencyBalance] ∧
      routedArgument.routeDependencyIds carrierRoute = [] ∧
      routedArgument.routeDependencyIds gasReceiverRoute = [] ∧
      routedArgument.routeDependencyIds planckRoute =
        [.classicalVoltageNoise, .frequencyBalance] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    frequencyRoute.outputs = [.frequencyResult] ∧
      classicalRoute.outputs = [.classicalResult, .sharedResult] ∧
      networkRoute.outputs = [.networkResult] ∧
      carrierRoute.outputs = [.carrierResult] ∧
      gasReceiverRoute.outputs = [.gasReceiverResult] ∧
      planckRoute.outputs = [.planckResult] := by
  native_decide

-- These implication-shaped calculations and assessments are applied by
-- result steps; declaring them is not a consequence of their antecedents.
theorem calculation_and_assessment_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyFrequencyCalculation =
        some ([], .frequencyCalculation) ∧
      argument.stepRule? .supplyModeCalculation =
        some ([], .modeCalculation) ∧
      argument.stepRule? .supplyResistanceReadout =
        some ([], .resistanceReadout) ∧
      argument.stepRule? .supplyNoiseReadout =
        some ([], .noiseReadout) ∧
      argument.stepRule? .supplyClassicalCalculation =
        some ([], .classicalCalculation) ∧
      argument.stepRule? .supplyNetworkCalculation =
        some ([], .networkCalculation) ∧
      argument.stepRule? .supplyGasReceiverEquilibrium =
        some ([], .gasReceiverEquilibrium) ∧
      argument.stepRule? .stateKineticTheoryAssessment =
        some ([], .kineticTheoryAssessment) ∧
      argument.stepRule? .supplyPlanckCalculation =
        some ([], .planckCalculation) := by
  decide

theorem local_setup_and_scope_inputs_are_independent_hypotheses :
    argument.stepRule? .stateTemperatureSetup =
        some ([], .temperatureSetup) ∧
      argument.stepRule? .statePureResistance =
        some ([], .pureResistance) ∧
      argument.stepRule? .stateLinearDissipation =
        some ([], .linearDissipation) ∧
      argument.stepRule? .stateVoltageFluctuation =
        some ([], .voltageFluctuation) ∧
      argument.stepRule? .stateLineSetup =
        some ([], .lineSetup) ∧
      argument.stepRule? .stateNetworkSetup =
        some ([], .networkSetup) ∧
      argument.stepRule? .stateCarrierAssessment =
        some ([], .carrierAssessment) ∧
      argument.stepRule? .stateGasReceiverSetup =
        some ([], .gasReceiverSetup) := by
  decide

theorem printed_equation_one_step_applies_exact_calculation_inputs :
    argument.stepRule? .retainEquationOneFormula =
      some ([.frequencyResult, .lineSetup, .modeCalculation,
        .classicalCalculation], .equationOneFormula) := by
  decide

theorem printed_planck_equation_step_applies_exact_calculation_inputs :
    argument.stepRule? .retainEquationsSevenAndEightFormula =
      some ([.classicalResult, .planckCalculation],
        .equationsSevenAndEightFormula) := by
  decide

theorem central_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveFrequencyResult =
        some ([.temperatureSetup, .frequencyCalculation],
          .frequencyResult) ∧
      argument.stepRule? .deriveClassicalResult =
        some ([.pureResistance, .linearDissipation,
          .voltageFluctuation, .frequencyResult, .lineSetup,
          .modeCalculation, .resistanceReadout, .noiseReadout,
          .classicalCalculation, .equationOneFormula],
          .classicalResult) ∧
      argument.stepRule? .realizeSharedResult =
        some ([.pureResistance, .linearDissipation,
          .voltageFluctuation, .frequencyResult, .lineSetup,
          .modeCalculation, .resistanceReadout, .noiseReadout,
          .classicalCalculation], .sharedResult) := by
  decide

theorem downstream_results_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveNetworkResult =
        some ([.classicalResult, .networkSetup, .networkCalculation],
          .networkResult) ∧
      argument.stepRule? .deriveCarrierResult =
        some ([.carrierAssessment], .carrierResult) ∧
      argument.stepRule? .deriveGasReceiverResult =
        some ([.gasReceiverSetup, .gasReceiverEquilibrium,
          .kineticTheoryAssessment], .gasReceiverResult) ∧
      argument.stepRule? .derivePlanckResult =
        some ([.classicalResult, .equationsSevenAndEightFormula,
          .planckCalculation], .planckResult) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .deriveClassicalResult =
        some ([.pureResistance, .linearDissipation,
          .voltageFluctuation, .frequencyResult, .lineSetup,
          .modeCalculation, .resistanceReadout, .noiseReadout,
          .classicalCalculation, .equationOneFormula],
          .classicalResult) ∧
      argument.stepRule? .deriveNetworkResult =
        some ([.classicalResult, .networkSetup, .networkCalculation],
          .networkResult) ∧
      argument.stepRule? .derivePlanckResult =
        some ([.classicalResult, .equationsSevenAndEightFormula,
          .planckCalculation], .planckResult) := by
  decide

theorem planck_result_depends_on_printed_equations_seven_and_eight :
    argument.ClaimReliesOnStep
      .planckResult .retainEquationsSevenAndEightFormula := by
  decide

theorem planck_replacement_retains_controlled_status :
    argument.ClaimReliesOnJustification
      .planckResult .controlledApproximation := by
  decide

theorem carrier_scope_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .carrierResult .interpretiveInference := by
  decide

theorem gas_receiver_result_retains_interpretive_and_expectation_status :
    argument.ClaimReliesOnJustification
        .gasReceiverResult .interpretiveInference ∧
      argument.ClaimReliesOnJustification
        .gasReceiverResult .authorExpectation := by
  decide

end PhysicsLogic.Papers.Nyquist1928
