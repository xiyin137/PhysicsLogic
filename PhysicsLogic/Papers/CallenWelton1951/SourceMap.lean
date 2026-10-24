import PhysicsLogic.Logic.Route

/-!
# Callen-Welton 1951 Source Map

This auxiliary module records provenance, paper order, and epistemic status
for *Irreversibility and Generalized Noise*. Proposition-valued physics
remains in `PhysicsLogic.Papers.CallenWelton1951`.

The sections II-III predecessors now supply the common canonical response
and commutator-velocity readouts. The section IV comparison derives the
quantum relation and finite integral; it does not assume that output. Its
classical clause is a quantified error estimate, and the original angular
frequency measure is retained independently of finite spectral controls.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CallenWelton1951

open PhysicsLogic.Logic

inductive Atom where
  | dissipationSetup
  | perturbativeDissipationCalculation
  | establishedDissipation
  | equilibriumFluctuationSetup
  | equilibriumFluctuationCalculation
  | establishedEquilibriumFluctuation
  | generalizedRelationCalculation
  | establishedGeneralizedRelation
  | generalizedNyquistFormulaPackage
  | sharedNoiseDissipation
  | brownianSetup
  | brownianCalculation
  | brownianResult
  | vacuumRadiationSetup
  | vacuumRadiationCalculation
  | vacuumRadiationResult
  | acousticSetup
  | acousticCalculation
  | acousticResult
  | coherentSource
  | sourceDissipativeCoupling
  | coherenceInterpretationCalculation
  | futureTheoryAssessment
  | interpretationAndScopeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | dissipationSetup
  | dissipationCalculation
  | dissipationResult
  | fluctuationSetup
  | fluctuationCalculation
  | fluctuationResult
  | relationCalculation
  | relationResult
  | relationFormula
  | sharedResult
  | brownianSetup
  | brownianCalculation
  | brownianResult
  | vacuumSetup
  | vacuumCalculation
  | vacuumResult
  | acousticSetup
  | acousticCalculation
  | acousticResult
  | coherentSource
  | coupling
  | interpretationCalculation
  | futureAssessment
  | interpretationResult
deriving DecidableEq, Repr

inductive StepId where
  | stateDissipationSetup
  | supplyDissipationCalculation
  | deriveDissipationResult
  | stateFluctuationSetup
  | supplyFluctuationCalculation
  | deriveFluctuationResult
  | supplyRelationCalculation
  | deriveRelationResult
  | retainRelationFormulaPackage
  | realizeSharedResult
  | stateBrownianSetup
  | supplyBrownianCalculation
  | deriveBrownianResult
  | stateVacuumSetup
  | supplyVacuumCalculation
  | deriveVacuumResult
  | stateAcousticSetup
  | supplyAcousticCalculation
  | deriveAcousticResult
  | stateCoherentSource
  | stateCoupling
  | supplyInterpretationCalculation
  | stateFutureAssessment
  | deriveInterpretationResult
deriving DecidableEq, Repr

inductive RouteId where
  | perturbativeDissipation
  | equilibriumFluctuation
  | generalizedNoiseDissipation
  | brownianMotion
  | vacuumRadiation
  | acousticPressure
  | interpretationScope
deriving DecidableEq, Repr

inductive RouteKind where
  | quantumTransitionDissipation
  | zeroForceEquilibriumFluctuation
  | generalizedQuantumNyquistRelation
  | viscousDragSpecialization
  | dipoleRadiationSpecialization
  | acousticRadiationSpecialization
  | coherenceInterpretationAndFutureProgram
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "H. B. Callen and T. A. Welton, Irreversibility and Generalized Noise, Physical Review 83 (1951) 34-40"
    locator :=
      "Physical Review p. " ++ toString page ++ ": " ++ description
    relation := relation }

def pageRange
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "H. B. Callen and T. A. Welton, Irreversibility and Generalized Noise, Physical Review 83 (1951) 34-40"
    locator := "Physical Review " ++ pages ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .dissipationSetup .dissipationSetup .setupPremise
      [pageRange "pp. 34-35, Sec. II"
        "an intensive generalized force is conjugate to an extensive thermodynamic coordinate, and a small periodic perturbation at a selected frequency in the declared spectral sector acts on a dense-spectrum system through that force and response"],
    paperClaim .dissipationCalculation
      .perturbativeDissipationCalculation .intermediate
      [pageRange "pp. 35-36, eqs. (2.1)-(2.15)"
        "time-dependent perturbation theory and f(E+hbar omega)/f(E)=exp(-hbar omega/(kT)) give the dissipative transition difference C_minus=(1-exp(-hbar omega/(kT)))A and quadratic power"
        .reconstructedStep],
    paperClaim .dissipationResult .establishedDissipation
      .mainConclusion
      [originalPaper 35
        "a sufficiently small perturbation of a dense-spectrum system is linear dissipative and has a resistance equal to the real part of impedance"],

    paperClaim .fluctuationSetup .equilibriumFluctuationSetup
      .setupPremise
      [originalPaper 36
        "the same system is left in thermal equilibrium with no applied force"],
    paperClaim .fluctuationCalculation
      .equilibriumFluctuationCalculation .intermediate
      [originalPaper 36
        "equations (3.1)-(3.6) compute the independent positive transition sum C_plus=(1+exp(-hbar omega/(kT)))A and convert equilibrium response fluctuations through impedance to force noise"
        .reconstructedStep],
    paperClaim .fluctuationResult .establishedEquilibriumFluctuation
      .mainConclusion
      [originalPaper 36
        "a spontaneous generalized force fluctuation exists in equilibrium and has a represented positive-frequency mean-square spectral value"],

    paperClaim .relationCalculation .generalizedRelationCalculation
      .intermediate
      [pageRange "pp. 36-37, eqs. (4.1)-(4.11)"
        "compare C_plus/C_minus=(1+exp(-x))/(1-exp(-x)); S_F(omega)=(2/pi)R(omega)E(omega,T), E=hbar omega/2+hbar omega/(exp(hbar omega/(kT))-1), and E approximately kT only in its classical regime"
        .reconstructedStep],
    paperClaim .relationResult .establishedGeneralizedRelation
      .mainConclusion
      [originalPaper 37
        "equations (4.8)-(4.11) relate generalized force noise to resistance through the explicit oscillator factor hbar omega/2 plus the Planck occupation term, retain the high-temperature approximation to kT, and give the classical integral"],
    paperClaim .relationFormula .generalizedNyquistFormulaPackage
      .intermediate
      [originalPaper 37
        "retain equations (4.8)-(4.11) as the selected generalized-Nyquist source formula package"],
    paperClaim .sharedResult .sharedNoiseDissipation
      .mainConclusion
      [originalPaper 37
        "represented positive-frequency mean-square equilibrium force noise equals the paper-local quantum prediction from represented dissipation in each selected frequency sector while the printed generalized-Nyquist formula package remains attached"
        .normalizedStatement],

    paperClaim .brownianSetup .brownianSetup .setupPremise
      [originalPaper 37
        "a particle in a fluid has viscous drag with friction coefficient eta"],
    paperClaim .brownianCalculation .brownianCalculation .intermediate
      [originalPaper 37
        "equations (5.1)-(5.3) insert R=eta to give S_F^classical=(2/pi)eta kT and S_F^quantum(omega)=(2/pi)eta E(omega,T)"
        .reconstructedStep],
    paperClaim .brownianResult .brownianResult .mainConclusion
      [originalPaper 37
        "viscous drag implies fluctuating Brownian force, reducing classically at high temperature or low frequency but not giving white noise at high frequency"],

    paperClaim .vacuumSetup .vacuumRadiationSetup .setupPremise
      [originalPaper 38
        "an oscillating electric dipole radiates and therefore has radiation resistance"],
    paperClaim .vacuumCalculation .vacuumRadiationCalculation
      .intermediate
      [originalPaper 38
        "equations (6.6)-(6.9) give R_rad=2e^2 omega^2/(3c^3), u=3<E_x^2>/(4pi), and distinct positive zero-point and Planck energy-density terms"
        .reconstructedStep],
    paperClaim .vacuumResult .vacuumRadiationResult .mainConclusion
      [originalPaper 38
        "vacuum electric-field fluctuations yield an energy density containing an infinite zero-point term and the Planck radiation term"],

    paperClaim .acousticSetup .acousticSetup .setupPremise
      [originalPaper 38
        "an oscillating sphere radiates acoustic waves into a gas"],
    paperClaim .acousticCalculation .acousticCalculation .intermediate
      [pageRange "pp. 38-39, eqs. (7.1)-(7.19)"
        "equations (7.11), (7.17), and (7.18) give S_P,volume=rho E omega^2/(2 pi^2 c^3), S_P,wall=2 S_P,volume, the rigid-wall velocity node, and c^2=C_p/(rho C_v kappa_T)"
        .reconstructedStep],
    paperClaim .acousticResult .acousticResult .mainConclusion
      [originalPaper 39
        "wall pressure variance is twice volume pressure variance, with the factor attributed to velocity nodes at the rigid wall"],

    paperClaim .coherentSource .coherentSource .setupPremise
      [originalPaper 39
        "an initially isolated simple source system has internal energy, periodic motion, and internal coherence"],
    paperClaim .coupling .sourceDissipativeCoupling .setupPremise
      [originalPaper 39
        "the source supplies a periodic force and is then coupled to the dense-spectrum dissipative system used by the generalized relation"],
    paperClaim .interpretationCalculation
      .coherenceInterpretationCalculation .interpretation
      [pageRange "pp. 39-40, Sec. VIII"
        "distinct source and dissipative systems acquire positive coupling and fluctuation backreaction; source periodicity and coherence vanish while E_initial=E_thermal+E_transferred"
        .reconstructedStep],
    paperClaim .futureAssessment .futureTheoryAssessment .intermediate
      [originalPaper 40
        "a broader theory of linear irreversible processes is proposed for subsequent work, not completed here"],
    paperClaim .interpretationResult .interpretationAndScopeResult
      .interpretation
      [originalPaper 40
        "dissipation is interpreted as the macroscopic manifestation of fluctuation-induced loss of source coherence while the general irreversible theory remains future work"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateDissipationSetup, premises := [],
      conclusion := .dissipationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyDissipationCalculation,
      premises := [],
      conclusion := .dissipationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDissipationResult,
      premises := [.dissipationSetup, .dissipationCalculation],
      conclusion := .dissipationResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateFluctuationSetup,
      premises := [],
      conclusion := .fluctuationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyFluctuationCalculation,
      premises := [],
      conclusion := .fluctuationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFluctuationResult,
      premises := [.dissipationResult, .fluctuationSetup,
        .fluctuationCalculation],
      conclusion := .fluctuationResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyRelationCalculation,
      premises := [],
      conclusion := .relationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveRelationResult,
      premises := [.dissipationResult, .fluctuationResult,
        .relationCalculation],
      conclusion := .relationResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainRelationFormulaPackage,
      premises := [.relationResult],
      conclusion := .relationFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .realizeSharedResult,
      premises := [.relationResult],
      conclusion := .sharedResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateBrownianSetup, premises := [],
      conclusion := .brownianSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyBrownianCalculation,
      premises := [],
      conclusion := .brownianCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveBrownianResult,
      premises := [.relationResult, .brownianSetup, .brownianCalculation],
      conclusion := .brownianResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateVacuumSetup, premises := [],
      conclusion := .vacuumSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyVacuumCalculation,
      premises := [],
      conclusion := .vacuumCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveVacuumResult,
      premises := [.relationResult, .vacuumSetup, .vacuumCalculation],
      conclusion := .vacuumResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateAcousticSetup, premises := [],
      conclusion := .acousticSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyAcousticCalculation,
      premises := [],
      conclusion := .acousticCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveAcousticResult,
      premises := [.relationResult, .acousticSetup, .acousticCalculation],
      conclusion := .acousticResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateCoherentSource, premises := [],
      conclusion := .coherentSource, inference := .introduce,
      justification := .interpretiveInference },
    { id := .stateCoupling, premises := [],
      conclusion := .coupling, inference := .introduce,
      justification := .interpretiveInference },
    { id := .supplyInterpretationCalculation,
      premises := [],
      conclusion := .interpretationCalculation,
      inference := .interpretation,
      justification := .interpretiveInference },
    { id := .stateFutureAssessment, premises := [],
      conclusion := .futureAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .deriveInterpretationResult,
      premises := [.relationResult, .coherentSource, .coupling,
        .interpretationCalculation, .futureAssessment],
      conclusion := .interpretationResult,
      inference := .interpretation,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateDissipationSetup =>
      [pageRange "pp. 34-35"
        "state the selected-frequency linear dissipative-system criteria"]
  | .supplyDissipationCalculation =>
      [pageRange "pp. 35-36" "perform equations (2.1)-(2.15)"]
  | .deriveDissipationResult =>
      [originalPaper 35 "identify quadratic power, impedance, and resistance"]
  | .stateFluctuationSetup =>
      [originalPaper 36 "remove the applied force and retain equilibrium"]
  | .supplyFluctuationCalculation =>
      [originalPaper 36 "perform equations (3.1)-(3.6)"]
  | .deriveFluctuationResult =>
      [originalPaper 36 "identify spontaneous generalized-force noise"]
  | .supplyRelationCalculation =>
      [pageRange "pp. 36-37"
        "compare the two spectral constructions and retain equations (4.8)-(4.11)"]
  | .deriveRelationResult =>
      [originalPaper 37
        "derive the generalized-Nyquist integral, oscillator factor, and classical limit in equations (4.8)-(4.11)"]
  | .retainRelationFormulaPackage =>
      [originalPaper 37 "retain equations (4.8)-(4.11)"]
  | .realizeSharedResult =>
      [originalPaper 37 "state the quantitative equilibrium relation"]
  | .stateBrownianSetup =>
      [originalPaper 37 "state viscous drag and friction"]
  | .supplyBrownianCalculation =>
      [originalPaper 37 "insert friction into equation (4.8)"]
  | .deriveBrownianResult =>
      [originalPaper 37 "retain the high-frequency qualification"]
  | .stateVacuumSetup =>
      [originalPaper 38 "state dipole radiation"]
  | .supplyVacuumCalculation =>
      [originalPaper 38 "perform equations (6.1)-(6.9)"]
  | .deriveVacuumResult =>
      [originalPaper 38 "separate zero-point and Planck terms"]
  | .stateAcousticSetup =>
      [originalPaper 38 "state acoustic sphere radiation"]
  | .supplyAcousticCalculation =>
      [pageRange "pp. 38-39" "perform equations (7.1)-(7.19)"]
  | .deriveAcousticResult =>
      [originalPaper 39 "compare volume and wall pressure"]
  | .stateCoherentSource =>
      [originalPaper 39
        "state the initially isolated, internally energetic, periodic coherent source"]
  | .stateCoupling =>
      [originalPaper 39
        "let the periodic source force act on and then couple to the dissipative system"]
  | .supplyInterpretationCalculation =>
      [pageRange "pp. 39-40"
        "interpret dissipative-system fluctuations as the backreaction destroying source motion and coherence"]
  | .stateFutureAssessment =>
      [originalPaper 40 "reserve the general irreversible theory for later work"]
  | .deriveInterpretationResult =>
      [originalPaper 40 "state the interpretation with its scope"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def dissipationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .perturbativeDissipation,
    kind := .quantumTransitionDissipation,
    dependsOn := [],
    steps := [.stateDissipationSetup, .supplyDissipationCalculation,
      .deriveDissipationResult],
    outputs := [.dissipationResult] }

def fluctuationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .equilibriumFluctuation,
    kind := .zeroForceEquilibriumFluctuation,
    dependsOn := [.perturbativeDissipation],
    steps := [.stateFluctuationSetup, .supplyFluctuationCalculation,
      .deriveFluctuationResult],
    outputs := [.fluctuationResult] }

def relationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .generalizedNoiseDissipation,
    kind := .generalizedQuantumNyquistRelation,
    dependsOn := [.equilibriumFluctuation],
    steps := [.supplyRelationCalculation, .deriveRelationResult,
      .retainRelationFormulaPackage, .realizeSharedResult],
    outputs := [.relationFormula, .relationResult, .sharedResult] }

def brownianRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .brownianMotion,
    kind := .viscousDragSpecialization,
    dependsOn := [.generalizedNoiseDissipation],
    steps := [.stateBrownianSetup, .supplyBrownianCalculation,
      .deriveBrownianResult],
    outputs := [.brownianResult] }

def vacuumRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .vacuumRadiation,
    kind := .dipoleRadiationSpecialization,
    dependsOn := [.generalizedNoiseDissipation],
    steps := [.stateVacuumSetup, .supplyVacuumCalculation,
      .deriveVacuumResult],
    outputs := [.vacuumResult] }

def acousticRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .acousticPressure,
    kind := .acousticRadiationSpecialization,
    dependsOn := [.generalizedNoiseDissipation],
    steps := [.stateAcousticSetup, .supplyAcousticCalculation,
      .deriveAcousticResult],
    outputs := [.acousticResult] }

def interpretationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .interpretationScope,
    kind := .coherenceInterpretationAndFutureProgram,
    dependsOn := [.generalizedNoiseDissipation],
    steps := [.stateCoherentSource, .stateCoupling,
      .supplyInterpretationCalculation, .stateFutureAssessment,
      .deriveInterpretationResult],
    outputs := [.interpretationResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [dissipationRoute, fluctuationRoute, relationRoute, brownianRoute,
    vacuumRoute, acousticRoute, interpretationRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Callen-Welton generalized noise argument (1951)"
    sources :=
      [pageRange "pp. 34-40" "complete original paper"]
    claims := claims
    steps := steps
    mainConclusion := .relationResult }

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
    dissipationRoute.dependsOn = [] ∧
      fluctuationRoute.dependsOn = [.perturbativeDissipation] ∧
      relationRoute.dependsOn = [.equilibriumFluctuation] ∧
      brownianRoute.dependsOn = [.generalizedNoiseDissipation] ∧
      vacuumRoute.dependsOn = [.generalizedNoiseDissipation] ∧
      acousticRoute.dependsOn = [.generalizedNoiseDissipation] ∧
      interpretationRoute.dependsOn =
        [.generalizedNoiseDissipation] := by
  native_decide

-- These implication-shaped calculations are applied by result steps; their
-- declarations are not consequences of the antecedents they mention.
theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyDissipationCalculation =
        some ([], .dissipationCalculation) ∧
      argument.stepRule? .supplyFluctuationCalculation =
        some ([], .fluctuationCalculation) ∧
      argument.stepRule? .supplyRelationCalculation =
        some ([], .relationCalculation) ∧
      argument.stepRule? .supplyBrownianCalculation =
        some ([], .brownianCalculation) ∧
      argument.stepRule? .supplyVacuumCalculation =
        some ([], .vacuumCalculation) ∧
      argument.stepRule? .supplyAcousticCalculation =
        some ([], .acousticCalculation) ∧
      argument.stepRule? .supplyInterpretationCalculation =
        some ([], .interpretationCalculation) := by
  decide

theorem local_setup_and_scope_inputs_are_independent_hypotheses :
    argument.stepRule? .stateDissipationSetup =
        some ([], .dissipationSetup) ∧
      argument.stepRule? .stateFluctuationSetup =
        some ([], .fluctuationSetup) ∧
      argument.stepRule? .stateBrownianSetup =
        some ([], .brownianSetup) ∧
      argument.stepRule? .stateVacuumSetup =
        some ([], .vacuumSetup) ∧
      argument.stepRule? .stateAcousticSetup =
        some ([], .acousticSetup) ∧
      argument.stepRule? .stateCoherentSource =
        some ([], .coherentSource) ∧
      argument.stepRule? .stateCoupling =
        some ([], .coupling) ∧
      argument.stepRule? .stateFutureAssessment =
        some ([], .futureAssessment) := by
  decide

theorem central_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveDissipationResult =
        some ([.dissipationSetup, .dissipationCalculation],
          .dissipationResult) ∧
      argument.stepRule? .deriveFluctuationResult =
        some ([.dissipationResult, .fluctuationSetup,
          .fluctuationCalculation], .fluctuationResult) ∧
      argument.stepRule? .deriveRelationResult =
        some ([.dissipationResult, .fluctuationResult,
          .relationCalculation], .relationResult) ∧
      argument.stepRule? .realizeSharedResult =
        some ([.relationResult], .sharedResult) := by
  decide

theorem relation_route_exposes_selected_nyquist_formula_package :
    relationRoute.steps =
        [.supplyRelationCalculation, .deriveRelationResult,
          .retainRelationFormulaPackage, .realizeSharedResult] ∧
      relationRoute.outputs =
        [.relationFormula, .relationResult, .sharedResult] ∧
      argument.stepRule? .retainRelationFormulaPackage =
        some ([.relationResult], .relationFormula) := by
  decide

theorem application_and_interpretation_results_apply_selected_inputs :
    argument.stepRule? .deriveBrownianResult =
        some ([.relationResult, .brownianSetup, .brownianCalculation],
          .brownianResult) ∧
      argument.stepRule? .deriveVacuumResult =
        some ([.relationResult, .vacuumSetup, .vacuumCalculation],
          .vacuumResult) ∧
      argument.stepRule? .deriveAcousticResult =
        some ([.relationResult, .acousticSetup, .acousticCalculation],
          .acousticResult) ∧
      argument.stepRule? .deriveInterpretationResult =
        some ([.relationResult, .coherentSource, .coupling,
          .interpretationCalculation, .futureAssessment],
          .interpretationResult) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .fluctuationResult .deriveDissipationResult ∧
      argument.ClaimReliesOnStep
        .relationResult .deriveFluctuationResult ∧
      argument.ClaimReliesOnStep
        .relationFormula .deriveRelationResult ∧
      argument.ClaimReliesOnStep
        .sharedResult .deriveFluctuationResult ∧
      argument.ClaimReliesOnStep
        .brownianResult .deriveRelationResult ∧
      argument.ClaimReliesOnStep
        .vacuumResult .deriveRelationResult ∧
      argument.ClaimReliesOnStep
        .acousticResult .deriveRelationResult ∧
      argument.ClaimReliesOnStep
        .interpretationResult .deriveRelationResult := by
  decide

theorem brownian_route_retains_controlled_high_frequency_scope :
    argument.ClaimReliesOnJustification
      .brownianResult .controlledApproximation := by
  decide

theorem acoustic_route_retains_controlled_high_frequency_scope :
    argument.ClaimReliesOnJustification
      .acousticResult .controlledApproximation := by
  decide

theorem future_theory_retains_open_obligation_status :
    argument.ClaimReliesOnJustification
      .futureAssessment .openObligation := by
  decide

theorem interpretation_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .interpretationResult .interpretiveInference := by
  decide

end PhysicsLogic.Papers.CallenWelton1951
