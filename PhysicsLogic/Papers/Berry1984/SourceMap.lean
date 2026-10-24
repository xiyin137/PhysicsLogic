import PhysicsLogic.Logic.Route

/-!
# Berry 1984 Source Map

This auxiliary module records primary-source provenance, paper order, and
epistemic status for Berry's geometrical-phase argument. Physical semantics
live in `PhysicsLogic.Papers.Berry1984`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Berry1984

open PhysicsLogic.Logic

inductive Atom where
  | adiabaticSetup
  | adiabaticCalculation
  | interferenceBridge
  | adiabaticResult
  | curvatureSetup
  | curvatureCalculation
  | printedEquationsSixAndNinePhaseFormula
  | holonomyInterpretationBridge
  | curvatureResult
  | degeneracySetup
  | degeneracyCalculation
  | printedTwoLevelDegeneracyFormulaPackage
  | degeneracyResult
  | spinSetup
  | spinCalculation
  | printedSpinFormulaPackage
  | spinObservationBridge
  | spinResult
  | aharonovBohmSetup
  | aharonovBohmCalculation
  | printedTransportedBoxFluxFormulaPackage
  | aharonovBohmObservationBridge
  | aharonovBohmResult
  | scopeAssessment
  | scopedConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | adiabaticSetup
  | adiabaticCalculation
  | interferenceBridge
  | adiabaticResult
  | curvatureSetup
  | curvatureCalculation
  | phaseFormula
  | holonomyInterpretationBridge
  | curvatureResult
  | degeneracySetup
  | degeneracyCalculation
  | degeneracyFormula
  | degeneracyResult
  | spinSetup
  | spinCalculation
  | spinFormula
  | spinObservationBridge
  | spinResult
  | aharonovBohmSetup
  | aharonovBohmCalculation
  | aharonovBohmFormula
  | aharonovBohmObservationBridge
  | aharonovBohmResult
  | scopeAssessment
  | scopedConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateAdiabaticSetup
  | supplyAdiabaticCalculation
  | stateInterferenceBridge
  | deriveAdiabaticResult
  | stateCurvatureSetup
  | supplyCurvatureCalculation
  | retainPrintedPhaseFormula
  | stateHolonomyInterpretationBridge
  | deriveCurvatureResult
  | stateDegeneracySetup
  | supplyDegeneracyCalculation
  | retainPrintedDegeneracyFormula
  | deriveDegeneracyResult
  | stateSpinSetup
  | supplySpinCalculation
  | retainPrintedSpinFormula
  | stateSpinObservationBridge
  | deriveSpinResult
  | stateAharonovBohmSetup
  | supplyAharonovBohmCalculation
  | retainPrintedAharonovBohmFormula
  | stateAharonovBohmObservationBridge
  | deriveAharonovBohmResult
  | stateScopeAssessment
  | deriveScopedConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | adiabaticCycle
  | curvatureFlux
  | nearDegeneracy
  | spinningParticle
  | aharonovBohm
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | adiabaticEvolution
  | spectralCurvature
  | twoLevelReduction
  | magneticSpinApplication
  | fluxLineApplication
  | qualificationAndGenerality
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "M. V. Berry, Quantal phase factors accompanying adiabatic changes, Proceedings of the Royal Society A 392, 45-57 (1984)"
    locator := locator
    relation := relation }

def journalPage
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("journal " ++ pages ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .adiabaticSetup .adiabaticSetup .setupPremise
      [journalPage "pp. 45-46"
        "choose a discrete instantaneous eigenstate, a closed parameter circuit, and transport slow enough for the adiabatic approximation"],
    paperClaim .adiabaticCalculation .adiabaticCalculation .intermediate
      [journalPage "pp. 46-47, eqs. (1)-(6)"
        "substitute the adiabatic state into the time-dependent Schrodinger equation and separate dynamical and geometrical phases"
        .reconstructedStep],
    paperClaim .interferenceBridge .interferenceBridge .intermediate
      [journalPage "p. 45"
        "recombine the cycled system with an uncycled reference so that the circuit-dependent phase is observable"],
    paperClaim .adiabaticResult .adiabaticResult .mainConclusion
      [journalPage "pp. 45-47"
        "a slowly cycled eigenstate returns to its initial ray with an additional traversal-rate-independent geometrical phase"],

    paperClaim .curvatureSetup .curvatureSetup .setupPremise
      [journalPage "pp. 46-47"
        "choose differentiable local phases and a surface spanning the circuit away from spectral degeneracies"],
    paperClaim .curvatureCalculation .curvatureCalculation .intermediate
      [journalPage "pp. 47-48, eqs. (6)-(10), appendix A"
        "use Stokes's theorem and the differentiated eigenvalue equation to obtain the spectral curvature flux, and show that phase-related eigenvector representatives give one curvature value"
        .reconstructedStep],
    paperClaim .phaseFormula
      .printedEquationsSixAndNinePhaseFormula .intermediate
      [journalPage "p. 47, eqs. (6) and (9)"
        "the geometrical phase equals i times the connection line integral and minus the spectral-curvature surface integral"],
    paperClaim .holonomyInterpretationBridge
      .holonomyInterpretationBridge .intermediate
      [journalPage "p. 48"
        "report Barry Simon's interpretation of the phase as line-bundle holonomy and the two-form as curvature"],
    paperClaim .curvatureResult .curvatureResult .mainConclusion
      [journalPage "pp. 47-48"
        "the geometrical phase is a gauge-invariant curvature flux whose value is independent of the phase representative, with higher-dimensional two-form and line-bundle holonomy interpretations"],

    paperClaim .degeneracySetup .degeneracySetup .setupPremise
      [journalPage "pp. 48-50"
        "restrict near an isolated two-state degeneracy and separately consider a circuit of real symmetric Hamiltonians"],
    paperClaim .degeneracyCalculation .degeneracyCalculation .intermediate
      [journalPage "pp. 48-50, eqs. (11)-(19)"
        "supply the physical two-level reduction, canonical matrix and computed radius, actual branch eigenvalue and spectral-curvature readout conditions, and the separate solid-angle integration and real-circuit inputs"
        .reconstructedStep],
    paperClaim .degeneracyFormula
      .printedTwoLevelDegeneracyFormulaPackage .intermediate
      [journalPage "pp. 49-50, eqs. (12)-(13), (17)-(19)"
        "derive the selected energy and curvature values from actual operator readouts, then retain the separately supplied phase integration and real-circuit sign rule"
        .reconstructedStep],
    paperClaim .degeneracyResult .degeneracyResult .mainConclusion
      [journalPage "pp. 49-50"
        "generic Hermitian degeneracies have codimension three, the phase is half the subtended solid angle, and an encircling real circuit changes sign",
       journalPage "pp. 46-50, eqs. (2), (6), (10)-(19)"
        "reconstruct the selected canonical Hamiltonian and spectral projectors, differentiate its matrix entries to obtain the half-monopole curvature, and exhibit a normalized real-circle eigenframe and its periodic complex gauge; this is not a general-system adiabatic or global-eigenvector theorem"
        .reconstructedStep],

    paperClaim .spinSetup .spinSetup .setupPremise
      [journalPage "pp. 50-51, eqs. (20)-(23)"
        "place a spin projection eigenstate in a slowly varied magnetic field"],
    paperClaim .spinCalculation .spinCalculation .intermediate
      [journalPage "pp. 51-52, eqs. (22)-(27)"
        "evaluate spin matrix elements and identify a monopole of strength set by the spin projection"
        .reconstructedStep],
    paperClaim .spinFormula .printedSpinFormulaPackage .intermediate
      [journalPage "pp. 50-52, eqs. (21), (26)-(28)"
        "retain the spin energy, curvature coefficient, phase factor, and split-beam contrast as selected values"],
    paperClaim .spinObservationBridge .spinObservationBridge .intermediate
      [journalPage "p. 52, eq. (28)"
        "split the beam, equalize field magnitudes and propagation phase, and read the geometrical phase from fringe contrast"],
    paperClaim .spinResult .spinResult .mainConclusion
      [journalPage "pp. 51-52"
        "the phase is projection times solid angle; full turns distinguish integer from half-integer projections while other circuits also give bosonic sign changes"],

    paperClaim .aharonovBohmSetup .aharonovBohmSetup .setupPremise
      [journalPage "pp. 52-53, eqs. (30)-(32)"
        "confine charged particles to a box outside a flux line and transport the box around a once-threaded circuit"],
    paperClaim .aharonovBohmCalculation .aharonovBohmCalculation .intermediate
      [journalPage "pp. 53-54, eqs. (33)-(35)"
        "construct exact Dirac-phase eigenstates and evaluate the parameter-space connection"
        .reconstructedStep],
    paperClaim .aharonovBohmFormula
      .printedTransportedBoxFluxFormulaPackage .intermediate
      [journalPage "pp. 52-54, eqs. (30), (34)-(35)"
        "retain the flux circulation, connection coefficient, and charge-times-flux phase as selected values"],
    paperClaim .aharonovBohmObservationBridge
      .aharonovBohmObservationBridge .intermediate
      [journalPage "p. 54"
        "interfere particles from the transported and reference boxes"],
    paperClaim .aharonovBohmResult .aharonovBohmResult .mainConclusion
      [journalPage "pp. 53-54"
        "the phase equals charge times flux over hbar, is level-independent, needs no adiabatic approximation here, and follows from single-valued wavefunctions"],

    paperClaim .scopeAssessment .scopeAssessment .intermediate
      [journalPage "pp. 54-55"
        "retain the smooth-change suppression claim, isospectral examples, incomplete determination by degeneracies, wave-physics generality, and distinction from dynamical phase"],
    paperClaim .scopedConclusion .scopedConclusion .mainConclusion
      [journalPage "pp. 55-56"
        "collect the geometrical-phase result with its degeneracy, spin, Aharonov-Bohm, observability, and generality qualifications"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateAdiabaticSetup, premises := [],
      conclusion := .adiabaticSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyAdiabaticCalculation, premises := [],
      conclusion := .adiabaticCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .stateInterferenceBridge, premises := [],
      conclusion := .interferenceBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveAdiabaticResult,
      premises :=
        [.adiabaticSetup, .adiabaticCalculation, .interferenceBridge],
      conclusion := .adiabaticResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCurvatureSetup, premises := [],
      conclusion := .curvatureSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyCurvatureCalculation, premises := [],
      conclusion := .curvatureCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPrintedPhaseFormula,
      premises := [.adiabaticResult, .curvatureSetup,
        .curvatureCalculation],
      conclusion := .phaseFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateHolonomyInterpretationBridge, premises := [],
      conclusion := .holonomyInterpretationBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveCurvatureResult,
      premises :=
        [.adiabaticResult, .curvatureSetup, .curvatureCalculation,
          .phaseFormula, .holonomyInterpretationBridge],
      conclusion := .curvatureResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateDegeneracySetup, premises := [],
      conclusion := .degeneracySetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyDegeneracyCalculation, premises := [],
      conclusion := .degeneracyCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPrintedDegeneracyFormula,
      premises := [.curvatureResult, .degeneracySetup,
        .degeneracyCalculation],
      conclusion := .degeneracyFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveDegeneracyResult,
      premises := [.curvatureResult, .degeneracySetup,
        .degeneracyCalculation, .degeneracyFormula],
      conclusion := .degeneracyResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSpinSetup, premises := [],
      conclusion := .spinSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySpinCalculation, premises := [],
      conclusion := .spinCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPrintedSpinFormula,
      premises := [.curvatureResult, .spinSetup, .spinCalculation],
      conclusion := .spinFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateSpinObservationBridge, premises := [],
      conclusion := .spinObservationBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveSpinResult,
      premises := [.curvatureResult, .spinSetup, .spinCalculation,
        .spinFormula, .spinObservationBridge],
      conclusion := .spinResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateAharonovBohmSetup, premises := [],
      conclusion := .aharonovBohmSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyAharonovBohmCalculation, premises := [],
      conclusion := .aharonovBohmCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPrintedAharonovBohmFormula,
      premises := [.aharonovBohmSetup, .aharonovBohmCalculation],
      conclusion := .aharonovBohmFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateAharonovBohmObservationBridge, premises := [],
      conclusion := .aharonovBohmObservationBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveAharonovBohmResult,
      premises :=
        [.aharonovBohmSetup, .aharonovBohmCalculation,
          .aharonovBohmFormula, .aharonovBohmObservationBridge],
      conclusion := .aharonovBohmResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveScopedConclusion,
      premises :=
        [.adiabaticResult, .curvatureResult, .degeneracyResult,
          .spinResult, .aharonovBohmResult, .scopeAssessment],
      conclusion := .scopedConclusion, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId -> List SourceRef
  | .stateAdiabaticSetup =>
      [journalPage "pp. 45-46" "state the slow closed-cycle setup"]
  | .supplyAdiabaticCalculation =>
      [journalPage "pp. 46-47" "derive equations (3)-(6)"
        .reconstructedStep]
  | .stateInterferenceBridge =>
      [journalPage "p. 45" "state the interference observability bridge"]
  | .deriveAdiabaticResult =>
      [journalPage "pp. 45-47" "obtain the additional geometrical phase"]
  | .stateCurvatureSetup =>
      [journalPage "p. 47" "choose a spanning surface away from degeneracies"]
  | .supplyCurvatureCalculation =>
      [journalPage "pp. 47-48 and appendix A"
        "derive the gauge-invariant spectral curvature"
        .reconstructedStep]
  | .retainPrintedPhaseFormula =>
      [journalPage "p. 47, eqs. (6) and (9)"
        "retain the printed line-integral and curvature-flux phase equalities"]
  | .stateHolonomyInterpretationBridge =>
      [journalPage "p. 48"
        "record Simon's line-bundle holonomy interpretation"]
  | .deriveCurvatureResult =>
      [journalPage "p. 48" "interpret the phase as curvature flux and holonomy"]
  | .stateDegeneracySetup =>
      [journalPage "pp. 48-49" "select the isolated two-level regime"]
  | .supplyDegeneracyCalculation =>
      [journalPage "pp. 46-50, eqs. (2), (11)-(19)"
        "identify the selected eigenvalue equations and spectral-curvature readouts of the reduced Hamiltonian, with separate physical reduction and phase-integration inputs"
        .reconstructedStep]
  | .retainPrintedDegeneracyFormula =>
      [journalPage "pp. 49-50, eqs. (12)-(13), (17)-(19)"
        "derive equations (13) and (17) from trace-one spectral projectors and the actual energy-gap denominator; retain the separate equations (18)-(19) inputs"
        .reconstructedStep]
  | .deriveDegeneracyResult =>
      [journalPage "p. 50" "deduce the real-wavefunction sign rule"]
  | .stateSpinSetup =>
      [journalPage "pp. 50-51" "state the slowly varied spin-field setup"]
  | .supplySpinCalculation =>
      [journalPage "p. 51" "calculate equations (22)-(27)"
        .reconstructedStep]
  | .retainPrintedSpinFormula =>
      [journalPage "pp. 50-52, eqs. (21), (26)-(28)"
        "retain the selected spin value formula package"]
  | .stateSpinObservationBridge =>
      [journalPage "p. 52" "state the split-beam observation proposal"]
  | .deriveSpinResult =>
      [journalPage "pp. 51-52" "collect fermionic and bosonic predictions"]
  | .stateAharonovBohmSetup =>
      [journalPage "pp. 52-53" "state the transported-box flux-line setup"]
  | .supplyAharonovBohmCalculation =>
      [journalPage "pp. 53-54" "derive equations (33)-(35)"
        .reconstructedStep]
  | .retainPrintedAharonovBohmFormula =>
      [journalPage "pp. 52-54, eqs. (30), (34)-(35)"
        "retain the selected transported-box value formula package"]
  | .stateAharonovBohmObservationBridge =>
      [journalPage "p. 54" "state the two-box interference proposal"]
  | .deriveAharonovBohmResult =>
      [journalPage "p. 54" "obtain the Aharonov-Bohm phase geometrically"]
  | .stateScopeAssessment =>
      [journalPage "pp. 54-55" "retain qualifications and wider applicability"]
  | .deriveScopedConclusion =>
      [journalPage "pp. 55-56" "collect the scoped paper conclusion"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def adiabaticRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .adiabaticCycle, kind := .adiabaticEvolution,
    dependsOn := [],
    steps :=
      [.stateAdiabaticSetup, .supplyAdiabaticCalculation,
        .stateInterferenceBridge, .deriveAdiabaticResult],
    outputs :=
      [.adiabaticSetup, .adiabaticCalculation, .interferenceBridge,
        .adiabaticResult] }

def curvatureRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .curvatureFlux, kind := .spectralCurvature,
    dependsOn := [.adiabaticCycle],
    steps :=
      [.stateCurvatureSetup, .supplyCurvatureCalculation,
        .retainPrintedPhaseFormula, .stateHolonomyInterpretationBridge,
        .deriveCurvatureResult],
    outputs :=
      [.curvatureSetup, .curvatureCalculation,
        .phaseFormula, .holonomyInterpretationBridge, .curvatureResult] }

def degeneracyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nearDegeneracy, kind := .twoLevelReduction,
    dependsOn := [.curvatureFlux],
    steps :=
      [.stateDegeneracySetup, .supplyDegeneracyCalculation,
        .retainPrintedDegeneracyFormula, .deriveDegeneracyResult],
    outputs :=
      [.degeneracySetup, .degeneracyCalculation, .degeneracyFormula,
        .degeneracyResult] }

def spinRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .spinningParticle, kind := .magneticSpinApplication,
    dependsOn := [.curvatureFlux],
    steps :=
      [.stateSpinSetup, .supplySpinCalculation,
        .retainPrintedSpinFormula, .stateSpinObservationBridge,
        .deriveSpinResult],
    outputs :=
      [.spinSetup, .spinCalculation, .spinFormula,
        .spinObservationBridge, .spinResult] }

def aharonovBohmRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .aharonovBohm, kind := .fluxLineApplication,
    dependsOn := [],
    steps :=
      [.stateAharonovBohmSetup, .supplyAharonovBohmCalculation,
        .retainPrintedAharonovBohmFormula,
        .stateAharonovBohmObservationBridge, .deriveAharonovBohmResult],
    outputs :=
      [.aharonovBohmSetup, .aharonovBohmCalculation,
        .aharonovBohmFormula, .aharonovBohmObservationBridge,
        .aharonovBohmResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .qualificationAndGenerality,
    dependsOn :=
      [.nearDegeneracy, .spinningParticle, .aharonovBohm],
    steps := [.stateScopeAssessment, .deriveScopedConclusion],
    outputs := [.scopeAssessment, .scopedConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [adiabaticRoute, curvatureRoute, degeneracyRoute, spinRoute,
    aharonovBohmRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Berry geometrical-phase argument (1984)"
    sources :=
      [originalPaper "complete original article, journal pp. 45-57"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .scopedConclusion }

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
    adiabaticRoute.dependsOn = [] ∧
      curvatureRoute.dependsOn = [.adiabaticCycle] ∧
      degeneracyRoute.dependsOn = [.curvatureFlux] ∧
      spinRoute.dependsOn = [.curvatureFlux] ∧
      aharonovBohmRoute.dependsOn = [] ∧
      scopeRoute.dependsOn =
        [.nearDegeneracy, .spinningParticle, .aharonovBohm] := by
  decide

theorem local_setups_and_scope_are_independent_hypotheses :
    argument.stepRule? .stateAdiabaticSetup =
        some ([], .adiabaticSetup) ∧
      argument.stepRule? .stateCurvatureSetup =
        some ([], .curvatureSetup) ∧
      argument.stepRule? .stateDegeneracySetup =
        some ([], .degeneracySetup) ∧
      argument.stepRule? .stateSpinSetup =
        some ([], .spinSetup) ∧
      argument.stepRule? .stateAharonovBohmSetup =
        some ([], .aharonovBohmSetup) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  decide

theorem calculation_and_interpretation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyAdiabaticCalculation =
        some ([], .adiabaticCalculation) ∧
      argument.stepRule? .stateInterferenceBridge =
        some ([], .interferenceBridge) ∧
      argument.stepRule? .supplyCurvatureCalculation =
        some ([], .curvatureCalculation) ∧
      argument.stepRule? .stateHolonomyInterpretationBridge =
        some ([], .holonomyInterpretationBridge) ∧
      argument.stepRule? .supplyDegeneracyCalculation =
        some ([], .degeneracyCalculation) ∧
      argument.stepRule? .supplySpinCalculation =
        some ([], .spinCalculation) ∧
      argument.stepRule? .stateSpinObservationBridge =
        some ([], .spinObservationBridge) ∧
      argument.stepRule? .supplyAharonovBohmCalculation =
        some ([], .aharonovBohmCalculation) ∧
      argument.stepRule? .stateAharonovBohmObservationBridge =
        some ([], .aharonovBohmObservationBridge) := by
  decide

theorem printed_phase_formula_is_retained_from_exact_curvature_inputs :
    argument.stepRule? .retainPrintedPhaseFormula =
        some ([.adiabaticResult, .curvatureSetup,
          .curvatureCalculation], .phaseFormula) := by
  decide

theorem downstream_formula_packages_are_retained_from_exact_inputs :
    argument.stepRule? .retainPrintedDegeneracyFormula =
        some ([.curvatureResult, .degeneracySetup,
          .degeneracyCalculation], .degeneracyFormula) /\
      argument.stepRule? .retainPrintedSpinFormula =
        some ([.curvatureResult, .spinSetup,
          .spinCalculation], .spinFormula) /\
      argument.stepRule? .retainPrintedAharonovBohmFormula =
        some ([.aharonovBohmSetup, .aharonovBohmCalculation],
          .aharonovBohmFormula) := by
  decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveAdiabaticResult =
        some ([.adiabaticSetup, .adiabaticCalculation,
          .interferenceBridge], .adiabaticResult) ∧
      argument.stepRule? .deriveCurvatureResult =
        some ([.adiabaticResult, .curvatureSetup,
          .curvatureCalculation, .phaseFormula,
          .holonomyInterpretationBridge],
          .curvatureResult) ∧
      argument.stepRule? .deriveDegeneracyResult =
        some ([.curvatureResult, .degeneracySetup,
          .degeneracyCalculation, .degeneracyFormula],
          .degeneracyResult) ∧
      argument.stepRule? .deriveSpinResult =
        some ([.curvatureResult, .spinSetup, .spinCalculation,
          .spinFormula, .spinObservationBridge], .spinResult) ∧
      argument.stepRule? .deriveAharonovBohmResult =
        some ([.aharonovBohmSetup, .aharonovBohmCalculation,
          .aharonovBohmFormula, .aharonovBohmObservationBridge],
          .aharonovBohmResult) ∧
      argument.stepRule? .deriveScopedConclusion =
        some ([.adiabaticResult, .curvatureResult, .degeneracyResult,
          .spinResult, .aharonovBohmResult, .scopeAssessment],
          .scopedConclusion) := by
  decide

theorem adiabatic_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .adiabaticResult .controlledApproximation := by
  decide

theorem adiabatic_result_retains_interference_interpretation :
    argument.ClaimReliesOnJustification
      .adiabaticResult .interpretiveInference := by
  decide

theorem spin_result_retains_observation_bridge :
    argument.ClaimReliesOnJustification
      .spinResult .interpretiveInference := by
  decide

theorem curvature_result_retains_reported_holonomy_interpretation :
    argument.ClaimReliesOnJustification
      .curvatureResult .interpretiveInference := by
  decide

theorem curvature_descendants_depend_on_certified_predecessors :
    argument.ClaimReliesOnStep
        .curvatureResult .deriveAdiabaticResult /\
      argument.ClaimReliesOnStep
        .degeneracyResult .deriveCurvatureResult /\
      argument.ClaimReliesOnStep
        .spinResult .deriveCurvatureResult := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .curvatureResult .deriveAdiabaticResult /\
      argument.ClaimReliesOnStep
        .degeneracyResult .deriveCurvatureResult /\
      argument.ClaimReliesOnStep
        .spinResult .deriveCurvatureResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveAdiabaticResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveCurvatureResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveDegeneracyResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveSpinResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveAharonovBohmResult := by
  decide

theorem scope_assessment_is_local_to_the_qualification_stage :
    argument.stepRule? .stateScopeAssessment =
      some ([], .scopeAssessment) := by
  decide

theorem scoped_conclusion_depends_on_every_route_output :
    argument.ClaimReliesOnStep
        .scopedConclusion .deriveAdiabaticResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveCurvatureResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveDegeneracyResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveSpinResult /\
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveAharonovBohmResult := by
  decide

theorem scoped_conclusion_retains_interpretive_scope_assessment :
    argument.ClaimReliesOnJustification
      .scopedConclusion .interpretiveInference := by
  decide

end PhysicsLogic.Papers.Berry1984
