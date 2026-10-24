import PhysicsLogic.Logic.Route

/-!
# Zabusky-Kruskal 1965 Source Map

This auxiliary module records paper order, primary-source provenance, and
epistemic status. The KdV, soliton, numerical, recurrence, and thermalization
semantics remain in `PhysicsLogic.Papers.ZabuskyKruskal1965`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ZabuskyKruskal1965

open PhysicsLogic.Logic

inductive Atom where
  | physicalKdVSetup
  | printedKdVEvolutionEquation
  | isolatedSolitonSetup
  | isolatedSolitonCalculation
  | isolatedSolitonFormula
  | isolatedSolitonInterpretationBridge
  | isolatedSolitonResult
  | numericalProtocol
  | printedPeriodicCosineInitialCondition
  | numericalValidationCalculation
  | numericalReliabilityBridge
  | validatedNumericalRun
  | solitonFormationCalculation
  | solitonIdentificationBridge
  | solitonFormationResult
  | interactionCalculation
  | closeInteractionUnresolved
  | interactionResult
  | phaseFocusingCalculation
  | nearRecurrenceInterpretationBridge
  | positiveRecurrenceTime
  | nearRecurrenceResult
  | thermalizationInterpretation
  | thermalizationExpectation
  | scopeAssessment
  | qualifiedConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | physicalSetup
  | evolutionEquation
  | isolatedSetup
  | isolatedCalculation
  | isolatedFormula
  | isolatedInterpretation
  | isolatedResult
  | protocol
  | initialCondition
  | validation
  | reliability
  | validatedRun
  | formationCalculation
  | identificationBridge
  | formationResult
  | interactionCalculation
  | unresolvedInteraction
  | interactionResult
  | focusingCalculation
  | recurrenceBridge
  | positiveTime
  | recurrenceResult
  | thermalizationInterpretation
  | thermalizationExpectation
  | scopeAssessment
  | qualifiedConclusion
deriving DecidableEq, Repr

inductive StepId where
  | statePhysicalSetup
  | retainEvolutionEquation
  | stateIsolatedSetup
  | supplyIsolatedCalculation
  | deriveIsolatedFormula
  | stateIsolatedInterpretation
  | deriveIsolatedResult
  | stateNumericalProtocol
  | retainInitialCondition
  | supplyValidationCalculation
  | stateReliabilityBridge
  | establishValidatedRun
  | supplyFormationCalculation
  | stateIdentificationBridge
  | deriveFormationResult
  | supplyInteractionCalculation
  | retainUnresolvedInteraction
  | deriveInteractionResult
  | supplyFocusingCalculation
  | stateRecurrenceBridge
  | statePositiveTime
  | deriveRecurrenceResult
  | stateThermalizationInterpretation
  | deriveThermalizationExpectation
  | stateScopeAssessment
  | retainQualifiedConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | physicalAndIsolatedSoliton
  | validatedNumericalFormation
  | nonlinearInteraction
  | phaseFocusingRecurrence
  | thermalizationAndScope
deriving DecidableEq, Repr

inductive RouteKind where
  | asymptoticKdVAndIsolatedPulse
  | controlledNumericalPulseFormation
  | identityPreservingNonlinearInteraction
  | interpretedNearRecurrence
  | qualifiedLongTimeConclusion
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "N. J. Zabusky and M. D. Kruskal, Interaction of \"Solitons\" in a Collisionless Plasma and the Recurrence of Initial States, Physical Review Letters 15 (1965) 240-243"
    locator := "p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .physicalSetup .physicalKdVSetup .setupPremise
      [originalPaper 240
        "the KdV equation is selected as a periodic one-dimensional long-time asymptotic description for small finite-amplitude waves"],
    paperClaim .evolutionEquation .printedKdVEvolutionEquation .intermediate
      [originalPaper 240
        "Eq. (1) retains u_t + u u_x + delta^2 u_xxx = 0 with both nonlinear steepening and third-order dispersion"],
    paperClaim .isolatedSetup .isolatedSolitonSetup .setupPremise
      [originalPaper 240
        "a stationary moving-frame pulse asymptotically constant at infinity is selected"],
    paperClaim .isolatedCalculation .isolatedSolitonCalculation
      .intermediate
      [originalPaper 240
        "Eqs. (1)-(4) substitute the stationary moving-frame ansatz, obtain the reduced ordinary differential equation, and calculate the isolated sech-squared profile with nonzero u0-u-infinity background contrast, width parameter, and contrast-dependent velocity"],
    paperClaim .isolatedFormula .isolatedSolitonFormula .intermediate
      [originalPaper 240
        "Eqs. (2)-(4) retain the sech-squared profile, delta-dependent width, and background-plus-one-third-contrast speed values"],
    paperClaim .isolatedInterpretation
      .isolatedSolitonInterpretationBridge .intermediate
      [originalPaper 240
        "the calculated nonconstant localized permanent-form solution is interpreted as the isolated solitary-wave pulse"
        .reconstructedStep],
    paperClaim .isolatedResult .isolatedSolitonResult .intermediate
      [originalPaper 240
        "the isolated shape-preserving solitary pulse retains the stationary reduction, nonzero pulse-background contrast, selected amplitude and width, and separate width and velocity relations"],

    paperClaim .protocol .numericalProtocol .setupPremise
      [originalPaper 241
        "periodic cosine initial data with delta equal to 0.022 are evolved numerically"],
    paperClaim .initialCondition .printedPeriodicCosineInitialCondition
      .intermediate
      [originalPaper 241
        "Eq. (5) fixes u(x,0) = cos(pi x) and the selected evolution has normalized spatial period two"],
    paperClaim .validation .numericalValidationCalculation
      .intermediate
      [originalPaper 243
        "the difference scheme conserves momentum and stable runs conserve energy to five significant figures"],
    paperClaim .reliability .numericalReliabilityBridge .setupPremise
      [originalPaper 243
        "momentum and energy checks are interpreted as supporting the retained numerical profiles and trajectories"
        .reconstructedStep],
    paperClaim .validatedRun .validatedNumericalRun .evidence
      [originalPaper 241
        "the numerical evolution is retained for profile and trajectory analysis"
        .reconstructedStep],
    paperClaim .formationCalculation .solitonFormationCalculation
      .intermediate
      [originalPaper 240
        "steepening is arrested by dispersion and a train of almost steady solitary-wave pulses develops"],
    paperClaim .identificationBridge .solitonIdentificationBridge
      .setupPremise
      [originalPaper 241
        "observed and calculated widths and velocities agree very well for the first seven pulses"
        .reconstructedStep],
    paperClaim .formationResult .solitonFormationResult .mainConclusion
      [originalPaper 240
        "the dispersive oscillations form the numerically identified soliton train"],

    paperClaim .interactionCalculation .interactionCalculation
      .intermediate
      [originalPaper 240
        "overlapping pulses reappear virtually unaffected in size or shape and preserve identity"],
    paperClaim .unresolvedInteraction .closeInteractionUnresolved
      .setupPremise
      [originalPaper 242
        "the authors explicitly say it is not yet clear how to describe close interaction"],
    paperClaim .interactionResult .interactionResult .mainConclusion
      [originalPaper 242
        "the pulses interact nonlinearly, preserve identity outside overlap, and may exchange amplitudes while the overlap mechanism remains unresolved"],

    paperClaim .focusingCalculation .phaseFocusingCalculation
      .intermediate
      [originalPaper 241
        "measured trajectories define the recurrence time at which all solitons focus"],
    paperClaim .recurrenceBridge .nearRecurrenceInterpretationBridge
      .setupPremise
      [originalPaper 242
        "almost in-phase arrival and stable identity phenomenologically explain reconstruction of the initial state"
        .reconstructedStep],
    paperClaim .positiveTime .positiveRecurrenceTime .setupPremise
      [originalPaper 241
        "the recurrence time is a positive multiple of the breakdown time"],
    paperClaim .recurrenceResult .nearRecurrenceResult .mainConclusion
      [originalPaper 242
        "at the recurrence time the solitons almost reconstruct the initial waveform; this profile criterion is distinct from the trajectory observable used to calculate the focus"],

    paperClaim .thermalizationInterpretation
      .thermalizationInterpretation .setupPremise
      [originalPaper 242
        "remarkably stable soliton identity is used to assess long-time energy sharing"
        .reconstructedStep],
    paperClaim .thermalizationExpectation
      .thermalizationExpectation .mainConclusion
      [originalPaper 242
        "thermalization is expected only after extremely long times, if ever"],
    paperClaim .scopeAssessment .scopeAssessment .setupPremise
      [originalPaper 242
        "the second near recurrence is poorer and close interactions are not fully described"],
    paperClaim .qualifiedConclusion .qualifiedConclusion
      .mainConclusion
      [originalPaper 243
        "numerical details are deferred and the recurrence and thermalization claims retain their numerical and interpretive scope"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .statePhysicalSetup, premises := [],
      conclusion := .physicalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .retainEvolutionEquation, premises := [.physicalSetup],
      conclusion := .evolutionEquation, inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .stateIsolatedSetup, premises := [],
      conclusion := .isolatedSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyIsolatedCalculation, premises := [],
      conclusion := .isolatedCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveIsolatedFormula,
      premises := [.isolatedSetup, .isolatedCalculation, .evolutionEquation],
      conclusion := .isolatedFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .stateIsolatedInterpretation, premises := [],
      conclusion := .isolatedInterpretation,
      inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveIsolatedResult,
      premises := [.isolatedSetup, .isolatedCalculation,
        .evolutionEquation, .isolatedFormula, .isolatedInterpretation],
      conclusion := .isolatedResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateNumericalProtocol, premises := [],
      conclusion := .protocol, inference := .introduce,
      justification := .controlledApproximation },
    { id := .retainInitialCondition, premises := [.protocol],
      conclusion := .initialCondition, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyValidationCalculation, premises := [],
      conclusion := .validation, inference := .computation,
      justification := .controlledApproximation },
    { id := .stateReliabilityBridge, premises := [],
      conclusion := .reliability, inference := .introduce,
      justification := .interpretiveInference },
    { id := .establishValidatedRun,
      premises := [.protocol, .initialCondition, .validation, .reliability],
      conclusion := .validatedRun, inference := .evidentialSupport,
      justification := .controlledApproximation },
    { id := .supplyFormationCalculation, premises := [],
      conclusion := .formationCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .stateIdentificationBridge, premises := [],
      conclusion := .identificationBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveFormationResult,
      premises := [.isolatedResult, .validatedRun,
        .formationCalculation, .identificationBridge],
      conclusion := .formationResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyInteractionCalculation, premises := [],
      conclusion := .interactionCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .retainUnresolvedInteraction, premises := [],
      conclusion := .unresolvedInteraction, inference := .introduce,
      justification := .openObligation },
    { id := .deriveInteractionResult,
      premises := [.validatedRun, .formationResult,
        .interactionCalculation, .unresolvedInteraction],
      conclusion := .interactionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyFocusingCalculation, premises := [],
      conclusion := .focusingCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .stateRecurrenceBridge, premises := [],
      conclusion := .recurrenceBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .statePositiveTime, premises := [],
      conclusion := .positiveTime, inference := .introduce,
      justification := .paperDerivation },
    { id := .deriveRecurrenceResult,
      premises := [.validatedRun, .formationResult, .interactionResult,
        .focusingCalculation, .recurrenceBridge, .positiveTime],
      conclusion := .recurrenceResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateThermalizationInterpretation, premises := [],
      conclusion := .thermalizationInterpretation,
      inference := .introduce,
      justification := .authorExpectation },
    { id := .deriveThermalizationExpectation,
      premises := [.interactionResult, .recurrenceResult,
        .thermalizationInterpretation],
      conclusion := .thermalizationExpectation,
      inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .retainQualifiedConclusion,
      premises := [.formationResult, .interactionResult,
        .recurrenceResult, .thermalizationExpectation,
        .scopeAssessment],
      conclusion := .qualifiedConclusion,
      inference := .logicalComposition,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .statePhysicalSetup =>
      [originalPaper 240 "select the physical KdV regime"
        .reconstructedStep]
  | .retainEvolutionEquation =>
      [originalPaper 240
        "retain the literal nonlinear and third-derivative KdV evolution equation (1)"]
  | .stateIsolatedSetup =>
      [originalPaper 240 "select the stationary isolated-pulse problem"
        .reconstructedStep]
  | .supplyIsolatedCalculation =>
      [originalPaper 240 "calculate equations (2)-(4)"
        .reconstructedStep]
  | .deriveIsolatedFormula =>
      [originalPaper 240
        "project the equation-(2) profile and equation-(3)/(4) coefficients"
        .reconstructedStep]
  | .stateIsolatedInterpretation =>
      [originalPaper 240
        "interpret the permanent-form localized solution as the isolated solitary-wave pulse"
        .reconstructedStep]
  | .deriveIsolatedResult =>
      [originalPaper 240 "retain the isolated pulse relations"
        .reconstructedStep]
  | .stateNumericalProtocol =>
      [originalPaper 241 "state the periodic cosine numerical experiment"
        .reconstructedStep]
  | .retainInitialCondition =>
      [originalPaper 241
        "retain the equation-(5) cosine initial profile and period-two spatial evolution"]
  | .supplyValidationCalculation =>
      [originalPaper 243 "calculate momentum and energy behavior of the scheme"
        .reconstructedStep]
  | .stateReliabilityBridge =>
      [originalPaper 243 "interpret the momentum and energy checks"
        .reconstructedStep]
  | .establishValidatedRun =>
      [originalPaper 241 "retain profile and trajectory observables"
        .reconstructedStep]
  | .supplyFormationCalculation =>
      [originalPaper 240 "read the three temporal stages"
        .reconstructedStep]
  | .stateIdentificationBridge =>
      [originalPaper 241 "identify pulses through isolated-profile agreement"
        .reconstructedStep]
  | .deriveFormationResult =>
      [originalPaper 240 "compose formation and identification"
        .reconstructedStep]
  | .supplyInteractionCalculation =>
      [originalPaper 242 "read interacting trajectory and overlap behavior"
        .reconstructedStep]
  | .retainUnresolvedInteraction =>
      [originalPaper 242 "retain the explicit interaction-description caveat"
        .reconstructedStep]
  | .deriveInteractionResult =>
      [originalPaper 242 "compose observed identity and unresolved overlap"
        .reconstructedStep]
  | .supplyFocusingCalculation =>
      [originalPaper 241 "calculate common focus from measured trajectories"
        .reconstructedStep]
  | .stateRecurrenceBridge =>
      [originalPaper 242 "interpret phase focusing as near reconstruction"
        .reconstructedStep]
  | .statePositiveTime =>
      [originalPaper 241 "record the positive recurrence time"
        .reconstructedStep]
  | .deriveRecurrenceResult =>
      [originalPaper 242 "derive initial-waveform profile near recurrence"
        .reconstructedStep]
  | .stateThermalizationInterpretation =>
      [originalPaper 242 "state the stability-based long-time interpretation"
        .reconstructedStep]
  | .deriveThermalizationExpectation =>
      [originalPaper 242 "retain the extremely-long-time or never expectation"
        .reconstructedStep]
  | .stateScopeAssessment =>
      [originalPaper 242 "retain unresolved interaction and unequal recurrences"
        .reconstructedStep,
       originalPaper 243 "retain deferred numerical details"
        .reconstructedStep]
  | .retainQualifiedConclusion =>
      [originalPaper 242 "combine results without exact or asymptotic promotion"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def physicalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .physicalAndIsolatedSoliton,
    kind := .asymptoticKdVAndIsolatedPulse,
    dependsOn := [],
    steps := [.statePhysicalSetup, .retainEvolutionEquation, .stateIsolatedSetup,
      .supplyIsolatedCalculation, .deriveIsolatedFormula,
      .stateIsolatedInterpretation,
      .deriveIsolatedResult],
    outputs :=
      [.physicalSetup, .evolutionEquation, .isolatedFormula, .isolatedResult] }

def formationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .validatedNumericalFormation,
    kind := .controlledNumericalPulseFormation,
    dependsOn := [.physicalAndIsolatedSoliton],
    steps := [.stateNumericalProtocol, .retainInitialCondition,
      .supplyValidationCalculation,
      .stateReliabilityBridge, .establishValidatedRun,
      .supplyFormationCalculation, .stateIdentificationBridge,
      .deriveFormationResult],
    outputs := [.initialCondition, .validatedRun, .formationResult] }

def interactionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nonlinearInteraction,
    kind := .identityPreservingNonlinearInteraction,
    dependsOn := [.validatedNumericalFormation],
    steps := [.supplyInteractionCalculation,
      .retainUnresolvedInteraction, .deriveInteractionResult],
    outputs := [.interactionResult] }

def recurrenceRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .phaseFocusingRecurrence,
    kind := .interpretedNearRecurrence,
    dependsOn := [.nonlinearInteraction],
    steps := [.supplyFocusingCalculation, .stateRecurrenceBridge,
      .statePositiveTime, .deriveRecurrenceResult],
    outputs := [.recurrenceResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thermalizationAndScope,
    kind := .qualifiedLongTimeConclusion,
    dependsOn := [.phaseFocusingRecurrence],
    steps := [.stateThermalizationInterpretation,
      .deriveThermalizationExpectation, .stateScopeAssessment,
      .retainQualifiedConclusion],
    outputs := [.thermalizationExpectation, .qualifiedConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [physicalRoute, formationRoute, interactionRoute, recurrenceRoute,
    scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Zabusky-Kruskal soliton interaction and near recurrence",
    sources :=
      [originalPaper 240 "complete original article, pp. 240-243"],
    claims := claims,
    steps := steps,
    mainConclusion := .qualifiedConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by native_decide
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    physicalRoute.dependsOn = [] ∧
      formationRoute.dependsOn = [.physicalAndIsolatedSoliton] ∧
      interactionRoute.dependsOn = [.validatedNumericalFormation] ∧
      recurrenceRoute.dependsOn = [.nonlinearInteraction] ∧
      scopeRoute.dependsOn = [.phaseFocusingRecurrence] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds physicalRoute = [] ∧
      routedArgument.routeDependencyIds formationRoute =
        [.physicalAndIsolatedSoliton] ∧
      routedArgument.routeDependencyIds interactionRoute =
        [.validatedNumericalFormation, .physicalAndIsolatedSoliton] ∧
      routedArgument.routeDependencyIds recurrenceRoute =
        [.nonlinearInteraction, .validatedNumericalFormation,
          .physicalAndIsolatedSoliton] ∧
      routedArgument.routeDependencyIds scopeRoute =
        [.phaseFocusingRecurrence, .nonlinearInteraction,
          .validatedNumericalFormation, .physicalAndIsolatedSoliton] := by
  decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .statePhysicalSetup =
        some ([], .physicalSetup) ∧
      argument.stepRule? .stateIsolatedSetup =
        some ([], .isolatedSetup) ∧
      argument.stepRule? .supplyIsolatedCalculation =
        some ([], .isolatedCalculation) ∧
      argument.stepRule? .stateIsolatedInterpretation =
        some ([], .isolatedInterpretation) ∧
      argument.stepRule? .stateNumericalProtocol =
        some ([], .protocol) ∧
      argument.stepRule? .supplyValidationCalculation =
        some ([], .validation) ∧
      argument.stepRule? .stateReliabilityBridge =
        some ([], .reliability) := by
  decide

theorem middle_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyFormationCalculation =
        some ([], .formationCalculation) ∧
      argument.stepRule? .stateIdentificationBridge =
        some ([], .identificationBridge) ∧
      argument.stepRule? .supplyInteractionCalculation =
        some ([], .interactionCalculation) ∧
      argument.stepRule? .retainUnresolvedInteraction =
        some ([], .unresolvedInteraction) ∧
      argument.stepRule? .supplyFocusingCalculation =
        some ([], .focusingCalculation) ∧
      argument.stepRule? .stateRecurrenceBridge =
        some ([], .recurrenceBridge) ∧
      argument.stepRule? .statePositiveTime =
        some ([], .positiveTime) := by
  decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateThermalizationInterpretation =
        some ([], .thermalizationInterpretation) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .retainEvolutionEquation =
        some ([.physicalSetup], .evolutionEquation) ∧
      argument.stepRule? .deriveIsolatedFormula =
        some ([.isolatedSetup, .isolatedCalculation, .evolutionEquation],
          .isolatedFormula) ∧
      argument.stepRule? .deriveIsolatedResult =
        some ([.isolatedSetup, .isolatedCalculation,
          .evolutionEquation, .isolatedFormula, .isolatedInterpretation],
          .isolatedResult) ∧
      argument.stepRule? .retainInitialCondition =
        some ([.protocol], .initialCondition) ∧
      argument.stepRule? .establishValidatedRun =
        some ([.protocol, .initialCondition, .validation, .reliability],
          .validatedRun) ∧
      argument.stepRule? .deriveFormationResult =
        some ([.isolatedResult, .validatedRun, .formationCalculation,
          .identificationBridge], .formationResult) := by
  decide

/-- Neither the isolated-wave derivation nor the validated numerical run may
discard the original governing PDE or its selected initial profile. -/
theorem original_dynamics_and_initial_data_are_explicit_route_dependencies :
    argument.ClaimReliesOnStep
        .isolatedFormula .retainEvolutionEquation ∧
      argument.ClaimReliesOnStep
          .isolatedResult .retainEvolutionEquation ∧
        argument.ClaimReliesOnStep
            .validatedRun .retainInitialCondition ∧
          argument.ClaimReliesOnStep
            .formationResult .retainInitialCondition := by
  decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveInteractionResult =
        some ([.validatedRun, .formationResult, .interactionCalculation,
          .unresolvedInteraction], .interactionResult) ∧
      argument.stepRule? .deriveRecurrenceResult =
        some ([.validatedRun, .formationResult, .interactionResult,
          .focusingCalculation, .recurrenceBridge, .positiveTime],
          .recurrenceResult) ∧
      argument.stepRule? .deriveThermalizationExpectation =
        some ([.interactionResult, .recurrenceResult,
          .thermalizationInterpretation], .thermalizationExpectation) ∧
      argument.stepRule? .retainQualifiedConclusion =
        some ([.formationResult, .interactionResult, .recurrenceResult,
          .thermalizationExpectation, .scopeAssessment],
          .qualifiedConclusion) := by
  decide

theorem formation_result_retains_controlled_numerical_status :
    argument.ClaimReliesOnJustification
      .formationResult .controlledApproximation := by decide

theorem isolated_result_retains_interpretive_bridge :
    argument.ClaimReliesOnJustification
      .isolatedResult .interpretiveInference := by decide

theorem interaction_result_retains_open_overlap_obligation :
    argument.ClaimReliesOnJustification
      .interactionResult .openObligation := by decide

theorem recurrence_result_retains_interpretive_bridge :
    argument.ClaimReliesOnJustification
      .recurrenceResult .interpretiveInference := by decide

theorem thermalization_claim_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .thermalizationExpectation .authorExpectation := by decide

theorem qualified_conclusion_retains_open_scope :
    argument.ClaimReliesOnJustification
      .qualifiedConclusion .openObligation := by decide

end PhysicsLogic.Papers.ZabuskyKruskal1965
