import PhysicsLogic.Papers.ZabuskyKruskal1965
import PhysicsLogic.Papers.ZabuskyKruskal1965.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Zabusky-Kruskal 1965

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and every named route has a checked realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ZabuskyKruskal1965

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : ZKTypes) where
  framework : KdVFramework T

namespace SemanticContext

variable {T : ZKTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .physicalKdVSetup => context.framework.PhysicalKdVSetup
  | .printedKdVEvolutionEquation =>
      context.framework.EquationOneKdVEvolutionFormulaAt
  | .isolatedSolitonSetup => context.framework.IsolatedSolitonSetup
  | .isolatedSolitonCalculation =>
      context.framework.IsolatedSolitonCalculation
  | .isolatedSolitonFormula =>
      context.framework.EquationTwoThroughFourIsolatedPulseFormulaBundleAt
  | .isolatedSolitonInterpretationBridge =>
      context.framework.IsolatedSolitonInterpretationBridge
  | .isolatedSolitonResult =>
      context.framework.IsolatedSolitonResult
  | .numericalProtocol => context.framework.NumericalProtocol
  | .printedPeriodicCosineInitialCondition =>
      context.framework.EquationFivePeriodicCosineInitialConditionAt
  | .numericalValidationCalculation =>
      context.framework.NumericalValidationCalculation
  | .numericalReliabilityBridge =>
      context.framework.NumericalReliabilityBridge
  | .validatedNumericalRun =>
      context.framework.ValidatedNumericalRun
  | .solitonFormationCalculation =>
      context.framework.SolitonFormationCalculation
  | .solitonIdentificationBridge =>
      context.framework.SolitonIdentificationBridge
  | .solitonFormationResult =>
      context.framework.SolitonFormationResult
  | .interactionCalculation =>
      context.framework.InteractionCalculation
  | .closeInteractionUnresolved =>
      ¬context.framework.closeInteractionMechanismResolved
        context.framework.selectedRun
  | .interactionResult => context.framework.InteractionResult
  | .phaseFocusingCalculation =>
      context.framework.PhaseFocusingCalculation
  | .nearRecurrenceInterpretationBridge =>
      context.framework.NearRecurrenceInterpretationBridge
  | .positiveRecurrenceTime =>
      context.framework.positiveTime context.framework.recurrenceTime
  | .nearRecurrenceResult =>
      context.framework.NearRecurrenceResult
  | .thermalizationInterpretation =>
      context.framework.ThermalizationInterpretation
  | .thermalizationExpectation =>
      context.framework
        |>.thermalizationExpectedOnlyAfterExtremelyLongTimesOrNever
          context.framework.selectedRun
  | .scopeAssessment => context.framework.ScopeAssessment
  | .qualifiedConclusion => context.framework.QualifiedConclusion

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext T)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext T)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

private theorem certifyRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem physical_and_isolated_soliton_route_is_semantically_realized
    (context : SemanticContext T)
    (physical : context.framework.PhysicalKdVSetup)
    (isolatedSetup : context.framework.IsolatedSolitonSetup)
    (calculation : context.framework.IsolatedSolitonCalculation)
    (interpretation :
      context.framework.IsolatedSolitonInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .physicalAndIsolatedSoliton := by
  have physicalClaim :=
    atomClaim context .physicalSetup .physicalKdVSetup
      (by rfl) physical
  have setupClaim :=
    atomClaim context .isolatedSetup .isolatedSolitonSetup
      (by rfl) isolatedSetup
  have calculationClaim :=
    atomClaim context .isolatedCalculation
      .isolatedSolitonCalculation (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .isolatedInterpretation
      .isolatedSolitonInterpretationBridge
        (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        physicalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePhysicalSetup, .retainEvolutionEquation, .stateIsolatedSetup,
        .supplyIsolatedCalculation, .deriveIsolatedFormula,
        .stateIsolatedInterpretation,
        .deriveIsolatedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePhysicalSetup
        .physicalSetup (by decide) physicalClaim
    · apply certifyPremiseAwareStep context .retainEvolutionEquation
        [.physicalSetup] .evolutionEquation (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.physicalSetup] premises .physicalSetup .physicalKdVSetup
          (by simp) (by rfl)
      exact atomClaim context .evolutionEquation
        .printedKdVEvolutionEquation (by rfl)
        (context.framework
          |>.physical_kdv_setup_retains_printed_equation_one
            setupFromPremises)
    · exact certifyPremiseFreeStep context .stateIsolatedSetup
        .isolatedSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyIsolatedCalculation
        .isolatedCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveIsolatedFormula
        [.isolatedSetup, .isolatedCalculation, .evolutionEquation]
          .isolatedFormula
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.isolatedSetup, .isolatedCalculation, .evolutionEquation]
          premises .isolatedSetup .isolatedSolitonSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.isolatedSetup, .isolatedCalculation, .evolutionEquation]
          premises .isolatedCalculation .isolatedSolitonCalculation
            (by simp) (by rfl)
      have evolutionFromPremises := atomOfPremise context
        [.isolatedSetup, .isolatedCalculation, .evolutionEquation]
          premises .evolutionEquation .printedKdVEvolutionEquation
            (by simp) (by rfl)
      have originalDynamicsAndProfile :
          context.framework.EquationOneKdVEvolutionFormulaAt ∧
            context.framework.EquationTwoThroughFourIsolatedPulseFormulaBundleAt :=
        ⟨evolutionFromPremises,
          context.framework
            |>.isolated_soliton_calculation_retains_equations_two_through_four
              setupFromPremises calculationFromPremises⟩
      exact atomClaim context .isolatedFormula .isolatedSolitonFormula
        (by rfl) originalDynamicsAndProfile.2
    · exact certifyPremiseFreeStep context .stateIsolatedInterpretation
        .isolatedInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context .deriveIsolatedResult
        [.isolatedSetup, .isolatedCalculation,
          .evolutionEquation, .isolatedFormula, .isolatedInterpretation]
          .isolatedResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.isolatedSetup, .isolatedCalculation, .evolutionEquation,
          .isolatedFormula, .isolatedInterpretation]
          premises .isolatedSetup .isolatedSolitonSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.isolatedSetup, .isolatedCalculation, .evolutionEquation,
          .isolatedFormula, .isolatedInterpretation]
          premises .isolatedCalculation .isolatedSolitonCalculation
            (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.isolatedSetup, .isolatedCalculation, .evolutionEquation,
          .isolatedFormula, .isolatedInterpretation]
          premises .isolatedFormula .isolatedSolitonFormula
            (by simp) (by rfl)
      have interpretationFromPremises := atomOfPremise context
        [.isolatedSetup, .isolatedCalculation, .evolutionEquation,
          .isolatedFormula, .isolatedInterpretation]
          premises .isolatedInterpretation
            .isolatedSolitonInterpretationBridge (by simp) (by rfl)
      exact atomClaim context .isolatedResult .isolatedSolitonResult
        (by rfl)
        (context.framework
          |>.stationary_reduction_and_profile_calculations_fix_width_and_speed
            setupFromPremises calculationFromPremises
              interpretationFromPremises formulaFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds physicalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .physicalAndIsolatedSoliton physicalRoute
      (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem validated_numerical_formation_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds formationRoute))
    (protocol : context.framework.NumericalProtocol)
    (validation : context.framework.NumericalValidationCalculation)
    (reliability : context.framework.NumericalReliabilityBridge)
    (formationCalculation :
      context.framework.SolitonFormationCalculation)
    (identification :
      context.framework.SolitonIdentificationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .validatedNumericalFormation := by
  have protocolClaim :=
    atomClaim context .protocol .numericalProtocol
      (by rfl) protocol
  have validationClaim :=
    atomClaim context .validation .numericalValidationCalculation
      (by rfl) validation
  have reliabilityClaim :=
    atomClaim context .reliability .numericalReliabilityBridge
      (by rfl) reliability
  have formationCalculationClaim :=
    atomClaim context .formationCalculation
      .solitonFormationCalculation (by rfl) formationCalculation
  have identificationClaim :=
    atomClaim context .identificationBridge
      .solitonIdentificationBridge (by rfl) identification
  have stepsSound :
      argument.StepsSound context.interpretAtom
        formationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNumericalProtocol, .retainInitialCondition,
        .supplyValidationCalculation,
        .stateReliabilityBridge, .establishValidatedRun,
        .supplyFormationCalculation, .stateIdentificationBridge,
        .deriveFormationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNumericalProtocol
        .protocol (by decide) protocolClaim
    · apply certifyPremiseAwareStep context .retainInitialCondition
        [.protocol] .initialCondition (by decide)
      intro premises
      have protocolFromPremises := atomOfPremise context
        [.protocol] premises .protocol .numericalProtocol
          (by simp) (by rfl)
      exact atomClaim context .initialCondition
        .printedPeriodicCosineInitialCondition (by rfl)
        (context.framework
          |>.numerical_protocol_retains_printed_periodic_cosine_initial_data
            protocolFromPremises)
    · exact certifyPremiseFreeStep context .supplyValidationCalculation
        .validation (by decide) validationClaim
    · exact certifyPremiseFreeStep context .stateReliabilityBridge
        .reliability
          (by decide) reliabilityClaim
    · apply certifyPremiseAwareStep context .establishValidatedRun
        [.protocol, .initialCondition, .validation, .reliability]
          .validatedRun
          (by decide)
      intro premises
      have protocolFromPremises := atomOfPremise context
        [.protocol, .initialCondition, .validation, .reliability] premises
          .protocol .numericalProtocol (by simp) (by rfl)
      have initialConditionFromPremises := atomOfPremise context
        [.protocol, .initialCondition, .validation, .reliability] premises
          .initialCondition .printedPeriodicCosineInitialCondition
            (by simp) (by rfl)
      have validationFromPremises := atomOfPremise context
        [.protocol, .initialCondition, .validation, .reliability] premises
          .validation .numericalValidationCalculation (by simp) (by rfl)
      have reliabilityFromPremises := atomOfPremise context
        [.protocol, .initialCondition, .validation, .reliability] premises
          .reliability .numericalReliabilityBridge (by simp) (by rfl)
      have protocolRetainsInitialCondition :
          context.framework.NumericalProtocol ∧
            context.framework.EquationFivePeriodicCosineInitialConditionAt :=
        ⟨protocolFromPremises, initialConditionFromPremises⟩
      exact atomClaim context .validatedRun .validatedNumericalRun
        (by rfl)
        (context.framework
          |>.protocol_checks_and_bridge_establish_validated_kdv_run
            protocolRetainsInitialCondition.1 validationFromPremises
              reliabilityFromPremises)
    · exact certifyPremiseFreeStep context .supplyFormationCalculation
        .formationCalculation
          (by decide) formationCalculationClaim
    · exact certifyPremiseFreeStep context .stateIdentificationBridge
        .identificationBridge (by decide) identificationClaim
    · apply certifyPremiseAwareStep context .deriveFormationResult
        [.isolatedResult, .validatedRun, .formationCalculation,
          .identificationBridge] .formationResult
          (by decide)
      intro premises
      have isolatedFromPremises := atomOfPremise context
        [.isolatedResult, .validatedRun, .formationCalculation,
          .identificationBridge] premises
          .isolatedResult .isolatedSolitonResult (by simp) (by rfl)
      have validatedFromPremises := atomOfPremise context
        [.isolatedResult, .validatedRun, .formationCalculation,
          .identificationBridge] premises
          .validatedRun .validatedNumericalRun (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.isolatedResult, .validatedRun, .formationCalculation,
          .identificationBridge] premises
          .formationCalculation .solitonFormationCalculation
            (by simp) (by rfl)
      have identificationFromPremises := atomOfPremise context
        [.isolatedResult, .validatedRun, .formationCalculation,
          .identificationBridge] premises
          .identificationBridge .solitonIdentificationBridge
            (by simp) (by rfl)
      exact atomClaim context .formationResult .solitonFormationResult
        (by rfl)
        (context.framework
          |>.validated_evolution_and_isolated_profile_identify_the_soliton_train
            validatedFromPremises isolatedFromPremises
              calculationFromPremises identificationFromPremises)
  exact
    certifyRoute context .validatedNumericalFormation formationRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem nonlinear_interaction_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds interactionRoute))
    (calculation : context.framework.InteractionCalculation)
    (unresolved :
      ¬context.framework.closeInteractionMechanismResolved
        context.framework.selectedRun) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonlinearInteraction := by
  have calculationClaim :=
    atomClaim context .interactionCalculation
      .interactionCalculation (by rfl) calculation
  have unresolvedClaim :=
    atomClaim context .unresolvedInteraction
      .closeInteractionUnresolved (by rfl) unresolved
  have stepsSound :
      argument.StepsSound context.interpretAtom
        interactionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyInteractionCalculation, .retainUnresolvedInteraction,
        .deriveInteractionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyInteractionCalculation
        .interactionCalculation
          (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .retainUnresolvedInteraction
        .unresolvedInteraction
          (by decide) unresolvedClaim
    · apply certifyPremiseAwareStep context .deriveInteractionResult
        [.validatedRun, .formationResult, .interactionCalculation,
          .unresolvedInteraction] .interactionResult
          (by decide)
      intro premises
      have validatedFromPremises := atomOfPremise context
        [.validatedRun, .formationResult, .interactionCalculation,
          .unresolvedInteraction] premises
          .validatedRun .validatedNumericalRun (by simp) (by rfl)
      have formationFromPremises := atomOfPremise context
        [.validatedRun, .formationResult, .interactionCalculation,
          .unresolvedInteraction] premises
          .formationResult .solitonFormationResult (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.validatedRun, .formationResult, .interactionCalculation,
          .unresolvedInteraction] premises
          .interactionCalculation .interactionCalculation (by simp) (by rfl)
      have unresolvedFromPremises := atomOfPremise context
        [.validatedRun, .formationResult, .interactionCalculation,
          .unresolvedInteraction] premises
          .unresolvedInteraction .closeInteractionUnresolved
            (by simp) (by rfl)
      exact atomClaim context .interactionResult .interactionResult
        (by rfl)
        (context.framework
          |>.interacting_pulses_preserve_identity_with_unresolved_overlap_mechanism
            validatedFromPremises formationFromPremises
              calculationFromPremises unresolvedFromPremises)
  exact
    certifyRoute context .nonlinearInteraction interactionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem phase_focusing_recurrence_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds recurrenceRoute))
    (focusing : context.framework.PhaseFocusingCalculation)
    (interpretation :
      context.framework.NearRecurrenceInterpretationBridge)
    (positive :
      context.framework.positiveTime context.framework.recurrenceTime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .phaseFocusingRecurrence := by
  have focusingClaim :=
    atomClaim context .focusingCalculation
      .phaseFocusingCalculation (by rfl) focusing
  have bridgeClaim :=
    atomClaim context .recurrenceBridge
      .nearRecurrenceInterpretationBridge (by rfl) interpretation
  have positiveClaim :=
    atomClaim context .positiveTime .positiveRecurrenceTime
      (by rfl) positive
  have stepsSound :
      argument.StepsSound context.interpretAtom
        recurrenceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyFocusingCalculation, .stateRecurrenceBridge,
        .statePositiveTime, .deriveRecurrenceResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyFocusingCalculation
        .focusingCalculation (by decide) focusingClaim
    · exact certifyPremiseFreeStep context .stateRecurrenceBridge
        .recurrenceBridge (by decide) bridgeClaim
    · exact certifyPremiseFreeStep context .statePositiveTime
        .positiveTime
          (by decide) positiveClaim
    · apply certifyPremiseAwareStep context .deriveRecurrenceResult
        [.validatedRun, .formationResult, .interactionResult,
          .focusingCalculation, .recurrenceBridge, .positiveTime]
          .recurrenceResult (by decide)
      intro premises
      have validatedFromPremises := atomOfPremise context
        [.validatedRun, .formationResult, .interactionResult,
          .focusingCalculation, .recurrenceBridge, .positiveTime]
          premises .validatedRun .validatedNumericalRun
            (by simp) (by rfl)
      have formationFromPremises := atomOfPremise context
        [.validatedRun, .formationResult, .interactionResult,
          .focusingCalculation, .recurrenceBridge, .positiveTime]
          premises .formationResult .solitonFormationResult
            (by simp) (by rfl)
      have interactionFromPremises := atomOfPremise context
        [.validatedRun, .formationResult, .interactionResult,
          .focusingCalculation, .recurrenceBridge, .positiveTime]
          premises .interactionResult .interactionResult
            (by simp) (by rfl)
      have focusingFromPremises := atomOfPremise context
        [.validatedRun, .formationResult, .interactionResult,
          .focusingCalculation, .recurrenceBridge, .positiveTime]
          premises .focusingCalculation .phaseFocusingCalculation
            (by simp) (by rfl)
      have bridgeFromPremises := atomOfPremise context
        [.validatedRun, .formationResult, .interactionResult,
          .focusingCalculation, .recurrenceBridge, .positiveTime]
          premises .recurrenceBridge .nearRecurrenceInterpretationBridge
            (by simp) (by rfl)
      have positiveFromPremises := atomOfPremise context
        [.validatedRun, .formationResult, .interactionResult,
          .focusingCalculation, .recurrenceBridge, .positiveTime]
          premises .positiveTime .positiveRecurrenceTime
            (by simp) (by rfl)
      exact atomClaim context .recurrenceResult .nearRecurrenceResult
        (by rfl)
        (context.framework
          |>.phase_focusing_and_stable_identity_yield_profile_near_recurrence
            validatedFromPremises formationFromPremises
              interactionFromPremises focusingFromPremises
                bridgeFromPremises positiveFromPremises)
  exact
    certifyRoute context .phaseFocusingRecurrence recurrenceRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem thermalization_and_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute))
    (interpretation : context.framework.ThermalizationInterpretation)
    (scope : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermalizationAndScope := by
  have interpretationClaim :=
    atomClaim context .thermalizationInterpretation
      .thermalizationInterpretation (by rfl) interpretation
  have scopeClaim :=
    atomClaim context .scopeAssessment .scopeAssessment
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateThermalizationInterpretation,
        .deriveThermalizationExpectation, .stateScopeAssessment,
        .retainQualifiedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateThermalizationInterpretation .thermalizationInterpretation
          (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context
        .deriveThermalizationExpectation
        [.interactionResult, .recurrenceResult,
          .thermalizationInterpretation]
          .thermalizationExpectation (by decide)
      intro premises
      have interactionFromPremises := atomOfPremise context
        [.interactionResult, .recurrenceResult,
          .thermalizationInterpretation] premises
          .interactionResult .interactionResult (by simp) (by rfl)
      have recurrenceFromPremises := atomOfPremise context
        [.interactionResult, .recurrenceResult,
          .thermalizationInterpretation] premises
          .recurrenceResult .nearRecurrenceResult (by simp) (by rfl)
      have interpretationFromPremises := atomOfPremise context
        [.interactionResult, .recurrenceResult,
          .thermalizationInterpretation] premises
          .thermalizationInterpretation .thermalizationInterpretation
            (by simp) (by rfl)
      exact atomClaim context .thermalizationExpectation
        .thermalizationExpectation (by rfl)
        (context.framework
          |>.stable_solitons_and_recurrence_support_only_qualified_thermalization_expectation
            interactionFromPremises recurrenceFromPremises
              interpretationFromPremises)
    · exact certifyPremiseFreeStep context .stateScopeAssessment
        .scopeAssessment (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .retainQualifiedConclusion
        [.formationResult, .interactionResult, .recurrenceResult,
          .thermalizationExpectation, .scopeAssessment]
          .qualifiedConclusion (by decide)
      intro premises
      have formationFromPremises := atomOfPremise context
        [.formationResult, .interactionResult, .recurrenceResult,
          .thermalizationExpectation, .scopeAssessment] premises
          .formationResult .solitonFormationResult (by simp) (by rfl)
      have interactionFromPremises := atomOfPremise context
        [.formationResult, .interactionResult, .recurrenceResult,
          .thermalizationExpectation, .scopeAssessment] premises
          .interactionResult .interactionResult (by simp) (by rfl)
      have recurrenceFromPremises := atomOfPremise context
        [.formationResult, .interactionResult, .recurrenceResult,
          .thermalizationExpectation, .scopeAssessment] premises
          .recurrenceResult .nearRecurrenceResult (by simp) (by rfl)
      have expectationFromPremises := atomOfPremise context
        [.formationResult, .interactionResult, .recurrenceResult,
          .thermalizationExpectation, .scopeAssessment] premises
          .thermalizationExpectation .thermalizationExpectation
            (by simp) (by rfl)
      have scopeFromPremises := atomOfPremise context
        [.formationResult, .interactionResult, .recurrenceResult,
          .thermalizationExpectation, .scopeAssessment] premises
          .scopeAssessment .scopeAssessment (by simp) (by rfl)
      exact atomClaim context .qualifiedConclusion .qualifiedConclusion
        (by rfl)
        (context.framework
          |>.paper_conclusion_retains_numerical_interpretive_and_asymptotic_scope
            formationFromPremises interactionFromPremises
              recurrenceFromPremises expectationFromPremises
                scopeFromPremises)
  exact
    certifyRoute context .thermalizationAndScope scopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (physical : context.framework.PhysicalKdVSetup)
    (isolatedSetup : context.framework.IsolatedSolitonSetup)
    (isolatedCalculation : context.framework.IsolatedSolitonCalculation)
    (isolatedInterpretation :
      context.framework.IsolatedSolitonInterpretationBridge)
    (protocol : context.framework.NumericalProtocol)
    (validation : context.framework.NumericalValidationCalculation)
    (reliability : context.framework.NumericalReliabilityBridge)
    (formationCalculation : context.framework.SolitonFormationCalculation)
    (identification : context.framework.SolitonIdentificationBridge)
    (interactionCalculation : context.framework.InteractionCalculation)
    (unresolved :
      ¬context.framework.closeInteractionMechanismResolved
        context.framework.selectedRun)
    (focusing : context.framework.PhaseFocusingCalculation)
    (recurrenceInterpretation :
      context.framework.NearRecurrenceInterpretationBridge)
    (positive :
      context.framework.positiveTime context.framework.recurrenceTime)
    (thermalizationInterpretation :
      context.framework.ThermalizationInterpretation)
    (scope : context.framework.ScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have physicalCertificate :=
    physical_and_isolated_soliton_route_is_semantically_realized
      context physical isolatedSetup isolatedCalculation
        isolatedInterpretation
  have formationDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds formationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.physicalAndIsolatedSoliton]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact physicalCertificate
  have formationCertificate :=
    validated_numerical_formation_route_is_semantically_realized
      context formationDependencies protocol validation reliability
        formationCalculation identification
  have interactionDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds interactionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.validatedNumericalFormation, .physicalAndIsolatedSoliton]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact formationCertificate
    · exact physicalCertificate
  have interactionCertificate :=
    nonlinear_interaction_route_is_semantically_realized
      context interactionDependencies interactionCalculation unresolved
  have recurrenceDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds recurrenceRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.nonlinearInteraction, .validatedNumericalFormation,
          .physicalAndIsolatedSoliton]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact interactionCertificate
    · exact formationCertificate
    · exact physicalCertificate
  have recurrenceCertificate :=
    phase_focusing_recurrence_route_is_semantically_realized
      context recurrenceDependencies focusing recurrenceInterpretation positive
  have scopeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.phaseFocusingRecurrence, .nonlinearInteraction,
          .validatedNumericalFormation, .physicalAndIsolatedSoliton]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact recurrenceCertificate
    · exact interactionCertificate
    · exact formationCertificate
    · exact physicalCertificate
  have scopeCertificate :=
    thermalization_and_scope_route_is_semantically_realized
      context scopeDependencies thermalizationInterpretation scope
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.physicalAndIsolatedSoliton, .validatedNumericalFormation,
      .nonlinearInteraction, .phaseFocusingRecurrence,
      .thermalizationAndScope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl
  · exact physicalCertificate
  · exact formationCertificate
  · exact interactionCertificate
  · exact recurrenceCertificate
  · exact scopeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.ZabuskyKruskal1965
