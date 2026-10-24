import PhysicsLogic.Papers.Bell1966
import PhysicsLogic.Papers.Bell1966.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Bell 1966

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bell1966

open PhysicsLogic.Logic

universe uState uObservable uContext uHidden

structure SemanticContext
    (State : Type uState) (Observable : Type uObservable)
    (Context : Type uContext) (HiddenState : Type uHidden) where
  framework : HiddenVariableFramework State Observable Context HiddenState
  contextualState : State

namespace SemanticContext

variable
  {State : Type uState} {Observable : Type uObservable}
  {Context : Type uContext} {HiddenState : Type uHidden}

def interpretAtom
    (context :
      SemanticContext State Observable Context HiddenState) :
    Atom → Prop
  | .spinHalfConstructionCalculation =>
      context.framework.SpinHalfConstructionCalculation
  | .spinHalfEquationsOneThroughThreeFormula =>
      context.framework.SelectedSpinHalfEquationsOneThroughThreeFormulaAt
  | .spinHalfDispersionFreeDecomposition =>
      context.framework.HasDispersionFreeDecompositionAt
        context.framework.selectedSpinState
  | .vonNeumannNoGoCalculation =>
      context.framework.VonNeumannNoGoCalculation
  | .vonNeumannConditionalConclusion =>
      ¬context.framework.UnrestrictedValueAdditivityAt
        context.framework.selectedSpinHiddenState
  | .spinHalfEscapeFromVonNeumann =>
      context.framework.HasDispersionFreeDecompositionAt
          context.framework.selectedSpinState ∧
        ¬context.framework.UnrestrictedValueAdditivityAt
          context.framework.selectedSpinHiddenState
  | .compatibleValueAdditivity =>
      context.framework.CompatibleValueAdditivityAt
        context.framework.selectedSpinHiddenState
  | .jauchPironNoGoCalculation =>
      context.framework.JauchPironNoGoCalculation
  | .arrangementIndependentMeetRuleRejected =>
      ¬context.framework.ArrangementIndependentMeetRuleAt
        context.framework.selectedSpinHiddenState
  | .referenceContextsAvailable =>
      context.framework.EveryObservableHasReferenceContext
  | .projectorConstraintsExtensional =>
      context.framework.ProjectorConstraintsAreExtensional
  | .gleasonObstructionCalculation =>
      context.framework.GleasonObstructionCalculation
  | .contextIndependentProjectorStateExcluded =>
      ¬∃ hiddenState,
        context.framework.SatisfiesProjectorConstraints hiddenState ∧
          context.framework.ContextIndependentAt hiddenState
  | .contextualProjectorDecomposition =>
      context.framework.ContextualProjectorDecompositionAt
        context.contextualState
  | .contextualAssignmentEscape =>
      context.framework.HasDispersionFreeDecompositionAt
          context.contextualState ∧
        ¬context.framework.toContextualityScenario.HasNoncontextualModel
  | .completeApparatusDispositionChangesValue =>
      ∃ hiddenState firstContext secondContext,
        context.framework.availableIn
            context.framework.selectedProjector firstContext ∧
          context.framework.availableIn
              context.framework.selectedProjector secondContext ∧
            context.framework.hiddenValue hiddenState
                context.framework.selectedProjector firstContext ≠
              context.framework.hiddenValue hiddenState
                context.framework.selectedProjector secondContext
  | .bohmCompletion =>
      context.framework.BohmCompletionAt
        context.framework.selectedBohmState
  | .bohmNonfactorableSetup =>
      context.framework.BohmNonfactorableSetup
  | .bohmTrajectoryCalculation =>
      context.framework.BohmTrajectoryCalculation
  | .bohmEquationsEightAndNineFormula =>
      context.framework.SelectedBohmEquationsEightAndNineFormulaAt
  | .bohmNonlocalModel =>
      context.framework.BohmCompletionAt
          context.framework.selectedBohmState ∧
        ¬context.framework.waveFunctionFactorizes
            context.framework.selectedBohmState ∧
          context.framework.distantArrangementAffectsLocalTrajectory
            context.framework.selectedBohmState
            context.framework.selectedLeftArrangement
            context.framework.selectedRightArrangement
  | .universalNonlocalityNotProved =>
      ¬context.framework.UniversalHiddenVariableNonlocality
  | .qualifiedLocalityConclusion =>
      context.framework.distantArrangementAffectsLocalTrajectory
          context.framework.selectedBohmState
          context.framework.selectedLeftArrangement
          context.framework.selectedRightArrangement ∧
        ¬context.framework.UniversalHiddenVariableNonlocality

def interpretFormula
    (context :
      SemanticContext State Observable Context HiddenState)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context :
      SemanticContext State Observable Context HiddenState) :
    List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context :
      SemanticContext State Observable Context HiddenState) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context :
      SemanticContext State Observable Context HiddenState)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context :
      SemanticContext State Observable Context HiddenState)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context :
      SemanticContext State Observable Context HiddenState)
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
    (context :
      SemanticContext State Observable Context HiddenState)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises →
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

private theorem certifyRoute
    (context :
      SemanticContext State Observable Context HiddenState)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound :
      argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputsAvailable :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio
        outputsAvailable

theorem spin_half_construction_route_is_semantically_realized
    (context :
      SemanticContext State Observable Context HiddenState)
    (calculation :
      context.framework.SpinHalfConstructionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinHalfConstruction := by
  have calculationClaim :=
    atomClaim context .spinCalculation
      .spinHalfConstructionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom spinRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplySpinCalculation, .retainSpinFormula,
        .deriveSpinDecomposition]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplySpinCalculation
        .spinCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainSpinFormula
        [.spinCalculation] .spinFormula (by decide)
      intro premises
      have calculationFromPremises := atomOfPremise context
        [.spinCalculation] premises .spinCalculation
          .spinHalfConstructionCalculation (by simp) (by rfl)
      exact atomClaim context .spinFormula
        .spinHalfEquationsOneThroughThreeFormula (by rfl)
        (context.framework
          |>.spin_half_construction_retains_equations_one_through_three
            calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveSpinDecomposition
        [.spinCalculation] .spinDecomposition (by decide)
      intro premises
      have calculationFromPremises := atomOfPremise context
        [.spinCalculation] premises .spinCalculation
          .spinHalfConstructionCalculation (by simp) (by rfl)
      exact atomClaim context .spinDecomposition
        .spinHalfDispersionFreeDecomposition (by rfl)
        (context.framework
          |>.spin_half_construction_supplies_dispersion_free_decomposition
            calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds spinRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .spinHalfConstruction spinRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem von_neumann_critique_route_is_semantically_realized
    (context :
      SemanticContext State Observable Context HiddenState)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds vonNeumannRoute))
    (noGo : context.framework.VonNeumannNoGoCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .vonNeumannCritique := by
  have noGoClaim :=
    atomClaim context .vonNeumannCalculation
      .vonNeumannNoGoCalculation (by rfl) noGo
  have stepsSound :
      argument.StepsSound context.interpretAtom
        vonNeumannRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyVonNeumannCalculation, .deriveVonNeumannConditional,
        .compareSpinConstructionWithVonNeumann]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyVonNeumannCalculation
        .vonNeumannCalculation (by decide) noGoClaim
    · apply certifyPremiseAwareStep context .deriveVonNeumannConditional
        [.spinCalculation, .vonNeumannCalculation]
          .vonNeumannConditional (by decide)
      intro premises
      have constructionFromPremises := atomOfPremise context
        [.spinCalculation, .vonNeumannCalculation]
          premises .spinCalculation .spinHalfConstructionCalculation
            (by simp) (by rfl)
      have noGoFromPremises := atomOfPremise context
        [.spinCalculation, .vonNeumannCalculation]
          premises .vonNeumannCalculation .vonNeumannNoGoCalculation
            (by simp) (by rfl)
      exact atomClaim context .vonNeumannConditional
        .vonNeumannConditionalConclusion (by rfl)
        (context.framework
          |>.von_neumann_conclusion_is_conditional_on_unrestricted_additivity
            noGoFromPremises constructionFromPremises.2.1)
    · apply certifyPremiseAwareStep context
        .compareSpinConstructionWithVonNeumann
        [.spinCalculation, .vonNeumannConditional]
          .vonNeumannEscape (by decide)
      intro premises
      have constructionFromPremises := atomOfPremise context
        [.spinCalculation, .vonNeumannConditional]
          premises .spinCalculation .spinHalfConstructionCalculation
            (by simp) (by rfl)
      have conditionalFromPremises := atomOfPremise context
        [.spinCalculation, .vonNeumannConditional]
          premises .vonNeumannConditional .vonNeumannConditionalConclusion
            (by simp) (by rfl)
      exact atomClaim context .vonNeumannEscape
        .spinHalfEscapeFromVonNeumann (by rfl)
        (context.framework
          |>.spin_half_decomposition_and_conditional_conclusion_establish_escape
            constructionFromPremises conditionalFromPremises)
  exact
    certifyRoute context .vonNeumannCritique vonNeumannRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem jauch_piron_critique_route_is_semantically_realized
    (context :
      SemanticContext State Observable Context HiddenState)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds jauchPironRoute))
    (compatibleAdditivity :
      context.framework.CompatibleValueAdditivityAt
        context.framework.selectedSpinHiddenState)
    (noGo : context.framework.JauchPironNoGoCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .jauchPironCritique := by
  have compatibleClaim :=
    atomClaim context .compatibleAdditivity
      .compatibleValueAdditivity (by rfl) compatibleAdditivity
  have noGoClaim :=
    atomClaim context .jauchPironCalculation
      .jauchPironNoGoCalculation (by rfl) noGo
  have stepsSound :
      argument.StepsSound context.interpretAtom
        jauchPironRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCompatibleAdditivity, .supplyJauchPironCalculation,
        .rejectArrangementIndependentMeetRule]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCompatibleAdditivity
        .compatibleAdditivity
          (by decide) compatibleClaim
    · exact certifyPremiseFreeStep context .supplyJauchPironCalculation
        .jauchPironCalculation (by decide) noGoClaim
    · apply certifyPremiseAwareStep context
        .rejectArrangementIndependentMeetRule
        [.spinCalculation, .compatibleAdditivity,
          .jauchPironCalculation]
          .meetRuleRejected (by decide)
      intro premises
      have constructionFromPremises := atomOfPremise context
        [.spinCalculation, .compatibleAdditivity,
          .jauchPironCalculation]
          premises .spinCalculation .spinHalfConstructionCalculation
            (by simp) (by rfl)
      have compatibleFromPremises := atomOfPremise context
        [.spinCalculation, .compatibleAdditivity,
          .jauchPironCalculation]
          premises .compatibleAdditivity .compatibleValueAdditivity
            (by simp) (by rfl)
      have noGoFromPremises := atomOfPremise context
        [.spinCalculation, .compatibleAdditivity,
          .jauchPironCalculation]
          premises .jauchPironCalculation .jauchPironNoGoCalculation
            (by simp) (by rfl)
      exact atomClaim context .meetRuleRejected
        .arrangementIndependentMeetRuleRejected (by rfl)
        (context.framework
          |>.jauch_piron_conclusion_requires_arrangement_independent_meet_rule
            noGoFromPremises constructionFromPremises.2.1
              compatibleFromPremises)
  exact
    certifyRoute context .jauchPironCritique jauchPironRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem gleason_obstruction_route_is_semantically_realized
    (context :
      SemanticContext State Observable Context HiddenState)
    (referenceAvailable :
      context.framework.EveryObservableHasReferenceContext)
    (extensional :
      context.framework.ProjectorConstraintsAreExtensional)
    (calculation :
      context.framework.GleasonObstructionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gleasonObstruction := by
  have referenceClaim :=
    atomClaim context .referenceAvailability
      .referenceContextsAvailable (by rfl) referenceAvailable
  have extensionalClaim :=
    atomClaim context .constraintExtensionality
      .projectorConstraintsExtensional (by rfl) extensional
  have calculationClaim :=
    atomClaim context .gleasonCalculation
      .gleasonObstructionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        gleasonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateReferenceAvailability, .stateConstraintExtensionality,
        .supplyGleasonCalculation,
        .excludeContextIndependentProjectorState]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateReferenceAvailability
        .referenceAvailability (by decide) referenceClaim
    · exact certifyPremiseFreeStep context .stateConstraintExtensionality
        .constraintExtensionality (by decide) extensionalClaim
    · exact certifyPremiseFreeStep context .supplyGleasonCalculation
        .gleasonCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .excludeContextIndependentProjectorState
        [.referenceAvailability, .constraintExtensionality,
          .gleasonCalculation]
          .noncontextualStateExcluded (by decide)
      intro premises
      have referenceFromPremises := atomOfPremise context
        [.referenceAvailability, .constraintExtensionality,
          .gleasonCalculation]
          premises .referenceAvailability .referenceContextsAvailable
            (by simp) (by rfl)
      have extensionalFromPremises := atomOfPremise context
        [.referenceAvailability, .constraintExtensionality,
          .gleasonCalculation]
          premises .constraintExtensionality .projectorConstraintsExtensional
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.referenceAvailability, .constraintExtensionality,
          .gleasonCalculation]
          premises .gleasonCalculation .gleasonObstructionCalculation
            (by simp) (by rfl)
      exact atomClaim context .noncontextualStateExcluded
        .contextIndependentProjectorStateExcluded (by rfl)
        (context.framework
          |>.gleason_obstruction_excludes_context_independent_projector_state
            referenceFromPremises extensionalFromPremises
              calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds gleasonRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .gleasonObstruction gleasonRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem contextual_escape_route_is_semantically_realized
    (context :
      SemanticContext State Observable Context HiddenState)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds contextualRoute))
    (construction :
      context.framework.ContextualProjectorDecompositionAt
        context.contextualState) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .contextualEscape := by
  have constructionClaim :=
    atomClaim context .contextualConstruction
      .contextualProjectorDecomposition (by rfl) construction
  have stepsSound :
      argument.StepsSound context.interpretAtom
        contextualRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyContextualConstruction, .deriveContextualEscape,
        .inferApparatusDependence]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyContextualConstruction
        .contextualConstruction
          (by decide) constructionClaim
    · apply certifyPremiseAwareStep context .deriveContextualEscape
        [.constraintExtensionality, .gleasonCalculation,
          .contextualConstruction]
          .contextualEscape (by decide)
      intro premises
      have extensionalFromPremises := atomOfPremise context
        [.constraintExtensionality, .gleasonCalculation,
          .contextualConstruction]
          premises .constraintExtensionality .projectorConstraintsExtensional
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.constraintExtensionality, .gleasonCalculation,
          .contextualConstruction]
          premises .gleasonCalculation .gleasonObstructionCalculation
            (by simp) (by rfl)
      have constructionFromPremises := atomOfPremise context
        [.constraintExtensionality, .gleasonCalculation,
          .contextualConstruction]
          premises .contextualConstruction .contextualProjectorDecomposition
            (by simp) (by rfl)
      exact atomClaim context .contextualEscape
        .contextualAssignmentEscape (by rfl)
        (context.framework
          |>.contextual_assignment_escapes_only_the_noncontextual_conclusion
            context.contextualState constructionFromPremises
              extensionalFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .inferApparatusDependence
        [.contextualConstruction] .apparatusDependence (by decide)
      intro premises
      have constructionFromPremises := atomOfPremise context
        [.contextualConstruction] premises .contextualConstruction
          .contextualProjectorDecomposition (by simp) (by rfl)
      obtain ⟨_, hiddenState, _, _, varies, _, _, _⟩ :=
        constructionFromPremises
      obtain ⟨firstContext, secondContext, firstAvailable,
        secondAvailable, unequal⟩ :=
          context.framework
            |>.complete_apparatus_disposition_can_change_assigned_value
              hiddenState varies
      exact atomClaim context .apparatusDependence
        .completeApparatusDispositionChangesValue (by rfl)
        ⟨hiddenState, firstContext, secondContext, firstAvailable,
          secondAvailable, unequal⟩
  exact
    certifyRoute context .contextualEscape contextualRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem bohm_locality_route_is_semantically_realized
    (context :
      SemanticContext State Observable Context HiddenState)
    (completion :
      context.framework.BohmCompletionAt
        context.framework.selectedBohmState)
    (setup : context.framework.BohmNonfactorableSetup)
    (calculation : context.framework.BohmTrajectoryCalculation)
    (noUniversalNonlocalityProof :
      ¬context.framework.UniversalHiddenVariableNonlocality) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .bohmLocality := by
  have completionClaim :=
    atomClaim context .bohmCompletion .bohmCompletion
      (by rfl) completion
  have setupClaim :=
    atomClaim context .bohmSetup .bohmNonfactorableSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .bohmCalculation .bohmTrajectoryCalculation
      (by rfl) calculation
  have qualificationClaim :=
    atomClaim context .universalQualification
      .universalNonlocalityNotProved
        (by rfl) noUniversalNonlocalityProof
  have stepsSound :
      argument.StepsSound context.interpretAtom bohmRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBohmCompletion, .stateBohmNonfactorableSetup,
        .supplyBohmTrajectoryCalculation, .retainBohmFormula,
        .deriveBohmNonlocality,
        .stateUniversalQualification,
        .retainQualifiedLocalityConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateBohmCompletion
        .bohmCompletion (by decide) completionClaim
    · exact certifyPremiseFreeStep context .stateBohmNonfactorableSetup
        .bohmSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyBohmTrajectoryCalculation
        .bohmCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainBohmFormula
        [.bohmCalculation] .bohmFormula (by decide)
      intro premises
      have calculationFromPremises := atomOfPremise context
        [.bohmCalculation] premises .bohmCalculation
          .bohmTrajectoryCalculation (by simp) (by rfl)
      exact atomClaim context .bohmFormula
        .bohmEquationsEightAndNineFormula (by rfl)
        (context.framework
          |>.bohm_trajectory_calculation_retains_equations_eight_and_nine
            calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveBohmNonlocality
        [.bohmCompletion, .bohmSetup, .bohmCalculation]
          .bohmNonlocality (by decide)
      intro premises
      have completionFromPremises := atomOfPremise context
        [.bohmCompletion, .bohmSetup, .bohmCalculation]
          premises .bohmCompletion .bohmCompletion (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.bohmCompletion, .bohmSetup, .bohmCalculation]
          premises .bohmSetup .bohmNonfactorableSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.bohmCompletion, .bohmSetup, .bohmCalculation]
          premises .bohmCalculation .bohmTrajectoryCalculation
            (by simp) (by rfl)
      exact atomClaim context .bohmNonlocality .bohmNonlocalModel
        (by rfl)
        (context.framework
          |>.bohm_nonfactorability_and_trajectory_calculation_give_nonlocal_model
            completionFromPremises setupFromPremises
              calculationFromPremises)
    · exact certifyPremiseFreeStep context .stateUniversalQualification
        .universalQualification (by decide) qualificationClaim
    · apply certifyPremiseAwareStep context
        .retainQualifiedLocalityConclusion
        [.bohmNonlocality, .universalQualification]
          .localityConclusion (by decide)
      intro premises
      have nonlocalFromPremises := atomOfPremise context
        [.bohmNonlocality, .universalQualification]
          premises .bohmNonlocality .bohmNonlocalModel
            (by simp) (by rfl)
      have qualificationFromPremises := atomOfPremise context
        [.bohmNonlocality, .universalQualification]
          premises .universalQualification .universalNonlocalityNotProved
            (by simp) (by rfl)
      exact atomClaim context .localityConclusion
        .qualifiedLocalityConclusion (by rfl)
        (context.framework
          |>.bohm_nonlocal_model_and_universal_qualification_establish_locality_conclusion
            nonlocalFromPremises qualificationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds bohmRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .bohmLocality bohmRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem all_routes_are_semantically_realizable
    (context :
      SemanticContext State Observable Context HiddenState)
    (spinCalculation :
      context.framework.SpinHalfConstructionCalculation)
    (vonNeumannCalculation :
      context.framework.VonNeumannNoGoCalculation)
    (compatibleAdditivity :
      context.framework.CompatibleValueAdditivityAt
        context.framework.selectedSpinHiddenState)
    (jauchPironCalculation :
      context.framework.JauchPironNoGoCalculation)
    (referenceAvailable :
      context.framework.EveryObservableHasReferenceContext)
    (extensional :
      context.framework.ProjectorConstraintsAreExtensional)
    (gleasonCalculation :
      context.framework.GleasonObstructionCalculation)
    (contextualConstruction :
      context.framework.ContextualProjectorDecompositionAt
        context.contextualState)
    (bohmCompletion :
      context.framework.BohmCompletionAt
        context.framework.selectedBohmState)
    (bohmSetup : context.framework.BohmNonfactorableSetup)
    (bohmCalculation : context.framework.BohmTrajectoryCalculation)
    (noUniversalNonlocalityProof :
      ¬context.framework.UniversalHiddenVariableNonlocality) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have spinCertificate :=
    spin_half_construction_route_is_semantically_realized
      context spinCalculation
  have vonNeumannDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds vonNeumannRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.spinHalfConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact spinCertificate
  have vonNeumannCertificate :=
    von_neumann_critique_route_is_semantically_realized
      context vonNeumannDependencies vonNeumannCalculation
  have jauchPironDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds jauchPironRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.spinHalfConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact spinCertificate
  have jauchPironCertificate :=
    jauch_piron_critique_route_is_semantically_realized
      context jauchPironDependencies compatibleAdditivity
        jauchPironCalculation
  have gleasonCertificate :=
    gleason_obstruction_route_is_semantically_realized
      context referenceAvailable extensional gleasonCalculation
  have contextualDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds contextualRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.gleasonObstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact gleasonCertificate
  have contextualCertificate :=
    contextual_escape_route_is_semantically_realized
      context contextualDependencies contextualConstruction
  have bohmCertificate :=
    bohm_locality_route_is_semantically_realized
      context bohmCompletion bohmSetup bohmCalculation
        noUniversalNonlocalityProof
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.spinHalfConstruction, .vonNeumannCritique, .jauchPironCritique,
      .gleasonObstruction, .contextualEscape, .bohmLocality]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact spinCertificate
  · exact vonNeumannCertificate
  · exact jauchPironCertificate
  · exact gleasonCertificate
  · exact contextualCertificate
  · exact bohmCertificate

theorem route_semantic_realization_is_exhaustive
    (context :
      SemanticContext State Observable Context HiddenState)
    (spinCalculation :
      context.framework.SpinHalfConstructionCalculation)
    (vonNeumannCalculation :
      context.framework.VonNeumannNoGoCalculation)
    (compatibleAdditivity :
      context.framework.CompatibleValueAdditivityAt
        context.framework.selectedSpinHiddenState)
    (jauchPironCalculation :
      context.framework.JauchPironNoGoCalculation)
    (referenceAvailable :
      context.framework.EveryObservableHasReferenceContext)
    (extensional :
      context.framework.ProjectorConstraintsAreExtensional)
    (gleasonCalculation :
      context.framework.GleasonObstructionCalculation)
    (contextualConstruction :
      context.framework.ContextualProjectorDecompositionAt
        context.contextualState)
    (bohmCompletion :
      context.framework.BohmCompletionAt
        context.framework.selectedBohmState)
    (bohmSetup : context.framework.BohmNonfactorableSetup)
    (bohmCalculation : context.framework.BohmTrajectoryCalculation)
    (noUniversalNonlocalityProof :
      ¬context.framework.UniversalHiddenVariableNonlocality) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context spinCalculation
    vonNeumannCalculation compatibleAdditivity jauchPironCalculation
      referenceAvailable extensional gleasonCalculation
        contextualConstruction bohmCompletion bohmSetup bohmCalculation
          noUniversalNonlocalityProof

end SemanticContext

end PhysicsLogic.Papers.Bell1966
