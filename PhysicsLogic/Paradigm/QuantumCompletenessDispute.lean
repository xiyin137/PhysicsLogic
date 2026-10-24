import PhysicsLogic.Philosophy.DescriptiveCompleteness

/-!
# Completeness and Experimental Arrangement

The EPR-style route first turns certainty and non-disturbance into
procedure-relative reality attributions. An explicit common-reality bridge is
required before descriptive completeness and a joint-representation
obstruction exclude completeness. An arrangement-contextual route instead
requires an actually meaningful quantity-arrangement pair and representation
of every quantity wherever it is meaningful in a specified experimental
arrangement.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.QuantumCompletenessDispute

open PhysicsLogic.Philosophy.DescriptiveCompleteness

universe
  uDescription uElement uProcedure uSituation uArrangement uRegime

/--
Reality attributions made under alternative procedures are kept distinct from
elements attributed to one procedure-independent physical situation.  This is
the distinction at issue between EPR's common-reality inference and Bohr's
arrangement-relative reply.
-/
structure AlternativeProcedureRealityContext
    (Element : Type uElement) (Procedure : Type uProcedure)
    (Situation : Type uSituation) (Regime : Type uRegime) where
  predictableWithCertainty :
    Procedure → Element → Situation → Regime → Prop
  leavesSituationUndisturbed :
    Procedure → Element → Situation → Regime → Prop
  attributedAsRealUnder :
    Procedure → Element → Situation → Regime → Prop
  physicallyAdmissibleIn : Element → Situation → Regime → Prop

variable
  {Element : Type uElement} {Procedure : Type uProcedure}
  {Situation : Type uSituation} {Regime : Type uRegime}

def AlternativeProcedureRealityContext.SufficientProcedureRelativeRealityCriterion
    (context :
      AlternativeProcedureRealityContext
        Element Procedure Situation Regime) : Prop :=
  ∀ procedure element situation regime,
    context.predictableWithCertainty
        procedure element situation regime →
      context.leavesSituationUndisturbed
          procedure element situation regime →
        context.attributedAsRealUnder
          procedure element situation regime

/--
Attributions obtained under either named alternative concern elements of one
procedure-independent physical situation.  The proposition is deliberately a
bridge, rather than a consequence of certainty or mechanical non-disturbance.
-/
def AlternativeProcedureRealityContext.CommonRealityAcrossAt
    (context :
      AlternativeProcedureRealityContext
        Element Procedure Situation Regime)
    (firstProcedure secondProcedure : Procedure)
    (situation : Situation) (regime : Regime) : Prop :=
  ∀ procedure element,
    (procedure = firstProcedure ∨ procedure = secondProcedure) →
      context.attributedAsRealUnder
          procedure element situation regime →
        context.physicallyAdmissibleIn element situation regime

def AlternativeProcedureRealityContext.MatchesCompletenessContextAt
    {Description : Type uDescription}
    (reality :
      AlternativeProcedureRealityContext
        Element Procedure Situation Regime)
    (completeness : CompletenessContext Description Element Regime)
    (situation : Situation) (regime : Regime) : Prop :=
  ∀ element,
    reality.physicallyAdmissibleIn element situation regime ↔
      completeness.physicallyAdmissible element regime

theorem alternative_predictions_are_jointly_admissible_in_common_reality
    (reality :
      AlternativeProcedureRealityContext
        Element Procedure Situation Regime)
    (firstProcedure secondProcedure : Procedure)
    (firstElement secondElement : Element)
    (situation : Situation) (regime : Regime)
    (criterion : reality.SufficientProcedureRelativeRealityCriterion)
    (commonReality :
      reality.CommonRealityAcrossAt
        firstProcedure secondProcedure situation regime)
    (firstCertain :
      reality.predictableWithCertainty
        firstProcedure firstElement situation regime)
    (firstUndisturbed :
      reality.leavesSituationUndisturbed
        firstProcedure firstElement situation regime)
    (secondCertain :
      reality.predictableWithCertainty
        secondProcedure secondElement situation regime)
    (secondUndisturbed :
      reality.leavesSituationUndisturbed
        secondProcedure secondElement situation regime) :
    reality.physicallyAdmissibleIn firstElement situation regime ∧
      reality.physicallyAdmissibleIn secondElement situation regime := by
  constructor
  · exact commonReality firstProcedure firstElement (Or.inl rfl)
      (criterion firstProcedure firstElement situation regime
        firstCertain firstUndisturbed)
  · exact commonReality secondProcedure secondElement (Or.inr rfl)
      (criterion secondProcedure secondElement situation regime
        secondCertain secondUndisturbed)

theorem procedure_relative_reality_and_common_reality_exclude_completeness
    {Description : Type uDescription}
    (reality :
      AlternativeProcedureRealityContext
        Element Procedure Situation Regime)
    (completeness : CompletenessContext Description Element Regime)
    (description : Description)
    (firstProcedure secondProcedure : Procedure)
    (firstElement secondElement : Element)
    (situation : Situation) (regime : Regime)
    (criterion : reality.SufficientProcedureRelativeRealityCriterion)
    (commonReality :
      reality.CommonRealityAcrossAt
        firstProcedure secondProcedure situation regime)
    (sameAdmissibility :
      reality.MatchesCompletenessContextAt
        completeness situation regime)
    (firstCertain :
      reality.predictableWithCertainty
        firstProcedure firstElement situation regime)
    (firstUndisturbed :
      reality.leavesSituationUndisturbed
        firstProcedure firstElement situation regime)
    (secondCertain :
      reality.predictableWithCertainty
        secondProcedure secondElement situation regime)
    (secondUndisturbed :
      reality.leavesSituationUndisturbed
        secondProcedure secondElement situation regime)
    (jointRepresentationExcluded :
      ¬(completeness.representedBy description firstElement regime ∧
        completeness.representedBy description secondElement regime)) :
    ¬completeness.CompleteAt description regime := by
  have admissible :=
    alternative_predictions_are_jointly_admissible_in_common_reality
      reality firstProcedure secondProcedure firstElement secondElement
        situation regime criterion commonReality firstCertain
          firstUndisturbed secondCertain secondUndisturbed
  intro complete
  apply jointRepresentationExcluded
  exact
    ⟨complete.2 firstElement
        ((sameAdmissibility firstElement).mp admissible.1),
      complete.2 secondElement
        ((sameAdmissibility secondElement).mp admissible.2)⟩

theorem arrangement_independent_reality_criterion_and_joint_obstruction_exclude_completeness
    {Description : Type uDescription} {Element : Type uElement}
    {Procedure : Type uProcedure} {Regime : Type uRegime}
    (reality : RealityCriterionContext Element Procedure Regime)
    (completeness : CompletenessContext Description Element Regime)
    (description : Description)
    (firstProcedure secondProcedure : Procedure)
    (firstElement secondElement : Element) (regime : Regime)
    (criterion : reality.SufficientRealityCriterion)
    (sameAdmissibility :
      reality.MatchesCompletenessContext completeness)
    (firstCertain :
      reality.predictableWithCertainty
        firstProcedure firstElement regime)
    (firstUndisturbed :
      reality.leavesUndisturbed firstProcedure firstElement regime)
    (secondCertain :
      reality.predictableWithCertainty
        secondProcedure secondElement regime)
    (secondUndisturbed :
      reality.leavesUndisturbed secondProcedure secondElement regime)
    (jointRepresentationExcluded :
      ¬(completeness.representedBy description firstElement regime ∧
        completeness.representedBy description secondElement regime)) :
    ¬completeness.CompleteAt description regime := by
  intro complete
  apply jointRepresentationExcluded
  constructor
  · exact
      certainty_without_disturbance_is_represented_through_both_bridges
        reality completeness description firstProcedure firstElement regime
        criterion sameAdmissibility complete firstCertain firstUndisturbed
  · exact
      certainty_without_disturbance_is_represented_through_both_bridges
        reality completeness description secondProcedure secondElement regime
        criterion sameAdmissibility complete secondCertain secondUndisturbed

structure ArrangementContext
    (Description : Type uDescription) (Element : Type uElement)
    (Arrangement : Type uArrangement) (Regime : Type uRegime) where
  meaningfulIn : Element → Arrangement → Regime → Prop
  representedIn :
    Description → Element → Arrangement → Regime → Prop
  predictionAvailableIn : Element → Arrangement → Regime → Prop
  mechanicallyDisturbsDistantSystem : Arrangement → Regime → Prop

variable
  {Description : Type uDescription} {Element : Type uElement}
  {Arrangement : Type uArrangement} {Regime : Type uRegime}

def ArrangementContext.MeaningfulScopeInhabitedAt
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (regime : Regime) : Prop :=
  ∃ element arrangement,
    context.meaningfulIn element arrangement regime

def ArrangementContext.CoversEveryMeaningfulElementAt
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (description : Description) (regime : Regime) : Prop :=
  ∀ element arrangement,
    context.meaningfulIn element arrangement regime →
      context.representedIn description element arrangement regime

/--
Substantive arrangement-relative completeness: at least one quantity is
meaningful in a selected arrangement, and the description represents every
quantity wherever it is meaningful. The coverage law alone may hold
vacuously when no quantity is meaningful in any arrangement.
-/
def ArrangementContext.ContextuallyCompleteAt
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (description : Description) (regime : Regime) : Prop :=
  context.MeaningfulScopeInhabitedAt regime ∧
    context.CoversEveryMeaningfulElementAt description regime

theorem contextual_completeness_has_meaningful_element
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (description : Description) (regime : Regime)
    (complete : context.ContextuallyCompleteAt description regime) :
    ∃ element arrangement,
      context.meaningfulIn element arrangement regime :=
  complete.1

theorem contextual_completeness_covers_every_meaningful_element
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (description : Description) (regime : Regime)
    (complete : context.ContextuallyCompleteAt description regime) :
    context.CoversEveryMeaningfulElementAt description regime :=
  complete.2

def ArrangementContext.JointlyMeaningfulAt
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (first second : Element) (regime : Regime) : Prop :=
  ∃ arrangement,
    context.meaningfulIn first arrangement regime ∧
      context.meaningfulIn second arrangement regime

def ArrangementContext.MeaningVariesByArrangementAt
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (element : Element) (regime : Regime) : Prop :=
  ∃ meaningfulArrangement excludedArrangement,
    context.meaningfulIn element meaningfulArrangement regime ∧
      ¬context.meaningfulIn element excludedArrangement regime

def ArrangementContext.PredictionScopeVariesByArrangementAt
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (firstArrangement secondArrangement : Arrangement)
    (regime : Regime) : Prop :=
  ∃ element,
    (context.predictionAvailableIn
        element firstArrangement regime ∧
      ¬context.predictionAvailableIn
        element secondArrangement regime) ∨
    (context.predictionAvailableIn
        element secondArrangement regime ∧
      ¬context.predictionAvailableIn
        element firstArrangement regime)

def ArrangementContext.PredictionConditionsPreservedAcrossAt
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (firstArrangement secondArrangement : Arrangement)
    (regime : Regime) : Prop :=
  ∀ element,
    context.predictionAvailableIn element firstArrangement regime ↔
      context.predictionAvailableIn element secondArrangement regime

/--
Bohr's 1935 distinction: the selected arrangement can change the conditions
defining possible predictions even when neither choice mechanically disturbs
the distant system during the critical measurement stage.
-/
def ArrangementContext.ContextualInfluenceWithoutMechanicalDisturbanceAt
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (firstArrangement secondArrangement : Arrangement)
    (regime : Regime) : Prop :=
  ¬context.mechanicallyDisturbsDistantSystem firstArrangement regime ∧
    ¬context.mechanicallyDisturbsDistantSystem secondArrangement regime ∧
      context.PredictionScopeVariesByArrangementAt
        firstArrangement secondArrangement regime

def ArrangementContext.MechanicalNonDisturbanceSufficesForPredictionConditionPreservationAt
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (firstArrangement secondArrangement : Arrangement)
    (regime : Regime) : Prop :=
  (¬context.mechanicallyDisturbsDistantSystem firstArrangement regime ∧
      ¬context.mechanicallyDisturbsDistantSystem secondArrangement regime) →
    context.PredictionConditionsPreservedAcrossAt
      firstArrangement secondArrangement regime

def ArrangementContext.PredictionAvailabilityMatchesMeaningAt
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (regime : Regime) : Prop :=
  ∀ element arrangement,
    context.predictionAvailableIn element arrangement regime ↔
      context.meaningfulIn element arrangement regime

theorem contextual_completeness_represents_each_quantity_in_its_arrangement
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (description : Description)
    (first second : Element)
    (firstArrangement secondArrangement : Arrangement)
    (regime : Regime)
    (complete : context.ContextuallyCompleteAt description regime)
    (firstMeaningful :
      context.meaningfulIn first firstArrangement regime)
    (secondMeaningful :
      context.meaningfulIn second secondArrangement regime) :
    context.representedIn
        description first firstArrangement regime ∧
      context.representedIn
        description second secondArrangement regime :=
  ⟨complete.2 first firstArrangement firstMeaningful,
    complete.2 second secondArrangement secondMeaningful⟩

theorem available_prediction_is_represented_through_meaning_bridge
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (description : Description) (element : Element)
    (arrangement : Arrangement) (regime : Regime)
    (complete : context.ContextuallyCompleteAt description regime)
    (availabilityMeaning :
      context.PredictionAvailabilityMatchesMeaningAt regime)
    (available :
      context.predictionAvailableIn element arrangement regime) :
    context.representedIn description element arrangement regime :=
  complete.2 element arrangement
    ((availabilityMeaning element arrangement).mp available)

theorem contextual_influence_changes_prediction_scope_without_mechanical_disturbance
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (firstArrangement secondArrangement : Arrangement)
    (regime : Regime)
    (influence :
      context.ContextualInfluenceWithoutMechanicalDisturbanceAt
        firstArrangement secondArrangement regime) :
    (¬context.mechanicallyDisturbsDistantSystem
        firstArrangement regime) ∧
      (¬context.mechanicallyDisturbsDistantSystem
        secondArrangement regime) ∧
        context.PredictionScopeVariesByArrangementAt
          firstArrangement secondArrangement regime :=
  influence

theorem prediction_scope_variation_excludes_condition_preservation
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (firstArrangement secondArrangement : Arrangement)
    (regime : Regime)
    (variation :
      context.PredictionScopeVariesByArrangementAt
        firstArrangement secondArrangement regime) :
    ¬context.PredictionConditionsPreservedAcrossAt
      firstArrangement secondArrangement regime := by
  intro preserved
  obtain ⟨element, firstOnly | secondOnly⟩ := variation
  · exact firstOnly.2 ((preserved element).mp firstOnly.1)
  · exact secondOnly.2 ((preserved element).mpr secondOnly.1)

theorem contextual_influence_separates_mechanical_and_predictive_nondisturbance
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (firstArrangement secondArrangement : Arrangement)
    (regime : Regime)
    (influence :
      context.ContextualInfluenceWithoutMechanicalDisturbanceAt
        firstArrangement secondArrangement regime) :
    (¬context.mechanicallyDisturbsDistantSystem
        firstArrangement regime) ∧
      (¬context.mechanicallyDisturbsDistantSystem
        secondArrangement regime) ∧
        ¬context.PredictionConditionsPreservedAcrossAt
          firstArrangement secondArrangement regime :=
  ⟨influence.1, influence.2.1,
    prediction_scope_variation_excludes_condition_preservation
      context firstArrangement secondArrangement regime influence.2.2⟩

theorem contextual_influence_refutes_mechanical_nondisturbance_sufficiency
    (context :
      ArrangementContext Description Element Arrangement Regime)
    (firstArrangement secondArrangement : Arrangement)
    (regime : Regime)
    (influence :
      context.ContextualInfluenceWithoutMechanicalDisturbanceAt
        firstArrangement secondArrangement regime) :
    ¬context.MechanicalNonDisturbanceSufficesForPredictionConditionPreservationAt
      firstArrangement secondArrangement regime := by
  intro sufficiency
  have preserved := sufficiency ⟨influence.1, influence.2.1⟩
  exact
    prediction_scope_variation_excludes_condition_preservation
      context firstArrangement secondArrangement regime influence.2.2
        preserved

namespace Countermodels

inductive TestProcedure where
  | first
  | second
  | control
deriving DecidableEq

inductive ProcedureRelativeElement where
  | first
  | second
  | control
deriving DecidableEq

inductive TestSituation where
  | selected
  | control
deriving DecidableEq

inductive TestRegime where
  | selected
  | control
deriving DecidableEq

inductive TestDescription where
  | selected
  | control
deriving DecidableEq

def procedureRelativeWithoutCommonReality :
    AlternativeProcedureRealityContext
      ProcedureRelativeElement TestProcedure TestSituation TestRegime where
  predictableWithCertainty
    | .first, .first, .selected, .selected => True
    | .second, .second, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  leavesSituationUndisturbed
    | .first, .first, .selected, .selected => True
    | .second, .second, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  attributedAsRealUnder
    | .first, .first, .selected, .selected => True
    | .second, .second, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  physicallyAdmissibleIn
    | .first, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem two_alternative_predictions_do_not_supply_common_reality_bridge :
    procedureRelativeWithoutCommonReality.SufficientProcedureRelativeRealityCriterion ∧
      procedureRelativeWithoutCommonReality.predictableWithCertainty
          .first .first .selected .selected ∧
      procedureRelativeWithoutCommonReality.leavesSituationUndisturbed
          .first .first .selected .selected ∧
      procedureRelativeWithoutCommonReality.predictableWithCertainty
          .second .second .selected .selected ∧
      procedureRelativeWithoutCommonReality.leavesSituationUndisturbed
          .second .second .selected .selected ∧
      ¬procedureRelativeWithoutCommonReality.CommonRealityAcrossAt
        .first .second .selected .selected := by
  refine ⟨?_, trivial, trivial, trivial, trivial, ?_⟩
  · intro procedure element situation regime certain _
    cases procedure <;> cases element <;> cases situation <;> cases regime <;>
      exact certain
  · intro commonReality
    exact commonReality .second .second (Or.inr rfl) trivial

theorem procedure_reality_roles_distinguish_alternatives_situations_and_control :
    procedureRelativeWithoutCommonReality.predictableWithCertainty
        .first .first .selected .selected ∧
      procedureRelativeWithoutCommonReality.predictableWithCertainty
        .second .second .selected .selected ∧
      ¬procedureRelativeWithoutCommonReality.predictableWithCertainty
        .first .second .selected .selected ∧
      ¬procedureRelativeWithoutCommonReality.predictableWithCertainty
        .first .first .control .selected ∧
      ¬procedureRelativeWithoutCommonReality.leavesSituationUndisturbed
        .first .second .selected .selected ∧
      procedureRelativeWithoutCommonReality.predictableWithCertainty
        .control .control .control .control ∧
      procedureRelativeWithoutCommonReality.physicallyAdmissibleIn
        .control .control .control := by
  simp [procedureRelativeWithoutCommonReality]

inductive Quantity where
  | position
  | momentum
  | control
deriving DecidableEq

inductive TestArrangement where
  | positionSetup
  | momentumSetup
  | controlSetup
deriving DecidableEq

def complementaryArrangements :
    ArrangementContext
      TestDescription Quantity TestArrangement TestRegime where
  meaningfulIn
    | .position, .positionSetup, .selected => True
    | .momentum, .momentumSetup, .selected => True
    | .control, .controlSetup, .control => True
    | _, _, _ => False
  representedIn
    | .selected, .position, .positionSetup, .selected => True
    | .selected, .momentum, .momentumSetup, .selected => True
    | .control, .control, .controlSetup, .control => True
    | _, _, _, _ => False
  predictionAvailableIn
    | .position, .positionSetup, .selected => True
    | .momentum, .momentumSetup, .selected => True
    | .control, .controlSetup, .control => True
    | _, _, _ => False
  mechanicallyDisturbsDistantSystem
    | .controlSetup, .selected => True
    | _, _ => False

theorem contextual_description_is_complete :
    complementaryArrangements.ContextuallyCompleteAt .selected .selected := by
  constructor
  · exact ⟨.position, .positionSetup, trivial⟩
  · intro quantity arrangement meaningful
    cases quantity <;> cases arrangement <;> exact meaningful

theorem complementary_quantities_are_not_jointly_meaningful :
    ¬complementaryArrangements.JointlyMeaningfulAt
      .position .momentum .selected := by
  intro jointlyMeaningful
  obtain ⟨arrangement, positionMeaningful, momentumMeaningful⟩ :=
    jointlyMeaningful
  cases arrangement with
  | positionSetup => exact momentumMeaningful
  | momentumSetup => exact positionMeaningful
  | controlSetup => exact positionMeaningful

theorem contextual_change_need_not_be_mechanical_disturbance :
    complementaryArrangements.MeaningVariesByArrangementAt
        .position .selected ∧
      ¬complementaryArrangements.mechanicallyDisturbsDistantSystem
        .momentumSetup .selected :=
  ⟨⟨.positionSetup, .momentumSetup, trivial, id⟩, id⟩

theorem contextual_prediction_change_without_mechanical_disturbance_is_consistent :
    complementaryArrangements.ContextualInfluenceWithoutMechanicalDisturbanceAt
      .positionSetup .momentumSetup .selected := by
  refine ⟨id, id, .position, ?_⟩
  exact Or.inl ⟨trivial, id⟩

theorem contextual_arrangements_distinguish_quantities_descriptions_and_regimes :
    complementaryArrangements.meaningfulIn
        .position .positionSetup .selected ∧
      complementaryArrangements.meaningfulIn
        .momentum .momentumSetup .selected ∧
      ¬complementaryArrangements.meaningfulIn
        .position .momentumSetup .selected ∧
      ¬complementaryArrangements.representedIn
        .control .position .positionSetup .selected ∧
      complementaryArrangements.predictionAvailableIn
        .control .controlSetup .control ∧
      complementaryArrangements.representedIn
        .control .control .controlSetup .control ∧
      complementaryArrangements.mechanicallyDisturbsDistantSystem
        .controlSetup .selected ∧
      ¬complementaryArrangements.mechanicallyDisturbsDistantSystem
        .controlSetup .control := by
  simp [complementaryArrangements]

def arrangementIndependentDescription :
    CompletenessContext TestDescription Quantity TestRegime where
  physicallyAdmissible
    | .position, .selected => True
    | .momentum, .selected => True
    | .control, .control => True
    | _, _ => False
  representedBy
    | .selected, .position, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem contextual_completeness_does_not_imply_arrangement_independent_completeness :
    complementaryArrangements.ContextuallyCompleteAt .selected .selected ∧
      ¬arrangementIndependentDescription.CompleteAt .selected .selected := by
  constructor
  · exact contextual_description_is_complete
  · intro complete
    have momentumRepresented := complete.2 .momentum trivial
    exact momentumRepresented

theorem arrangement_independent_control_description_is_complete :
    arrangementIndependentDescription.CompleteAt .control .control ∧
      ¬arrangementIndependentDescription.CompleteAt .selected .selected := by
  constructor
  · refine ⟨⟨.control, trivial⟩, ?_⟩
    intro quantity admissible
    cases quantity <;> exact admissible
  · exact
      contextual_completeness_does_not_imply_arrangement_independent_completeness.2

def noMeaningfulArrangements :
    ArrangementContext
      TestDescription Quantity TestArrangement TestRegime where
  meaningfulIn
    | .control, .controlSetup, .control => True
    | _, _, _ => False
  representedIn
    | .control, .control, .controlSetup, .control => True
    | _, _, _, _ => False
  predictionAvailableIn
    | .control, .controlSetup, .control => True
    | _, _, _ => False
  mechanicallyDisturbsDistantSystem
    | .controlSetup, .selected => True
    | _, _ => False

theorem empty_meaning_scope_makes_coverage_vacuous_but_not_contextual_completeness :
    noMeaningfulArrangements.CoversEveryMeaningfulElementAt
        .selected .selected ∧
      ¬noMeaningfulArrangements.ContextuallyCompleteAt .selected .selected := by
  constructor
  · intro element arrangement meaningful
    cases element <;> cases arrangement <;> exact False.elim meaningful
  · intro complete
    obtain ⟨element, arrangement, meaningful⟩ := complete.1
    cases element <;> cases arrangement <;> exact meaningful

theorem selected_empty_arrangement_scope_retains_meaningful_control_regime :
    ¬noMeaningfulArrangements.MeaningfulScopeInhabitedAt .selected ∧
      noMeaningfulArrangements.ContextuallyCompleteAt .control .control ∧
      noMeaningfulArrangements.predictionAvailableIn
        .control .controlSetup .control := by
  refine ⟨?_, ?_, trivial⟩
  · intro inhabited
    obtain ⟨element, arrangement, meaningful⟩ := inhabited
    cases element <;> cases arrangement <;> exact meaningful
  · refine ⟨⟨.control, .controlSetup, trivial⟩, ?_⟩
    intro element arrangement meaningful
    cases element <;> cases arrangement <;> exact meaningful

end Countermodels

end PhysicsLogic.Paradigm.QuantumCompletenessDispute
