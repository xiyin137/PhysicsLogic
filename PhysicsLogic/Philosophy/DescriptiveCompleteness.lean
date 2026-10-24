/-!
# Descriptive Completeness and Reality Criteria

A description is complete only relative to a specified class of physically
admissible elements and a regime.  Predictability with certainty and absence
of disturbance imply physical admissibility only through an explicit reality
criterion.  Completeness then supplies a separate representation bridge.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.DescriptiveCompleteness

universe uDescription uElement uRegime uProcedure

structure CompletenessContext
    (Description : Type uDescription) (Element : Type uElement)
    (Regime : Type uRegime) where
  physicallyAdmissible : Element → Regime → Prop
  representedBy : Description → Element → Regime → Prop

variable
  {Description : Type uDescription} {Element : Type uElement}
  {Regime : Type uRegime}

def CompletenessContext.AdmissibleElementsInhabitedAt
    (context : CompletenessContext Description Element Regime)
    (regime : Regime) : Prop :=
  ∃ element, context.physicallyAdmissible element regime

def CompletenessContext.CoversEveryAdmissibleElementAt
    (context : CompletenessContext Description Element Regime)
    (description : Description) (regime : Regime) : Prop :=
  ∀ element,
    context.physicallyAdmissible element regime →
      context.representedBy description element regime

/--
Substantive descriptive completeness: the selected regime contains at least
one physically admissible element, and the description represents every such
element. The coverage law alone may hold vacuously on an empty domain.
-/
def CompletenessContext.CompleteAt
    (context : CompletenessContext Description Element Regime)
    (description : Description) (regime : Regime) : Prop :=
  context.AdmissibleElementsInhabitedAt regime ∧
    context.CoversEveryAdmissibleElementAt description regime

def CompletenessContext.IncompleteAt
    (context : CompletenessContext Description Element Regime)
    (description : Description) (regime : Regime) : Prop :=
  ∃ element,
    context.physicallyAdmissible element regime ∧
      ¬context.representedBy description element regime

/-- Failure of substantive completeness need not exhibit an omitted element:
the selected admissible domain may instead be empty. -/
theorem not_complete_iff_empty_or_omitted
    (context : CompletenessContext Description Element Regime)
    (description : Description) (regime : Regime) :
    ¬context.CompleteAt description regime ↔
      (∀ element, ¬context.physicallyAdmissible element regime) ∨
        ∃ element, context.physicallyAdmissible element regime ∧
          ¬context.representedBy description element regime := by
  classical
  constructor
  · intro notComplete
    by_cases inhabited : context.AdmissibleElementsInhabitedAt regime
    · right
      apply Classical.byContradiction
      intro noOmission
      apply notComplete
      refine ⟨inhabited, ?_⟩
      intro element admissible
      apply Classical.byContradiction
      intro absent
      exact noOmission ⟨element, admissible, absent⟩
    · exact Or.inl (fun element admissible => inhabited ⟨element, admissible⟩)
  · rintro (empty | ⟨element, admissible, absent⟩) complete
    · obtain ⟨element, admissible⟩ := complete.1
      exact empty element admissible
    · exact absent (complete.2 element admissible)

theorem incompleteness_excludes_completeness
    (context : CompletenessContext Description Element Regime)
    (description : Description) (regime : Regime)
    (incomplete : context.IncompleteAt description regime) :
    ¬context.CompleteAt description regime := by
  intro complete
  obtain ⟨element, admissible, absent⟩ := incomplete
  exact absent (complete.2 element admissible)

theorem completeness_has_admissible_element
    (context : CompletenessContext Description Element Regime)
    (description : Description) (regime : Regime)
    (complete : context.CompleteAt description regime) :
    ∃ element, context.physicallyAdmissible element regime :=
  complete.1

theorem completeness_covers_every_admissible_element
    (context : CompletenessContext Description Element Regime)
    (description : Description) (regime : Regime)
    (complete : context.CompleteAt description regime) :
    context.CoversEveryAdmissibleElementAt description regime :=
  complete.2

structure RealityCriterionContext
    (Element : Type uElement) (Procedure : Type uProcedure)
    (Regime : Type uRegime) where
  predictableWithCertainty : Procedure → Element → Regime → Prop
  leavesUndisturbed : Procedure → Element → Regime → Prop
  physicallyAdmissible : Element → Regime → Prop

variable {Procedure : Type uProcedure}

def RealityCriterionContext.SufficientRealityCriterion
    (context : RealityCriterionContext Element Procedure Regime) : Prop :=
  ∀ procedure element regime,
    context.predictableWithCertainty procedure element regime →
      context.leavesUndisturbed procedure element regime →
        context.physicallyAdmissible element regime

def RealityCriterionContext.MatchesCompletenessContext
    (reality : RealityCriterionContext Element Procedure Regime)
    (completeness : CompletenessContext Description Element Regime) : Prop :=
  ∀ element regime,
    reality.physicallyAdmissible element regime ↔
      completeness.physicallyAdmissible element regime

theorem certainty_without_disturbance_is_represented_through_both_bridges
    (reality : RealityCriterionContext Element Procedure Regime)
    (completeness : CompletenessContext Description Element Regime)
    (description : Description) (procedure : Procedure)
    (element : Element) (regime : Regime)
    (criterion : reality.SufficientRealityCriterion)
    (sameAdmissibility : reality.MatchesCompletenessContext completeness)
    (complete : completeness.CompleteAt description regime)
    (certain :
      reality.predictableWithCertainty procedure element regime)
    (undisturbed : reality.leavesUndisturbed procedure element regime) :
    completeness.representedBy description element regime :=
  complete.2 element
    ((sameAdmissibility element regime).1
      (criterion procedure element regime certain undisturbed))

namespace Countermodels

inductive RealityElement where
  | predictedElement
  | controlElement
deriving DecidableEq

inductive RealityProcedure where
  | predictionProcedure
  | controlProcedure
deriving DecidableEq

inductive RealityDescription where
  | incompleteDescription
  | controlDescription
deriving DecidableEq

inductive RealityRegime where
  | selected
  | control
deriving DecidableEq

def certaintyWithoutRealityBridge :
    RealityCriterionContext
      RealityElement RealityProcedure RealityRegime where
  predictableWithCertainty := fun procedure element regime =>
    (procedure = .predictionProcedure /\
      element = .predictedElement /\ regime = .selected) \/
      (procedure = .controlProcedure /\
        element = .controlElement /\ regime = .control)
  leavesUndisturbed := fun procedure element regime =>
    (procedure = .predictionProcedure /\
      element = .predictedElement /\ regime = .selected) \/
      (procedure = .controlProcedure /\
        element = .controlElement /\ regime = .control)
  physicallyAdmissible := fun element regime =>
    element = .controlElement /\ regime = .control

theorem reality_criterion_distinguishes_procedures_elements_and_regimes :
    certaintyWithoutRealityBridge.predictableWithCertainty
        .predictionProcedure .predictedElement .selected /\
      certaintyWithoutRealityBridge.leavesUndisturbed
        .predictionProcedure .predictedElement .selected /\
      Not (certaintyWithoutRealityBridge.physicallyAdmissible
        .predictedElement .selected) /\
      certaintyWithoutRealityBridge.physicallyAdmissible
        .controlElement .control /\
      certaintyWithoutRealityBridge.predictableWithCertainty
        .controlProcedure .controlElement .control /\
      Not (certaintyWithoutRealityBridge.predictableWithCertainty
        .predictionProcedure .controlElement .selected) := by
  simp [certaintyWithoutRealityBridge]

theorem certainty_and_non_disturbance_do_not_define_reality :
    certaintyWithoutRealityBridge.predictableWithCertainty
        .predictionProcedure .predictedElement .selected /\
      certaintyWithoutRealityBridge.leavesUndisturbed
        .predictionProcedure .predictedElement .selected /\
      Not (certaintyWithoutRealityBridge.physicallyAdmissible
        .predictedElement .selected) :=
  ⟨reality_criterion_distinguishes_procedures_elements_and_regimes.1,
    reality_criterion_distinguishes_procedures_elements_and_regimes.2.1,
    reality_criterion_distinguishes_procedures_elements_and_regimes.2.2.1⟩

def emptyAdmissibleReality :
    CompletenessContext
      RealityDescription RealityElement RealityRegime where
  physicallyAdmissible := fun element regime =>
    element = .controlElement /\ regime = .control
  representedBy := fun description element regime =>
    description = .controlDescription /\
      element = .controlElement /\ regime = .control

theorem empty_selected_reality_scope_retains_a_complete_control_description :
    Not (emptyAdmissibleReality.AdmissibleElementsInhabitedAt .selected) /\
      emptyAdmissibleReality.CompleteAt .controlDescription .control /\
      emptyAdmissibleReality.IncompleteAt
        .incompleteDescription .control /\
      Not (emptyAdmissibleReality.CompleteAt
        .incompleteDescription .control) := by
  simp [CompletenessContext.AdmissibleElementsInhabitedAt,
    CompletenessContext.CompleteAt,
    CompletenessContext.CoversEveryAdmissibleElementAt,
    CompletenessContext.IncompleteAt,
    emptyAdmissibleReality]

theorem empty_admissible_reality_makes_coverage_vacuous_but_not_completeness :
    emptyAdmissibleReality.CoversEveryAdmissibleElementAt
        .incompleteDescription .selected /\
      Not (emptyAdmissibleReality.CompleteAt
        .incompleteDescription .selected) := by
  constructor
  · intro _element admissible
    exact RealityRegime.noConfusion admissible.2
  · intro complete
    obtain ⟨_element, admissible⟩ := complete.1
    exact RealityRegime.noConfusion admissible.2

end Countermodels

end PhysicsLogic.Philosophy.DescriptiveCompleteness
