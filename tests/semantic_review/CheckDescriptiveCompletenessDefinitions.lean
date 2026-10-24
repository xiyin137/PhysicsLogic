import PhysicsLogic.Philosophy.DescriptiveCompleteness

open PhysicsLogic.Philosophy.DescriptiveCompleteness
universe u v w
variable {Description : Type u} {Element : Type v} {Regime : Type w}

example (admissible : Element → Regime → Prop)
    (represented : Description → Element → Regime → Prop) :
    (CompletenessContext.mk admissible represented).physicallyAdmissible = admissible ∧
      (CompletenessContext.mk admissible represented).representedBy = represented := ⟨rfl, rfl⟩

variable (context : CompletenessContext Description Element Regime)
  (description : Description) (regime : Regime)

example : context.AdmissibleElementsInhabitedAt regime =
    (∃ element, context.physicallyAdmissible element regime) := rfl
example : context.CoversEveryAdmissibleElementAt description regime =
    (∀ element, context.physicallyAdmissible element regime →
      context.representedBy description element regime) := rfl
example : context.CompleteAt description regime =
    ((∃ element, context.physicallyAdmissible element regime) ∧
      ∀ element, context.physicallyAdmissible element regime →
        context.representedBy description element regime) := rfl
example : context.IncompleteAt description regime =
    (∃ element, context.physicallyAdmissible element regime ∧
      ¬context.representedBy description element regime) := rfl
