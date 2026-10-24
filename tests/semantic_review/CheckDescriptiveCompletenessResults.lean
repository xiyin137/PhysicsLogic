import PhysicsLogic.Philosophy.DescriptiveCompleteness

open PhysicsLogic.Philosophy.DescriptiveCompleteness
universe u v w
variable {Description : Type u} {Element : Type v} {Regime : Type w}

example : ∀ (context : CompletenessContext Description Element Regime)
    (description : Description) (regime : Regime),
    ¬context.CompleteAt description regime ↔
      (∀ element, ¬context.physicallyAdmissible element regime) ∨
        ∃ element, context.physicallyAdmissible element regime ∧
          ¬context.representedBy description element regime :=
  not_complete_iff_empty_or_omitted

#print axioms not_complete_iff_empty_or_omitted
