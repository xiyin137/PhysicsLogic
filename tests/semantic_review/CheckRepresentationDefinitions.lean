import PhysicsLogic.Philosophy.MathematicsAndNature

open PhysicsLogic.Philosophy.MathematicsAndNature
variable {S P M Q F V W R : Type}
  (c : QuantityRepresentationContext S P M Q F V W R)
  (m : M) (p : P) (f : F) (q : Q) (w : W) (v : V) (s : S) (r : R)

example (physical : Q → P → S → V → R → Prop)
    (stateAdmissible : M → R → Prop) (quantityAdmissible : F → R → Prop)
    (stateRepresentation : M → P → S → R → Prop)
    (quantityRepresentation : F → Q → S → R → Prop)
    (assignment : F → M → W → R → Prop) (valueRepresentation : W → V → F → Q → R → Prop) :
    (⟨physical, stateAdmissible, quantityAdmissible, stateRepresentation,
      quantityRepresentation, assignment, valueRepresentation⟩ : QuantityRepresentationContext S P M Q F V W R) =
      { physicallyHasValueAt := physical
        mathematicalStateAdmissibleAt := stateAdmissible
        mathematicalQuantityAdmissibleAt := quantityAdmissible
        representsStateAt := stateRepresentation
        representsQuantityAt := quantityRepresentation
        assignsValueAt := assignment
        representsValueAt := valueRepresentation } := rfl

example : c.RepresentationalSetupAt m p f q s r ↔
    c.mathematicalStateAdmissibleAt m r ∧ c.mathematicalQuantityAdmissibleAt f r ∧
    c.representsStateAt m p s r ∧ c.representsQuantityAt f q s r := Iff.rfl
example : c.AssignedRepresentedValueAt m p f q w v s r ↔
    c.RepresentationalSetupAt m p f q s r ∧ c.assignsValueAt f m w r ∧
    c.representsValueAt w v f q r := Iff.rfl
example : c.ValueBearingRepresentationAt f q s r ↔
    ∃ m p w v, c.AssignedRepresentedValueAt m p f q w v s r := Iff.rfl
example : c.AssignmentSoundAt f q s r ↔
    ∀ m p w v, c.AssignedRepresentedValueAt m p f q w v s r →
      c.physicallyHasValueAt q p s v r := Iff.rfl
example : c.FaithfullyRepresentsAt f q s r ↔
    c.ValueBearingRepresentationAt f q s r ∧ c.AssignmentSoundAt f q s r := Iff.rfl
example : c.UnfaithfullyRepresentsAt f q s r ↔
    ∃ m p w v, c.AssignedRepresentedValueAt m p f q w v s r ∧
      ¬c.physicallyHasValueAt q p s v r := Iff.rfl
example : c.EstablishedRepresentedValueAt m p f q w v s r ↔
    c.AssignedRepresentedValueAt m p f q w v s r ∧ c.physicallyHasValueAt q p s v r := Iff.rfl
