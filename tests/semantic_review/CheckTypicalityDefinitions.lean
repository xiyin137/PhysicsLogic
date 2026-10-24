import PhysicsLogic.Philosophy.ProbabilityRoles

open PhysicsLogic.Philosophy.ProbabilityRoles
variable {S P M : Type} (c : TypicalitySelectionContext S P M)

example : c.TypicalPropertyBridge ↔
    ∀ m p, c.propertyTypicalFor m p → ∀ s, c.typical m s → c.hasProperty s p := Iff.rfl
example (p : P) : c.UniversalProperty p ↔ ∀ s, c.hasProperty s p := Iff.rfl
example (m : M) : c.TypicalStateScopeInhabitedFor m ↔ ∃ s, c.typical m s := Iff.rfl
example (m : M) (p : P) : c.NonvacuousTypicalPropertyFor m p ↔
    c.propertyTypicalFor m p ∧ ∃ s, c.typical m s := Iff.rfl
