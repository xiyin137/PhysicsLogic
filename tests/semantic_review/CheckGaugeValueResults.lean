import PhysicsLogic.Philosophy.SymmetryAndGauge

open PhysicsLogic.Philosophy.SymmetryAndGauge
universe u v w x

example : ∀ {MathematicalState : Type u} {PhysicalState : Type v}
    {Quantity : Type w} {Value : Type x}
    (context : RepresentationContext MathematicalState PhysicalState Quantity Value)
    (quantity : Quantity) (physical : PhysicalState),
    context.ValueIsPhysicalAt quantity physical ↔
      ∃ value,
        (∃ representative, context.represents representative physical ∧
          context.valueAt quantity representative = value) ∧
        ∀ representative, context.represents representative physical →
          context.valueAt quantity representative = value :=
  physical_value_at_iff_one_attained_value

#print axioms physical_value_at_iff_one_attained_value
