import PhysicsLogic.Philosophy.SymmetryAndGauge

open PhysicsLogic.Philosophy.SymmetryAndGauge
universe u v w x
variable {MathematicalState : Type u} {PhysicalState : Type v}
  {Quantity : Type w} {Value : Type x}

example (represents : MathematicalState → PhysicalState → Prop)
    (related : MathematicalState → MathematicalState → Prop)
    (valueAt : Quantity → MathematicalState → Value) :
    (RepresentationContext.mk represents related valueAt).represents = represents ∧
      (RepresentationContext.mk represents related valueAt).relatedByRedundancy = related ∧
      (RepresentationContext.mk represents related valueAt).valueAt = valueAt := ⟨rfl, rfl, rfl⟩

variable (context : RepresentationContext MathematicalState PhysicalState Quantity Value)
  (quantity : Quantity) (physical : PhysicalState)

example : context.RedundancyIdentifiesPhysicalState =
    (∀ first second state, context.relatedByRedundancy first second →
      context.represents first state → context.represents second state) := rfl
example : context.InvariantQuantity quantity =
    (∀ first second, context.relatedByRedundancy first second →
      context.valueAt quantity first = context.valueAt quantity second) := rfl
example : context.HasRepresentation =
    (∃ representative state, context.represents representative state) := rfl
example : context.HasRepresentativeAt physical =
    (∃ representative, context.represents representative physical) := rfl
example : context.RepresentativeValueAgreement quantity =
    (∀ first second state, context.represents first state → context.represents second state →
      context.valueAt quantity first = context.valueAt quantity second) := rfl
example : context.RepresentativeValueAgreementAt quantity physical =
    (∀ first second, context.represents first physical → context.represents second physical →
      context.valueAt quantity first = context.valueAt quantity second) := rfl
example : context.ValueIsPhysical quantity =
    ((∃ representative state, context.represents representative state) ∧
      ∀ first second state, context.represents first state → context.represents second state →
        context.valueAt quantity first = context.valueAt quantity second) := rfl
example : context.ValueIsPhysicalAt quantity physical =
    ((∃ representative, context.represents representative physical) ∧
      ∀ first second, context.represents first physical → context.represents second physical →
        context.valueAt quantity first = context.valueAt quantity second) := rfl
example : context.RepresentativesShareRedundancyOrbit =
    (∀ first second state, context.represents first state → context.represents second state →
      context.relatedByRedundancy first second) := rfl
example : context.RepresentativesShareRedundancyOrbitAt physical =
    (∀ first second, context.represents first physical → context.represents second physical →
      context.relatedByRedundancy first second) := rfl
