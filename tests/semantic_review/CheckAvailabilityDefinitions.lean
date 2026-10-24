import PhysicsLogic.Philosophy.Observability

open PhysicsLogic.Philosophy.Observability

universe u v w
variable {System : Type u} {Quantity : Type v} {Regime : Type w}

example (available : Quantity → System → Regime → Prop) :
    (ObservableAvailabilityContext.mk available).availableOn = available := rfl

example (context : ObservableAvailabilityContext System Quantity Regime)
    (system : System) (regime : Regime) (sector : Quantity → Prop) :
    context.AvailableSectorAt system regime sector =
      (∀ quantity, sector quantity → context.availableOn quantity system regime) := rfl

example (context : ObservableAvailabilityContext System Quantity Regime)
    (system : System) (regime : Regime) (sector : Quantity → Prop) :
    context.NonvacuousAvailableSectorAt system regime sector =
      ((∃ quantity, sector quantity) ∧
        ∀ quantity, sector quantity → context.availableOn quantity system regime) := rfl
