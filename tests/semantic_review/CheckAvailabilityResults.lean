import PhysicsLogic.Philosophy.Observability

open PhysicsLogic.Philosophy.Observability

universe u v w

example : ∀ {System : Type u} {Quantity : Type v} {Regime : Type w}
    (context : ObservableAvailabilityContext System Quantity Regime)
    (system : System) (regime : Regime) (sector : Quantity → Prop),
    context.NonvacuousAvailableSectorAt system regime sector ↔
      (∃ quantity, sector quantity ∧ context.availableOn quantity system regime) ∧
        (∀ quantity, sector quantity → context.availableOn quantity system regime) :=
  nonvacuous_availability_iff_inhabited_and_available

#print axioms nonvacuous_availability_iff_inhabited_and_available
