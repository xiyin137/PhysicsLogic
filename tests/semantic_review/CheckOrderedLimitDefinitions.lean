import PhysicsLogic.Paradigm.OrderedLimits

set_option autoImplicit false
open Filter Topology PhysicsLogic.Paradigm.OrderedLimits

universe u v w
variable {First : Type u} {Second : Type v} {Result : Type w}

example (family : ObservableLimitFamily First Second Result) :
    family.swap = ⟨fun second first => family.valueAt first second,
      family.secondApproach, family.firstApproach⟩ := rfl

example (family : ObservableLimitFamily First Second Result) :
    family.NontrivialApproaches ↔
      family.firstApproach.NeBot ∧ family.secondApproach.NeBot := Iff.rfl

example [TopologicalSpace Result] (family : ObservableLimitFamily First Second Result)
    (intermediate : Second -> Result) (value : Result) :
    family.RealizesFirstThenSecondAt intermediate value ↔
      (family.firstApproach.NeBot ∧ family.secondApproach.NeBot) ∧
        (∀ᶠ second in family.secondApproach,
          Tendsto (fun first => family.valueAt first second)
            family.firstApproach (nhds (intermediate second))) ∧
          Tendsto intermediate family.secondApproach (nhds value) := Iff.rfl

example [TopologicalSpace Result] (family : ObservableLimitFamily First Second Result)
    (value : Result) :
    family.HasFirstThenSecondLimitAt value ↔ ∃ intermediate : Second -> Result,
      (family.firstApproach.NeBot ∧ family.secondApproach.NeBot) ∧
        (∀ᶠ second in family.secondApproach,
          Tendsto (fun first => family.valueAt first second)
            family.firstApproach (nhds (intermediate second))) ∧
          Tendsto intermediate family.secondApproach (nhds value) := Iff.rfl

example [TopologicalSpace Result] (family : ObservableLimitFamily First Second Result) :
    family.CommutingLimitsAt ↔ ∃ value,
      family.HasFirstThenSecondLimitAt value ∧
        family.swap.HasFirstThenSecondLimitAt value := Iff.rfl

example [TopologicalSpace Result] (family : ObservableLimitFamily First Second Result) :
    family.NoncommutingLimitsAt ↔ ∃ firstValue secondValue,
      family.HasFirstThenSecondLimitAt firstValue ∧
        family.swap.HasFirstThenSecondLimitAt secondValue ∧
          firstValue ≠ secondValue := Iff.rfl
