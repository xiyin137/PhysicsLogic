import PhysicsLogic.Papers.HohenbergKohn1964.GroundStateQuotient

set_option autoImplicit false
open PhysicsLogic.Papers.HohenbergKohn1964.GroundStateQuotient
universe u
example {Configuration : Type u} (left right : Configuration → Complex) :
    GlobalPhase left right ↔ ∃ phase : Complex, Complex.normSq phase = 1 ∧
      ∀ configuration, right configuration = phase * left configuration := Iff.rfl
