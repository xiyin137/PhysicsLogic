import PhysicsLogic.Papers.Bell1964

open PhysicsLogic.Papers.Bell1964
open PhysicsLogic.Papers.Bell1964.BellFramework

example : singleSpinOutcomeValue .plus = 1 := rfl
example : singleSpinOutcomeValue .minus = -1 := rfl
example : singleSpinOutcomeValue = fun outcome =>
    match outcome with | .plus => (1 : Real) | .minus => -1 := rfl
