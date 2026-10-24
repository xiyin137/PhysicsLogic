import PhysicsLogic.Papers.Bell1964

open PhysicsLogic.Papers.Bell1964
open PhysicsLogic.Papers.Bell1964.BellFramework

example : (fun outcome => match outcome with | .plus => (1 : Real) | .minus => -1) =
    outcomeValue realCorrelationOrder := singleSpinOutcomeValue_preserves_generic_encoding
