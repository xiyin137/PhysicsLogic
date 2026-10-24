import PhysicsLogicConsumer.ImpermeableLayer

open PhysicsLogicConsumer.ImpermeableLayer

example (epsilon time y : Real) : velocity epsilon time y =
    Real.exp (-y / epsilon) * Real.cos (time - y / epsilon) := rfl

example (epsilon time y : Real) : gradient epsilon time y =
    Real.exp (-y / epsilon) *
      (Real.sin (time - y / epsilon) - Real.cos (time - y / epsilon)) / epsilon := rfl

example (epsilon : Real) : (layer epsilon).density = 1 := rfl
example (epsilon : Real) : (layer epsilon).viscosity = epsilon ^ 2 / 2 := rfl
example (epsilon time x y : Real) :
    (layer epsilon).tangential time x y = velocity epsilon time y := rfl
example (epsilon time x y : Real) : (layer epsilon).normal time x y = 0 := rfl
example (epsilon time x y : Real) : (layer epsilon).pressure time x y = 0 := rfl
example (epsilon time x : Real) : (layer epsilon).outerPressure time x = 0 := rfl
example (epsilon time x : Real) : (layer epsilon).outerTangential time x = 0 := rfl
