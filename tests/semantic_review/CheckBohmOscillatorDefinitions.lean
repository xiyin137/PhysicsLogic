import PhysicsLogic.Papers.Bohm1952

set_option autoImplicit false
open PhysicsLogic.Papers.Bohm1952.StationaryGaussianOscillator

example (x : Real) : amplitude x =
    Real.sqrt ((Real.sqrt Real.pi)⁻¹) * Real.exp (-x ^ 2 / 2) := rfl
example (t : Real) : phase t = -t / 2 := rfl
example (t : Real) : phaseFactor t = Complex.exp (Complex.I * (phase t : Complex)) := rfl
example (t x : Real) : wave t x = (amplitude x : Complex) * phaseFactor t := rfl
example (t : Real) : energy t = -deriv phase t := rfl
example (t x : Real) : guidanceVelocity t x = (deriv (wave t) x / wave t x).im := rfl
example (x : Real) : quantumPotential x = -(1 / 2) * deriv (deriv amplitude) x / amplitude x := rfl
