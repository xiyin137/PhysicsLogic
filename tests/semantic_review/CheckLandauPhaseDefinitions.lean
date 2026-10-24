import PhysicsLogic.Papers.LandauDamping1946

open PhysicsLogic.Papers.LandauDamping1946.LateTime
open PhysicsLogic.Framework.ElectrostaticKinetic Filter
open scoped Topology

example (signal : Real -> Complex) (rate : Real) :
    ExponentialEnvelope signal rate ↔ 0 < rate ∧ ∃ bound : Real, 0 ≤ bound ∧
      ∀ᶠ time in atTop, ‖signal time‖ ≤ bound * Real.exp (-rate * time) := Iff.rfl
example (signal : Real -> Complex) (frequency : Real) (coefficient : Complex) :
    AsymptoticPhase signal frequency coefficient ↔
      Tendsto (fun time => signal time - fourierPhase (-frequency) time * coefficient)
        atTop (nhds 0) := Iff.rfl
