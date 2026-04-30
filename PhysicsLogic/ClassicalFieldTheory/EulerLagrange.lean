import PhysicsLogic.ClassicalFieldTheory.Action
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace PhysicsLogic.ClassicalFieldTheory

/-- The action is stationary at `phi` under every one-parameter variation
through `phi`.

This is the canonical on-shell predicate used by the generic
Euler-Lagrange interface.  It prevents the equation-of-motion record from
storing an arbitrary `ClassicalField F -> Prop`; model-specific differential
operators can still prove concrete residual equations from this predicate. -/
def StationaryAction (actionTheory : ActionTheory F)
    (phi : ClassicalField F) : Prop :=
  ∀ (variation : ScalingDimension → ClassicalField F),
    variation 0 = phi →
      deriv (fun ε => (actionTheory.Action (variation ε)).value) 0 = 0

/-- Structure for Hamilton's equations and their equivalence with the
stationary-action Euler-Lagrange condition. -/
structure EquationsOfMotion (F : Type*) (actionTheory : ActionTheory F) where
  /-- Hamilton's equations: φ̇ = δH/δπ, π̇ = -δH/δφ -/
  hamiltonEquations : ClassicalField F → Prop
  /-- Equivalence of Lagrangian and Hamiltonian formulations. -/
  lagrangian_hamiltonian_equivalence : ∀ (phi : ClassicalField F),
    StationaryAction actionTheory phi ↔ hamiltonEquations phi

end PhysicsLogic.ClassicalFieldTheory
