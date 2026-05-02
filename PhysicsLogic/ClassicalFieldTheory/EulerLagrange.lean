import PhysicsLogic.ClassicalFieldTheory.Action
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace PhysicsLogic.ClassicalFieldTheory

/-- The action is stationary at `phi` under every one-parameter variation
through `phi`.

This is the canonical on-shell predicate used by the generic
Euler-Lagrange interface.  It prevents the equation-of-motion record from
storing an arbitrary `ClassicalField F -> Prop`; model-specific differential
operators can still prove concrete residual equations from this predicate. -/
structure StationaryAction (actionTheory : ActionTheory F)
    (phi : ClassicalField F) : Prop where
  variation_derivative_zero :
    ∀ (variation : ScalingDimension → ClassicalField F),
    variation 0 = phi →
      deriv (fun ε => (actionTheory.Action (variation ε)).value) 0 = 0

/-- Hamiltonian equations presented by a model-specific residual.

The residual target is explicit because a generic field type `F` does not
determine the canonical phase-space coordinates, variational derivative, or
boundary conventions.  The physical equation is the vanishing of this residual,
and the record requires that this displayed Hamiltonian equation coincide with
the stationary-action Euler-Lagrange condition. -/
structure EquationsOfMotion (F Residual : Type*) [Zero Residual]
    (actionTheory : ActionTheory F) where
  /-- Residual for the chosen Hamiltonian presentation of the field equation. -/
  hamiltonianResidual : ClassicalField F → Residual
  /-- The Hamiltonian residual vanishes exactly at stationary-action fields. -/
  stationaryAction_iff_hamiltonianResidual_zero : ∀ (phi : ClassicalField F),
    StationaryAction actionTheory phi ↔ hamiltonianResidual phi = 0

namespace EquationsOfMotion

/-- Derived Hamilton-equation predicate: the displayed residual vanishes. -/
structure hamiltonEquations {F Residual : Type*} [Zero Residual]
    {actionTheory : ActionTheory F}
    (eom : EquationsOfMotion F Residual actionTheory)
    (phi : ClassicalField F) : Prop where
  hamiltonian_residual_zero : eom.hamiltonianResidual phi = 0

/-- Equivalence of stationary-action and Hamiltonian-residual formulations. -/
theorem lagrangian_hamiltonian_equivalence {F Residual : Type*} [Zero Residual]
    {actionTheory : ActionTheory F}
    (eom : EquationsOfMotion F Residual actionTheory)
    (phi : ClassicalField F) :
    StationaryAction actionTheory phi ↔ eom.hamiltonEquations phi := by
  constructor
  · intro hstationary
    exact ⟨(eom.stationaryAction_iff_hamiltonianResidual_zero phi).mp hstationary⟩
  · intro hhamilton
    exact (eom.stationaryAction_iff_hamiltonianResidual_zero phi).mpr
      hhamilton.hamiltonian_residual_zero

end EquationsOfMotion

end PhysicsLogic.ClassicalFieldTheory
