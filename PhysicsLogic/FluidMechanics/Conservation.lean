import PhysicsLogic.FluidMechanics.Basic

namespace PhysicsLogic.FluidMechanics

set_option autoImplicit false

/- ============= CONSERVATION LAWS ============= -/

variable (ops : DifferentialOperators)
variable (md : MaterialDerivative ops)

/-- Continuity equation (mass conservation): Dρ/Dt + ρ∇·v = 0 -/
def satisfiesContinuity (ρ : DensityField) (v : VelocityField) : Prop :=
  ∀ x t, md.materialDerivativeScalar v ρ x t + ρ x t * ops.divergence v x t = 0

/-- Incompressibility condition: ∇·v = 0 -/
def isIncompressible (v : VelocityField) : Prop :=
  ∀ x t, ops.divergence v x t = 0

/-- For incompressible flow, the continuity equation reduces to vanishing
material derivative of the density. -/
theorem incompressible_continuity_materialDerivative_zero
    (v : VelocityField) (ρ : DensityField)
    (h_incompressible : isIncompressible ops v)
    (h_continuity : satisfiesContinuity ops md ρ v) :
    ∀ x t, md.materialDerivativeScalar v ρ x t = 0 := by
  intro x t
  have h_eq := h_continuity x t
  rw [h_incompressible x t] at h_eq
  simpa using h_eq

/-- Structure for conservation laws -/
structure ConservationLaws (ops : DifferentialOperators) (md : MaterialDerivative ops) where
  /-- For incompressible flow, continuity implies Dρ/Dt = 0 -/
  incompressible_implies_constant_density : ∀ (v : VelocityField) (ρ : DensityField),
    isIncompressible ops v →
    satisfiesContinuity ops md ρ v →
    (∀ x t, md.materialDerivativeScalar v ρ x t = 0)

/-- Momentum conservation (Cauchy equation): ρDv/Dt = ∇·σ + f -/
def satisfiesMomentumEquation
  (ρ : DensityField)
  (v : VelocityField)
  (σ : StressTensor)
  (f : VectorField3D) : Prop :=
  ∀ x t i, ρ x t * md.materialDerivativeVector v v x t i =
           ops.divergenceTensor σ x t i + f x t i

/-- Energy equation: ρ De/Dt = -∇·q + σ:∇v + Q -/
def satisfiesEnergyEquation
  (ρ : DensityField)
  (e : ScalarField)
  (v : VelocityField)
  (q : VectorField3D)
  (σ : StressTensor)
  (Q : ScalarField) : Prop :=
  ∀ x t, ρ x t * md.materialDerivativeScalar v e x t =
         -(ops.divergence q x t) +
         (∑ i : Fin 3, ∑ j : Fin 3, σ x t i j * ops.gradient (fun y s => v y s j) x t i) +
         Q x t

end PhysicsLogic.FluidMechanics
