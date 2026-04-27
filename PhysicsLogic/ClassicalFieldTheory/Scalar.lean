import PhysicsLogic.ClassicalFieldTheory.EulerLagrange
import PhysicsLogic.ClassicalFieldTheory.EnergyMomentum
import PhysicsLogic.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace PhysicsLogic.ClassicalFieldTheory

open SpaceTime

/-- Affine scalar field `φ(x) = a + b_μ x^μ`.

This finite coordinate model is intentionally modest but concrete: its second
coordinate derivatives vanish by computation, so every affine scalar solves the
massless Klein-Gordon equation in the flat d'Alembertian model below. -/
structure AffineScalarField where
  constant : ℝ
  linear : Fin 4 -> ℝ

namespace AffineScalarField

/-- Evaluate an affine scalar field as an ordinary spacetime-indexed scalar. -/
noncomputable def toScalarField (phi : AffineScalarField) : ScalarField :=
  fun x => phi.constant + ∑ μ : Fin 4, phi.linear μ * x μ

/-- Coordinate derivative of an affine scalar field. -/
def coordinateDerivative (phi : AffineScalarField) (μ : Fin 4) : ℝ :=
  phi.linear μ

/-- Second coordinate derivative of an affine scalar field. -/
def secondCoordinateDerivative (_phi : AffineScalarField)
    (_μ _ν : Fin 4) : ℝ :=
  0

/-- Flat d'Alembertian of an affine scalar field. -/
def dalembertian (phi : AffineScalarField) : ScalarField :=
  fun _ => - secondCoordinateDerivative phi 0 0 +
    ∑ i : Fin 3, secondCoordinateDerivative phi i.succ i.succ

theorem dalembertian_eq_zero (phi : AffineScalarField) (x : SpaceTimePoint) :
    dalembertian phi x = 0 := by
  calc
    dalembertian phi x =
        - secondCoordinateDerivative phi 0 0 +
          ∑ i : Fin 3, secondCoordinateDerivative phi i.succ i.succ := rfl
    _ = -0 + ∑ _i : Fin 3, 0 := by
      rfl
    _ = 0 := by
      simp

/-- Typed Klein-Gordon residual `(□ + m^2)φ` for affine scalar fields. -/
noncomputable def typedKleinGordonResidual
    (phi : AffineScalarField) (mass : TypedMassScale) : ScalarField :=
  fun x => dalembertian phi x + mass.value ^ (2 : ℕ) * toScalarField phi x

/-- Every affine scalar field solves the massless flat Klein-Gordon equation. -/
theorem massless_typedKleinGordon
    (phi : AffineScalarField) :
    ∀ x, typedKleinGordonResidual phi (0 : TypedMassScale) x = 0 := by
  intro x
  calc
    typedKleinGordonResidual phi (0 : TypedMassScale) x =
        dalembertian phi x +
          (0 : TypedMassScale).value ^ (2 : ℕ) * toScalarField phi x := rfl
    _ = 0 + 0 ^ (2 : ℕ) * toScalarField phi x := by
      rw [dalembertian_eq_zero phi x]
      rfl
    _ = 0 := by
      ring

end AffineScalarField

/-- Structure for scalar field theory -/
structure ScalarFieldTheory (sfo : ScalarFieldOperators) (actTheory : ActionTheory ℝ)
    (eom : EquationsOfMotion ℝ actTheory) where
  /-- Free scalar field Lagrangian: L = (1/2)∂_μφ ∂^μφ - (1/2)m²φ² -/
  freeScalarLagrangian : MassScale → ScalarField → ScalarField
  /-- φ⁴ interaction Lagrangian: L = L_free - (λ/4!)φ⁴ -/
  phi4Lagrangian : MassScale → DimensionlessCoupling → ScalarField → ScalarField
  /-- Sine-Gordon Lagrangian: L = (1/2)∂_μφ ∂^μφ + (m²/β²)cos(βφ) -/
  sineGordonLagrangian : MassScale → DimensionlessCoupling → ScalarField → ScalarField
  /-- Soliton solution -/
  solitonSolution : LengthScale → ScalarField
  /-- Free scalar field satisfies Klein-Gordon equation -/
  free_scalar_satisfies_kg : ∀ (phi : ScalarField) (m : MassScale),
    eom.eulerLagrange phi →
    ∀ x, sfo.dalembertian phi x + m.value ^ (2 : ℕ) * phi x = 0
  /-- φ⁴ equation of motion: (□ + m²)φ + (λ/6)φ³ = 0 -/
  phi4_equation : ∀ (phi : ScalarField) (m : MassScale) (lambda : DimensionlessCoupling),
    eom.eulerLagrange phi →
    ∀ x, sfo.dalembertian phi x + m.value ^ (2 : ℕ) * phi x + (lambda / 6) * (phi x)^3 = 0

/-- Klein-Gordon equation: (□ + m²)φ = 0 -/
def kleinGordonEquation (sfo : ScalarFieldOperators) (phi : ScalarField) (m : MassScale) : Prop :=
  ∀ x, sfo.dalembertian phi x + m.value ^ (2 : ℕ) * phi x = 0

/-- Sine-Gordon equation: □φ - (m²/β)sin(βφ) = 0 -/
def sineGordonEquation
    (sfo : ScalarFieldOperators) (phi : ScalarField)
    (m : MassScale) (beta : DimensionlessCoupling) : Prop :=
  ∀ x, sfo.dalembertian phi x - (m.value ^ (2 : ℕ) / beta) * Real.sin (beta * phi x) = 0

/-- Structure for charged scalar field theory (complex) -/
structure ChargedScalarTheory (actTheory : ActionTheory ℂ)
    (eom : EquationsOfMotion ℂ actTheory)
    (fd : FieldDerivatives ℂ) where
  /-- Charged scalar field Lagrangian: L = ∂_μφ* ∂^μφ - m²|φ|² -/
  chargedScalarLagrangian : MassScale → ComplexScalarField → ScalarField
  /-- Global U(1) symmetry: φ → e^(iα)φ -/
  u1Symmetry : Angle → ComplexScalarField → ComplexScalarField
  /-- Noether current from U(1) symmetry: j^μ = i(φ* ∂^μφ - φ ∂^μφ*) -/
  u1Current : ComplexScalarField → VectorField
  /-- U(1) charge conservation: ∂_μ j^μ = 0 -/
  u1_charge_conservation : ∀ (phi : ComplexScalarField)
      (_h : eom.eulerLagrange phi)
      (x : SpaceTimePoint),
    ∑ μ, fd.partialDerivative (fun y => u1Current phi y μ) μ x = 0

end PhysicsLogic.ClassicalFieldTheory
