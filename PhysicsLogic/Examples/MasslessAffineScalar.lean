import PhysicsLogic.ClassicalFieldTheory.Scalar

/-!
# Massless Affine Scalar Example

This file gives a concrete scalar-field example in the classical field-theory
lane.  The field is not advertised as a full free Klein-Gordon quantum field:
it is a finite affine classical configuration whose flat d'Alembertian and
massless Klein-Gordon residual are computed in Lean.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.MasslessAffineScalar

open PhysicsLogic.ClassicalFieldTheory
open PhysicsLogic.SpaceTime

/-- A concrete affine scalar `φ(t,x,y,z) = 1 + 2t`. -/
def timeLinearScalar : AffineScalarField where
  constant := 1
  linear := fun μ => if μ = (0 : Fin 4) then 2 else 0

example :
    AffineScalarField.toScalarField timeLinearScalar (fun _ => 0) = 1 := by
  simp [AffineScalarField.toScalarField, timeLinearScalar]

example :
    AffineScalarField.coordinateDerivative timeLinearScalar 0 = 2 := by
  simp [AffineScalarField.coordinateDerivative, timeLinearScalar]

example (i : Fin 3) :
    AffineScalarField.coordinateDerivative timeLinearScalar i.succ = 0 := by
  simp [AffineScalarField.coordinateDerivative, timeLinearScalar, Fin.succ_ne_zero]

theorem timeLinearScalar_masslessKleinGordonResidual
    (x : SpaceTimePoint) :
    AffineScalarField.typedKleinGordonResidual
      timeLinearScalar (0 : TypedMassScale) x = 0 := by
  calc
    AffineScalarField.typedKleinGordonResidual
        timeLinearScalar (0 : TypedMassScale) x =
        AffineScalarField.dalembertian timeLinearScalar x +
          (0 : TypedMassScale).value ^ (2 : ℕ) *
            AffineScalarField.toScalarField timeLinearScalar x := rfl
    _ =
        (- AffineScalarField.secondCoordinateDerivative timeLinearScalar 0 0 +
          ∑ i : Fin 3,
            AffineScalarField.secondCoordinateDerivative timeLinearScalar i.succ i.succ) +
          (0 : TypedMassScale).value ^ (2 : ℕ) *
            AffineScalarField.toScalarField timeLinearScalar x := rfl
    _ = 0 := by
      simp [AffineScalarField.secondCoordinateDerivative]

end PhysicsLogic.Examples.MasslessAffineScalar
