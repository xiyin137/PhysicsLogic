import PhysicsLogic.GeneralRelativity.EinsteinEquations
import Mathlib.Tactic

namespace PhysicsLogic.GeneralRelativity

/-- Mass-length parameter `GM/c²` in the Kerr horizon quadratic. -/
noncomputable def kerrMassLengthValue (consts : GRConstants) (M : MassScale) : ℝ :=
  (consts.G * M / consts.c^2).value

/-- Discriminant of the Kerr radial horizon quadratic. -/
noncomputable def kerrHorizonDiscriminant
    (consts : GRConstants) (M : MassScale) (a : LengthScale) : ℝ :=
  (kerrMassLengthValue consts M)^2 - a.value^2

/-- Outer (event) horizon radius -/
noncomputable def kerrOuterHorizon
    (consts : GRConstants) (M : MassScale) (a : LengthScale) : LengthScale :=
  (kerrMassLengthValue consts M +
    Real.sqrt (kerrHorizonDiscriminant consts M a) : ℝ)

/-- Inner (Cauchy) horizon radius -/
noncomputable def kerrInnerHorizon
    (consts : GRConstants) (M : MassScale) (a : LengthScale) : LengthScale :=
  (kerrMassLengthValue consts M -
    Real.sqrt (kerrHorizonDiscriminant consts M a) : ℝ)

/-- When the Kerr horizon discriminant vanishes, the inner and outer horizon
radii coincide. -/
theorem kerrHorizons_coincide_of_zero_discriminant
    (consts : GRConstants) (M : MassScale) (a : LengthScale)
    (hdisc : kerrHorizonDiscriminant consts M a = 0) :
    (kerrInnerHorizon consts M a).value = (kerrOuterHorizon consts M a).value := by
  dsimp [kerrInnerHorizon, kerrOuterHorizon]
  rw [hdisc, Real.sqrt_zero]
  ring

/-- Ergosphere outer boundary -/
noncomputable def ergoregionBoundary (consts : GRConstants) (M : MassScale) (a : LengthScale)
    (θ : ℝ) : LengthScale :=
  (kerrMassLengthValue consts M +
    Real.sqrt ((kerrMassLengthValue consts M)^2 - a.value^2 * (Real.cos θ)^2) : ℝ)

end PhysicsLogic.GeneralRelativity
