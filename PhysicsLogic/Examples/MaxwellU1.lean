import PhysicsLogic.ClassicalFieldTheory.Electromagnetic

/-!
# Affine U(1) Maxwell Example

This example computes a constant electric field from an affine electromagnetic
potential.  The Maxwell equations are not stored as structure fields: the field
strength, gauge invariance, Bianchi identity, and source-free equation are
derived from the finite coefficient data in
`ClassicalFieldTheory.Electromagnetic`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.MaxwellU1

open PhysicsLogic.ClassicalFieldTheory

private abbrev timeIndex : Fin 4 := ⟨0, by decide⟩
private abbrev xIndex : Fin 4 := ⟨1, by decide⟩

/-- Constant electric field in the `x` direction, represented by the affine
potential `A_0 = -E x`, `A_i = 0`. -/
def constantElectricXPotential (E : ℝ) : AffineEMPotential where
  constant := fun _ => 0
  linear := fun μ ρ => if μ = timeIndex ∧ ρ = xIndex then -E else 0

/-- The displayed potential produces `F_{0x} = E`. -/
theorem constantElectricX_fieldStrength_time_x (E : ℝ) :
    AffineEMPotential.fieldStrength (constantElectricXPotential E)
      timeIndex xIndex = E := by
  simp [AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
    constantElectricXPotential, timeIndex, xIndex]

/-- Antisymmetry gives the opposite component `F_{x0} = -E`. -/
theorem constantElectricX_fieldStrength_x_time (E : ℝ) :
    AffineEMPotential.fieldStrength (constantElectricXPotential E)
      xIndex timeIndex = -E := by
  simp [AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
    constantElectricXPotential, timeIndex, xIndex]

/-- Quadratic U(1) phase parameter with symmetric Hessian, used to exercise
the concrete gauge-invariance theorem. -/
def symmetricTXGaugeParameter (a b : ℝ) :
    AffineEMPotential.QuadraticGaugeParameter where
  gradientConstant := fun μ =>
    if μ = timeIndex then a else if μ = xIndex then b else 0
  hessian := fun μ ν =>
    if (μ = timeIndex ∧ ν = xIndex) ∨ (μ = xIndex ∧ ν = timeIndex) then 1 else 0
  hessian_symm := by
    intro μ ν
    fin_cases μ <;> fin_cases ν <;> simp [timeIndex, xIndex]

/-- Adding `dλ` for a quadratic U(1) gauge phase leaves the electric field
component unchanged. -/
theorem constantElectricX_fieldStrength_gaugeInvariant
    (E : ℝ) (lambda : AffineEMPotential.QuadraticGaugeParameter) :
    AffineEMPotential.fieldStrength
        (AffineEMPotential.gaugeTransform (constantElectricXPotential E) lambda)
        timeIndex xIndex = E := by
  rw [AffineEMPotential.fieldStrength_gaugeTransform]
  exact constantElectricX_fieldStrength_time_x E

/-- The constant-field configuration satisfies the source-free inhomogeneous
Maxwell equation. -/
theorem constantElectricX_sourceFreeMaxwell (E : ℝ) :
    AffineEMPotential.sourceFreeMaxwell (constantElectricXPotential E) :=
  AffineEMPotential.sourceFreeMaxwell_of_affine _

/-- The same configuration also satisfies the homogeneous Maxwell/Bianchi
identity. -/
theorem constantElectricX_bianchiIdentity (E : ℝ) :
    AffineEMPotential.bianchiIdentity (constantElectricXPotential E) :=
  AffineEMPotential.bianchiIdentity_of_affine _

end PhysicsLogic.Examples.MaxwellU1
