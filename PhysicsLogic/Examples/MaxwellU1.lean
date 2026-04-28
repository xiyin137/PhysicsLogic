import PhysicsLogic.ClassicalFieldTheory.Electromagnetic
import PhysicsLogic.PaperLogic.Catalog.Frameworks
import PhysicsLogic.Philosophy.Framework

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
open PhysicsLogic.Philosophy

private abbrev timeIndex : Fin 4 := ⟨0, by decide⟩
private abbrev xIndex : Fin 4 := ⟨1, by decide⟩
private abbrev yIndex : Fin 4 := ⟨2, by decide⟩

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

/-- Local finite-coordinate check: the constant electric field has Lorentz
contraction `F_{μν}F^{μν} = -2 E^2` in the `(-,+,+,+)` convention. -/
example (E : ℝ) :
    AffineEMPotential.fieldStrengthContraction
      (constantElectricXPotential E) = -2 * E ^ 2 := by
  simp [AffineEMPotential.fieldStrengthContraction,
    AffineEMPotential.raisedFieldStrength,
    AffineEMPotential.minkowskiMetricSign,
    AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
    constantElectricXPotential, timeIndex, xIndex, Fin.sum_univ_four]
  ring

/-- Local finite-coordinate check: the affine Maxwell Lagrangian density for the
displayed electric field is `E^2 / 2`. -/
example (E : ℝ) :
    AffineEMPotential.maxwellLagrangianDensity
      (constantElectricXPotential E) = E ^ 2 / 2 := by
  simp [AffineEMPotential.maxwellLagrangianDensity,
    AffineEMPotential.fieldStrengthContraction,
    AffineEMPotential.raisedFieldStrength,
    AffineEMPotential.minkowskiMetricSign,
    AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
    constantElectricXPotential, timeIndex, xIndex, Fin.sum_univ_four]
  ring

/-- The field-strength component observable reads the displayed electric field
as the value `E`. -/
theorem constantElectricX_fieldStrengthQuantity_time_x (E : ℝ) :
    (AffineEMPotential.fieldStrengthComponentQuantity timeIndex xIndex).value
      (constantElectricXPotential E) = E :=
  constantElectricX_fieldStrength_time_x E

/-- The Lorentz-contraction observable reads `-2 E^2` on the displayed
electric field. -/
example (E : ℝ) :
    AffineEMPotential.fieldStrengthContractionQuantity.value
      (constantElectricXPotential E) = -2 * E ^ 2 := by
  simp [AffineEMPotential.fieldStrengthContractionQuantity,
    AffineEMPotential.fieldStrengthContraction,
    AffineEMPotential.raisedFieldStrength,
    AffineEMPotential.minkowskiMetricSign,
    AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
    constantElectricXPotential, timeIndex, xIndex, Fin.sum_univ_four]
  ring

/-- The Maxwell Lagrangian-density observable reads `E^2/2` on the displayed
electric field. -/
example (E : ℝ) :
    AffineEMPotential.maxwellLagrangianDensityQuantity.value
      (constantElectricXPotential E) = E ^ 2 / 2 := by
  simp [AffineEMPotential.maxwellLagrangianDensityQuantity,
    AffineEMPotential.maxwellLagrangianDensity,
    AffineEMPotential.fieldStrengthContraction,
    AffineEMPotential.raisedFieldStrength,
    AffineEMPotential.minkowskiMetricSign,
    AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
    constantElectricXPotential, timeIndex, xIndex, Fin.sum_univ_four]
  ring

/-- Gauge-transforming the displayed potential leaves the Lagrangian-density
observable unchanged.  The explicit value is checked locally above rather than
exported as a formula theorem. -/
theorem constantElectricX_lagrangianQuantity_gaugeInvariant
    (E : ℝ) (lambda : AffineEMPotential.QuadraticGaugeParameter) :
    AffineEMPotential.maxwellLagrangianDensityQuantity.value
      (AffineEMPotential.gaugeTransform (constantElectricXPotential E) lambda) =
      AffineEMPotential.maxwellLagrangianDensityQuantity.value
        (constantElectricXPotential E) :=
  AffineEMPotential.AffineGaugeInvariantQuantity.value_gaugeTransform
    AffineEMPotential.maxwellLagrangianDensityQuantity
    (constantElectricXPotential E) lambda

/-- Constant magnetic field in the `z` direction, represented by the affine
potential `A_y = B x`, with all other components zero. -/
def constantMagneticZPotential (B : ℝ) : AffineEMPotential where
  constant := fun _ => 0
  linear := fun μ ρ => if μ = yIndex ∧ ρ = xIndex then B else 0

/-- The displayed potential produces `F_{xy}=B` and `F_{yx}=-B`. -/
theorem constantMagneticZ_fieldStrength_xy_yx (B : ℝ) :
    AffineEMPotential.fieldStrength (constantMagneticZPotential B)
        xIndex yIndex = B ∧
      AffineEMPotential.fieldStrength (constantMagneticZPotential B)
        yIndex xIndex = -B := by
  constructor <;>
    simp [AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
      constantMagneticZPotential, xIndex, yIndex]

/-- Local finite-coordinate check: the constant magnetic field has Lorentz
contraction `F_{μν}F^{μν} = 2 B^2` in the `(-,+,+,+)` convention. -/
example (B : ℝ) :
    AffineEMPotential.fieldStrengthContraction
      (constantMagneticZPotential B) = 2 * B ^ 2 := by
  simp [AffineEMPotential.fieldStrengthContraction,
    AffineEMPotential.raisedFieldStrength,
    AffineEMPotential.minkowskiMetricSign,
    AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
    constantMagneticZPotential, xIndex, yIndex, Fin.sum_univ_four]
  ring

/-- Local finite-coordinate check: the affine Maxwell Lagrangian density for the
displayed magnetic field is `-B^2 / 2`. -/
example (B : ℝ) :
    AffineEMPotential.maxwellLagrangianDensity
      (constantMagneticZPotential B) = -(B ^ 2) / 2 := by
  simp [AffineEMPotential.maxwellLagrangianDensity,
    AffineEMPotential.fieldStrengthContraction,
    AffineEMPotential.raisedFieldStrength,
    AffineEMPotential.minkowskiMetricSign,
    AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
    constantMagneticZPotential, xIndex, yIndex, Fin.sum_univ_four]
  ring

/-- Gauge-transforming the displayed magnetic potential leaves the
Lagrangian-density observable unchanged. -/
theorem constantMagneticZ_lagrangianQuantity_gaugeInvariant
    (B : ℝ) (lambda : AffineEMPotential.QuadraticGaugeParameter) :
    AffineEMPotential.maxwellLagrangianDensityQuantity.value
      (AffineEMPotential.gaugeTransform (constantMagneticZPotential B) lambda) =
      AffineEMPotential.maxwellLagrangianDensityQuantity.value
        (constantMagneticZPotential B) :=
  AffineEMPotential.AffineGaugeInvariantQuantity.value_gaugeTransform
    AffineEMPotential.maxwellLagrangianDensityQuantity
    (constantMagneticZPotential B) lambda

/-- Constant electric field in the `x` direction and magnetic field in the `z`
direction, represented by `A_0 = -E x` and `A_y = B x`. -/
def constantElectricXMagneticZPotential (E B : ℝ) : AffineEMPotential where
  constant := fun _ => 0
  linear := fun μ ρ =>
    if μ = timeIndex ∧ ρ = xIndex then -E
    else if μ = yIndex ∧ ρ = xIndex then B
    else 0

/-- The combined constant field has the expected electric and magnetic
components. -/
theorem constantElectricXMagneticZ_fieldStrength_components (E B : ℝ) :
    AffineEMPotential.fieldStrength (constantElectricXMagneticZPotential E B)
        timeIndex xIndex = E ∧
      AffineEMPotential.fieldStrength (constantElectricXMagneticZPotential E B)
        xIndex timeIndex = -E ∧
      AffineEMPotential.fieldStrength (constantElectricXMagneticZPotential E B)
        xIndex yIndex = B ∧
      AffineEMPotential.fieldStrength (constantElectricXMagneticZPotential E B)
        yIndex xIndex = -B := by
  constructor
  · simp [AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
      constantElectricXMagneticZPotential, timeIndex, xIndex, yIndex]
  · constructor
    · simp [AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
        constantElectricXMagneticZPotential, timeIndex, xIndex, yIndex]
    · constructor <;>
        simp [AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
          constantElectricXMagneticZPotential, timeIndex, xIndex, yIndex]

/-- Local finite-coordinate check: the combined constant field has Lorentz
contraction `F_{μν}F^{μν} = 2(B^2 - E^2)`. -/
example (E B : ℝ) :
    AffineEMPotential.fieldStrengthContraction
      (constantElectricXMagneticZPotential E B) = 2 * (B ^ 2 - E ^ 2) := by
  simp [AffineEMPotential.fieldStrengthContraction,
    AffineEMPotential.raisedFieldStrength,
    AffineEMPotential.minkowskiMetricSign,
    AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
    constantElectricXMagneticZPotential, timeIndex, xIndex, yIndex,
    Fin.sum_univ_four]
  ring

/-- Local finite-coordinate check: the affine Maxwell Lagrangian density for the
combined constant field is `(E^2 - B^2) / 2`. -/
example (E B : ℝ) :
    AffineEMPotential.maxwellLagrangianDensity
      (constantElectricXMagneticZPotential E B) = (E ^ 2 - B ^ 2) / 2 := by
  simp [AffineEMPotential.maxwellLagrangianDensity,
    AffineEMPotential.fieldStrengthContraction,
    AffineEMPotential.raisedFieldStrength,
    AffineEMPotential.minkowskiMetricSign,
    AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
    constantElectricXMagneticZPotential, timeIndex, xIndex, yIndex,
    Fin.sum_univ_four]
  ring

/-- Gauge-transforming the combined constant field leaves the Lagrangian-density
observable unchanged. -/
theorem constantElectricXMagneticZ_lagrangianQuantity_gaugeInvariant
    (E B : ℝ) (lambda : AffineEMPotential.QuadraticGaugeParameter) :
    AffineEMPotential.maxwellLagrangianDensityQuantity.value
      (AffineEMPotential.gaugeTransform
        (constantElectricXMagneticZPotential E B) lambda) =
      AffineEMPotential.maxwellLagrangianDensityQuantity.value
        (constantElectricXMagneticZPotential E B) :=
  AffineEMPotential.AffineGaugeInvariantQuantity.value_gaugeTransform
    AffineEMPotential.maxwellLagrangianDensityQuantity
    (constantElectricXMagneticZPotential E B) lambda

/-- The lower-index stress-energy component `T_{00}` of the combined constant
field is the standard electromagnetic energy density `(E^2 + B^2)/2`; this is
kept as a local finite-coordinate check. -/
example (E B : ℝ) :
    AffineEMPotential.energyDensity
      (constantElectricXMagneticZPotential E B) = (E ^ 2 + B ^ 2) / 2 := by
  simp [AffineEMPotential.energyDensity,
    AffineEMPotential.stressEnergyTensor,
    AffineEMPotential.raiseSecondFieldStrength,
    AffineEMPotential.minkowskiMetric,
    AffineEMPotential.minkowskiMetricSign,
    AffineEMPotential.fieldStrengthContraction,
    AffineEMPotential.raisedFieldStrength,
    AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
    constantElectricXMagneticZPotential, timeIndex, xIndex, yIndex,
    Fin.sum_univ_four]
  ring

/-- Gauge-transforming the combined constant field leaves the energy-density
observable unchanged. -/
theorem constantElectricXMagneticZ_energyDensity_gaugeInvariant
    (E B : ℝ) (lambda : AffineEMPotential.QuadraticGaugeParameter) :
    AffineEMPotential.energyDensityQuantity.value
      (AffineEMPotential.gaugeTransform
        (constantElectricXMagneticZPotential E B) lambda) =
      AffineEMPotential.energyDensityQuantity.value
        (constantElectricXMagneticZPotential E B) :=
  AffineEMPotential.AffineGaugeInvariantQuantity.value_gaugeTransform
    AffineEMPotential.energyDensityQuantity
    (constantElectricXMagneticZPotential E B) lambda

/-- Local finite-coordinate check: the combined constant field has nonnegative
electromagnetic energy density. -/
example (E B : ℝ) :
    0 ≤ AffineEMPotential.energyDensity
      (constantElectricXMagneticZPotential E B) := by
  have h_energy :
      AffineEMPotential.energyDensity
        (constantElectricXMagneticZPotential E B) = (E ^ 2 + B ^ 2) / 2 := by
    simp [AffineEMPotential.energyDensity,
      AffineEMPotential.stressEnergyTensor,
      AffineEMPotential.raiseSecondFieldStrength,
      AffineEMPotential.minkowskiMetric,
      AffineEMPotential.minkowskiMetricSign,
      AffineEMPotential.fieldStrengthContraction,
      AffineEMPotential.raisedFieldStrength,
      AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
      constantElectricXMagneticZPotential, timeIndex, xIndex, yIndex,
      Fin.sum_univ_four]
    ring
  rw [h_energy]
  nlinarith [sq_nonneg E, sq_nonneg B]

/-- The combined constant field has lower-index off-diagonal stress component
`T_{0y}=T_{y0}=-EB`. -/
theorem constantElectricXMagneticZ_stressEnergy_time_y (E B : ℝ) :
    AffineEMPotential.stressEnergyTensor
        (constantElectricXMagneticZPotential E B) timeIndex yIndex = -(E * B) ∧
      AffineEMPotential.stressEnergyTensor
        (constantElectricXMagneticZPotential E B) yIndex timeIndex = -(E * B) := by
  constructor
  · simp [AffineEMPotential.stressEnergyTensor,
      AffineEMPotential.raiseSecondFieldStrength,
      AffineEMPotential.minkowskiMetric,
      AffineEMPotential.minkowskiMetricSign,
      AffineEMPotential.fieldStrengthContraction,
      AffineEMPotential.raisedFieldStrength,
      AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
      constantElectricXMagneticZPotential, timeIndex, xIndex, yIndex,
      Fin.sum_univ_four]
  ·
    simp [AffineEMPotential.stressEnergyTensor,
      AffineEMPotential.raiseSecondFieldStrength,
      AffineEMPotential.minkowskiMetric,
      AffineEMPotential.minkowskiMetricSign,
      AffineEMPotential.fieldStrengthContraction,
      AffineEMPotential.raisedFieldStrength,
      AffineEMPotential.fieldStrength, AffineEMPotential.partialDerivative,
      constantElectricXMagneticZPotential, timeIndex, xIndex, yIndex,
      Fin.sum_univ_four]
    ring

/-- The affine Maxwell theory object selected by the constant electric-field
example. -/
def constantElectricXTheory (E : ℝ) :
    AffineEMPotential.AffineMaxwellTheory where
  potential := constantElectricXPotential E

/-- Philosophy-layer framework view for the affine U(1) Maxwell substrate. -/
def affineMaxwellFrameworkView (E : ℝ) :
    TheoryView where
  id := PhysicsLogic.PaperLogic.Catalog.Frameworks.classical_u1_maxwell_affine
  Theory := AffineEMPotential.AffineMaxwellTheory
  theory := constantElectricXTheory E
  validity := AffineEMPotential.AffineMaxwellTheory.Valid
  validity_holds := AffineEMPotential.AffineMaxwellTheory.valid _

/-- The constant electric-field potential is a concrete instance of the affine
U(1) Maxwell framework view.  The admissibility predicate is not vacuous: it
requires the source-free Maxwell and Bianchi equations for the concrete
potential, and framework validity adds the derived gauge-invariance law. -/
def constantElectricXFrameworkRealization (E : ℝ) :
    FrameworkRealization (affineMaxwellFrameworkView E) AffineEMPotential where
  concrete := constantElectricXPotential E
  toTheory := fun A => { potential := A }
  admissible := fun A =>
    AffineEMPotential.sourceFreeMaxwell A ∧
      AffineEMPotential.bianchiIdentity A
  concrete_admissible :=
    ⟨AffineEMPotential.sourceFreeMaxwell_of_affine _,
      AffineEMPotential.bianchiIdentity_of_affine _⟩
  selected_eq := rfl
  validity_of_admissible := by
    intro A hA
    refine ⟨hA.1, hA.2, ?_⟩
    intro lambda μ ν
    exact AffineEMPotential.fieldStrength_gaugeTransform A lambda μ ν

/-- Predicate-level instance evidence for the affine U(1) Maxwell framework. -/
def constantElectricXIsFrameworkInstance (E : ℝ) :
    IsFrameworkInstance (affineMaxwellFrameworkView E) AffineEMPotential :=
  ⟨constantElectricXFrameworkRealization E⟩

end PhysicsLogic.Examples.MaxwellU1
