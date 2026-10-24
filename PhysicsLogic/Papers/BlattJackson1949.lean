import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import PhysicsLogic.Framework.EffectiveRangeBoundStateExtraction
import PhysicsLogic.Framework.LowEnergyEffectiveRangeReduction
import PhysicsLogic.Papers.BlattJackson1949.WellDepthInterpolation
import PhysicsLogic.Papers.BlattJackson1949.ThresholdExtraction
import PhysicsLogic.Paradigm.EffectiveTheory
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ReductionAndOntologyPositions
import PhysicsLogic.Paradigm.ScaleAndRegime

/-!
# Formal Logic of Blatt and Jackson's 1949 Scattering Analysis

This module parses John M. Blatt and J. David Jackson,
*On the Interpretation of Neutron-Proton Scattering Data by the Schwinger
Variational Method*, `Physical Review` 76 (1949), 18-37.

The Schwinger quotient is constructed from a bilinear numerator and a linear
overlap tied to the original standing-wave integrals. Lean derives its
directional stationarity, exact quadratic trial-error identity, and normalized
low-energy error transfer. Integral realizations, trial-wave series reductions,
numerical well-shape calculations, and experimental reductions remain explicit
mathematical or physical inputs, with their source qualifications retained.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogic.Papers.BlattJackson1949

noncomputable section

/-!
Journal pp. 26-27, equations (5.3)-(5.5): the small-range branch and the
continued quartic remainder determine the first two binding corrections.
The constants below are sufficient quantitative bounds, not numerical
error estimates quoted by the authors. A common coefficient bound over
a nonzero interval is required for the separately stated uniform result.
This paper-local mechanism is not identified with Bethe's inverse extraction.
-/
namespace BindingIteration

def bindingResidual (smallRange scaledMomentum : Real) : Real :=
  scaledMomentum - 1 - smallRange / 2 * scaledMomentum ^ 2

def secondOrderMomentum (smallRange : Real) : Real :=
  1 + smallRange / 2 + smallRange ^ 2 / 2

def PerturbativeBranchAt (smallRange scaledMomentum : Real) : Prop :=
  0 ≤ smallRange ∧ smallRange ≤ 1 / 2 ∧ 0 < scaledMomentum ∧ scaledMomentum ≤ 2

def ControlledShapeRemainderAt (smallRange scaledMomentum coefficientBound : Real) : Prop :=
  0 ≤ coefficientBound ∧
    |bindingResidual smallRange scaledMomentum| ≤
      coefficientBound * smallRange ^ 3 * scaledMomentum ^ 4

theorem exact_iteration_error_retains_the_shape_remainder
    (smallRange scaledMomentum : Real) :
    scaledMomentum - secondOrderMomentum smallRange =
      smallRange ^ 3 / 8 * scaledMomentum ^ 2 *
          (scaledMomentum ^ 2 + 2 * scaledMomentum + 2) +
        bindingResidual smallRange scaledMomentum *
          (1 + smallRange / 2 * (scaledMomentum + 1) +
            smallRange ^ 2 / 4 * (scaledMomentum ^ 2 + 2 * scaledMomentum + 2)) := by
  unfold secondOrderMomentum bindingResidual
  ring

theorem branch_control_bounds_the_iteration_amplification
    (smallRange scaledMomentum : Real)
    (branch : PerturbativeBranchAt smallRange scaledMomentum) :
    0 ≤ 1 + smallRange / 2 * (scaledMomentum + 1) +
        smallRange ^ 2 / 4 * (scaledMomentum ^ 2 + 2 * scaledMomentum + 2) ∧
      1 + smallRange / 2 * (scaledMomentum + 1) +
          smallRange ^ 2 / 4 * (scaledMomentum ^ 2 + 2 * scaledMomentum + 2) ≤ 3 := by
  rcases branch with ⟨nonnegative, small, positive, bounded⟩
  have square : scaledMomentum ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - scaledMomentum)
      (by linarith : 0 ≤ 2 + scaledMomentum)]
  have rangeSquare : smallRange ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg nonnegative (by linarith : 0 ≤ 1 / 2 - smallRange)]
  have linear := mul_le_mul_of_nonneg_left
    (show scaledMomentum + 1 ≤ 3 by linarith)
    (show 0 ≤ smallRange / 2 by positivity)
  have quadratic := mul_le_mul_of_nonneg_left
    (show scaledMomentum ^ 2 + 2 * scaledMomentum + 2 ≤ 10 by linarith)
    (show 0 ≤ smallRange ^ 2 / 4 by positivity)
  constructor
  · positivity
  · nlinarith

theorem branch_control_bounds_the_explicit_cubic_term
    (smallRange scaledMomentum : Real)
    (branch : PerturbativeBranchAt smallRange scaledMomentum) :
    0 ≤ smallRange ^ 3 / 8 * scaledMomentum ^ 2 *
        (scaledMomentum ^ 2 + 2 * scaledMomentum + 2) ∧
      smallRange ^ 3 / 8 * scaledMomentum ^ 2 *
          (scaledMomentum ^ 2 + 2 * scaledMomentum + 2) ≤ 5 * smallRange ^ 3 := by
  rcases branch with ⟨nonnegative, _small, positive, bounded⟩
  have square : scaledMomentum ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - scaledMomentum)
      (by linarith : 0 ≤ 2 + scaledMomentum)]
  have polynomial : 0 ≤ scaledMomentum ^ 2 + 2 * scaledMomentum + 2 := by positivity
  have product := mul_le_mul square
    (show scaledMomentum ^ 2 + 2 * scaledMomentum + 2 ≤ 10 by linarith)
    polynomial (by norm_num : (0 : Real) ≤ 4)
  have scaled := mul_le_mul_of_nonneg_left product
    (show 0 ≤ smallRange ^ 3 / 8 by positivity)
  constructor
  · positivity
  · nlinarith

theorem branch_and_shape_control_give_an_actual_second_order_error_bound
    (smallRange scaledMomentum coefficientBound : Real)
    (branch : PerturbativeBranchAt smallRange scaledMomentum)
    (shape : ControlledShapeRemainderAt smallRange scaledMomentum coefficientBound) :
    |scaledMomentum - secondOrderMomentum smallRange| ≤
      (5 + 48 * coefficientBound) * smallRange ^ 3 := by
  have nonnegative := branch.1
  have coefficientNonnegative := shape.1
  have positive := branch.2.2.1
  have bounded := branch.2.2.2
  have square : scaledMomentum ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - scaledMomentum)
      (by linarith : 0 ≤ 2 + scaledMomentum)]
  have fourth : scaledMomentum ^ 4 ≤ 16 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 4 - scaledMomentum ^ 2)
      (by positivity : 0 ≤ 4 + scaledMomentum ^ 2)]
  have remainder : |bindingResidual smallRange scaledMomentum| ≤
      16 * coefficientBound * smallRange ^ 3 := by
    have scale := mul_le_mul_of_nonneg_left fourth
      (show 0 ≤ coefficientBound * smallRange ^ 3 by positivity)
    nlinarith [shape.2]
  have amplification := branch_control_bounds_the_iteration_amplification smallRange scaledMomentum branch
  have cubic := branch_control_bounds_the_explicit_cubic_term smallRange scaledMomentum branch
  rw [exact_iteration_error_retains_the_shape_remainder]
  have triangle := abs_add_le
    (smallRange ^ 3 / 8 * scaledMomentum ^ 2 * (scaledMomentum ^ 2 + 2 * scaledMomentum + 2))
    (bindingResidual smallRange scaledMomentum *
      (1 + smallRange / 2 * (scaledMomentum + 1) +
        smallRange ^ 2 / 4 * (scaledMomentum ^ 2 + 2 * scaledMomentum + 2)))
  rw [abs_of_nonneg cubic.1, abs_mul, abs_of_nonneg amplification.1] at triangle
  have propagated := mul_le_mul remainder amplification.2 amplification.1
    (show 0 ≤ 16 * coefficientBound * smallRange ^ 3 by positivity)
  nlinarith [cubic.2]

def UniformShapeControlledBranch (root : Real → Real) (radius coefficientBound : Real) : Prop :=
  0 < radius ∧ radius ≤ 1 / 2 ∧ 0 ≤ coefficientBound ∧
    ∀ smallRange ∈ Set.Ioc 0 radius,
      PerturbativeBranchAt smallRange (root smallRange) ∧
        ControlledShapeRemainderAt smallRange (root smallRange) coefficientBound

theorem one_common_shape_bound_gives_one_common_cubic_iteration_bound
    (root : Real → Real) (radius coefficientBound : Real)
    (controlled : UniformShapeControlledBranch root radius coefficientBound) :
    ∀ smallRange ∈ Set.Ioc 0 radius,
      |root smallRange - secondOrderMomentum smallRange| ≤
        (5 + 48 * coefficientBound) * smallRange ^ 3 := by
  intro smallRange selected
  exact branch_and_shape_control_give_an_actual_second_order_error_bound
    smallRange (root smallRange) coefficientBound
      (controlled.2.2.2 smallRange selected).1 (controlled.2.2.2 smallRange selected).2

structure DimensionalData where
  inverseLength : Real
  effectiveRange : Real
  bindingMomentum : Real
  shapeRemainder : Real
  coefficientBound : Real

namespace DimensionalData

def smallRange (data : DimensionalData) : Real := data.effectiveRange * data.inverseLength
def scaledMomentum (data : DimensionalData) : Real := data.bindingMomentum / data.inverseLength

def Inputs (data : DimensionalData) : Prop :=
  0 < data.inverseLength ∧ 0 ≤ data.effectiveRange ∧
    0 < data.bindingMomentum ∧ data.bindingMomentum ≤ 2 * data.inverseLength ∧
    data.smallRange ≤ 1 / 2 ∧ 0 ≤ data.coefficientBound ∧
    PhysicsLogic.Framework.NeutralBoundState.effectiveRangeResidual
      data.inverseLength data.effectiveRange data.bindingMomentum = data.shapeRemainder ∧
    |data.shapeRemainder| ≤ data.coefficientBound * data.effectiveRange ^ 3 * data.bindingMomentum ^ 4

def iteratedMomentum (data : DimensionalData) : Real :=
  data.inverseLength + data.effectiveRange / 2 * data.inverseLength ^ 2 +
    data.effectiveRange ^ 2 / 2 * data.inverseLength ^ 3

def iterationError (data : DimensionalData) : Real := data.bindingMomentum - data.iteratedMomentum

theorem normalization_retains_the_actual_binding_residual
    (data : DimensionalData) (positive : 0 < data.inverseLength) :
    bindingResidual data.smallRange data.scaledMomentum =
      PhysicsLogic.Framework.NeutralBoundState.effectiveRangeResidual
        data.inverseLength data.effectiveRange data.bindingMomentum / data.inverseLength := by
  unfold bindingResidual smallRange scaledMomentum
    PhysicsLogic.Framework.NeutralBoundState.effectiveRangeResidual
  field_simp [positive.ne']

theorem normalization_retains_the_dimensional_iteration_error
    (data : DimensionalData) (positive : 0 < data.inverseLength) :
    data.scaledMomentum - secondOrderMomentum data.smallRange =
      data.iterationError / data.inverseLength := by
  unfold smallRange scaledMomentum secondOrderMomentum iterationError iteratedMomentum
  field_simp [positive.ne']

theorem physical_inputs_realize_the_normalized_branch
    (data : DimensionalData) (inputs : data.Inputs) :
    PerturbativeBranchAt data.smallRange data.scaledMomentum := by
  rcases inputs with ⟨alphaPositive, rangeNonnegative, gammaPositive, branch, small, _⟩
  refine ⟨mul_nonneg rangeNonnegative alphaPositive.le, small,
    div_pos gammaPositive alphaPositive, ?_⟩
  exact (div_le_iff₀ alphaPositive).2 (by simpa [mul_comm] using branch)

theorem physical_inputs_realize_the_normalized_shape_bound
    (data : DimensionalData) (inputs : data.Inputs) :
    ControlledShapeRemainderAt data.smallRange data.scaledMomentum data.coefficientBound := by
  rcases inputs with ⟨positive, _range, _gamma, _branch, _small, nonnegative, relation, bound⟩
  refine ⟨nonnegative, ?_⟩
  rw [normalization_retains_the_actual_binding_residual data positive, relation,
    abs_div, abs_of_pos positive]
  have normalization :
      data.coefficientBound * data.smallRange ^ 3 * data.scaledMomentum ^ 4 =
        (data.coefficientBound * data.effectiveRange ^ 3 * data.bindingMomentum ^ 4) /
          data.inverseLength := by
    unfold smallRange scaledMomentum
    field_simp [positive.ne']
  rw [normalization]
  exact div_le_div_of_nonneg_right bound positive.le

theorem the_dimensional_iteration_has_a_computed_error_bound
    (data : DimensionalData) (inputs : data.Inputs) :
    |data.iterationError| ≤
      (5 + 48 * data.coefficientBound) * data.effectiveRange ^ 3 * data.inverseLength ^ 4 := by
  have positive := inputs.1
  have bound := branch_and_shape_control_give_an_actual_second_order_error_bound
    data.smallRange data.scaledMomentum data.coefficientBound
      (physical_inputs_realize_the_normalized_branch data inputs)
      (physical_inputs_realize_the_normalized_shape_bound data inputs)
  rw [normalization_retains_the_dimensional_iteration_error data positive,
    abs_div, abs_of_pos positive] at bound
  have multiplied := (div_le_iff₀ positive).mp bound
  convert multiplied using 1
  unfold smallRange
  ring

theorem the_iteration_formula_retains_its_computed_remainder
    (data : DimensionalData) (inputs : data.Inputs) :
    data.bindingMomentum = data.inverseLength + data.effectiveRange / 2 * data.inverseLength ^ 2 +
        data.effectiveRange ^ 2 / 2 * data.inverseLength ^ 3 + data.iterationError ∧
      |data.iterationError| ≤
        (5 + 48 * data.coefficientBound) * data.effectiveRange ^ 3 * data.inverseLength ^ 4 := by
  refine ⟨?_, the_dimensional_iteration_has_a_computed_error_bound data inputs⟩
  unfold iterationError iteratedMomentum
  ring

end DimensionalData

end BindingIteration

/- The actual homogeneous functional of (2.11), with its source realization and controls. -/
namespace SchwingerFunctional

open PhysicsLogic.Framework

universe u

noncomputable section

structure Data (Wave : Type u) [AddCommGroup Wave] [Module Real Wave] where
  numerator : LinearMap.BilinForm Real Wave
  overlap : Wave →ₗ[Real] Real

variable {Wave : Type u} [AddCommGroup Wave] [Module Real Wave]

namespace Data

def AdmissibleAt (data : Data Wave) (wave : Wave) : Prop := data.overlap wave ≠ 0

def value (data : Data Wave) (wave : Wave) : Real :=
  data.numerator wave wave / data.overlap wave ^ 2

def normalizedWave (data : Data Wave) (wave : Wave) : Wave :=
  (data.overlap wave)⁻¹ • wave

def Symmetric (data : Data Wave) : Prop :=
  ∀ left right, data.numerator left right = data.numerator right left

def IntegralPairingAt (data : Data Wave) (wave : Wave) (sourceCoefficient : Real) : Prop :=
  ∀ variation, data.numerator wave variation = sourceCoefficient * data.overlap variation

def EulerEquationAt (data : Data Wave) (wave : Wave) : Prop :=
  ∀ variation, data.numerator wave variation =
    data.value wave * data.overlap wave * data.overlap variation

def StationaryAt (data : Data Wave) (wave : Wave) : Prop :=
  data.AdmissibleAt wave ∧
    ∀ variation, HasDerivAt (fun parameter : Real =>
      data.value (wave + parameter • variation)) 0 0

def errorNumerator (data : Data Wave) (exact error : Wave) : Real :=
  data.numerator error error - data.value exact * data.overlap error ^ 2

theorem nonzero_rescaling_preserves_admissibility (data : Data Wave)
    (wave : Wave) (scale : Real) (nonzero : scale ≠ 0) :
    data.AdmissibleAt (scale • wave) ↔ data.AdmissibleAt wave := by
  simp [AdmissibleAt, nonzero]

theorem nonzero_rescaling_preserves_the_actual_functional (data : Data Wave)
    (wave : Wave) (scale : Real) (nonzero : scale ≠ 0) :
    data.value (scale • wave) = data.value wave := by
  simp only [value, map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases active : data.overlap wave = 0
  · simp [active]
  · field_simp

theorem integral_pairing_identifies_the_phase_value (data : Data Wave)
    (wave : Wave) (coefficient : Real) (active : data.AdmissibleAt wave)
    (equation : data.IntegralPairingAt wave coefficient) :
    data.value wave = coefficient / data.overlap wave := by
  rw [value, equation wave]
  unfold AdmissibleAt at active
  field_simp

theorem the_normalized_wave_has_unit_overlap (data : Data Wave)
    (wave : Wave) (active : data.AdmissibleAt wave) :
    data.overlap (data.normalizedWave wave) = 1 := by
  unfold AdmissibleAt at active
  simp [normalizedWave, active]

theorem the_normalized_wave_retains_the_phase_value (data : Data Wave)
    (wave : Wave) (active : data.AdmissibleAt wave) :
    data.value (data.normalizedWave wave) = data.value wave :=
  data.nonzero_rescaling_preserves_the_actual_functional wave _ (inv_ne_zero active)

theorem nonzero_rescaling_does_not_change_the_normalized_comparison (data : Data Wave)
    (wave : Wave) (scale : Real) (nonzero : scale ≠ 0) :
    data.normalizedWave (scale • wave) = data.normalizedWave wave := by
  simp [normalizedWave, smul_smul, mul_inv_rev, nonzero, mul_comm]

theorem integral_pairing_gives_the_euler_equation (data : Data Wave)
    (wave : Wave) (coefficient : Real) (active : data.AdmissibleAt wave)
    (equation : data.IntegralPairingAt wave coefficient) :
    data.EulerEquationAt wave := by
  intro variation
  rw [equation variation,
    data.integral_pairing_identifies_the_phase_value wave coefficient active equation]
  unfold AdmissibleAt at active
  field_simp

theorem rescaling_the_wave_rescales_the_source_coefficient (data : Data Wave)
    (wave : Wave) (coefficient scale : Real) (equation : data.IntegralPairingAt wave coefficient) :
    data.IntegralPairingAt (scale • wave) (scale * coefficient) := by
  intro variation
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, equation variation]
  ring

theorem the_normalized_reference_retains_the_euler_equation (data : Data Wave)
    (wave : Wave) (active : data.AdmissibleAt wave) (equation : data.EulerEquationAt wave) :
    data.EulerEquationAt (data.normalizedWave wave) := by
  intro variation
  rw [data.the_normalized_wave_retains_the_phase_value wave active,
    data.the_normalized_wave_has_unit_overlap wave active, mul_one]
  simp only [normalizedWave, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [equation variation]
  unfold AdmissibleAt at active
  field_simp

theorem numerator_on_a_variation_line (data : Data Wave) (symmetric : data.Symmetric)
    (wave variation : Wave) (parameter : Real) :
    data.numerator (wave + parameter • variation) (wave + parameter • variation) =
      data.numerator wave wave + 2 * parameter * data.numerator wave variation +
        parameter ^ 2 * data.numerator variation variation := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [symmetric variation wave]
  ring

theorem the_actual_directional_derivative (data : Data Wave)
    (symmetric : data.Symmetric) (wave variation : Wave) (active : data.AdmissibleAt wave) :
    HasDerivAt (fun parameter : Real => data.value (wave + parameter • variation))
      (2 * (data.numerator wave variation * data.overlap wave -
        data.numerator wave wave * data.overlap variation) / data.overlap wave ^ 3) 0 := by
  have top := ((hasDerivAt_const (0 : Real) (data.numerator wave wave)).add
    ((hasDerivAt_id (0 : Real)).const_mul (2 * data.numerator wave variation))).add
      (((hasDerivAt_id (0 : Real)).pow 2).mul_const (data.numerator variation variation))
  have bottom := ((hasDerivAt_const (0 : Real) (data.overlap wave)).add
    ((hasDerivAt_id (0 : Real)).mul_const (data.overlap variation))).pow 2
  have quotient := top.div bottom (by simpa using pow_ne_zero 2 active)
  convert quotient using 1
  · funext parameter
    change data.value (wave + parameter • variation) =
      (data.numerator wave wave + 2 * data.numerator wave variation * parameter +
        parameter ^ 2 * data.numerator variation variation) /
          (data.overlap wave + parameter * data.overlap variation) ^ 2
    rw [value, data.numerator_on_a_variation_line symmetric, map_add, map_smul]
    simp only [smul_eq_mul]
    congr 1
    ring
  · norm_num [Pi.add_apply, Pi.pow_apply, id_eq]
    unfold AdmissibleAt at active
    field_simp

theorem the_euler_equation_establishes_stationarity (data : Data Wave)
    (symmetric : data.Symmetric) (wave : Wave) (active : data.AdmissibleAt wave)
    (equation : data.EulerEquationAt wave) : data.StationaryAt wave := by
  refine ⟨active, ?_⟩
  intro variation
  have derivative := data.the_actual_directional_derivative symmetric wave variation active
  rw [equation variation, equation wave] at derivative
  convert derivative using 1
  ring

theorem the_euler_equation_gives_the_exact_trial_error (data : Data Wave)
    (symmetric : data.Symmetric) (exact trial : Wave)
    (equation : data.EulerEquationAt exact) (active : data.AdmissibleAt trial) :
    data.value trial - data.value exact =
      data.errorNumerator exact (trial - exact) / data.overlap trial ^ 2 := by
  have diagonal : data.numerator trial trial =
      data.value exact * data.overlap trial ^ 2 +
        data.errorNumerator exact (trial - exact) := by
    simp only [errorNumerator, map_sub, LinearMap.sub_apply]
    rw [symmetric trial exact, equation trial, equation exact]
    ring
  change data.numerator trial trial / data.overlap trial ^ 2 - data.value exact = _
  rw [diagonal]
  unfold AdmissibleAt at active
  field_simp
  ring

theorem a_denominator_bound_transfers_quadratic_error (data : Data Wave)
    (symmetric : data.Symmetric) (exact trial : Wave)
    (equation : data.EulerEquationAt exact) (lower coefficient errorSize : Real)
    (positive : 0 < lower) (nonnegative : 0 ≤ coefficient)
    (separated : lower ≤ |data.overlap trial|)
    (controlled : |data.errorNumerator exact (trial - exact)| ≤ coefficient * errorSize ^ 2) :
    |data.value trial - data.value exact| ≤ coefficient * errorSize ^ 2 / lower ^ 2 := by
  have active : data.AdmissibleAt trial := by
    intro zero
    simp [zero] at separated
    linarith
  rw [data.the_euler_equation_gives_the_exact_trial_error symmetric exact trial equation active,
    abs_div, abs_of_nonneg (sq_nonneg (data.overlap trial))]
  apply div_le_div₀ (mul_nonneg nonnegative (sq_nonneg _)) controlled (sq_pos_of_pos positive)
  nlinarith [sq_nonneg (|data.overlap trial| - lower), sq_abs (data.overlap trial)]

theorem a_k_squared_interior_error_gives_a_k_four_phase_bound (data : Data Wave)
    (symmetric : data.Symmetric) (exact trial : Wave)
    (equation : data.EulerEquationAt exact) (lower coefficient waveCoefficient errorSize momentum : Real)
    (positive : 0 < lower) (nonnegative : 0 ≤ coefficient)
    (waveNonnegative : 0 ≤ waveCoefficient) (errorNonnegative : 0 ≤ errorSize)
    (separated : lower ≤ |data.overlap trial|)
    (controlled : |data.errorNumerator exact (trial - exact)| ≤ coefficient * errorSize ^ 2)
    (interior : errorSize ≤ waveCoefficient * momentum ^ 2) :
    |data.value trial - data.value exact| ≤
      (coefficient * waveCoefficient ^ 2 / lower ^ 2) * momentum ^ 4 := by
  calc
    _ ≤ coefficient * errorSize ^ 2 / lower ^ 2 :=
      data.a_denominator_bound_transfers_quadratic_error symmetric exact trial equation
        lower coefficient errorSize positive nonnegative separated controlled
    _ ≤ coefficient * (waveCoefficient * momentum ^ 2) ^ 2 / lower ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ nonnegative
      exact (sq_le_sq₀ errorNonnegative (mul_nonneg waveNonnegative (sq_nonneg _))).2 interior
    _ = _ := by ring

end Data

open MeasureTheory

structure StandingWaveSource where
  hbar : Real
  reducedMass : Real
  waveSpace : Submodule Real (Real → Real)
  potentialAction : waveSpace →ₗ[Real] (Real → Real)
  functionalAt : Real → Data waveSpace

namespace StandingWaveSource

def PhysicalUnits (source : StandingWaveSource) : Prop :=
  0 < source.hbar ∧ 0 < source.reducedMass

def scaledPotential (source : StandingWaveSource) : source.waveSpace →ₗ[Real] (Real → Real) :=
  (-(2 * source.reducedMass / source.hbar ^ 2)) • source.potentialAction

def LocalPotentialRepresentation (source : StandingWaveSource) (potential : Real → Real) : Prop :=
  ∀ wave radius, source.potentialAction wave radius = potential radius * wave.1 radius

def NonlocalPotentialRepresentation (source : StandingWaveSource)
    (kernel : Real → Real → Real) : Prop :=
  ∀ wave radius, source.potentialAction wave radius =
    ∫ otherRadius in Set.Ioi (0 : Real), kernel radius otherRadius * wave.1 otherRadius

def standingGreen (momentum radius otherRadius : Real) : Real :=
  momentum⁻¹ * Real.sin (momentum * min radius otherRadius) *
    Real.cos (momentum * max radius otherRadius)

theorem the_standing_kernel_is_symmetric (momentum radius otherRadius : Real) :
    standingGreen momentum radius otherRadius = standingGreen momentum otherRadius radius := by
  simp only [standingGreen, min_comm, max_comm]

theorem the_standing_kernel_vanishes_at_the_origin (momentum otherRadius : Real)
    (physical : 0 ≤ otherRadius) : standingGreen momentum 0 otherRadius = 0 := by
  simp [standingGreen, min_eq_left physical]

theorem the_standing_kernel_has_the_source_cosine_tail (momentum radius otherRadius : Real)
    (beyond : otherRadius ≤ radius) : standingGreen momentum radius otherRadius =
      momentum⁻¹ * Real.sin (momentum * otherRadius) * Real.cos (momentum * radius) := by
  rw [standingGreen, min_eq_right beyond, max_eq_left beyond]

def greenAction (source : StandingWaveSource) (momentum : Real)
    (wave : source.waveSpace) (radius : Real) : Real :=
  ∫ otherRadius in Set.Ioi (0 : Real),
    standingGreen momentum radius otherRadius * source.scaledPotential wave otherRadius

def overlapIntegral (source : StandingWaveSource) (momentum : Real) (wave : source.waveSpace) : Real :=
  momentum⁻¹ * ∫ radius in Set.Ioi (0 : Real),
    source.scaledPotential wave radius * Real.sin (momentum * radius)

def potentialIntegral (source : StandingWaveSource) (left right : source.waveSpace) : Real :=
  ∫ radius in Set.Ioi (0 : Real), source.scaledPotential left radius * right.1 radius

def kernelIntegral (source : StandingWaveSource) (momentum : Real)
    (left right : source.waveSpace) : Real :=
  ∫ radius in Set.Ioi (0 : Real),
    source.scaledPotential left radius * source.greenAction momentum right radius

def numeratorIntegral (source : StandingWaveSource) (momentum : Real)
    (left right : source.waveSpace) : Real :=
  source.potentialIntegral left right - source.kernelIntegral momentum left right

def literalFunctional (source : StandingWaveSource) (momentum : Real) (wave : source.waveSpace) : Real :=
  source.numeratorIntegral momentum wave wave / source.overlapIntegral momentum wave ^ 2

def RealizesIntegralsAt (source : StandingWaveSource) (momentum : Real) : Prop :=
  (∀ wave : source.waveSpace,
    IntegrableOn (fun radius => source.scaledPotential wave radius *
      Real.sin (momentum * radius)) (Set.Ioi (0 : Real)) ∧
    (source.functionalAt momentum).overlap wave = source.overlapIntegral momentum wave ∧
    ∀ radius, 0 ≤ radius →
      IntegrableOn (fun otherRadius => standingGreen momentum radius otherRadius *
        source.scaledPotential wave otherRadius) (Set.Ioi (0 : Real))) ∧
  ∀ left right : source.waveSpace,
    IntegrableOn (fun radius => source.scaledPotential left radius * right.1 radius)
      (Set.Ioi (0 : Real)) ∧
    IntegrableOn (fun radius => source.scaledPotential left radius *
      source.greenAction momentum right radius) (Set.Ioi (0 : Real)) ∧
    (source.functionalAt momentum).numerator left right = source.numeratorIntegral momentum left right

def PotentialInterchange (source : StandingWaveSource) : Prop :=
  ∀ left right, source.potentialIntegral left right = source.potentialIntegral right left

def KernelInterchangeAt (source : StandingWaveSource) (momentum : Real) : Prop :=
  ∀ left right : source.waveSpace,
    source.kernelIntegral momentum left right = source.kernelIntegral momentum right left

def IntegralEquationAt (source : StandingWaveSource) (momentum : Real)
    (wave : source.waveSpace) : Prop :=
  ∀ radius, 0 ≤ radius → wave.1 radius =
    Real.sin (momentum * radius) + source.greenAction momentum wave radius

theorem a_local_potential_makes_the_potential_pairing_symmetric (source : StandingWaveSource)
    (potential : Real → Real) (localAction : source.LocalPotentialRepresentation potential) :
    source.PotentialInterchange := by
  intro left right
  unfold potentialIntegral scaledPotential
  congr 1
  funext radius
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [localAction left radius, localAction right radius]
  ring

theorem the_integrated_standing_kernel_vanishes_at_the_origin (source : StandingWaveSource)
    (momentum : Real) (wave : source.waveSpace) : source.greenAction momentum wave 0 = 0 := by
  unfold greenAction
  calc
    _ = ∫ _radius in Set.Ioi (0 : Real), (0 : Real) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with otherRadius physical
      rw [the_standing_kernel_vanishes_at_the_origin momentum otherRadius physical.le]
      simp
    _ = 0 := by simp

theorem the_actual_integral_solution_is_regular_at_the_origin (source : StandingWaveSource)
    (momentum : Real) (wave : source.waveSpace) (equation : source.IntegralEquationAt momentum wave) :
    wave.1 0 = 0 := by
  rw [equation 0 le_rfl, source.the_integrated_standing_kernel_vanishes_at_the_origin momentum wave]
  simp

theorem the_realized_functional_is_the_displayed_integral_ratio (source : StandingWaveSource)
    (momentum : Real) (represented : source.RealizesIntegralsAt momentum) (wave : source.waveSpace) :
    (source.functionalAt momentum).value wave = source.literalFunctional momentum wave := by
  rw [Data.value, (represented.2 wave wave).2.2, (represented.1 wave).2.1]
  rfl

theorem literal_evaluation_at_zero_momentum_is_totalized (source : StandingWaveSource)
    (wave : source.waveSpace) : source.literalFunctional 0 wave = 0 := by
  simp [literalFunctional, overlapIntegral]

theorem represented_kernel_interchange_makes_the_form_symmetric (source : StandingWaveSource)
    (momentum : Real) (represented : source.RealizesIntegralsAt momentum)
    (potentialSymmetric : source.PotentialInterchange)
    (interchange : source.KernelInterchangeAt momentum) :
    (source.functionalAt momentum).Symmetric := by
  intro left right
  rw [(represented.2 left right).2.2, (represented.2 right left).2.2,
    numeratorIntegral, numeratorIntegral, potentialSymmetric left right, interchange left right]

/-- Only changes seen by the interaction can affect the quotient. For a local
potential this includes changes supported outside the interaction region. -/
theorem potential_null_directions_leave_the_actual_functional_unchanged
    (source : StandingWaveSource) (momentum : Real)
    (represented : source.RealizesIntegralsAt momentum)
    (potentialSymmetric : source.PotentialInterchange)
    (interchange : source.KernelInterchangeAt momentum)
    (wave error : source.waveSpace) (invisible : source.scaledPotential error = 0) :
    (source.functionalAt momentum).value (wave + error) =
      (source.functionalAt momentum).value wave := by
  have overlapZero : (source.functionalAt momentum).overlap error = 0 := by
    rw [(represented.1 error).2.1]
    simp [overlapIntegral, invisible]
  have numeratorZero (variation : source.waveSpace) :
      (source.functionalAt momentum).numerator error variation = 0 := by
    rw [(represented.2 error variation).2.2]
    simp [numeratorIntegral, potentialIntegral, kernelIntegral, invisible]
  have symmetric := source.represented_kernel_interchange_makes_the_form_symmetric
    momentum represented potentialSymmetric interchange
  simp only [Data.value, map_add, LinearMap.add_apply, overlapZero, add_zero,
    symmetric wave error, numeratorZero]

theorem the_actual_integral_equation_gives_the_variational_pairing (source : StandingWaveSource)
    (momentum : Real) (positive : 0 < momentum)
    (represented : source.RealizesIntegralsAt momentum)
    (potentialSymmetric : source.PotentialInterchange)
    (interchange : source.KernelInterchangeAt momentum)
    (wave : source.waveSpace) (equation : source.IntegralEquationAt momentum wave) :
    (source.functionalAt momentum).IntegralPairingAt wave momentum := by
  intro variation
  rw [source.represented_kernel_interchange_makes_the_form_symmetric momentum represented
    potentialSymmetric interchange wave variation, (represented.2 variation wave).2.2]
  unfold numeratorIntegral potentialIntegral kernelIntegral
  rw [← integral_sub (represented.2 variation wave).1 (represented.2 variation wave).2.1]
  calc
    _ = ∫ radius in Set.Ioi (0 : Real),
        source.scaledPotential variation radius * Real.sin (momentum * radius) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with radius physical
      rw [equation radius physical.le]
      ring
    _ = momentum * (source.functionalAt momentum).overlap variation := by
      rw [(represented.1 variation).2.1, overlapIntegral]
      field_simp

theorem the_original_integral_equation_establishes_stationary_phase_and_quadratic_error
    (source : StandingWaveSource) (momentum : Real) (positive : 0 < momentum)
    (represented : source.RealizesIntegralsAt momentum)
    (potentialSymmetric : source.PotentialInterchange)
    (interchange : source.KernelInterchangeAt momentum)
    (wave : source.waveSpace) (active : (source.functionalAt momentum).AdmissibleAt wave)
    (equation : source.IntegralEquationAt momentum wave) :
    (source.functionalAt momentum).value wave =
        momentum / (source.functionalAt momentum).overlap wave ∧
      (source.functionalAt momentum).StationaryAt wave ∧
        ∀ trial, (source.functionalAt momentum).AdmissibleAt trial →
          (source.functionalAt momentum).value trial - (source.functionalAt momentum).value wave =
            (source.functionalAt momentum).errorNumerator wave (trial - wave) /
              (source.functionalAt momentum).overlap trial ^ 2 := by
  have symmetric := source.represented_kernel_interchange_makes_the_form_symmetric momentum
    represented potentialSymmetric interchange
  have pairing := source.the_actual_integral_equation_gives_the_variational_pairing momentum positive
    represented potentialSymmetric interchange wave equation
  have euler := (source.functionalAt momentum).integral_pairing_gives_the_euler_equation
    wave momentum active pairing
  exact ⟨(source.functionalAt momentum).integral_pairing_identifies_the_phase_value
      wave momentum active pairing,
    (source.functionalAt momentum).the_euler_equation_establishes_stationarity symmetric wave active euler,
    fun trial admissible => (source.functionalAt momentum).the_euler_equation_gives_the_exact_trial_error
      symmetric wave trial euler admissible⟩

end StandingWaveSource

namespace LowEnergy

open Filter PhysicsLogic.Paradigm.ScaleAndRegime
open scoped Topology

def approach : Filter Real := EffectiveRangeExpansion.approach

theorem the_positive_energy_approach_is_nontrivial : approach.NeBot :=
  EffectiveRangeExpansion.the_positive_energy_approach_is_nontrivial

theorem the_approach_really_tends_to_zero : Tendsto (fun momentum : Real => momentum) approach (𝓝 0) :=
  EffectiveRangeExpansion.the_approach_really_tends_to_zero

def HasQuarticError (approximate target : Real → Real) : Prop :=
  EffectiveRangeExpansion.HasQuarticError approximate target

def HasFirstTwoCoefficients (phase : Real → Real) (constant quadratic : Real) : Prop :=
  EffectiveRangeExpansion.HasFirstTwoCoefficients phase constant quadratic

def scaledPhaseContext : ApproximationContext (Real → Real) (Set Real) Real Real Real :=
  EffectiveRangeExpansion.scaledPhaseContext

theorem a_quartic_bound_realizes_controlled_approximation
    (approximate target : Real → Real) (radius coefficient : Real) (positive : 0 < radius)
    (bound : ∀ momentum, 0 < momentum → momentum < radius →
      |approximate momentum - target momentum| ≤ coefficient * momentum ^ 4) :
    scaledPhaseContext.ControlledApproximation approximate target (Set.Ioo 0 radius)
      (fun _ => True) coefficient :=
  EffectiveRangeExpansion.a_quartic_bound_realizes_controlled_approximation
    approximate target radius coefficient positive bound

theorem controlled_approximation_recovers_the_quartic_bound
    (approximate target : Real → Real) (radius coefficient : Real)
    (controlled : scaledPhaseContext.ControlledApproximation approximate target (Set.Ioo 0 radius)
      (fun _ => True) coefficient) :
    ∀ momentum, 0 < momentum → momentum < radius →
      |approximate momentum - target momentum| ≤ coefficient * momentum ^ 4 :=
  EffectiveRangeExpansion.controlled_approximation_recovers_the_quartic_bound
    approximate target radius coefficient controlled

theorem independent_quartic_errors_compose_through_the_shared_paradigm
    (approximate intermediate target : Real → Real)
    (first : HasQuarticError approximate intermediate)
    (second : HasQuarticError intermediate target) : HasQuarticError approximate target :=
  EffectiveRangeExpansion.independent_quartic_errors_compose_through_the_shared_paradigm
    approximate intermediate target first second

theorem reversing_the_comparison_preserves_the_quartic_error
    (approximate target : Real → Real) (controlled : HasQuarticError approximate target) :
    HasQuarticError target approximate :=
  EffectiveRangeExpansion.reversing_the_comparison_preserves_the_quartic_error approximate target controlled

theorem every_positive_control_radius_contains_the_actual_approach (radius : Real) (positive : 0 < radius) :
    ∀ᶠ momentum in approach, 0 < momentum ∧ momentum < radius :=
  EffectiveRangeExpansion.every_positive_control_radius_contains_the_actual_approach radius positive

theorem a_quartic_remainder_determines_the_first_two_actual_coefficients
    (phase : Real → Real) (constant quadratic : Real)
    (remainder : HasQuarticError phase (fun momentum => constant + quadratic * momentum ^ 2)) :
    HasFirstTwoCoefficients phase constant quadratic :=
  EffectiveRangeExpansion.a_quartic_remainder_determines_the_first_two_actual_coefficients
    phase constant quadratic remainder

end LowEnergy

structure ScatteringFamily where
  source : StandingWaveSource
  exactWaveAt : Real → source.waveSpace
  zeroEnergyTrial : source.waveSpace

namespace ScatteringFamily

open Filter
open scoped Topology

def exactPhaseAt (family : ScatteringFamily) (momentum : Real) : Real :=
  (family.source.functionalAt momentum).value (family.exactWaveAt momentum)

def trialPhaseAt (family : ScatteringFamily) (momentum : Real) : Real :=
  (family.source.functionalAt momentum).value family.zeroEnergyTrial

def normalizedReferenceAt (family : ScatteringFamily) (momentum : Real) : family.source.waveSpace :=
  (family.source.functionalAt momentum).normalizedWave (family.exactWaveAt momentum)

def errorWaveAt (family : ScatteringFamily) (momentum : Real) : family.source.waveSpace :=
  family.zeroEnergyTrial - family.normalizedReferenceAt momentum

def interactionErrorAt (family : ScatteringFamily) (momentum : Real) : Real :=
  Real.sqrt (∫ radius in Set.Ioi (0 : Real),
    family.source.scaledPotential (family.errorWaveAt momentum) radius ^ 2)

def ExactSourceEquationsOn (family : ScatteringFamily) (upperMomentum : Real) : Prop :=
  family.source.PotentialInterchange ∧
    ∀ momentum, 0 < momentum → momentum < upperMomentum →
      family.source.RealizesIntegralsAt momentum ∧
        family.source.KernelInterchangeAt momentum ∧
          family.source.IntegralEquationAt momentum (family.exactWaveAt momentum) ∧
            (family.source.functionalAt momentum).AdmissibleAt (family.exactWaveAt momentum)

/-- The regular integral form of `-u_0'' = W u_0`. A single origin slope
and locally integrable force permit finite potential steps without requiring
second differentiability at the step or admitting a jump at the origin. -/
def RegularZeroEnergyRadialEquation (family : ScatteringFamily) : Prop :=
  ∃ originSlope : Real, ∀ radius : Real, 0 ≤ radius →
    IntegrableOn (family.source.scaledPotential family.zeroEnergyTrial) (Set.Icc 0 radius) ∧
      family.zeroEnergyTrial.1 radius = originSlope * radius -
        ∫ otherRadius in Set.Icc 0 radius,
          (radius - otherRadius) * family.source.scaledPotential family.zeroEnergyTrial otherRadius

theorem the_regular_integral_equation_imposes_the_origin_boundary
    (family : ScatteringFamily) (equation : family.RegularZeroEnergyRadialEquation) :
    family.zeroEnergyTrial.1 0 = 0 := by
  obtain ⟨originSlope, equation⟩ := equation
  simpa using (equation 0 le_rfl).2

def ZeroEnergyReferenceAt (family : ScatteringFamily) (inverseLength : Real) : Prop :=
  family.RegularZeroEnergyRadialEquation ∧
    Tendsto (fun radius => family.zeroEnergyTrial.1 radius + inverseLength * radius)
      atTop (𝓝 1)

def effectiveRangeIntegrand (family : ScatteringFamily) (inverseLength radius : Real) : Real :=
  (1 - inverseLength * radius) ^ 2 - family.zeroEnergyTrial.1 radius ^ 2

def effectiveRange (family : ScatteringFamily) (inverseLength : Real) : Real :=
  2 * ∫ radius in Set.Ioi (0 : Real), family.effectiveRangeIntegrand inverseLength radius

def EffectiveRangeIntegralDefinedAt (family : ScatteringFamily) (inverseLength range : Real) : Prop :=
  IntegrableOn (family.effectiveRangeIntegrand inverseLength) (Set.Ioi (0 : Real)) ∧
    range = family.effectiveRange inverseLength

def UniformInteriorControlOn (family : ScatteringFamily) (upperMomentum : Real) : Prop :=
  ∃ lower coefficient waveCoefficient,
    0 < lower ∧ 0 ≤ coefficient ∧ 0 ≤ waveCoefficient ∧
      ∀ momentum, 0 < momentum → momentum < upperMomentum →
        IntegrableOn (fun radius => family.source.scaledPotential (family.errorWaveAt momentum) radius ^ 2)
          (Set.Ioi (0 : Real)) ∧
        lower ≤ |(family.source.functionalAt momentum).overlap family.zeroEnergyTrial| ∧
        |(family.source.functionalAt momentum).errorNumerator (family.normalizedReferenceAt momentum)
            (family.errorWaveAt momentum)| ≤ coefficient * family.interactionErrorAt momentum ^ 2 ∧
        family.interactionErrorAt momentum ≤ waveCoefficient * momentum ^ 2

theorem actual_source_equations_and_interior_control_give_a_uniform_quartic_phase_error
    (family : ScatteringFamily) (upperMomentum : Real) (positive : 0 < upperMomentum)
    (equations : family.ExactSourceEquationsOn upperMomentum)
    (control : family.UniformInteriorControlOn upperMomentum) :
    LowEnergy.HasQuarticError family.trialPhaseAt family.exactPhaseAt := by
  obtain ⟨lower, coefficient, waveCoefficient, lowerPositive, coefficientNonnegative,
    waveNonnegative, bounds⟩ := control
  refine ⟨upperMomentum, coefficient * waveCoefficient ^ 2 / lower ^ 2, positive,
    div_nonneg (mul_nonneg coefficientNonnegative (sq_nonneg _)) (sq_nonneg _), ?_⟩
  intro momentum hpos hsmall
  obtain ⟨represented, interchange, integralEquation, active⟩ := equations.2 momentum hpos hsmall
  obtain ⟨_integrable, separated, kernelBound, interior⟩ := bounds momentum hpos hsmall
  have symmetric := family.source.represented_kernel_interchange_makes_the_form_symmetric
    momentum represented equations.1 interchange
  have pairing := family.source.the_actual_integral_equation_gives_the_variational_pairing
    momentum hpos represented equations.1 interchange (family.exactWaveAt momentum) integralEquation
  have euler := (family.source.functionalAt momentum).integral_pairing_gives_the_euler_equation
    (family.exactWaveAt momentum) momentum active pairing
  have normalized := (family.source.functionalAt momentum).the_normalized_reference_retains_the_euler_equation
    (family.exactWaveAt momentum) active euler
  have controlled := (family.source.functionalAt momentum).a_k_squared_interior_error_gives_a_k_four_phase_bound
    symmetric (family.normalizedReferenceAt momentum) family.zeroEnergyTrial normalized
    lower coefficient waveCoefficient (family.interactionErrorAt momentum) momentum
    lowerPositive coefficientNonnegative waveNonnegative (Real.sqrt_nonneg _) separated kernelBound interior
  simpa only [trialPhaseAt, exactPhaseAt, normalizedReferenceAt,
    (family.source.functionalAt momentum).the_normalized_wave_retains_the_phase_value
      (family.exactWaveAt momentum) active] using controlled

theorem variational_control_and_the_trial_expansion_fix_the_physical_low_energy_coefficients
    (family : ScatteringFamily) (upperMomentum inverseLength range : Real)
    (positive : 0 < upperMomentum) (equations : family.ExactSourceEquationsOn upperMomentum)
    (control : family.UniformInteriorControlOn upperMomentum)
    (trialExpansion : LowEnergy.HasQuarticError family.trialPhaseAt
      (fun momentum => -inverseLength + range / 2 * momentum ^ 2)) :
    EffectiveRangeExpansion.NonvacuousEffectiveRangeExpansionAt family.exactPhaseAt inverseLength range := by
  have variational := family.actual_source_equations_and_interior_control_give_a_uniform_quartic_phase_error
    upperMomentum positive equations control
  have combined := LowEnergy.independent_quartic_errors_compose_through_the_shared_paradigm
    family.exactPhaseAt family.trialPhaseAt (fun momentum => -inverseLength + range / 2 * momentum ^ 2)
    (LowEnergy.reversing_the_comparison_preserves_the_quartic_error _ _ variational) trialExpansion
  exact EffectiveRangeExpansion.quartic_control_establishes_nonvacuous_effective_range_expansion
    family.exactPhaseAt inverseLength range combined

end ScatteringFamily

namespace Controls

open Filter
open scoped Topology

/-- A discontinuous radial candidate, not a regular scattering solution. -/
def discontinuousOriginWave (radius : Real) : Real := if radius = 0 then 0 else 1

def discontinuousFreeFamily : ScatteringFamily where
  source :=
    { hbar := 1
      reducedMass := 1
      waveSpace := ⊤
      potentialAction := 0
      functionalAt := fun _ => { numerator := 0, overlap := 0 } }
  exactWaveAt := fun _ => 0
  zeroEnergyTrial := ⟨discontinuousOriginWave, by trivial⟩

theorem the_discontinuous_wave_is_locally_constant_away_from_the_origin
    (radius : Real) (positive : 0 < radius) :
    discontinuousOriginWave =ᶠ[𝓝 radius] (fun _ => (1 : Real)) := by
  filter_upwards [Ioi_mem_nhds positive] with other physical
  simp [discontinuousOriginWave, ne_of_gt (show (0 : Real) < other from physical)]

theorem the_discontinuous_wave_has_zero_first_derivative_at_positive_radii
    (radius : Real) (positive : 0 < radius) : HasDerivAt discontinuousOriginWave 0 radius := by
  exact (hasDerivAt_const radius (1 : Real)).congr_of_eventuallyEq
    (the_discontinuous_wave_is_locally_constant_away_from_the_origin radius positive)

theorem the_discontinuous_wave_has_zero_second_derivative_at_positive_radii
    (radius : Real) (positive : 0 < radius) : HasDerivAt (deriv discontinuousOriginWave) 0 radius := by
  apply (hasDerivAt_const radius (0 : Real)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds positive] with other physical
  exact (the_discontinuous_wave_has_zero_first_derivative_at_positive_radii other physical).deriv

def PointwiseFreeEquationAndBoundaryValues : Prop :=
  discontinuousFreeFamily.zeroEnergyTrial.1 0 = 0 ∧
    (∀ radius, 0 < radius →
      HasDerivAt discontinuousOriginWave 0 radius ∧
        HasDerivAt (deriv discontinuousOriginWave) 0 radius) ∧
    (∀ radius, discontinuousFreeFamily.source.scaledPotential
      discontinuousFreeFamily.zeroEnergyTrial radius = 0) ∧
    Tendsto discontinuousFreeFamily.zeroEnergyTrial.1 atTop (𝓝 1)

theorem pointwise_free_equation_and_boundary_values_do_not_supply_a_regular_radial_wave :
    PointwiseFreeEquationAndBoundaryValues ∧ ¬discontinuousFreeFamily.RegularZeroEnergyRadialEquation := by
  have forceZero (radius : Real) :
      discontinuousFreeFamily.source.scaledPotential discontinuousFreeFamily.zeroEnergyTrial radius = 0 := by
    change (-(2 * 1 / (1 : Real) ^ 2)) * 0 = 0
    norm_num
  refine ⟨⟨?_, ?_, forceZero, ?_⟩, ?_⟩
  · change discontinuousOriginWave 0 = 0
    norm_num [discontinuousOriginWave]
  · intro radius positive
    exact ⟨the_discontinuous_wave_has_zero_first_derivative_at_positive_radii radius positive,
      the_discontinuous_wave_has_zero_second_derivative_at_positive_radii radius positive⟩
  · change Tendsto discontinuousOriginWave atTop (𝓝 1)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : Real)] with radius positive
    simp [discontinuousOriginWave, ne_of_gt positive]
  · rintro ⟨slope, equation⟩
    have first := (equation 1 (by norm_num)).2
    have second := (equation 2 (by norm_num)).2
    have firstValue : discontinuousFreeFamily.zeroEnergyTrial.1 1 = 1 := by
      change discontinuousOriginWave 1 = 1
      norm_num [discontinuousOriginWave]
    have secondValue : discontinuousFreeFamily.zeroEnergyTrial.1 2 = 1 := by
      change discontinuousOriginWave 2 = 1
      norm_num [discontinuousOriginWave]
    simp only [forceZero, mul_zero, integral_zero, sub_zero, mul_one, firstValue] at first
    simp only [forceZero, mul_zero, integral_zero, sub_zero, secondValue] at second
    linarith

abbrev Vector := Fin 3 → Real

def coordinate (index : Fin 3) : Vector →ₗ[Real] Real := LinearMap.proj index

def form (shift phase firstCurvature secondCurvature : Real) : Data Vector where
  numerator := phase • (coordinate 0).smulRight (coordinate 0) +
    firstCurvature • (coordinate 1 - shift • coordinate 0).smulRight
      (coordinate 1 - shift • coordinate 0) +
    secondCurvature • (coordinate 2).smulRight (coordinate 2)
  overlap := coordinate 0

theorem numerator_is_an_actual_operator_quadratic (shift phase firstCurvature secondCurvature : Real)
    (left right : Vector) :
    (form shift phase firstCurvature secondCurvature).numerator left right =
      phase * left 0 * right 0 +
        firstCurvature * (left 1 - shift * left 0) * (right 1 - shift * right 0) +
          secondCurvature * left 2 * right 2 := by
  simp [form, coordinate, LinearMap.smulRight_apply]
  ring

theorem the_operator_form_is_symmetric (shift phase firstCurvature secondCurvature : Real) :
    (form shift phase firstCurvature secondCurvature).Symmetric := by
  intro left right
  rw [numerator_is_an_actual_operator_quadratic, numerator_is_an_actual_operator_quadratic]
  ring

def reference (shift : Real) : Vector := ![1, shift, 0]

def firstDirection : Vector := ![0, 1, 0]

def secondDirection : Vector := ![0, 0, 1]

theorem the_reference_is_admissible (shift phase firstCurvature secondCurvature : Real) :
    (form shift phase firstCurvature secondCurvature).AdmissibleAt (reference shift) := by
  norm_num [Data.AdmissibleAt, form, coordinate, reference]

theorem the_reference_satisfies_the_exact_pairing (shift phase firstCurvature secondCurvature : Real) :
    (form shift phase firstCurvature secondCurvature).IntegralPairingAt (reference shift) phase := by
  intro variation
  rw [numerator_is_an_actual_operator_quadratic]
  simp [reference, form, coordinate]

theorem the_reference_value_and_all_directional_derivatives_are_computed
    (shift phase firstCurvature secondCurvature : Real) :
    (form shift phase firstCurvature secondCurvature).value (reference shift) = phase ∧
      (form shift phase firstCurvature secondCurvature).StationaryAt (reference shift) := by
  have active := the_reference_is_admissible shift phase firstCurvature secondCurvature
  have pairing := the_reference_satisfies_the_exact_pairing shift phase firstCurvature secondCurvature
  refine ⟨?_, (form shift phase firstCurvature secondCurvature).the_euler_equation_establishes_stationarity
    (the_operator_form_is_symmetric shift phase firstCurvature secondCurvature) (reference shift) active
    ((form shift phase firstCurvature secondCurvature).integral_pairing_gives_the_euler_equation
      (reference shift) phase active pairing)⟩
  simpa [form, coordinate, reference] using
    (form shift phase firstCurvature secondCurvature).integral_pairing_identifies_the_phase_value
      (reference shift) phase active pairing

theorem the_two_trial_errors_come_from_one_actual_functional
    (shift phase firstCurvature secondCurvature parameter : Real) :
    (form shift phase firstCurvature secondCurvature).value
        (reference shift + parameter • firstDirection) = phase + firstCurvature * parameter ^ 2 ∧
      (form shift phase firstCurvature secondCurvature).value
        (reference shift + parameter • secondDirection) = phase + secondCurvature * parameter ^ 2 := by
  constructor <;> rw [Data.value, numerator_is_an_actual_operator_quadratic] <;>
    simp [form, coordinate, reference, firstDirection, secondDirection, pow_two, mul_assoc]

def indefinite := form 0 1 1 (-1)

def upperBoundForm := form 0 1 1 1

def lowerBoundForm := form 0 1 (-1) (-1)

def UpperBoundForEveryTrial (data : Data Vector) (exact : Vector) : Prop :=
  ∀ trial, data.AdmissibleAt trial → data.value exact ≤ data.value trial

def LowerBoundForEveryTrial (data : Data Vector) (exact : Vector) : Prop :=
  ∀ trial, data.AdmissibleAt trial → data.value trial ≤ data.value exact

theorem an_actual_stationary_functional_has_arbitrarily_small_errors_of_both_signs
    (parameter : Real) (nonzero : parameter ≠ 0) :
    indefinite.StationaryAt (reference 0) ∧
      indefinite.value (reference 0 + parameter • firstDirection) - indefinite.value (reference 0) =
          parameter ^ 2 ∧
        indefinite.value (reference 0 + parameter • secondDirection) - indefinite.value (reference 0) =
          -parameter ^ 2 ∧
          0 < parameter ^ 2 := by
  have base := the_reference_value_and_all_directional_derivatives_are_computed 0 1 1 (-1)
  have trials := the_two_trial_errors_come_from_one_actual_functional 0 1 1 (-1) parameter
  refine ⟨base.2, ?_, ?_, sq_pos_of_ne_zero nonzero⟩
  · rw [indefinite, trials.1, base.1]
    ring
  · rw [indefinite, trials.2, base.1]
    ring

theorem stationarity_does_not_supply_either_bound_direction :
    indefinite.StationaryAt (reference 0) ∧
      ¬UpperBoundForEveryTrial indefinite (reference 0) ∧
        ¬LowerBoundForEveryTrial indefinite (reference 0) := by
  have errors := an_actual_stationary_functional_has_arbitrarily_small_errors_of_both_signs 1 (by norm_num)
  refine ⟨errors.1, ?_, ?_⟩
  · intro upper
    have bound := upper (reference 0 + (1 : Real) • secondDirection) (by
      norm_num [Data.AdmissibleAt, indefinite, form, coordinate, reference, secondDirection])
    linarith [errors.2.2.1]
  · intro lower
    have bound := lower (reference 0 + (1 : Real) • firstDirection) (by
      norm_num [Data.AdmissibleAt, indefinite, form, coordinate, reference, firstDirection])
    linarith [errors.2.1]

theorem additional_operator_positivity_can_supply_an_upper_bound :
    upperBoundForm.StationaryAt (reference 0) ∧ UpperBoundForEveryTrial upperBoundForm (reference 0) := by
  have base := the_reference_value_and_all_directional_derivatives_are_computed 0 1 1 1
  refine ⟨base.2, ?_⟩
  intro trial active
  rw [upperBoundForm, base.1, Data.value, numerator_is_an_actual_operator_quadratic]
  have nonzero : trial 0 ≠ 0 := active
  change 1 ≤ (1 * trial 0 * trial 0 + 1 * (trial 1 - 0 * trial 0) * (trial 1 - 0 * trial 0) +
    1 * trial 2 * trial 2) / trial 0 ^ 2
  apply (le_div_iff₀ (sq_pos_of_ne_zero nonzero)).2
  nlinarith [sq_nonneg (trial 1), sq_nonneg (trial 2)]

theorem additional_operator_negativity_can_supply_a_lower_bound :
    lowerBoundForm.StationaryAt (reference 0) ∧ LowerBoundForEveryTrial lowerBoundForm (reference 0) := by
  have base := the_reference_value_and_all_directional_derivatives_are_computed 0 1 (-1) (-1)
  refine ⟨base.2, ?_⟩
  intro trial active
  rw [lowerBoundForm, base.1, Data.value, numerator_is_an_actual_operator_quadratic]
  have nonzero : trial 0 ≠ 0 := active
  change (1 * trial 0 * trial 0 + (-1) * (trial 1 - 0 * trial 0) * (trial 1 - 0 * trial 0) +
    (-1) * trial 2 * trial 2) / trial 0 ^ 2 ≤ 1
  apply (div_le_iff₀ (sq_pos_of_ne_zero nonzero)).2
  nlinarith [sq_nonneg (trial 1), sq_nonneg (trial 2)]

def scaledReference (scale : Real) : Vector := scale • reference 0

def scaledTrial (scale : Real) : Vector := scale • (reference 0 + firstDirection)

theorem shrinking_the_normalization_preserves_a_nonzero_phase_error (scale : Real) (nonzero : scale ≠ 0) :
    indefinite.StationaryAt (scaledReference scale) ∧
      indefinite.AdmissibleAt (scaledTrial scale) ∧
        indefinite.value (scaledReference scale) = 1 ∧
          indefinite.value (scaledTrial scale) = 2 := by
  have referenceActive := the_reference_is_admissible 0 1 1 (-1)
  have scaledActive := (indefinite.nonzero_rescaling_preserves_admissibility (reference 0) scale nonzero).mpr
    referenceActive
  have pairing := indefinite.rescaling_the_wave_rescales_the_source_coefficient (reference 0) 1 scale
    (the_reference_satisfies_the_exact_pairing 0 1 1 (-1))
  have euler := indefinite.integral_pairing_gives_the_euler_equation _ _ scaledActive pairing
  refine ⟨indefinite.the_euler_equation_establishes_stationarity (the_operator_form_is_symmetric 0 1 1 (-1))
    _ scaledActive euler, ?_, ?_, ?_⟩
  · exact (indefinite.nonzero_rescaling_preserves_admissibility _ scale nonzero).mpr
      (by norm_num [Data.AdmissibleAt, indefinite, form, coordinate, reference, firstDirection])
  · rw [scaledReference, indefinite.nonzero_rescaling_preserves_the_actual_functional _ scale nonzero]
    exact (the_reference_value_and_all_directional_derivatives_are_computed 0 1 1 (-1)).1
  · rw [scaledTrial, indefinite.nonzero_rescaling_preserves_the_actual_functional _ scale nonzero]
    have actual := (the_two_trial_errors_come_from_one_actual_functional 0 1 1 (-1) 1).1
    norm_num at actual
    exact actual

theorem the_actual_absolute_wave_error_tends_to_zero :
    Filter.Tendsto (fun scale : Real => ‖scaledTrial scale - scaledReference scale‖)
      (nhds 0) (nhds 0) := by
  have identity (scale : Real) : scaledTrial scale - scaledReference scale = scale • firstDirection := by
    simp [scaledTrial, scaledReference, smul_add]
  have limit : Filter.Tendsto (fun scale : Real => scale • firstDirection) (nhds 0) (nhds (0 : Vector)) := by
    simpa using ((Filter.tendsto_id : Filter.Tendsto (fun scale : Real => scale)
      (nhds (0 : Real)) (nhds 0)).smul (tendsto_const_nhds (x := firstDirection)))
  simpa only [identity, norm_zero] using limit.norm

theorem small_unnormalized_wave_error_does_not_make_the_phase_error_small :
    Filter.Tendsto (fun scale : Real => ‖scaledTrial scale - scaledReference scale‖)
        LowEnergy.approach (nhds 0) ∧
      ¬Filter.Tendsto (fun scale : Real => |indefinite.value (scaledTrial scale) -
        indefinite.value (scaledReference scale)|) LowEnergy.approach (nhds 0) := by
  refine ⟨the_actual_absolute_wave_error_tends_to_zero.mono_left nhdsWithin_le_nhds, ?_⟩
  have limit : Filter.Tendsto (fun scale : Real => |indefinite.value (scaledTrial scale) -
      indefinite.value (scaledReference scale)|) LowEnergy.approach (nhds 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [show ∀ᶠ scale in LowEnergy.approach, 0 < scale from self_mem_nhdsWithin]
      with scale positive
    have values := shrinking_the_normalization_preserves_a_nonzero_phase_error scale positive.ne'
    rw [values.2.2.1, values.2.2.2]
    norm_num
  intro alleged
  haveI : LowEnergy.approach.NeBot := LowEnergy.the_positive_energy_approach_is_nontrivial
  have impossible := tendsto_nhds_unique limit alleged
  norm_num at impossible

def lowEnergyForm (momentum : Real) : Data Vector :=
  form (momentum ^ 2) (1 + momentum ^ 4) 1 (-1)

def lowEnergyExact (momentum : Real) : Vector := reference (momentum ^ 2)

def lowEnergyTrial : Vector := reference 0

def lowEnergyPhase (momentum : Real) : Real :=
  (lowEnergyForm momentum).value (lowEnergyExact momentum)

def lowEnergyTrialPhase (momentum : Real) : Real :=
  (lowEnergyForm momentum).value lowEnergyTrial

theorem the_fixed_trial_and_actual_stationary_family_have_quartic_error (momentum : Real) :
    (lowEnergyForm momentum).StationaryAt (lowEnergyExact momentum) ∧
      lowEnergyPhase momentum = 1 + momentum ^ 4 ∧
        lowEnergyTrialPhase momentum = 1 + 2 * momentum ^ 4 ∧
          lowEnergyTrialPhase momentum - lowEnergyPhase momentum = momentum ^ 4 := by
  have base := the_reference_value_and_all_directional_derivatives_are_computed
    (momentum ^ 2) (1 + momentum ^ 4) 1 (-1)
  have trial : lowEnergyTrialPhase momentum = 1 + 2 * momentum ^ 4 := by
    rw [lowEnergyTrialPhase, Data.value, lowEnergyForm, numerator_is_an_actual_operator_quadratic]
    simp [form, coordinate, lowEnergyTrial, reference]
    ring
  refine ⟨base.2, base.1, trial, ?_⟩
  change lowEnergyTrialPhase momentum -
    (form (momentum ^ 2) (1 + momentum ^ 4) 1 (-1)).value (reference (momentum ^ 2)) = momentum ^ 4
  rw [trial, base.1]
  ring

theorem actual_first_two_coefficients_do_not_erase_the_quartic_term :
    LowEnergy.HasQuarticError lowEnergyTrialPhase lowEnergyPhase ∧
      LowEnergy.HasFirstTwoCoefficients lowEnergyPhase 1 0 ∧
        (∀ momentum, 0 < momentum → lowEnergyPhase momentum ≠ 1) := by
  have remainder : LowEnergy.HasQuarticError lowEnergyPhase (fun _ => (1 : Real)) := by
    refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro momentum positive _small
    rw [(the_fixed_trial_and_actual_stationary_family_have_quartic_error momentum).2.1]
    simp [abs_of_nonneg (pow_nonneg positive.le 4)]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro momentum positive _small
    rw [(the_fixed_trial_and_actual_stationary_family_have_quartic_error momentum).2.2.2]
    simp [abs_of_nonneg (pow_nonneg positive.le 4)]
  · exact LowEnergy.a_quartic_remainder_determines_the_first_two_actual_coefficients lowEnergyPhase 1 0
      (by simpa using remainder)
  · intro momentum positive
    rw [(the_fixed_trial_and_actual_stationary_family_have_quartic_error momentum).2.1]
    have nonzero : momentum ^ 4 ≠ 0 := pow_ne_zero 4 positive.ne'
    exact fun same => nonzero (by linarith)

def LowEnergyTrialControlled : Prop :=
  (∀ momentum, (lowEnergyForm momentum).StationaryAt (lowEnergyExact momentum)) ∧
    LowEnergy.HasQuarticError lowEnergyTrialPhase lowEnergyPhase ∧
      LowEnergy.HasFirstTwoCoefficients lowEnergyPhase 1 0

def TwoParameterLawExactAtAllOrders : Prop :=
  ∀ momentum, 0 < momentum → lowEnergyPhase momentum = 1

theorem the_controlled_family_is_not_exact_at_all_orders :
    LowEnergyTrialControlled ∧ ¬TwoParameterLawExactAtAllOrders := by
  have actual := actual_first_two_coefficients_do_not_erase_the_quartic_term
  refine ⟨⟨fun momentum => (the_fixed_trial_and_actual_stationary_family_have_quartic_error momentum).1,
    actual.1, actual.2.1⟩, ?_⟩
  intro allOrders
  exact actual.2.2 1 (by norm_num) (allOrders 1 (by norm_num))

end Controls

def UniversalUpperBoundFromStationarity : Prop :=
  ∀ (data : Data Controls.Vector) (reference : Controls.Vector),
    data.Symmetric → data.StationaryAt reference → Controls.UpperBoundForEveryTrial data reference

def UniversalLowerBoundFromStationarity : Prop :=
  ∀ (data : Data Controls.Vector) (reference : Controls.Vector),
    data.Symmetric → data.StationaryAt reference → Controls.LowerBoundForEveryTrial data reference

def NoGeneralBoundDirection : Prop :=
  ¬UniversalUpperBoundFromStationarity ∧ ¬UniversalLowerBoundFromStationarity

theorem the_variational_template_does_not_supply_a_general_bound : NoGeneralBoundDirection := by
  have witness := Controls.stationarity_does_not_supply_either_bound_direction
  constructor
  · intro universal
    exact witness.2.1 (universal Controls.indefinite (Controls.reference 0)
      (Controls.the_operator_form_is_symmetric 0 1 1 (-1)) witness.1)
  · intro universal
    exact witness.2.2 (universal Controls.indefinite (Controls.reference 0)
      (Controls.the_operator_form_is_symmetric 0 1 1 (-1)) witness.1)

end
end SchwingerFunctional


open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ReductionAndOntologyPositions
open PhysicsLogic.Paradigm

universe
  uChannel uEnergy uWaveFunction uPotential uExperiment uWellShape
  uRegime uParameterization

/--
The paper-local derivation whose source is the stationary Schwinger
functional followed by the controlled zero-energy trial-wave expansion.
-/
inductive BlattJacksonEffectiveRangeDerivation where
  | stationaryFunctionalAndZeroEnergyTrial
deriving DecidableEq, Repr

/--
Blatt and Jackson's distinct source route from scattering-matrix continuation
to the deuteron pole through the measured triplet-range extraction.
-/
inductive BlattJacksonBoundStateExtractionDerivation where
  | scatteringMatrixContinuationAndEmpiricalExtraction
deriving DecidableEq, Repr

/-- Blatt and Jackson's stationary-law to analytically continued pole join. -/
inductive BlattJacksonEffectiveRangeBoundStateHandoffDerivation where
  | stationaryFunctionalScatteringMatrixPoleControlledRangeAndTripletEvidence
deriving DecidableEq, Repr

structure BlattJacksonTypes where
  Channel : Type uChannel
  Energy : Type uEnergy
  WaveFunction : Type uWaveFunction
  Potential : Type uPotential
  Experiment : Type uExperiment
  WellShape : Type uWellShape
  Regime : Type uRegime
  Parameterization : Type uParameterization

/--
Paper-local physical vocabulary. Data fields select physical objects and
numerical values; all physical, calculational, empirical, and interpretive
claims remain proposition-valued relations.
-/
structure ScatteringFramework (T : BlattJacksonTypes) where
  neutronProtonTriplet : T.Channel
  neutronProtonSinglet : T.Channel
  zeroEnergy : T.Energy
  selectedLowEnergy : T.Energy
  upperAnalyzedEnergy : T.Energy
  deuteronBoundEnergy : T.Energy

  exactScatteringWave : T.WaveFunction
  zeroEnergyTrialWave : T.WaveFunction
  firstImprovedTrialWave : T.WaveFunction
  deuteronBoundWave : T.WaveFunction

  selectedPotential : T.Potential
  squareWellPotential : T.Potential
  gaussianPotential : T.Potential
  exponentialPotential : T.Potential
  yukawaPotential : T.Potential
  neutronProtonExperiment : T.Experiment

  squareWellShape : T.WellShape
  gaussianShape : T.WellShape
  exponentialShape : T.WellShape
  yukawaShape : T.WellShape
  shapeIndependentParameterization : T.Parameterization
  nuclearRegime : T.Regime

  waveNumberSquared : T.Energy → Real
  phaseFunctionValue : T.Channel → T.Energy → Real
  shapeIndependentPhaseFunctionValue : T.Channel → T.Energy → Real
  reciprocalScatteringLength : T.Channel → Real
  effectiveRangeValue : T.Channel → Real
  bindingMomentumValue : T.Energy → Real
  scatteringMatrixValueAt : T.Channel → Complex → Complex
  phaseCotangentValueAt : T.Channel → Complex → Complex
  radialWaveValueAt : T.WaveFunction → Real → Complex
  hbar : Real
  reducedMass : Real
  radialTrialSpace : Submodule Real (Real → Real)
  potentialOperatorAt : T.Potential → radialTrialSpace →ₗ[Real] (Real → Real)
  schwingerFunctionalAt : Real → SchwingerFunctional.Data radialTrialSpace
  standingWaveProfile : T.WaveFunction → radialTrialSpace
  standingWaveAtMomentum : Real → T.WaveFunction
  positiveMomentumEnergy : Real → T.Energy
  selectedMomentum : Real
  lowEnergyMomentumRadius : Real
  equationFiveThreeRemainderValueAt : T.Channel → T.Energy → Real
  boundStateShapeCoefficientBound : T.Channel → Real
  boundStateRelativeErrorTolerance : T.Channel → T.Regime → Real
  shapeCoefficientValue : T.WellShape → T.Channel → Real
  intrinsicRangeValue : T.Potential → Real
  shapeConditionedIntrinsicRangeValue : T.WellShape → Real
  shapeConditionedWellDepthValue : T.WellShape → Real
  reportedTripletEffectiveRange : Real

  neutralSWaveChannelAt : T.Channel → T.Regime → Prop
  energyInAnalyzedRangeAt : T.Energy → T.Regime → Prop
  energyAtOrBelowAt : T.Energy → T.Energy → T.Regime → Prop
  lowEnergyRelativeToForceRangeAt :
    T.Channel → T.Energy → T.Regime → Prop
  shortRangePotentialForAt :
    T.Potential → T.Channel → T.Regime → Prop
  waveSolvesRadialEquationAt :
    T.WaveFunction → T.Potential → T.Channel → T.Energy → T.Regime → Prop
  waveHasScatteringAsymptoticsAt :
    T.WaveFunction → T.Channel → T.Energy → T.Regime → Prop
  waveHasBoundStateAsymptoticsAt :
    T.WaveFunction → T.Channel → T.Energy → T.Regime → Prop
  integralEquationEquivalentAt :
    T.WaveFunction → T.Potential → T.Channel → T.Energy → T.Regime → Prop

  phaseFunctionApproximationControlledAt :
    Real → Real → T.Channel → T.Energy → T.Regime → Prop
  shapeIndependentApproximationAccurateAt :
    T.Channel → T.Energy → T.Regime → Prop

  potentialHasShape : T.Potential → T.WellShape → Prop
  potentialAdjustedToZeroEnergyResonanceAt :
    T.Potential → T.Channel → T.Regime → Prop
  intrinsicRangeDefinedFromResonanceWaveAt :
    T.Potential → T.Channel → T.Regime → Prop
  intrinsicRangeValueCalculatedAt :
    T.Potential → T.Channel → Real → T.Regime → Prop
  sameLowEnergyParametersAt :
    T.Potential → T.Potential → T.Channel → T.Regime → Prop
  potentialsPhysicallyDistinct :
    T.Potential → T.Potential → Prop
  detailedPotentialShapeResolvedByDataAt :
    T.Experiment → T.Channel → T.Regime → Prop

  scatteringMatrixAnalyticallyContinuedAt :
    T.Channel → T.Energy → T.Regime → Prop
  deuteronBoundStateAt :
    T.Channel → T.Energy → T.Regime → Prop
  relationIsControlledApproximationAt :
    T.Channel → T.Energy → T.Regime → Prop
  epithermalCrossSectionMeasuredAt :
    T.Experiment → T.Channel → T.Regime → Prop
  coherentScatteringAmplitudeMeasuredAt :
    T.Experiment → T.Channel → T.Regime → Prop
  deuteronBindingEnergyMeasuredAt :
    T.Experiment → T.Channel → T.Energy → T.Regime → Prop
  tripletThresholdReadout :
    T.Experiment → T.Channel → T.Regime → ThresholdExtraction.Readout
  reportedTripletEffectiveRangeQualifiedAt :
    T.Experiment → T.Channel → Real → T.Regime → Prop
  singletEffectiveRangeAccuratelyDeterminedAt :
    T.Experiment → T.Channel → T.Regime → Prop
  improvedFastNeutronDataCouldDetermineSingletRangeAt :
    T.Channel → T.Regime → Prop
  existingFastNeutronDataMayContainSystematicErrorAt :
    T.Experiment → T.Regime → Prop

  improvedWaveObtainedByIterationAt :
    T.WaveFunction → T.WaveFunction → T.Channel → T.Energy →
      T.Regime → Prop
  shapeCoefficientCalculatedAt :
    T.Channel → T.Energy → T.Regime → Prop
  shapeCoefficientValueCalculatedAt :
    T.WellShape → T.Channel → T.Energy → Real → T.Regime → Prop
  shapeCoefficientIsFirstShapeSensitiveTermAt :
    T.Channel → T.Regime → Prop
  conventionalWellShapeCoefficientSmallAt :
    T.WellShape → T.Channel → T.Regime → Prop
  presentDataResolveShapeCoefficientAt :
    T.Experiment → T.Channel → T.Regime → Prop
  longTailIncreasesShapeSensitivityAt :
    T.WellShape → T.Channel → T.Regime → Prop
  tensorForceCouldChangeShapeCoefficientOrderAt :
    T.Channel → T.Regime → Prop
  tensorForceEffectOnShapeCoefficientCalculatedAt :
    T.Channel → T.Regime → Prop

  higherOrderBoundStateRelationCalculatedAt :
    T.Channel → T.Energy → T.Regime → Prop
  shapeConditionedIntrinsicRangeExtractedAt :
    T.Experiment → T.Channel → T.WellShape → Real → T.Regime → Prop
  shapeConditionedWellDepthExtractedAt :
    T.Experiment → T.Channel → T.WellShape → Real → T.Regime → Prop
  wellDepthRelationExactlySolvableAt :
    T.WellShape → T.Regime → Prop
  potentialShapeUniquelySelectedByTripletDataAt :
    T.Experiment → T.Channel → T.Regime → Prop

  protonProtonCompanionAnalysisDeferredAt : T.Regime → Prop
  tensorForceExtensionDeferredAt : T.Regime → Prop

namespace ScatteringFramework

open Filter
open scoped Topology

variable {T : BlattJacksonTypes}

/-- One source, selected potential, and profile map underlie both trial and exact waves. -/
def scatteringFamily (framework : ScatteringFramework T) : SchwingerFunctional.ScatteringFamily where
  source :=
    { hbar := framework.hbar
      reducedMass := framework.reducedMass
      waveSpace := framework.radialTrialSpace
      potentialAction := framework.potentialOperatorAt framework.selectedPotential
      functionalAt := framework.schwingerFunctionalAt }
  exactWaveAt := fun momentum => framework.standingWaveProfile (framework.standingWaveAtMomentum momentum)
  zeroEnergyTrial := framework.standingWaveProfile framework.zeroEnergyTrialWave

def physicalPhaseAt (framework : ScatteringFramework T) (momentum : Real) : Real :=
  framework.phaseFunctionValue framework.neutronProtonTriplet (framework.positiveMomentumEnergy momentum)

def SelectedStandingWaveScope (framework : ScatteringFramework T) : Prop :=
  0 < framework.selectedMomentum ∧
    framework.selectedMomentum < framework.lowEnergyMomentumRadius ∧
      framework.positiveMomentumEnergy framework.selectedMomentum = framework.selectedLowEnergy ∧
        framework.standingWaveAtMomentum framework.selectedMomentum = framework.exactScatteringWave

/-- Equations (2.3), (2.9), and (2.10), in the sine-normalized standing-wave
convention. The complex radial and cotangent readouts are the same physical
objects used by the later continuation route. No stationarity is assumed. -/
def StandingWaveReadoutOn (framework : ScatteringFramework T) : Prop :=
  framework.scatteringFamily.source.PhysicalUnits ∧
    framework.SelectedStandingWaveScope ∧
      ∀ momentum, 0 < momentum → momentum < framework.lowEnergyMomentumRadius →
        framework.waveNumberSquared (framework.positiveMomentumEnergy momentum) = momentum ^ 2 ∧
        (∀ radius, 0 ≤ radius →
          framework.radialWaveValueAt (framework.standingWaveAtMomentum momentum) radius =
            ((framework.scatteringFamily.exactWaveAt momentum).1 radius : Complex)) ∧
        Tendsto (fun radius => (framework.scatteringFamily.exactWaveAt momentum).1 radius -
          Real.sin (momentum * radius) -
            (framework.schwingerFunctionalAt momentum).overlap
              (framework.scatteringFamily.exactWaveAt momentum) * Real.cos (momentum * radius))
          atTop (𝓝 0) ∧
        framework.physicalPhaseAt momentum = momentum /
          (framework.schwingerFunctionalAt momentum).overlap (framework.scatteringFamily.exactWaveAt momentum) ∧
        framework.phaseCotangentValueAt framework.neutronProtonTriplet (momentum : Complex) =
          (((framework.schwingerFunctionalAt momentum).overlap
            (framework.scatteringFamily.exactWaveAt momentum))⁻¹ : Real)

def scatteringLengthDefinedAt (framework : ScatteringFramework T)
    (channel : T.Channel) (regime : T.Regime) : Prop :=
  channel = framework.neutronProtonTriplet ∧ regime = framework.nuclearRegime ∧
    framework.scatteringFamily.ZeroEnergyReferenceAt (framework.reciprocalScatteringLength channel)

def zeroEnergyWaveNormalizedAt (framework : ScatteringFramework T)
    (wave : T.WaveFunction) (channel : T.Channel) (regime : T.Regime) : Prop :=
  wave = framework.zeroEnergyTrialWave ∧ channel = framework.neutronProtonTriplet ∧
    regime = framework.nuclearRegime ∧ framework.waveNumberSquared framework.zeroEnergy = 0 ∧
    (∀ radius, 0 ≤ radius → framework.radialWaveValueAt wave radius =
      ((framework.standingWaveProfile wave).1 radius : Complex)) ∧
    Tendsto (fun radius => (framework.standingWaveProfile wave).1 radius +
      framework.reciprocalScatteringLength channel * radius) atTop (𝓝 1)

def zeroEnergyWaveDefinesScatteringLengthAt (framework : ScatteringFramework T)
    (wave : T.WaveFunction) (channel : T.Channel) (regime : T.Regime) : Prop :=
  wave = framework.zeroEnergyTrialWave ∧ framework.scatteringLengthDefinedAt channel regime

/-- Uniform interaction-region control after matching the exact wave's cosine
coefficient to the fixed zero-energy normalization. Absolute error before
normalization is insufficient for a homogeneous functional. -/
def zeroEnergyTrialApproximatesInteriorWaveToOrderK2At (framework : ScatteringFramework T)
    (trial exact : T.WaveFunction) (channel : T.Channel) (energy : T.Energy) (regime : T.Regime) : Prop :=
  trial = framework.zeroEnergyTrialWave ∧ exact = framework.exactScatteringWave ∧
    channel = framework.neutronProtonTriplet ∧ energy = framework.selectedLowEnergy ∧
    regime = framework.nuclearRegime ∧
    framework.scatteringFamily.UniformInteriorControlOn framework.lowEnergyMomentumRadius

def effectiveRangeDefinedAt (framework : ScatteringFramework T)
    (channel : T.Channel) (regime : T.Regime) : Prop :=
  channel = framework.neutronProtonTriplet ∧ regime = framework.nuclearRegime ∧
    framework.scatteringFamily.EffectiveRangeIntegralDefinedAt
      (framework.reciprocalScatteringLength channel) (framework.effectiveRangeValue channel)

def firstTwoPhaseExpansionCoefficientsExactAt (framework : ScatteringFramework T)
    (channel : T.Channel) (energy : T.Energy) (regime : T.Regime) : Prop :=
  channel = framework.neutronProtonTriplet ∧ energy = framework.selectedLowEnergy ∧
    regime = framework.nuclearRegime ∧
    SchwingerFunctional.LowEnergy.HasFirstTwoCoefficients framework.physicalPhaseAt
      (-framework.reciprocalScatteringLength channel) (framework.effectiveRangeValue channel / 2)

def omittedRemainderStartsAtOrderK4At (framework : ScatteringFramework T)
    (channel : T.Channel) (energy : T.Energy) (regime : T.Regime) : Prop :=
  channel = framework.neutronProtonTriplet ∧ energy = framework.selectedLowEnergy ∧
    regime = framework.nuclearRegime ∧
    SchwingerFunctional.LowEnergy.HasQuarticError framework.physicalPhaseAt
      (fun momentum => -framework.reciprocalScatteringLength channel +
        framework.effectiveRangeValue channel / 2 * momentum ^ 2)

def phaseFunctionMatchesShapeIndependentLawAt
    (framework : ScatteringFramework T)
    (channel : T.Channel) (energy : T.Energy) (regime : T.Regime) : Prop :=
  framework.phaseFunctionApproximationControlledAt
    (framework.phaseFunctionValue channel energy)
    (framework.shapeIndependentPhaseFunctionValue channel energy)
    channel energy regime

/-- Equation (1.4), with the `k^4` and higher terms excluded. -/
def NeutralEffectiveRangeLawAt
    (framework : ScatteringFramework T)
    (channel : T.Channel) (energy : T.Energy) : Prop :=
  framework.shapeIndependentPhaseFunctionValue channel energy =
    -framework.reciprocalScatteringLength channel +
      (1 / 2 : Real) * framework.waveNumberSquared energy *
        framework.effectiveRangeValue channel

def AnalyzedEnergyScope
    (framework : ScatteringFramework T) : Prop :=
  framework.energyInAnalyzedRangeAt
      framework.selectedLowEnergy framework.nuclearRegime ∧
    framework.energyInAnalyzedRangeAt
        framework.upperAnalyzedEnergy framework.nuclearRegime ∧
      framework.energyAtOrBelowAt
        framework.selectedLowEnergy framework.upperAnalyzedEnergy
          framework.nuclearRegime

def VariationalSetup
    (framework : ScatteringFramework T) : Prop :=
  framework.neutralSWaveChannelAt
      framework.neutronProtonTriplet framework.nuclearRegime ∧
    framework.AnalyzedEnergyScope ∧
      framework.shortRangePotentialForAt
          framework.selectedPotential framework.neutronProtonTriplet
            framework.nuclearRegime ∧
        framework.waveSolvesRadialEquationAt
            framework.exactScatteringWave framework.selectedPotential
              framework.neutronProtonTriplet framework.selectedLowEnergy
                framework.nuclearRegime ∧
          framework.waveHasScatteringAsymptoticsAt
              framework.exactScatteringWave framework.neutronProtonTriplet
                framework.selectedLowEnergy framework.nuclearRegime ∧
            framework.integralEquationEquivalentAt
                framework.exactScatteringWave framework.selectedPotential
                  framework.neutronProtonTriplet framework.selectedLowEnergy
                    framework.nuclearRegime

def SchwingerVariationalCalculation
    (framework : ScatteringFramework T) : Prop :=
  framework.VariationalSetup →
    framework.StandingWaveReadoutOn ∧
      framework.scatteringFamily.ExactSourceEquationsOn framework.lowEnergyMomentumRadius

def StationaryPhaseAndErrorOn (framework : ScatteringFramework T) : Prop :=
  ∀ momentum, 0 < momentum → momentum < framework.lowEnergyMomentumRadius →
    (framework.scatteringFamily.source.functionalAt momentum).StationaryAt
      (framework.scatteringFamily.exactWaveAt momentum) ∧
    (framework.scatteringFamily.source.functionalAt momentum).value
      (framework.scatteringFamily.exactWaveAt momentum) = framework.physicalPhaseAt momentum ∧
    ∀ trial : framework.scatteringFamily.source.waveSpace,
      (framework.scatteringFamily.source.functionalAt momentum).AdmissibleAt trial →
      (framework.scatteringFamily.source.functionalAt momentum).value trial - framework.physicalPhaseAt momentum =
        (framework.scatteringFamily.source.functionalAt momentum).errorNumerator
          (framework.scatteringFamily.exactWaveAt momentum)
          (trial - framework.scatteringFamily.exactWaveAt momentum) /
            (framework.scatteringFamily.source.functionalAt momentum).overlap trial ^ 2

def EstablishedVariationalFoundation
    (framework : ScatteringFramework T) : Prop :=
  framework.VariationalSetup ∧
    framework.StandingWaveReadoutOn ∧
      framework.scatteringFamily.ExactSourceEquationsOn framework.lowEnergyMomentumRadius ∧
        framework.StationaryPhaseAndErrorOn ∧ SchwingerFunctional.NoGeneralBoundDirection

theorem schwinger_functional_controls_phase_function_error
    (framework : ScatteringFramework T)
    (setup : framework.VariationalSetup)
    (calculation : framework.SchwingerVariationalCalculation) :
    framework.EstablishedVariationalFoundation := by
  obtain ⟨readout, equations⟩ := calculation setup
  refine ⟨setup, readout, equations, ?_,
    SchwingerFunctional.the_variational_template_does_not_supply_a_general_bound⟩
  intro momentum positive small
  obtain ⟨represented, interchange, integralEquation, active⟩ := equations.2 momentum positive small
  obtain ⟨_waveSquare, _radialReadout, _asymptotics, phaseReadout, _cotangent⟩ :=
    readout.2.2 momentum positive small
  have actual := framework.scatteringFamily.source
    |>.the_original_integral_equation_establishes_stationary_phase_and_quadratic_error
      momentum positive represented equations.1 interchange
        (framework.scatteringFamily.exactWaveAt momentum) active integralEquation
  have phase : (framework.schwingerFunctionalAt momentum).value
      (framework.scatteringFamily.exactWaveAt momentum) = framework.physicalPhaseAt momentum :=
    actual.1.trans phaseReadout.symm
  refine ⟨actual.2.1, phase, ?_⟩
  intro trial admissible
  rw [← phase]
  exact actual.2.2 trial admissible

theorem established_variational_foundation_has_positive_momentum_radius
    (framework : ScatteringFramework T) (foundation : framework.EstablishedVariationalFoundation) :
    0 < framework.lowEnergyMomentumRadius :=
  lt_trans foundation.2.1.2.1.1 foundation.2.1.2.1.2.1

theorem established_variational_foundation_identifies_the_selected_phase
    (framework : ScatteringFramework T) (foundation : framework.EstablishedVariationalFoundation) :
    (framework.schwingerFunctionalAt framework.selectedMomentum).StationaryAt
        (framework.standingWaveProfile framework.exactScatteringWave) ∧
      (framework.schwingerFunctionalAt framework.selectedMomentum).value
        (framework.standingWaveProfile framework.exactScatteringWave) =
          framework.phaseFunctionValue framework.neutronProtonTriplet framework.selectedLowEnergy := by
  obtain ⟨positive, small, selectedEnergy, selectedWave⟩ := foundation.2.1.2.1
  have actual := foundation.2.2.2.1 framework.selectedMomentum positive small
  simpa only [scatteringFamily, physicalPhaseAt, selectedEnergy, selectedWave] using
    And.intro actual.1 actual.2.1

theorem established_variational_foundation_has_zero_readout_error
    (framework : ScatteringFramework T) (foundation : framework.EstablishedVariationalFoundation) :
    SchwingerFunctional.LowEnergy.HasQuarticError
      framework.scatteringFamily.exactPhaseAt framework.physicalPhaseAt := by
  refine ⟨framework.lowEnergyMomentumRadius, 0,
    framework.established_variational_foundation_has_positive_momentum_radius foundation, le_rfl, ?_⟩
  intro momentum positive small
  have phase := (foundation.2.2.2.1 momentum positive small).2.1
  change |(framework.scatteringFamily.source.functionalAt momentum).value
    (framework.scatteringFamily.exactWaveAt momentum) - framework.physicalPhaseAt momentum| ≤ _
  simp only [phase, sub_self, abs_zero, zero_mul, le_refl]

/--
The zero-energy trial-wave premises that do not already assert the stationary
variational result.
-/
def ZeroEnergyTrialPhysicalSetup
    (framework : ScatteringFramework T) : Prop :=
  framework.lowEnergyRelativeToForceRangeAt
      framework.neutronProtonTriplet framework.selectedLowEnergy
        framework.nuclearRegime ∧
    framework.waveSolvesRadialEquationAt
        framework.zeroEnergyTrialWave framework.selectedPotential
          framework.neutronProtonTriplet framework.zeroEnergy
            framework.nuclearRegime ∧
      framework.zeroEnergyWaveNormalizedAt
          framework.zeroEnergyTrialWave framework.neutronProtonTriplet
            framework.nuclearRegime ∧
        framework.zeroEnergyWaveDefinesScatteringLengthAt
            framework.zeroEnergyTrialWave framework.neutronProtonTriplet
              framework.nuclearRegime

def ZeroEnergyTrialSetup
    (framework : ScatteringFramework T) : Prop :=
  framework.EstablishedVariationalFoundation ∧
    framework.lowEnergyRelativeToForceRangeAt
        framework.neutronProtonTriplet framework.selectedLowEnergy
          framework.nuclearRegime ∧
      framework.waveSolvesRadialEquationAt
          framework.zeroEnergyTrialWave framework.selectedPotential
            framework.neutronProtonTriplet framework.zeroEnergy
              framework.nuclearRegime ∧
        framework.zeroEnergyWaveNormalizedAt
            framework.zeroEnergyTrialWave framework.neutronProtonTriplet
              framework.nuclearRegime ∧
          framework.zeroEnergyWaveDefinesScatteringLengthAt
              framework.zeroEnergyTrialWave framework.neutronProtonTriplet
                framework.nuclearRegime

theorem zero_energy_trial_setup_retains_the_actual_regular_origin
    (framework : ScatteringFramework T) (setup : framework.ZeroEnergyTrialSetup) :
    framework.radialWaveValueAt framework.zeroEnergyTrialWave 0 = 0 := by
  obtain ⟨_foundation, _lowEnergy, _radialEquation, normalized, length⟩ := setup
  have origin := framework.scatteringFamily.the_regular_integral_equation_imposes_the_origin_boundary
    length.2.2.2.1
  rw [normalized.2.2.2.2.1 0 le_rfl]
  change (framework.scatteringFamily.zeroEnergyTrial.1 0 : Complex) = 0
  rw [origin]
  simp

def ZeroEnergyTrialControlCalculation
    (framework : ScatteringFramework T) : Prop :=
  framework.ZeroEnergyTrialSetup →
    framework.zeroEnergyTrialApproximatesInteriorWaveToOrderK2At
          framework.zeroEnergyTrialWave framework.exactScatteringWave
            framework.neutronProtonTriplet framework.selectedLowEnergy
              framework.nuclearRegime ∧
      framework.scatteringLengthDefinedAt
        framework.neutronProtonTriplet framework.nuclearRegime

def EffectiveRangeReductionCalculation
    (framework : ScatteringFramework T) : Prop :=
  framework.ZeroEnergyTrialSetup →
    framework.zeroEnergyTrialApproximatesInteriorWaveToOrderK2At
        framework.zeroEnergyTrialWave framework.exactScatteringWave
          framework.neutronProtonTriplet framework.selectedLowEnergy
            framework.nuclearRegime →
      framework.scatteringLengthDefinedAt
          framework.neutronProtonTriplet framework.nuclearRegime →
        framework.effectiveRangeDefinedAt
            framework.neutronProtonTriplet framework.nuclearRegime ∧
          SchwingerFunctional.LowEnergy.HasQuarticError framework.scatteringFamily.trialPhaseAt
            (fun momentum => -framework.reciprocalScatteringLength framework.neutronProtonTriplet +
              framework.effectiveRangeValue framework.neutronProtonTriplet / 2 * momentum ^ 2) ∧
            framework.NeutralEffectiveRangeLawAt
              framework.neutronProtonTriplet framework.selectedLowEnergy

theorem controlled_zero_energy_trial_has_quartic_physical_phase_error
    (framework : ScatteringFramework T) (foundation : framework.EstablishedVariationalFoundation)
    (controlled : framework.zeroEnergyTrialApproximatesInteriorWaveToOrderK2At
      framework.zeroEnergyTrialWave framework.exactScatteringWave framework.neutronProtonTriplet
        framework.selectedLowEnergy framework.nuclearRegime) :
    SchwingerFunctional.LowEnergy.HasQuarticError
      framework.scatteringFamily.trialPhaseAt framework.physicalPhaseAt := by
  have variational := framework.scatteringFamily
    |>.actual_source_equations_and_interior_control_give_a_uniform_quartic_phase_error
      framework.lowEnergyMomentumRadius
        (framework.established_variational_foundation_has_positive_momentum_radius foundation)
        foundation.2.2.1 controlled.2.2.2.2.2
  exact SchwingerFunctional.LowEnergy.independent_quartic_errors_compose_through_the_shared_paradigm
    _ _ _ variational (framework.established_variational_foundation_has_zero_readout_error foundation)

/-- The supplied integral expansion belongs to the fixed trial wave. Its
transfer to the exact physical phase and both limiting coefficients is checked. -/
theorem effective_range_trial_calculation_derives_the_physical_coefficients
    (framework : ScatteringFramework T) (setup : framework.ZeroEnergyTrialSetup)
    (controlled : framework.zeroEnergyTrialApproximatesInteriorWaveToOrderK2At
      framework.zeroEnergyTrialWave framework.exactScatteringWave framework.neutronProtonTriplet
        framework.selectedLowEnergy framework.nuclearRegime)
    (scatteringLength : framework.scatteringLengthDefinedAt framework.neutronProtonTriplet framework.nuclearRegime)
    (calculation : framework.EffectiveRangeReductionCalculation) :
    framework.effectiveRangeDefinedAt framework.neutronProtonTriplet framework.nuclearRegime ∧
      framework.firstTwoPhaseExpansionCoefficientsExactAt
        framework.neutronProtonTriplet framework.selectedLowEnergy framework.nuclearRegime ∧
      framework.NeutralEffectiveRangeLawAt framework.neutronProtonTriplet framework.selectedLowEnergy ∧
      framework.omittedRemainderStartsAtOrderK4At
        framework.neutronProtonTriplet framework.selectedLowEnergy framework.nuclearRegime := by
  obtain ⟨effectiveRange, trialExpansion, law⟩ := calculation setup controlled scatteringLength
  have transferred := framework.scatteringFamily
    |>.variational_control_and_the_trial_expansion_fix_the_physical_low_energy_coefficients
      framework.lowEnergyMomentumRadius
        (framework.reciprocalScatteringLength framework.neutronProtonTriplet)
        (framework.effectiveRangeValue framework.neutronProtonTriplet)
        (framework.established_variational_foundation_has_positive_momentum_radius setup.1)
        setup.1.2.2.1 controlled.2.2.2.2.2 trialExpansion
  have physicalRemainder :=
    SchwingerFunctional.LowEnergy.independent_quartic_errors_compose_through_the_shared_paradigm
      _ _ _ (SchwingerFunctional.LowEnergy.reversing_the_comparison_preserves_the_quartic_error _ _
        (framework.established_variational_foundation_has_zero_readout_error setup.1)) transferred
  have coefficients := SchwingerFunctional.LowEnergy.a_quartic_remainder_determines_the_first_two_actual_coefficients
    framework.physicalPhaseAt (-framework.reciprocalScatteringLength framework.neutronProtonTriplet)
      (framework.effectiveRangeValue framework.neutronProtonTriplet / 2) physicalRemainder
  exact ⟨effectiveRange, ⟨rfl, rfl, rfl, coefficients⟩, law, ⟨rfl, rfl, rfl, physicalRemainder⟩⟩

def EffectiveRangeIdentificationBridge
    (framework : ScatteringFramework T) : Prop :=
  framework.NeutralEffectiveRangeLawAt
      framework.neutronProtonTriplet framework.selectedLowEnergy →
    framework.omittedRemainderStartsAtOrderK4At
        framework.neutronProtonTriplet framework.selectedLowEnergy
          framework.nuclearRegime →
      framework.phaseFunctionMatchesShapeIndependentLawAt
        framework.neutronProtonTriplet framework.selectedLowEnergy
          framework.nuclearRegime

def EstablishedShapeIndependentLaw
    (framework : ScatteringFramework T) : Prop :=
  framework.ZeroEnergyTrialSetup ∧
    framework.zeroEnergyTrialApproximatesInteriorWaveToOrderK2At
        framework.zeroEnergyTrialWave framework.exactScatteringWave
          framework.neutronProtonTriplet framework.selectedLowEnergy
            framework.nuclearRegime ∧
      framework.scatteringLengthDefinedAt
          framework.neutronProtonTriplet framework.nuclearRegime ∧
        framework.effectiveRangeDefinedAt
            framework.neutronProtonTriplet framework.nuclearRegime ∧
          framework.firstTwoPhaseExpansionCoefficientsExactAt
              framework.neutronProtonTriplet framework.selectedLowEnergy
                framework.nuclearRegime ∧
            framework.NeutralEffectiveRangeLawAt
                framework.neutronProtonTriplet framework.selectedLowEnergy ∧
              framework.omittedRemainderStartsAtOrderK4At
                  framework.neutronProtonTriplet framework.selectedLowEnergy
                    framework.nuclearRegime ∧
                framework.phaseFunctionMatchesShapeIndependentLawAt
                    framework.neutronProtonTriplet
                      framework.selectedLowEnergy framework.nuclearRegime

/--
The selected order-`k^2` effective-range truncation interpreted in the shared
expansion-control vocabulary. `Unit` indexes the one paper-local truncation;
the physical order and remainder are retained by the predicates themselves.
-/
def effectiveRangeTruncationContext
    (framework : ScatteringFramework T) :
    EffectiveTheory.TruncationAssessmentContext Unit T.Regime where
  calculationCompleteAt := fun _ regime =>
    regime = framework.nuclearRegime ∧
      framework.firstTwoPhaseExpansionCoefficientsExactAt
          framework.neutronProtonTriplet framework.selectedLowEnergy regime ∧
        framework.NeutralEffectiveRangeLawAt
          framework.neutronProtonTriplet framework.selectedLowEnergy
  remainderControlledAt := fun _ regime =>
    regime = framework.nuclearRegime ∧
      framework.omittedRemainderStartsAtOrderK4At
          framework.neutronProtonTriplet framework.selectedLowEnergy regime ∧
        framework.phaseFunctionMatchesShapeIndependentLawAt
          framework.neutronProtonTriplet framework.selectedLowEnergy regime
  empiricallyAdequateAt := fun _ regime =>
    regime = framework.nuclearRegime ∧
      framework.shapeIndependentApproximationAccurateAt
        framework.neutronProtonTriplet framework.selectedLowEnergy regime

inductive EffectiveRangeDescription where
  | shapeIndependent
  | exact
deriving DecidableEq, Repr

def selectedEffectiveRangeSector
    (framework : ScatteringFramework T) :
    (T.Channel × T.Energy) → Prop :=
  fun observable =>
    observable =
      (framework.neutronProtonTriplet, framework.selectedLowEnergy)

/--
The selected order-`k^2` law and the exact phase function are kept as distinct
descriptions of one channel-energy observable. The agreement relation is the
paper-local variational and remainder calculation, not numerical equality.
-/
def effectiveRangePredictiveTruncationContext
    (framework : ScatteringFramework T) :
    EffectiveTheory.PredictiveTruncationContext
      Unit T.Regime EffectiveRangeDescription (T.Channel × T.Energy)
        Real Unit where
  assessment := framework.effectiveRangeTruncationContext
  truncatedDescription := fun _ => .shapeIndependent
  targetDescription := .exact
  approximation :=
    { predictions :=
        { observableIn := fun observable regime =>
            observable =
                (framework.neutronProtonTriplet,
                  framework.selectedLowEnergy) ∧
              regime = framework.nuclearRegime
          predicts := fun description observable value =>
            match description with
            | .shapeIndependent =>
                value = framework.shapeIndependentPhaseFunctionValue
                  observable.1 observable.2
            | .exact =>
                value = framework.phaseFunctionValue
                  observable.1 observable.2 }
      validity :=
        { validAt := fun description regime =>
            match description with
            | .shapeIndependent =>
                regime = framework.nuclearRegime ∧
                  framework.neutralSWaveChannelAt
                      framework.neutronProtonTriplet regime ∧
                    framework.lowEnergyRelativeToForceRangeAt
                        framework.neutronProtonTriplet
                          framework.selectedLowEnergy regime ∧
                      framework.NeutralEffectiveRangeLawAt
                        framework.neutronProtonTriplet
                          framework.selectedLowEnergy
            | .exact =>
                regime = framework.nuclearRegime ∧
                  framework.neutralSWaveChannelAt
                      framework.neutronProtonTriplet regime ∧
                    framework.energyInAnalyzedRangeAt
                      framework.selectedLowEnergy regime }
      agreesWithin := fun _ approximateValue exactValue =>
        framework.phaseFunctionApproximationControlledAt
          exactValue approximateValue framework.neutronProtonTriplet
            framework.selectedLowEnergy framework.nuclearRegime }

theorem established_effective_range_law_realizes_shared_controlled_truncation
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw) :
    framework.effectiveRangeTruncationContext.ControlledAt
      () framework.nuclearRegime := by
  rcases law with
    ⟨_setup, _interiorControl, _scatteringLength, _effectiveRange,
      coefficients, phaseLaw, remainder, phaseControl⟩
  exact
    ⟨⟨rfl, coefficients, phaseLaw⟩,
      ⟨rfl, remainder, phaseControl⟩⟩

theorem established_effective_range_law_realizes_selected_controlled_prediction
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw) :
    framework.effectiveRangePredictiveTruncationContext.approximation.ControlledApproximation
      .shapeIndependent .exact framework.nuclearRegime
        framework.selectedEffectiveRangeSector () := by
  rcases law with
    ⟨setup, _interiorControl, _scatteringLength, _effectiveRange,
      _coefficients, phaseLaw, _remainder, phaseControl⟩
  have neutral := setup.1.1.1
  have selectedEnergy := setup.1.1.2.1.1
  have lowEnergy := setup.2.1
  refine ⟨⟨rfl, neutral, lowEnergy, phaseLaw⟩,
    ⟨rfl, neutral, selectedEnergy⟩, ?_, ?_⟩
  · exact
      ⟨(framework.neutronProtonTriplet, framework.selectedLowEnergy),
        framework.phaseFunctionValue
          framework.neutronProtonTriplet framework.selectedLowEnergy,
        rfl, ⟨rfl, rfl⟩, rfl⟩
  intro observable selected observableIn exactValue exactPrediction
  rcases selected with rfl
  refine
    ⟨framework.shapeIndependentPhaseFunctionValue
        framework.neutronProtonTriplet framework.selectedLowEnergy,
      rfl, ?_⟩
  rw [exactPrediction]
  exact phaseControl

theorem established_effective_range_law_realizes_selected_accuracy_bridge
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw) :
    framework.effectiveRangePredictiveTruncationContext.TruncationAccuracyBridgeAt
      () framework.nuclearRegime framework.selectedEffectiveRangeSector
        () := by
  intro _controlled
  exact
    framework.established_effective_range_law_realizes_selected_controlled_prediction
      law

theorem established_effective_range_law_realizes_selected_predictive_truncation
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw) :
    framework.effectiveRangeTruncationContext.ControlledAt
        () framework.nuclearRegime ∧
      (framework.effectiveRangePredictiveTruncationContext.TruncationAccuracyBridgeAt
          () framework.nuclearRegime framework.selectedEffectiveRangeSector
            ()) ∧
        framework.effectiveRangePredictiveTruncationContext.approximation.ControlledApproximation
          .shapeIndependent .exact framework.nuclearRegime
            framework.selectedEffectiveRangeSector () := by
  have controlled :=
    framework.established_effective_range_law_realizes_shared_controlled_truncation
      law
  have bridge :=
    framework.established_effective_range_law_realizes_selected_accuracy_bridge
      law
  exact
    ⟨controlled, bridge,
      EffectiveTheory.controlled_truncation_yields_controlled_prediction_at_through_bridge
        framework.effectiveRangePredictiveTruncationContext ()
          framework.nuclearRegime framework.selectedEffectiveRangeSector ()
            controlled bridge⟩

theorem zero_energy_trial_yields_shape_independent_effective_range_law
    (framework : ScatteringFramework T)
    (setup : framework.ZeroEnergyTrialSetup)
    (controlCalculation : framework.ZeroEnergyTrialControlCalculation)
    (calculation : framework.EffectiveRangeReductionCalculation)
    (identification : framework.EffectiveRangeIdentificationBridge) :
    framework.EstablishedShapeIndependentLaw := by
  rcases controlCalculation setup with ⟨controlled, scatteringLength⟩
  rcases framework.effective_range_trial_calculation_derives_the_physical_coefficients
      setup controlled scatteringLength calculation with
    ⟨effectiveRange, coefficients, law, remainder⟩
  have phaseMatches := identification law remainder
  exact
    ⟨setup, controlled, scatteringLength, effectiveRange, coefficients,
      law, remainder, phaseMatches⟩

theorem established_shape_independent_law_exposes_complete_route
    (framework : ScatteringFramework T)
    (established : framework.EstablishedShapeIndependentLaw) :
    framework.ZeroEnergyTrialControlCalculation ∧
      framework.EffectiveRangeReductionCalculation ∧
        framework.EffectiveRangeIdentificationBridge := by
  rcases established with
    ⟨setup, controlled, scatteringLength, effectiveRange, coefficients,
      law, remainder, phaseMatches⟩
  have trialExpansion :=
    SchwingerFunctional.LowEnergy.independent_quartic_errors_compose_through_the_shared_paradigm
      _ _ _ (framework.controlled_zero_energy_trial_has_quartic_physical_phase_error setup.1 controlled)
        remainder.2.2.2
  exact
    ⟨fun _setup => ⟨controlled, scatteringLength⟩,
      fun _setup _controlled _scatteringLength =>
        ⟨effectiveRange, trialExpansion, law⟩,
      fun _law _remainder => phaseMatches⟩

def ConventionalWellFamily
    (framework : ScatteringFramework T) : Prop :=
  framework.potentialHasShape
      framework.squareWellPotential framework.squareWellShape ∧
    framework.potentialHasShape
        framework.gaussianPotential framework.gaussianShape ∧
      framework.potentialHasShape
          framework.exponentialPotential framework.exponentialShape ∧
        framework.potentialHasShape
          framework.yukawaPotential framework.yukawaShape

def ConventionalIntrinsicRangeCalculation
    (framework : ScatteringFramework T) : Prop :=
  framework.ConventionalWellFamily ∧
    framework.potentialAdjustedToZeroEnergyResonanceAt
        framework.squareWellPotential framework.neutronProtonTriplet
          framework.nuclearRegime ∧
      framework.potentialAdjustedToZeroEnergyResonanceAt
          framework.gaussianPotential framework.neutronProtonTriplet
            framework.nuclearRegime ∧
        framework.potentialAdjustedToZeroEnergyResonanceAt
            framework.exponentialPotential framework.neutronProtonTriplet
              framework.nuclearRegime ∧
          framework.potentialAdjustedToZeroEnergyResonanceAt
              framework.yukawaPotential framework.neutronProtonTriplet
                framework.nuclearRegime ∧
            framework.intrinsicRangeDefinedFromResonanceWaveAt
                framework.squareWellPotential framework.neutronProtonTriplet
                  framework.nuclearRegime ∧
              framework.intrinsicRangeDefinedFromResonanceWaveAt
                  framework.gaussianPotential framework.neutronProtonTriplet
                    framework.nuclearRegime ∧
                framework.intrinsicRangeDefinedFromResonanceWaveAt
                    framework.exponentialPotential
                      framework.neutronProtonTriplet
                        framework.nuclearRegime ∧
                  framework.intrinsicRangeDefinedFromResonanceWaveAt
                      framework.yukawaPotential framework.neutronProtonTriplet
                        framework.nuclearRegime ∧
                    framework.intrinsicRangeValueCalculatedAt
                        framework.squareWellPotential
                          framework.neutronProtonTriplet
                            (framework.intrinsicRangeValue
                              framework.squareWellPotential)
                                framework.nuclearRegime ∧
                      framework.intrinsicRangeValueCalculatedAt
                          framework.gaussianPotential
                            framework.neutronProtonTriplet
                              (framework.intrinsicRangeValue
                                framework.gaussianPotential)
                                  framework.nuclearRegime ∧
                        framework.intrinsicRangeValueCalculatedAt
                            framework.exponentialPotential
                              framework.neutronProtonTriplet
                                (framework.intrinsicRangeValue
                                  framework.exponentialPotential)
                                    framework.nuclearRegime ∧
                          framework.intrinsicRangeValueCalculatedAt
                              framework.yukawaPotential
                                framework.neutronProtonTriplet
                                  (framework.intrinsicRangeValue
                                    framework.yukawaPotential)
                                      framework.nuclearRegime

def IntrinsicRangeCalculation
    (framework : ScatteringFramework T) : Prop :=
  framework.EstablishedShapeIndependentLaw →
    framework.ConventionalIntrinsicRangeCalculation ∧
      framework.sameLowEnergyParametersAt
        framework.squareWellPotential framework.yukawaPotential
          framework.neutronProtonTriplet framework.nuclearRegime

def IntrinsicRangeInterpretation
    (framework : ScatteringFramework T) : Prop :=
  framework.sameLowEnergyParametersAt
      framework.squareWellPotential framework.yukawaPotential
        framework.neutronProtonTriplet framework.nuclearRegime →
    framework.potentialsPhysicallyDistinct
        framework.squareWellPotential framework.yukawaPotential ∧
      framework.squareWellPotential ≠ framework.yukawaPotential ∧
        ¬framework.detailedPotentialShapeResolvedByDataAt
          framework.neutronProtonExperiment framework.neutronProtonTriplet
            framework.nuclearRegime

def EstablishedIntrinsicRangeScope
    (framework : ScatteringFramework T) : Prop :=
  framework.ConventionalIntrinsicRangeCalculation ∧
    framework.sameLowEnergyParametersAt
        framework.squareWellPotential framework.yukawaPotential
          framework.neutronProtonTriplet framework.nuclearRegime ∧
      framework.potentialsPhysicallyDistinct
          framework.squareWellPotential framework.yukawaPotential ∧
        framework.squareWellPotential ≠ framework.yukawaPotential ∧
          ¬framework.detailedPotentialShapeResolvedByDataAt
            framework.neutronProtonExperiment framework.neutronProtonTriplet
              framework.nuclearRegime

theorem identical_low_energy_parameters_do_not_identify_well_shape
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (calculation : framework.IntrinsicRangeCalculation)
    (interpretation : framework.IntrinsicRangeInterpretation) :
    framework.EstablishedIntrinsicRangeScope := by
  rcases calculation law with ⟨rangeCalculation, sameParameters⟩
  rcases interpretation sameParameters with
    ⟨physicallyDistinct, unequal, unresolved⟩
  exact
    ⟨rangeCalculation, sameParameters, physicallyDistinct, unequal,
      unresolved⟩

/--
Selected universality semantics for the paper's square and Yukawa examples.
The shared feature is the common scattering-length/effective-range
parameterization, and the shared behavior is only the controlled low-energy
phase function. Shape-sensitive higher orders remain outside this context.
-/
def toSelectedWellUniversalityExplanationContext
    (framework : ScatteringFramework T) :
    UniversalityExplanationContext
      T.Potential T.Parameterization T.Parameterization
        (T.Channel × T.Energy × T.Regime) where
  realization :=
    { realizes := fun potential parameterization =>
        parameterization = framework.shapeIndependentParameterization ∧
          framework.sameLowEnergyParametersAt
              framework.squareWellPotential framework.yukawaPotential
                framework.neutronProtonTriplet framework.nuclearRegime ∧
            ((potential = framework.squareWellPotential ∧
                framework.potentialHasShape
                  potential framework.squareWellShape) ∨
              (potential = framework.yukawaPotential ∧
                framework.potentialHasShape
                  potential framework.yukawaShape))
      microSupports := fun potential behavior =>
        behavior =
            (framework.neutronProtonTriplet,
              framework.selectedLowEnergy, framework.nuclearRegime) ∧
          framework.sameLowEnergyParametersAt
              framework.squareWellPotential framework.yukawaPotential
                framework.neutronProtonTriplet framework.nuclearRegime ∧
            ((potential = framework.squareWellPotential ∧
                framework.potentialHasShape
                  potential framework.squareWellShape) ∨
              (potential = framework.yukawaPotential ∧
                framework.potentialHasShape
                  potential framework.yukawaShape)) ∧
              framework.phaseFunctionMatchesShapeIndependentLawAt
                framework.neutronProtonTriplet
                  framework.selectedLowEnergy framework.nuclearRegime
      macroExhibits := fun parameterization behavior =>
        parameterization = framework.shapeIndependentParameterization ∧
          behavior =
              (framework.neutronProtonTriplet,
                framework.selectedLowEnergy, framework.nuclearRegime) ∧
            framework.sameLowEnergyParametersAt
                framework.squareWellPotential framework.yukawaPotential
                  framework.neutronProtonTriplet framework.nuclearRegime ∧
              framework.phaseFunctionMatchesShapeIndependentLawAt
                framework.neutronProtonTriplet
                  framework.selectedLowEnergy framework.nuclearRegime }
  hasFeature := fun potential feature =>
    feature = framework.shapeIndependentParameterization ∧
      framework.sameLowEnergyParametersAt
          framework.squareWellPotential framework.yukawaPotential
            framework.neutronProtonTriplet framework.nuclearRegime ∧
        ((potential = framework.squareWellPotential ∧
            framework.potentialHasShape potential framework.squareWellShape) ∨
          (potential = framework.yukawaPotential ∧
            framework.potentialHasShape potential framework.yukawaShape))

theorem selected_well_realization_has_derivation_bridge
    (framework : ScatteringFramework T) :
    framework.toSelectedWellUniversalityExplanationContext.realization
      |>.DerivationBridge := by
  intro _potential _parameterization _behavior realizes supports
  exact ⟨realizes.1, supports.1, realizes.2.1, supports.2.2.2⟩

theorem square_and_yukawa_wells_realize_selected_universality_explanation
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (calculation : framework.IntrinsicRangeCalculation)
    (interpretation : framework.IntrinsicRangeInterpretation) :
    framework.toSelectedWellUniversalityExplanationContext
      |>.UniversalityExplains framework.shapeIndependentParameterization
        framework.shapeIndependentParameterization
          (framework.neutronProtonTriplet,
            framework.selectedLowEnergy, framework.nuclearRegime) := by
  have scope :=
    framework.identical_low_energy_parameters_do_not_identify_well_shape
      law calculation interpretation
  let context := framework.toSelectedWellUniversalityExplanationContext
  have multiple :
      context.realization.MultipleRealization
        framework.shapeIndependentParameterization := by
    refine
      ⟨framework.squareWellPotential, framework.yukawaPotential, ?_, ?_,
        scope.2.2.2.1⟩
    · exact ⟨rfl, scope.2.1, Or.inl ⟨rfl, scope.1.1.1⟩⟩
    · exact
        ⟨rfl, scope.2.1,
          Or.inr ⟨rfl, scope.1.1.2.2.2⟩⟩
  have shared :
      context.AllRealizersShare framework.shapeIndependentParameterization
        framework.shapeIndependentParameterization := by
    intro _potential realizes
    exact ⟨rfl, realizes.2.1, realizes.2.2⟩
  have phaseControl := law.2.2.2.2.2.2.2
  have controls :
      context.FeatureControls framework.shapeIndependentParameterization
        (framework.neutronProtonTriplet,
          framework.selectedLowEnergy, framework.nuclearRegime) := by
    intro _potential feature
    exact ⟨rfl, feature.2.1, feature.2.2, phaseControl⟩
  have derivation : context.realization.DerivationBridge := by
    intro _potential _parameterization _behavior realizes supports
    exact ⟨realizes.1, supports.1, realizes.2.1, supports.2.2.2⟩
  exact
    shared_controlling_feature_yields_universality_explanation
      context framework.shapeIndependentParameterization
        framework.shapeIndependentParameterization
          (framework.neutronProtonTriplet,
            framework.selectedLowEnergy, framework.nuclearRegime)
              multiple shared controls derivation

theorem selected_well_universality_retains_distinct_shape_scope
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (calculation : framework.IntrinsicRangeCalculation)
    (interpretation : framework.IntrinsicRangeInterpretation) :
    framework.EstablishedIntrinsicRangeScope ∧
      (framework.toSelectedWellUniversalityExplanationContext
        |>.UniversalityExplains framework.shapeIndependentParameterization
          framework.shapeIndependentParameterization
            (framework.neutronProtonTriplet,
              framework.selectedLowEnergy, framework.nuclearRegime)) := by
  exact
    ⟨framework.identical_low_energy_parameters_do_not_identify_well_shape
        law calculation interpretation,
      framework.square_and_yukawa_wells_realize_selected_universality_explanation
        law calculation interpretation⟩

def SelectedWellReductionAndAutonomousEmergence
    (framework : ScatteringFramework T) : Prop :=
  let context := framework.toSelectedWellUniversalityExplanationContext
  let behavior :=
    (framework.neutronProtonTriplet,
      framework.selectedLowEnergy, framework.nuclearRegime)
  DerivationalReductionAt
      context.realization framework.shapeIndependentParameterization behavior ∧
    AutonomousEmergenceAt
      context.realization framework.shapeIndependentParameterization behavior

theorem selected_well_universality_entails_reduction_and_autonomous_emergence
    (framework : ScatteringFramework T)
    (explanation :
      framework.toSelectedWellUniversalityExplanationContext
        |>.UniversalityExplains framework.shapeIndependentParameterization
          framework.shapeIndependentParameterization
            (framework.neutronProtonTriplet,
              framework.selectedLowEnergy, framework.nuclearRegime)) :
    DerivationalReductionAt
        framework.toSelectedWellUniversalityExplanationContext.realization
        framework.shapeIndependentParameterization
        (framework.neutronProtonTriplet,
          framework.selectedLowEnergy, framework.nuclearRegime) ∧
      AutonomousEmergenceAt
        framework.toSelectedWellUniversalityExplanationContext.realization
        framework.shapeIndependentParameterization
        (framework.neutronProtonTriplet,
          framework.selectedLowEnergy, framework.nuclearRegime) := by
  let context := framework.toSelectedWellUniversalityExplanationContext
  let behavior :=
    (framework.neutronProtonTriplet,
      framework.selectedLowEnergy, framework.nuclearRegime)
  have reduction :
      DerivationalReductionAt
        context.realization framework.shapeIndependentParameterization
          behavior :=
    ⟨framework.selected_well_realization_has_derivation_bridge,
      explanation.2.2.2.1, explanation.2.2.2.2.2⟩
  exact
    derivational_reduction_and_autonomous_emergence_are_compatible
      context.realization framework.shapeIndependentParameterization
        behavior reduction explanation.1

theorem square_and_yukawa_wells_realize_reduction_and_autonomous_emergence
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (calculation : framework.IntrinsicRangeCalculation)
    (interpretation : framework.IntrinsicRangeInterpretation) :
    DerivationalReductionAt
        framework.toSelectedWellUniversalityExplanationContext.realization
        framework.shapeIndependentParameterization
        (framework.neutronProtonTriplet,
          framework.selectedLowEnergy, framework.nuclearRegime) ∧
      AutonomousEmergenceAt
        framework.toSelectedWellUniversalityExplanationContext.realization
        framework.shapeIndependentParameterization
        (framework.neutronProtonTriplet,
          framework.selectedLowEnergy, framework.nuclearRegime) := by
  exact
    framework
      |>.selected_well_universality_entails_reduction_and_autonomous_emergence
        (framework.square_and_yukawa_wells_realize_selected_universality_explanation
          law calculation interpretation)

/--
Journal p. 26: the analytic-continuation point `k = -i gamma`
used in equations (5.1)-(5.2').
-/
def boundStateContinuationMomentumAt
    (framework : ScatteringFramework T) : Complex :=
  -Complex.I *
    (framework.bindingMomentumValue framework.deuteronBoundEnergy : Complex)

/-- The same physical parameters used by the continued phase expansion. -/
def bindingIterationData (framework : ScatteringFramework T)
    (channel : T.Channel) (energy : T.Energy) : BindingIteration.DimensionalData where
  inverseLength := framework.reciprocalScatteringLength channel
  effectiveRange := framework.effectiveRangeValue channel
  bindingMomentum := framework.bindingMomentumValue energy
  shapeRemainder := framework.equationFiveThreeRemainderValueAt channel energy
  coefficientBound := framework.boundStateShapeCoefficientBound channel

/-- Equation (5.5)'s error is computed from the actual momentum, not supplied. -/
def equationFiveFiveRemainderValueAt (framework : ScatteringFramework T)
    (channel : T.Channel) (energy : T.Energy) : Real :=
  (framework.bindingIterationData channel energy).iterationError

/-- A selected relative error budget, not an uninterpreted accuracy label. -/
def boundStateRemainderNegligibleAt (framework : ScatteringFramework T)
    (remainder : Real) (channel : T.Channel) (energy : T.Energy) (regime : T.Regime) : Prop :=
  let tolerance := framework.boundStateRelativeErrorTolerance channel regime
  0 < framework.bindingMomentumValue energy ∧ 0 ≤ tolerance ∧ tolerance < 1 ∧
    |remainder| ≤ tolerance * framework.bindingMomentumValue energy

/-- The pointwise bound underlying (5.5). A common coefficient over a
nonzero parameter interval is separately needed for the uniform order claim. -/
def boundStateRemainderIsOrderOfAt (framework : ScatteringFramework T)
    (remainder scale : Real) (channel : T.Channel) (_energy : T.Energy) (_regime : T.Regime) : Prop :=
  0 ≤ framework.boundStateShapeCoefficientBound channel ∧ 0 ≤ scale ∧
    |remainder| ≤ (5 + 48 * framework.boundStateShapeCoefficientBound channel) * scale

/-- The omitted continued phase term is bounded at order r0^3 gamma^4.
This is an explicit analytic-continuation input, not inferred from positive-energy data. -/
def boundStateShapeRemainderControlledAt (framework : ScatteringFramework T)
    (remainder : Real) (channel : T.Channel) (energy : T.Energy) : Prop :=
  0 ≤ framework.boundStateShapeCoefficientBound channel ∧
    |remainder| ≤ framework.boundStateShapeCoefficientBound channel *
      framework.effectiveRangeValue channel ^ 3 * framework.bindingMomentumValue energy ^ 4

/-- A sufficient quantitative triplet branch for the source's iteration.
The bounds 1/2 and 2 and the requested tolerance are reconstruction choices;
they are not numerical estimates claimed in the paper. -/
def BoundStatePerturbativeControlAt (framework : ScatteringFramework T) : Prop :=
  let alpha := framework.reciprocalScatteringLength framework.neutronProtonTriplet
  let r0 := framework.effectiveRangeValue framework.neutronProtonTriplet
  let gamma := framework.bindingMomentumValue framework.deuteronBoundEnergy
  let coefficient := framework.boundStateShapeCoefficientBound framework.neutronProtonTriplet
  let tolerance := framework.boundStateRelativeErrorTolerance
    framework.neutronProtonTriplet framework.nuclearRegime
  0 < alpha ∧ 0 ≤ r0 ∧ gamma ≤ 2 * alpha ∧ r0 * alpha ≤ 1 / 2 ∧
    0 ≤ tolerance ∧ tolerance < 1 ∧ coefficient * (r0 * gamma) ^ 3 ≤ tolerance

/-- Equation (5.1), evaluated at the source's lower-half-plane momentum. -/
def continuedRadialMode (framework : ScatteringFramework T) : NeutralBoundState.RadialMode where
  inverseLength := framework.bindingMomentumValue framework.deuteronBoundEnergy
  decayingAmplitude := 1
  growingAmplitude := -framework.scatteringMatrixValueAt framework.neutronProtonTriplet
    framework.boundStateContinuationMomentumAt

/-- Match the growing asymptotic coefficient of the selected actual wave.
This does not identify its regular interior with the exterior comparison. -/
def GrowingCoefficientRepresentationAt (framework : ScatteringFramework T) : Prop :=
  Tendsto (fun radius =>
      (NeutralBoundState.decayingFactor framework.continuedRadialMode.inverseLength radius : Complex) *
        (framework.radialWaveValueAt framework.deuteronBoundWave radius -
          framework.continuedRadialMode.valueAt radius)) atTop (𝓝 0)

def boundStatePoleConditionCalculatedAt (framework : ScatteringFramework T)
    (channel : T.Channel) (energy : T.Energy) (_regime : T.Regime) : Prop :=
  0 < framework.bindingMomentumValue energy ∧
    framework.scatteringMatrixValueAt channel (-Complex.I * (framework.bindingMomentumValue energy : Complex)) = 0

/--
Journal p. 26, equation (5.2): the bound state requires positive `gamma`
and a zero of the continued S matrix at `k = -i gamma`.
-/
def EquationFiveTwoPoleFormulaAt
    (framework : ScatteringFramework T) : Prop :=
  0 < framework.bindingMomentumValue framework.deuteronBoundEnergy ∧
    framework.scatteringMatrixValueAt framework.neutronProtonTriplet
      framework.boundStateContinuationMomentumAt = 0

/--
Journal p. 26, equation (5.2 prime): the same pole condition is written as
`cot delta = -i` at the continued momentum.
-/
def EquationFiveTwoPrimeCotangentFormulaAt
    (framework : ScatteringFramework T) : Prop :=
  framework.phaseCotangentValueAt framework.neutronProtonTriplet
      framework.boundStateContinuationMomentumAt =
    -Complex.I

/--
Journal p. 26, equation (5.3): `gamma ~= alpha + (1/2) r0 gamma^2`.
The paper's approximation sign is retained as an explicit remainder together
with a quantitative bound relative to the selected positive binding momentum.
-/
def EquationFiveThreeApproximateBoundStateFormulaAt
    (framework : ScatteringFramework T) : Prop :=
  let gamma := framework.bindingMomentumValue framework.deuteronBoundEnergy
  let alpha :=
    framework.reciprocalScatteringLength framework.neutronProtonTriplet
  let r0 := framework.effectiveRangeValue framework.neutronProtonTriplet
  let remainder :=
    framework.equationFiveThreeRemainderValueAt
      framework.neutronProtonTriplet framework.deuteronBoundEnergy
  gamma = alpha + (1 / 2 : Real) * r0 * gamma ^ 2 + remainder ∧
    framework.boundStateRemainderNegligibleAt remainder
      framework.neutronProtonTriplet framework.deuteronBoundEnergy
        framework.nuclearRegime

def effectiveRangeBoundStateRelationObtainedAt (framework : ScatteringFramework T)
    (channel : T.Channel) (energy : T.Energy) (regime : T.Regime) : Prop :=
  NeutralBoundState.effectiveRangeResidual (framework.reciprocalScatteringLength channel)
      (framework.effectiveRangeValue channel) (framework.bindingMomentumValue energy) =
    framework.equationFiveThreeRemainderValueAt channel energy ∧
      framework.boundStateRemainderNegligibleAt
        (framework.equationFiveThreeRemainderValueAt channel energy) channel energy regime

/--
Journal p. 26, equation (5.4): if the range correction and the retained
approximation remainder are set to zero, the selected bound momentum reduces
to the reciprocal scattering length.
-/
def EquationFiveFourZeroRangeFormulaAt
    (framework : ScatteringFramework T) : Prop :=
  framework.effectiveRangeValue framework.neutronProtonTriplet = 0 →
    framework.equationFiveThreeRemainderValueAt
        framework.neutronProtonTriplet framework.deuteronBoundEnergy = 0 →
      framework.bindingMomentumValue framework.deuteronBoundEnergy =
        framework.reciprocalScatteringLength framework.neutronProtonTriplet

/--
Journal p. 27, equation (5.5): iteration of (5.3) through
`(1/2) r0^2 alpha^3`, with the omitted term explicitly retained as
order `r0^3 alpha^4` rather than silently discarded.
-/
def EquationFiveFiveIteratedBoundStateFormulaAt
    (framework : ScatteringFramework T) : Prop :=
  let gamma := framework.bindingMomentumValue framework.deuteronBoundEnergy
  let alpha :=
    framework.reciprocalScatteringLength framework.neutronProtonTriplet
  let r0 := framework.effectiveRangeValue framework.neutronProtonTriplet
  let remainder :=
    framework.equationFiveFiveRemainderValueAt
      framework.neutronProtonTriplet framework.deuteronBoundEnergy
  gamma =
      alpha + r0 / 2 * alpha ^ 2 + r0 ^ 2 / 2 * alpha ^ 3 + remainder ∧
    framework.boundStateRemainderIsOrderOfAt remainder
      (r0 ^ 3 * alpha ^ 4) framework.neutronProtonTriplet
        framework.deuteronBoundEnergy framework.nuclearRegime

/--
The printed p. 26-27 pole and effective-range formulas. Named continuation,
pole, and approximation predicates remain route inputs, but cannot substitute
for this value-level package.
-/
def BoundStateFormulaPackageAt
    (framework : ScatteringFramework T) : Prop :=
  framework.EquationFiveTwoPoleFormulaAt ∧
    framework.EquationFiveTwoPrimeCotangentFormulaAt ∧
      framework.EquationFiveThreeApproximateBoundStateFormulaAt ∧
        framework.EquationFiveFourZeroRangeFormulaAt ∧
          framework.EquationFiveFiveIteratedBoundStateFormulaAt

/--
The displayed equation (5.3) checks the zero-range reduction (5.4) once the
range term and selected approximation remainder are set to zero.
-/
theorem equation_five_three_reduces_to_equation_five_four
    (framework : ScatteringFramework T)
    (equationFiveThree :
      framework.EquationFiveThreeApproximateBoundStateFormulaAt) :
    framework.EquationFiveFourZeroRangeFormulaAt := by
  unfold EquationFiveFourZeroRangeFormulaAt
  intro zeroRange zeroRemainder
  rcases equationFiveThree with ⟨formula, _remainderNegligible⟩
  simpa [zeroRange, zeroRemainder] using formula

/-- The S/cotangent identity has a genuine denominator condition; a
totalized value at a pole is not a physical zero of the continued S matrix. -/
def ContinuedCotangentRepresentationAt (framework : ScatteringFramework T) : Prop :=
  let cotangent := framework.phaseCotangentValueAt framework.neutronProtonTriplet
    framework.boundStateContinuationMomentumAt
  cotangent - Complex.I ≠ 0 ∧
    framework.scatteringMatrixValueAt framework.neutronProtonTriplet
      framework.boundStateContinuationMomentumAt =
        (cotangent + Complex.I) / (cotangent - Complex.I)

/-- Continue the phase expansion before deducing equation (5.3). The
negative of its phase remainder is the retained binding-relation remainder. -/
def ContinuedEffectiveRangeRepresentationAt (framework : ScatteringFramework T) : Prop :=
  let momentum := framework.boundStateContinuationMomentumAt
  let remainder := framework.equationFiveThreeRemainderValueAt
    framework.neutronProtonTriplet framework.deuteronBoundEnergy
  momentum * framework.phaseCotangentValueAt framework.neutronProtonTriplet momentum =
    -(framework.reciprocalScatteringLength framework.neutronProtonTriplet : Complex) +
      (framework.effectiveRangeValue framework.neutronProtonTriplet : Complex) / 2 * momentum ^ 2 -
      (remainder : Complex) ∧
    framework.boundStateShapeRemainderControlledAt remainder
      framework.neutronProtonTriplet framework.deuteronBoundEnergy

/-- Actual radial boundary behavior and the growing-coefficient
identification. This exact step needs no effective-range approximation. -/
def BoundStateRadialReadoutAt (framework : ScatteringFramework T) : Prop :=
  0 < framework.bindingMomentumValue framework.deuteronBoundEnergy ∧
    framework.waveNumberSquared framework.deuteronBoundEnergy =
      -(framework.bindingMomentumValue framework.deuteronBoundEnergy ^ 2) ∧
    framework.radialWaveValueAt framework.deuteronBoundWave 0 = 0 ∧
    Tendsto (framework.radialWaveValueAt framework.deuteronBoundWave) atTop (𝓝 0) ∧
    framework.GrowingCoefficientRepresentationAt ∧
    ∃ radius : Real, 0 < radius ∧ framework.radialWaveValueAt framework.deuteronBoundWave radius ≠ 0

/-- Retain the exact radial step, continued phase representation, and raw
branch/error control separately. Neither binding formula is an input. -/
def BoundStateContinuationReadoutAt (framework : ScatteringFramework T) : Prop :=
  framework.BoundStateRadialReadoutAt ∧
    framework.ContinuedCotangentRepresentationAt ∧
    framework.ContinuedEffectiveRangeRepresentationAt ∧
    framework.BoundStatePerturbativeControlAt

theorem radial_continuation_derives_source_s_matrix_zero
    (framework : ScatteringFramework T) (readout : framework.BoundStateRadialReadoutAt) :
    framework.EquationFiveTwoPoleFormulaAt := by
  have decay : Tendsto (fun radius =>
      (NeutralBoundState.decayingFactor framework.continuedRadialMode.inverseLength radius : Complex))
        atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).comp
      (NeutralBoundState.positive_inverse_length_gives_decay _ readout.1)
  have actual := decay.mul readout.2.2.2.1
  have difference := readout.2.2.2.2.1
  dsimp only [GrowingCoefficientRepresentationAt] at difference
  have scaled : Tendsto (fun radius =>
      (NeutralBoundState.decayingFactor framework.continuedRadialMode.inverseLength radius : Complex) *
        framework.continuedRadialMode.valueAt radius) atTop (𝓝 0) := by
    have subtraction := actual.sub difference
    have algebra : (fun radius =>
        (NeutralBoundState.decayingFactor framework.continuedRadialMode.inverseLength radius : Complex) *
          framework.radialWaveValueAt framework.deuteronBoundWave radius -
        (NeutralBoundState.decayingFactor framework.continuedRadialMode.inverseLength radius : Complex) *
          (framework.radialWaveValueAt framework.deuteronBoundWave radius -
            framework.continuedRadialMode.valueAt radius)) =
        (fun radius =>
          (NeutralBoundState.decayingFactor framework.continuedRadialMode.inverseLength radius : Complex) *
            framework.continuedRadialMode.valueAt radius) := by funext radius; ring
    simpa only [algebra, mul_zero, sub_self] using subtraction
  have zero := tendsto_nhds_unique
    (framework.continuedRadialMode.scaled_mode_tends_to_growing_amplitude readout.1) scaled
  refine ⟨readout.1, ?_⟩
  change -framework.scatteringMatrixValueAt framework.neutronProtonTriplet
    framework.boundStateContinuationMomentumAt = 0 at zero
  exact neg_eq_zero.mp zero

theorem radial_continuation_derives_source_cotangent
    (framework : ScatteringFramework T) (readout : framework.BoundStateRadialReadoutAt)
    (representation : framework.ContinuedCotangentRepresentationAt) :
    framework.EquationFiveTwoPrimeCotangentFormulaAt := by
  have zero := (framework.radial_continuation_derives_source_s_matrix_zero readout).2
  dsimp only [ContinuedCotangentRepresentationAt] at representation
  rw [representation.2] at zero
  have numerator := congrArg (fun value => value *
    (framework.phaseCotangentValueAt framework.neutronProtonTriplet
      framework.boundStateContinuationMomentumAt - Complex.I)) zero
  dsimp only at numerator
  rw [div_mul_cancel₀ _ representation.1, zero_mul] at numerator
  unfold EquationFiveTwoPrimeCotangentFormulaAt
  linear_combination numerator

theorem continued_shape_bound_resolves_the_selected_relative_precision
    (framework : ScatteringFramework T) (readout : framework.BoundStateRadialReadoutAt)
    (representation : framework.ContinuedEffectiveRangeRepresentationAt)
    (control : framework.BoundStatePerturbativeControlAt) :
    framework.boundStateRemainderNegligibleAt
      (framework.equationFiveThreeRemainderValueAt framework.neutronProtonTriplet
        framework.deuteronBoundEnergy)
      framework.neutronProtonTriplet framework.deuteronBoundEnergy framework.nuclearRegime := by
  rcases control with ⟨_alpha, _range, _branch, _small, toleranceNonnegative, toleranceSmall, budget⟩
  have scaled := mul_le_mul_of_nonneg_right budget readout.1.le
  have normalized :
      framework.boundStateShapeCoefficientBound framework.neutronProtonTriplet *
          (framework.effectiveRangeValue framework.neutronProtonTriplet *
            framework.bindingMomentumValue framework.deuteronBoundEnergy) ^ 3 *
          framework.bindingMomentumValue framework.deuteronBoundEnergy =
        framework.boundStateShapeCoefficientBound framework.neutronProtonTriplet *
          framework.effectiveRangeValue framework.neutronProtonTriplet ^ 3 *
          framework.bindingMomentumValue framework.deuteronBoundEnergy ^ 4 := by ring
  rw [normalized] at scaled
  exact ⟨readout.1, toleranceNonnegative, toleranceSmall, representation.2.2.trans scaled⟩

theorem continued_phase_expansion_derives_binding_formula
    (framework : ScatteringFramework T) (readout : framework.BoundStateRadialReadoutAt)
    (cotangentRepresentation : framework.ContinuedCotangentRepresentationAt)
    (representation : framework.ContinuedEffectiveRangeRepresentationAt)
    (control : framework.BoundStatePerturbativeControlAt) :
    framework.EquationFiveThreeApproximateBoundStateFormulaAt := by
  have cotangent := framework.radial_continuation_derives_source_cotangent readout cotangentRepresentation
  dsimp only [ContinuedEffectiveRangeRepresentationAt] at representation
  have equation := representation.1
  rw [cotangent] at equation
  have realEquation := congrArg Complex.re equation
  norm_num [boundStateContinuationMomentumAt, Complex.mul_re, Complex.mul_im,
    pow_two, Complex.div_re, Complex.div_im, Complex.normSq_apply] at realEquation
  refine ⟨?_, framework.continued_shape_bound_resolves_the_selected_relative_precision
    readout representation control⟩
  nlinarith [realEquation]

theorem continued_phase_and_branch_control_realize_the_iterative_inputs
    (framework : ScatteringFramework T) (readout : framework.BoundStateContinuationReadoutAt) :
    (framework.bindingIterationData framework.neutronProtonTriplet
      framework.deuteronBoundEnergy).Inputs := by
  have binding := framework.continued_phase_expansion_derives_binding_formula
    readout.1 readout.2.1 readout.2.2.1 readout.2.2.2
  rcases readout.2.2.2 with ⟨alpha, range, branch, small, _precision⟩
  refine ⟨alpha, range, readout.1.1, branch, small, readout.2.2.1.2.1, ?_,
    readout.2.2.1.2.2⟩
  dsimp [bindingIterationData, NeutralBoundState.effectiveRangeResidual]
  nlinarith [binding.1]

theorem controlled_continuation_derives_the_iterated_binding_formula
    (framework : ScatteringFramework T) (readout : framework.BoundStateContinuationReadoutAt) :
    framework.EquationFiveFiveIteratedBoundStateFormulaAt := by
  have inputs := framework.continued_phase_and_branch_control_realize_the_iterative_inputs readout
  have iteration := (framework.bindingIterationData framework.neutronProtonTriplet
    framework.deuteronBoundEnergy).the_iteration_formula_retains_its_computed_remainder inputs
  refine ⟨iteration.1, readout.2.2.1.2.1, ?_, ?_⟩
  · exact mul_nonneg (pow_nonneg readout.2.2.2.2.1 3) (pow_nonneg readout.2.2.2.1.le 4)
  · simpa only [mul_assoc] using iteration.2

theorem radial_continuation_derives_printed_bound_state_formulas
    (framework : ScatteringFramework T) (readout : framework.BoundStateContinuationReadoutAt) :
    framework.BoundStateFormulaPackageAt := by
  have binding := framework.continued_phase_expansion_derives_binding_formula
    readout.1 readout.2.1 readout.2.2.1 readout.2.2.2
  exact ⟨framework.radial_continuation_derives_source_s_matrix_zero readout.1,
    framework.radial_continuation_derives_source_cotangent readout.1 readout.2.1, binding,
    framework.equation_five_three_reduces_to_equation_five_four binding,
    framework.controlled_continuation_derives_the_iterated_binding_formula readout⟩

theorem equation_five_three_realizes_computed_bound_relation
    (framework : ScatteringFramework T)
    (binding : framework.EquationFiveThreeApproximateBoundStateFormulaAt) :
    framework.effectiveRangeBoundStateRelationObtainedAt framework.neutronProtonTriplet
      framework.deuteronBoundEnergy framework.nuclearRegime := by
  refine ⟨?_, binding.2⟩
  unfold NeutralBoundState.effectiveRangeResidual
  nlinarith [binding.1]

def BoundStateContinuationCalculation
    (framework : ScatteringFramework T) : Prop :=
  framework.EstablishedShapeIndependentLaw →
    framework.waveSolvesRadialEquationAt
        framework.deuteronBoundWave framework.selectedPotential
          framework.neutronProtonTriplet framework.deuteronBoundEnergy
            framework.nuclearRegime ∧
      framework.waveHasBoundStateAsymptoticsAt
          framework.deuteronBoundWave framework.neutronProtonTriplet
            framework.deuteronBoundEnergy framework.nuclearRegime ∧
        framework.scatteringMatrixAnalyticallyContinuedAt
          framework.neutronProtonTriplet framework.deuteronBoundEnergy
            framework.nuclearRegime ∧
        framework.BoundStateContinuationReadoutAt ∧
          framework.relationIsControlledApproximationAt
            framework.neutronProtonTriplet framework.deuteronBoundEnergy
              framework.nuclearRegime

def EstablishedBoundStateRelation
    (framework : ScatteringFramework T) : Prop :=
  framework.waveSolvesRadialEquationAt
      framework.deuteronBoundWave framework.selectedPotential
        framework.neutronProtonTriplet framework.deuteronBoundEnergy
          framework.nuclearRegime ∧
    framework.waveHasBoundStateAsymptoticsAt
        framework.deuteronBoundWave framework.neutronProtonTriplet
          framework.deuteronBoundEnergy framework.nuclearRegime ∧
      framework.scatteringMatrixAnalyticallyContinuedAt
        framework.neutronProtonTriplet framework.deuteronBoundEnergy
          framework.nuclearRegime ∧
        framework.boundStatePoleConditionCalculatedAt
          framework.neutronProtonTriplet framework.deuteronBoundEnergy
            framework.nuclearRegime ∧
          framework.effectiveRangeBoundStateRelationObtainedAt
              framework.neutronProtonTriplet framework.deuteronBoundEnergy
                framework.nuclearRegime ∧
            framework.BoundStateFormulaPackageAt ∧
              framework.relationIsControlledApproximationAt
                framework.neutronProtonTriplet framework.deuteronBoundEnergy
                  framework.nuclearRegime ∧
                framework.BoundStateContinuationReadoutAt

theorem analytic_continuation_yields_approximate_deuteron_relation
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (calculation : framework.BoundStateContinuationCalculation) :
    framework.EstablishedBoundStateRelation := by
  rcases calculation law with
    ⟨wave, asymptotics, continuation, readout, controlled⟩
  have formulas := framework.radial_continuation_derives_printed_bound_state_formulas readout
  have pole : framework.boundStatePoleConditionCalculatedAt framework.neutronProtonTriplet
      framework.deuteronBoundEnergy framework.nuclearRegime := formulas.1
  have relation := framework.equation_five_three_realizes_computed_bound_relation formulas.2.2.1
  exact
    ⟨wave, asymptotics, continuation, pole, relation, formulas, controlled, readout⟩

theorem established_bound_state_relation_retains_printed_pole_formulas
    (framework : ScatteringFramework T)
    (established : framework.EstablishedBoundStateRelation) :
    framework.BoundStateFormulaPackageAt := by
  rcases established with
    ⟨_wave, _asymptotics, _continuation, _pole, _relation, formulas,
      _controlled, _readout⟩
  exact formulas

theorem established_bound_state_relation_exposes_complete_route
    (framework : ScatteringFramework T)
    (established : framework.EstablishedBoundStateRelation) :
    framework.BoundStateContinuationCalculation := by
  rcases established with
    ⟨wave, asymptotics, continuation, _pole, _relation, _formulas, controlled, readout⟩
  exact
    fun _law =>
      ⟨wave, asymptotics, continuation, readout, controlled⟩

theorem bound_state_route_retains_actual_radial_boundary_conditions
    (framework : ScatteringFramework T) (established : framework.EstablishedBoundStateRelation) :
    framework.continuedRadialMode.NonvacuousBoundMode ∧
      framework.radialWaveValueAt framework.deuteronBoundWave 0 = 0 ∧
      framework.waveNumberSquared framework.deuteronBoundEnergy < 0 ∧
      ∃ radius : Real, 0 < radius ∧ framework.radialWaveValueAt framework.deuteronBoundWave radius ≠ 0 := by
  have readout := established.2.2.2.2.2.2.2
  have pole := framework.radial_continuation_derives_source_s_matrix_zero readout.1
  refine ⟨framework.continuedRadialMode.no_growing_component_realizes_bound_mode readout.1.1
    (by exact one_ne_zero) ?_, readout.1.2.2.1, ?_, readout.1.2.2.2.2.2⟩
  · change -framework.scatteringMatrixValueAt framework.neutronProtonTriplet
      framework.boundStateContinuationMomentumAt = 0
    rw [pole.2, neg_zero]
  · rw [readout.1.2.1]
    exact neg_neg_of_pos (sq_pos_of_pos readout.1.1)

theorem bound_state_route_exposes_range_extraction_error
    (framework : ScatteringFramework T) (established : framework.EstablishedBoundStateRelation) :
    NeutralBoundState.extractedRange (framework.reciprocalScatteringLength framework.neutronProtonTriplet)
        (framework.bindingMomentumValue framework.deuteronBoundEnergy) -
      framework.effectiveRangeValue framework.neutronProtonTriplet =
        2 / framework.bindingMomentumValue framework.deuteronBoundEnergy ^ 2 *
          framework.equationFiveThreeRemainderValueAt framework.neutronProtonTriplet
            framework.deuteronBoundEnergy := by
  have readout := established.2.2.2.2.2.2.2
  have relation := established.2.2.2.2.1
  rw [NeutralBoundState.range_extraction_error_is_scaled_binding_residual _ _ _ readout.1.1.ne',
    relation.1]

theorem bound_state_route_retains_a_quantitative_iteration_error
    (framework : ScatteringFramework T) (established : framework.EstablishedBoundStateRelation) :
    |framework.equationFiveFiveRemainderValueAt framework.neutronProtonTriplet
      framework.deuteronBoundEnergy| ≤
      (5 + 48 * framework.boundStateShapeCoefficientBound framework.neutronProtonTriplet) *
        framework.effectiveRangeValue framework.neutronProtonTriplet ^ 3 *
        framework.reciprocalScatteringLength framework.neutronProtonTriplet ^ 4 := by
  have formulas := framework.established_bound_state_relation_retains_printed_pole_formulas established
  simpa only [mul_assoc] using formulas.2.2.2.2.2.2.2

theorem bound_state_route_quantifies_the_inverse_range_extraction_error
    (framework : ScatteringFramework T) (established : framework.EstablishedBoundStateRelation) :
    |NeutralBoundState.extractedRange
        (framework.reciprocalScatteringLength framework.neutronProtonTriplet)
        (framework.bindingMomentumValue framework.deuteronBoundEnergy) -
      framework.effectiveRangeValue framework.neutronProtonTriplet| ≤
      2 * framework.boundStateShapeCoefficientBound framework.neutronProtonTriplet *
        framework.effectiveRangeValue framework.neutronProtonTriplet ^ 3 *
        framework.bindingMomentumValue framework.deuteronBoundEnergy ^ 2 := by
  have readout := established.2.2.2.2.2.2.2
  have relation := established.2.2.2.2.1
  have positive := readout.1.1
  have bound := NeutralBoundState.controlled_binding_residual_bounds_range_error
    (framework.reciprocalScatteringLength framework.neutronProtonTriplet)
    (framework.effectiveRangeValue framework.neutronProtonTriplet)
    (framework.bindingMomentumValue framework.deuteronBoundEnergy)
    (framework.boundStateShapeCoefficientBound framework.neutronProtonTriplet *
      framework.effectiveRangeValue framework.neutronProtonTriplet ^ 3 *
      framework.bindingMomentumValue framework.deuteronBoundEnergy ^ 4)
    positive (by rw [relation.1]; exact readout.2.2.1.2.2)
  convert bound using 1
  field_simp [positive.ne']

theorem the_controlled_zero_range_limit_needs_no_independent_zero_remainder_assumption
    (framework : ScatteringFramework T) (readout : framework.BoundStateContinuationReadoutAt)
    (zeroRange : framework.effectiveRangeValue framework.neutronProtonTriplet = 0) :
    framework.equationFiveThreeRemainderValueAt framework.neutronProtonTriplet
        framework.deuteronBoundEnergy = 0 ∧
      framework.bindingMomentumValue framework.deuteronBoundEnergy =
        framework.reciprocalScatteringLength framework.neutronProtonTriplet := by
  have bound := readout.2.2.1.2.2
  rw [zeroRange, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_mul] at bound
  have zeroRemainder := abs_eq_zero.mp (le_antisymm bound (abs_nonneg _))
  refine ⟨zeroRemainder, ?_⟩
  exact framework.equation_five_three_reduces_to_equation_five_four
    (framework.continued_phase_expansion_derives_binding_formula
      readout.1 readout.2.1 readout.2.2.1 readout.2.2.2) zeroRange zeroRemainder

def TripletBoundStateSetup
    (framework : ScatteringFramework T) : Prop :=
  framework.deuteronBoundStateAt
      framework.neutronProtonTriplet framework.deuteronBoundEnergy
        framework.nuclearRegime ∧
    framework.tensorForceExtensionDeferredAt framework.nuclearRegime

def TripletExtractionSetup
    (framework : ScatteringFramework T) : Prop :=
  framework.TripletBoundStateSetup ∧
    framework.epithermalCrossSectionMeasuredAt
        framework.neutronProtonExperiment framework.neutronProtonTriplet
          framework.nuclearRegime ∧
      framework.coherentScatteringAmplitudeMeasuredAt
          framework.neutronProtonExperiment framework.neutronProtonTriplet
            framework.nuclearRegime ∧
        framework.deuteronBindingEnergyMeasuredAt
            framework.neutronProtonExperiment framework.neutronProtonTriplet
              framework.deuteronBoundEnergy framework.nuclearRegime

/-- The selected central parameters refer to the same bound-state relation. -/
def TripletCentralCalibrationAt (framework : ScatteringFramework T)
    (experiment : T.Experiment) (channel : T.Channel) (regime : T.Regime) : Prop :=
  let readout := framework.tripletThresholdReadout experiment channel regime
  readout.tripletCentral⁻¹ = framework.reciprocalScatteringLength channel ∧
    readout.bindingMomentumCentral = framework.bindingMomentumValue framework.deuteronBoundEnergy

/--
Equations (6.5)-(6.6) select a central triplet length on the physical sign
branch. Equation (5.3) then fixes the central range within an explicit rounding
budget. Neither step establishes the paper's experimental uncertainty.
-/
def tripletEffectiveRangeExtractedAt (framework : ScatteringFramework T)
    (experiment : T.Experiment) (channel : T.Channel) (reportedRange : Real)
    (regime : T.Regime) : Prop :=
  (framework.tripletThresholdReadout experiment channel regime).ExtractedAt reportedRange ∧
    framework.TripletCentralCalibrationAt experiment channel regime

def TripletExtractionCalculation
    (framework : ScatteringFramework T) : Prop :=
  framework.TripletExtractionSetup →
    framework.EstablishedBoundStateRelation →
      ((framework.tripletThresholdReadout framework.neutronProtonExperiment
          framework.neutronProtonTriplet framework.nuclearRegime).ArithmeticReductionAt
            framework.reportedTripletEffectiveRange ∧
        framework.TripletCentralCalibrationAt framework.neutronProtonExperiment
          framework.neutronProtonTriplet framework.nuclearRegime) ∧
        framework.reportedTripletEffectiveRangeQualifiedAt
          framework.neutronProtonExperiment framework.neutronProtonTriplet
            framework.reportedTripletEffectiveRange framework.nuclearRegime

def EstablishedTripletExtraction
    (framework : ScatteringFramework T) : Prop :=
  framework.TripletExtractionSetup ∧
    framework.tripletEffectiveRangeExtractedAt
      framework.neutronProtonExperiment framework.neutronProtonTriplet
          framework.reportedTripletEffectiveRange framework.nuclearRegime ∧
      framework.reportedTripletEffectiveRangeQualifiedAt
        framework.neutronProtonExperiment framework.neutronProtonTriplet
          framework.reportedTripletEffectiveRange framework.nuclearRegime

theorem scattering_and_binding_data_extract_triplet_effective_range
    (framework : ScatteringFramework T)
    (setup : framework.TripletExtractionSetup)
    (boundRelation : framework.EstablishedBoundStateRelation)
    (calculation : framework.TripletExtractionCalculation) :
    framework.EstablishedTripletExtraction :=
  by
    rcases calculation setup boundRelation with ⟨⟨arithmetic, calibration⟩, qualified⟩
    exact ⟨setup, ⟨ThresholdExtraction.arithmetic_inputs_derive_a_unique_central_range
      _ _ arithmetic, calibration⟩, qualified⟩

theorem established_triplet_extraction_exposes_complete_route
    (framework : ScatteringFramework T)
    (established : framework.EstablishedTripletExtraction) :
    framework.TripletExtractionCalculation := by
  rcases established with ⟨setup, extracted, qualified⟩
  exact fun _setup _boundRelation =>
    ⟨⟨ThresholdExtraction.an_extracted_central_range_retains_its_arithmetic_inputs
      _ _ extracted.1, extracted.2⟩, qualified⟩

theorem established_triplet_extraction_retains_the_measured_central_reduction
    (framework : ScatteringFramework T) (established : framework.EstablishedTripletExtraction) :
    let readout := framework.tripletThresholdReadout framework.neutronProtonExperiment
      framework.neutronProtonTriplet framework.nuclearRegime
    ThresholdExtraction.records.RecordDeterminesValueAt () readout.record
        (framework.reciprocalScatteringLength framework.neutronProtonTriplet)⁻¹ ∧
      |framework.reportedTripletEffectiveRange - NeutralBoundState.extractedRange
        (framework.reciprocalScatteringLength framework.neutronProtonTriplet)
        (framework.bindingMomentumValue framework.deuteronBoundEnergy)| ≤ readout.rangeRoundingBudget := by
  rcases established.2.1 with ⟨extracted, inverseCalibration, bindingCalibration⟩
  have centralCalibration := congrArg (fun value : Real => value⁻¹) inverseCalibration
  simp only [inv_inv] at centralCalibration
  refine ⟨?_, ?_⟩
  · simpa only [centralCalibration] using extracted.2.2.1
  · have bound := extracted.2.2.2
    simpa only [ThresholdExtraction.Readout.rangeCentral, inverseCalibration, bindingCalibration] using bound

/-- The same calibrated central inputs support a sum of distinct error bounds. -/
theorem scattering_binding_and_rounding_control_bound_the_reported_range_error
    (framework : ScatteringFramework T)
    (setup : framework.TripletExtractionSetup)
    (boundRelation : framework.EstablishedBoundStateRelation)
    (calculation : framework.TripletExtractionCalculation) :
    |framework.reportedTripletEffectiveRange -
      framework.effectiveRangeValue framework.neutronProtonTriplet| ≤
      (framework.tripletThresholdReadout framework.neutronProtonExperiment
        framework.neutronProtonTriplet framework.nuclearRegime).rangeRoundingBudget +
        2 * framework.boundStateShapeCoefficientBound framework.neutronProtonTriplet *
          framework.effectiveRangeValue framework.neutronProtonTriplet ^ 3 *
          framework.bindingMomentumValue framework.deuteronBoundEnergy ^ 2 := by
  have extraction := framework.scattering_and_binding_data_extract_triplet_effective_range
    setup boundRelation calculation
  have rounding :=
    (framework.established_triplet_extraction_retains_the_measured_central_reduction extraction).2
  have modelError := framework.bound_state_route_quantifies_the_inverse_range_extraction_error boundRelation
  exact (abs_sub_le framework.reportedTripletEffectiveRange
    (NeutralBoundState.extractedRange
      (framework.reciprocalScatteringLength framework.neutronProtonTriplet)
      (framework.bindingMomentumValue framework.deuteronBoundEnergy))
    (framework.effectiveRangeValue framework.neutronProtonTriplet)).trans
      (add_le_add rounding modelError)


/-- Finite input bounds replace exact central calibration in this conditional route. -/
theorem finite_scattering_and_binding_records_enclose_the_effective_range
    (framework : ScatteringFramework T)
    (budgets : ThresholdExtraction.FiniteAccuracy.Budgets)
    (candidate : ThresholdExtraction.FiniteAccuracy.Configuration)
    (regular : (ThresholdExtraction.FiniteAccuracy.inputBox
      (framework.tripletThresholdReadout framework.neutronProtonExperiment
        framework.neutronProtonTriplet framework.nuclearRegime) budgets).Regular)
    (compatible : (ThresholdExtraction.FiniteAccuracy.records budgets).RecordFiberAt ()
      (ThresholdExtraction.FiniteAccuracy.reportedInputs
        (framework.tripletThresholdReadout framework.neutronProtonExperiment
          framework.neutronProtonTriplet framework.nuclearRegime)) candidate)
    (inverseLength : candidate.lengths.triplet⁻¹ =
      framework.reciprocalScatteringLength framework.neutronProtonTriplet)
    (bindingMomentum : candidate.momentum = framework.bindingMomentumValue framework.deuteronBoundEnergy)
    (boundRelation : framework.EstablishedBoundStateRelation) :
    let box := ThresholdExtraction.FiniteAccuracy.inputBox
      (framework.tripletThresholdReadout framework.neutronProtonExperiment
        framework.neutronProtonTriplet framework.nuclearRegime) budgets
    let modelError := 2 * framework.boundStateShapeCoefficientBound framework.neutronProtonTriplet *
      framework.effectiveRangeValue framework.neutronProtonTriplet ^ 3 *
      framework.bindingMomentumValue framework.deuteronBoundEnergy ^ 2
    box.rangeLower - modelError ≤ framework.effectiveRangeValue framework.neutronProtonTriplet ∧
      framework.effectiveRangeValue framework.neutronProtonTriplet ≤ box.rangeUpper + modelError := by
  have inputs := ThresholdExtraction.FiniteAccuracy.a_compatible_record_places_the_physical_inputs_in_the_box
    _ budgets candidate compatible
  have controlled := framework.bound_state_route_quantifies_the_inverse_range_extraction_error boundRelation
  apply ThresholdExtraction.FiniteAccuracy.a_controlled_model_error_enlarges_the_input_enclosure
    _ candidate.lengths candidate.momentum _ _ regular inputs
  simpa only [inverseLength, bindingMomentum] using controlled


def SingletRangeAssessment
    (framework : ScatteringFramework T) : Prop :=
  ¬framework.singletEffectiveRangeAccuratelyDeterminedAt
      framework.neutronProtonExperiment framework.neutronProtonSinglet
        framework.nuclearRegime ∧
    framework.improvedFastNeutronDataCouldDetermineSingletRangeAt
        framework.neutronProtonSinglet framework.nuclearRegime ∧
      framework.existingFastNeutronDataMayContainSystematicErrorAt
        framework.neutronProtonExperiment framework.nuclearRegime

theorem existing_data_leave_singlet_range_underdetermined
    (framework : ScatteringFramework T)
    (assessment : framework.SingletRangeAssessment) :
    ¬framework.singletEffectiveRangeAccuratelyDeterminedAt
        framework.neutronProtonExperiment framework.neutronProtonSinglet
          framework.nuclearRegime ∧
      framework.improvedFastNeutronDataCouldDetermineSingletRangeAt
          framework.neutronProtonSinglet framework.nuclearRegime :=
  ⟨assessment.1, assessment.2.1⟩

def ConventionalShapeCorrectionsSmall
    (framework : ScatteringFramework T) : Prop :=
  framework.conventionalWellShapeCoefficientSmallAt
      framework.squareWellShape framework.neutronProtonTriplet
        framework.nuclearRegime ∧
    framework.conventionalWellShapeCoefficientSmallAt
        framework.gaussianShape framework.neutronProtonTriplet
          framework.nuclearRegime ∧
      framework.conventionalWellShapeCoefficientSmallAt
          framework.exponentialShape framework.neutronProtonTriplet
            framework.nuclearRegime ∧
        framework.conventionalWellShapeCoefficientSmallAt
          framework.yukawaShape framework.neutronProtonTriplet
            framework.nuclearRegime

def ConventionalShapeCoefficientCalculationAt
    (framework : ScatteringFramework T)
    (channel : T.Channel) (energy : T.Energy)
    (regime : T.Regime) : Prop :=
  framework.shapeCoefficientValueCalculatedAt
      framework.squareWellShape channel energy
        (framework.shapeCoefficientValue framework.squareWellShape channel)
          regime ∧
    framework.shapeCoefficientValueCalculatedAt
        framework.gaussianShape channel energy
          (framework.shapeCoefficientValue framework.gaussianShape channel)
            regime ∧
      framework.shapeCoefficientValueCalculatedAt
          framework.exponentialShape channel energy
            (framework.shapeCoefficientValue
              framework.exponentialShape channel) regime ∧
        framework.shapeCoefficientValueCalculatedAt
          framework.yukawaShape channel energy
            (framework.shapeCoefficientValue framework.yukawaShape channel)
              regime

def HigherOrderShapeCalculation
    (framework : ScatteringFramework T) : Prop :=
  framework.EstablishedShapeIndependentLaw →
    framework.improvedWaveObtainedByIterationAt
        framework.zeroEnergyTrialWave framework.firstImprovedTrialWave
          framework.neutronProtonTriplet framework.selectedLowEnergy
            framework.nuclearRegime ∧
      framework.shapeCoefficientCalculatedAt
          framework.neutronProtonTriplet framework.selectedLowEnergy
            framework.nuclearRegime ∧
        framework.ConventionalShapeCoefficientCalculationAt
            framework.neutronProtonTriplet framework.selectedLowEnergy
              framework.nuclearRegime ∧
          framework.shapeCoefficientIsFirstShapeSensitiveTermAt
              framework.neutronProtonTriplet framework.nuclearRegime ∧
            framework.ConventionalWellFamily ∧
              framework.ConventionalShapeCorrectionsSmall

def ShapeCoefficientInterpretation
    (framework : ScatteringFramework T) : Prop :=
  framework.shapeCoefficientCalculatedAt
      framework.neutronProtonTriplet framework.selectedLowEnergy
        framework.nuclearRegime →
    framework.ConventionalShapeCoefficientCalculationAt
        framework.neutronProtonTriplet framework.selectedLowEnergy
          framework.nuclearRegime →
      framework.ConventionalWellFamily →
        framework.ConventionalShapeCorrectionsSmall →
          framework.shapeIndependentApproximationAccurateAt
              framework.neutronProtonTriplet framework.selectedLowEnergy
                framework.nuclearRegime ∧
            ¬framework.presentDataResolveShapeCoefficientAt
              framework.neutronProtonExperiment framework.neutronProtonTriplet
                framework.nuclearRegime ∧
              framework.longTailIncreasesShapeSensitivityAt
                  framework.yukawaShape framework.neutronProtonTriplet
                    framework.nuclearRegime ∧
                framework.tensorForceCouldChangeShapeCoefficientOrderAt
                    framework.neutronProtonTriplet framework.nuclearRegime ∧
                  ¬framework.tensorForceEffectOnShapeCoefficientCalculatedAt
                    framework.neutronProtonTriplet framework.nuclearRegime

def EstablishedHigherOrderShapeScope
    (framework : ScatteringFramework T) : Prop :=
  framework.improvedWaveObtainedByIterationAt
      framework.zeroEnergyTrialWave framework.firstImprovedTrialWave
        framework.neutronProtonTriplet framework.selectedLowEnergy
          framework.nuclearRegime ∧
    framework.shapeCoefficientCalculatedAt
        framework.neutronProtonTriplet framework.selectedLowEnergy
          framework.nuclearRegime ∧
      framework.ConventionalShapeCoefficientCalculationAt
          framework.neutronProtonTriplet framework.selectedLowEnergy
            framework.nuclearRegime ∧
        framework.shapeCoefficientIsFirstShapeSensitiveTermAt
            framework.neutronProtonTriplet framework.nuclearRegime ∧
          framework.ConventionalWellFamily ∧
            framework.ConventionalShapeCorrectionsSmall ∧
              framework.shapeIndependentApproximationAccurateAt
                  framework.neutronProtonTriplet framework.selectedLowEnergy
                    framework.nuclearRegime ∧
                ¬framework.presentDataResolveShapeCoefficientAt
                    framework.neutronProtonExperiment
                      framework.neutronProtonTriplet
                        framework.nuclearRegime ∧
                  framework.longTailIncreasesShapeSensitivityAt
                      framework.yukawaShape framework.neutronProtonTriplet
                        framework.nuclearRegime ∧
                    framework.tensorForceCouldChangeShapeCoefficientOrderAt
                        framework.neutronProtonTriplet
                          framework.nuclearRegime ∧
                      ¬framework.tensorForceEffectOnShapeCoefficientCalculatedAt
                        framework.neutronProtonTriplet framework.nuclearRegime

theorem calculated_shape_term_is_small_but_not_a_shape_measurement
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (calculation : framework.HigherOrderShapeCalculation)
    (interpretation : framework.ShapeCoefficientInterpretation) :
    framework.EstablishedHigherOrderShapeScope := by
  rcases calculation law with
    ⟨improvedWave, coefficient, coefficientValues, firstShapeTerm,
      wellFamily, smallCorrections⟩
  rcases
      interpretation coefficient coefficientValues wellFamily smallCorrections
    with
    ⟨accurate, unresolved, longTail, tensorCouldChange, tensorOpen⟩
  exact
    ⟨improvedWave, coefficient, coefficientValues, firstShapeTerm,
      wellFamily, smallCorrections, accurate, unresolved, longTail,
      tensorCouldChange, tensorOpen⟩

theorem established_higher_order_shape_scope_exposes_complete_route
    (framework : ScatteringFramework T)
    (established : framework.EstablishedHigherOrderShapeScope) :
    framework.HigherOrderShapeCalculation ∧
      framework.ShapeCoefficientInterpretation := by
  rcases established with
    ⟨improvedWave, coefficient, coefficientValues, firstShapeTerm,
      wellFamily, smallCorrections, accurate, unresolved, longTail,
      tensorCouldChange, tensorOpen⟩
  exact
    ⟨fun _law =>
        ⟨improvedWave, coefficient, coefficientValues, firstShapeTerm,
          wellFamily, smallCorrections⟩,
      fun _coefficient _coefficientValues _wellFamily _smallCorrections =>
        ⟨accurate, unresolved, longTail, tensorCouldChange, tensorOpen⟩⟩

def wellDepthParameters (framework : ScatteringFramework T) (shape : T.WellShape) :
    WellDepthInterpolation.Parameters where
  inverseScatteringLength := framework.reciprocalScatteringLength framework.neutronProtonTriplet
  effectiveRange := framework.effectiveRangeValue framework.neutronProtonTriplet
  intrinsicRange := framework.shapeConditionedIntrinsicRangeValue shape
  bindingMomentum := framework.bindingMomentumValue framework.deuteronBoundEnergy
  depth := framework.shapeConditionedWellDepthValue shape

/-- Table V is applied at the same selected physical parameters in all three
coordinates. Its reported accuracy is an explicit local input, not a global
certificate for every number in the printed intervals. -/
def ShapeInterpolationFormulaFamilyAt
    (framework : ScatteringFramework T) (shape : T.WellShape)
    (printedShape : WellDepthInterpolation.Shape) : Prop :=
  (framework.wellDepthParameters shape).ThreeCoordinateAccuracy printedShape

def ExactlySolvableConventionalWellDepthRelations
    (framework : ScatteringFramework T) : Prop :=
  framework.wellDepthRelationExactlySolvableAt
      framework.squareWellShape framework.nuclearRegime ∧
    framework.wellDepthRelationExactlySolvableAt
      framework.exponentialShape framework.nuclearRegime

def ConventionalShapeParameterExtraction
    (framework : ScatteringFramework T) : Prop :=
  framework.shapeConditionedIntrinsicRangeExtractedAt
      framework.neutronProtonExperiment framework.neutronProtonTriplet
        framework.squareWellShape
          (framework.shapeConditionedIntrinsicRangeValue
            framework.squareWellShape) framework.nuclearRegime ∧
    framework.shapeConditionedWellDepthExtractedAt
        framework.neutronProtonExperiment framework.neutronProtonTriplet
          framework.squareWellShape
            (framework.shapeConditionedWellDepthValue
              framework.squareWellShape) framework.nuclearRegime ∧
      framework.ShapeInterpolationFormulaFamilyAt
          framework.squareWellShape .square ∧
        framework.shapeConditionedIntrinsicRangeExtractedAt
            framework.neutronProtonExperiment framework.neutronProtonTriplet
              framework.gaussianShape
                (framework.shapeConditionedIntrinsicRangeValue
                  framework.gaussianShape) framework.nuclearRegime ∧
          framework.shapeConditionedWellDepthExtractedAt
              framework.neutronProtonExperiment framework.neutronProtonTriplet
                framework.gaussianShape
                  (framework.shapeConditionedWellDepthValue
                    framework.gaussianShape) framework.nuclearRegime ∧
            framework.ShapeInterpolationFormulaFamilyAt
                framework.gaussianShape .gaussian ∧
              framework.shapeConditionedIntrinsicRangeExtractedAt
                  framework.neutronProtonExperiment
                    framework.neutronProtonTriplet
                      framework.exponentialShape
                        (framework.shapeConditionedIntrinsicRangeValue
                          framework.exponentialShape)
                            framework.nuclearRegime ∧
                framework.shapeConditionedWellDepthExtractedAt
                    framework.neutronProtonExperiment
                      framework.neutronProtonTriplet
                        framework.exponentialShape
                          (framework.shapeConditionedWellDepthValue
                            framework.exponentialShape)
                              framework.nuclearRegime ∧
                  framework.ShapeInterpolationFormulaFamilyAt
                      framework.exponentialShape .exponential ∧
                    framework.shapeConditionedIntrinsicRangeExtractedAt
                        framework.neutronProtonExperiment
                          framework.neutronProtonTriplet
                            framework.yukawaShape
                              (framework.shapeConditionedIntrinsicRangeValue
                                framework.yukawaShape)
                                  framework.nuclearRegime ∧
                      framework.shapeConditionedWellDepthExtractedAt
                          framework.neutronProtonExperiment
                            framework.neutronProtonTriplet
                              framework.yukawaShape
                                (framework.shapeConditionedWellDepthValue
                                  framework.yukawaShape)
                                    framework.nuclearRegime ∧
                        framework.ShapeInterpolationFormulaFamilyAt
                          framework.yukawaShape .yukawa

def HigherOrderDeuteronCalculation
    (framework : ScatteringFramework T) : Prop :=
  framework.EstablishedTripletExtraction →
    framework.EstablishedHigherOrderShapeScope →
      framework.EstablishedIntrinsicRangeScope →
        framework.higherOrderBoundStateRelationCalculatedAt
            framework.neutronProtonTriplet framework.deuteronBoundEnergy
              framework.nuclearRegime ∧
          framework.ConventionalShapeParameterExtraction ∧
            framework.ExactlySolvableConventionalWellDepthRelations

def HigherOrderDeuteronInterpretation
    (framework : ScatteringFramework T) : Prop :=
  framework.ConventionalShapeParameterExtraction →
    ¬framework.potentialShapeUniquelySelectedByTripletDataAt
        framework.neutronProtonExperiment framework.neutronProtonTriplet
          framework.nuclearRegime

def EstablishedHigherOrderDeuteronAssessment
    (framework : ScatteringFramework T) : Prop :=
  framework.higherOrderBoundStateRelationCalculatedAt
      framework.neutronProtonTriplet framework.deuteronBoundEnergy
        framework.nuclearRegime ∧
    framework.ConventionalShapeParameterExtraction ∧
      framework.ExactlySolvableConventionalWellDepthRelations ∧
        ¬framework.potentialShapeUniquelySelectedByTripletDataAt
          framework.neutronProtonExperiment framework.neutronProtonTriplet
            framework.nuclearRegime

theorem higher_order_bound_state_analysis_yields_shape_conditioned_parameters
    (framework : ScatteringFramework T)
    (triplet : framework.EstablishedTripletExtraction)
    (higher : framework.EstablishedHigherOrderShapeScope)
    (intrinsic : framework.EstablishedIntrinsicRangeScope)
    (calculation : framework.HigherOrderDeuteronCalculation)
    (interpretation : framework.HigherOrderDeuteronInterpretation) :
    framework.EstablishedHigherOrderDeuteronAssessment := by
  rcases calculation triplet higher intrinsic with
    ⟨boundStateRelation, parameterExtraction, exactSolutions⟩
  exact
    ⟨boundStateRelation, parameterExtraction, exactSolutions,
      interpretation parameterExtraction⟩

def PaperScopeQualifications
    (framework : ScatteringFramework T) : Prop :=
  framework.protonProtonCompanionAnalysisDeferredAt
      framework.nuclearRegime ∧
    framework.tensorForceExtensionDeferredAt framework.nuclearRegime

/-- Paper-local realization of the shared effective-range component. -/
def toLowEnergyEffectiveRangeContext
    (framework : ScatteringFramework T) :
    LowEnergyEffectiveRangeContext
      T.Channel T.Energy T.Regime T.Parameterization where
  selectedChannel := framework.neutronProtonTriplet
  selectedZeroEnergy := framework.zeroEnergy
  selectedEnergy := framework.selectedLowEnergy
  selectedRegime := framework.nuclearRegime
  selectedTwoParameterLaw := framework.shapeIndependentParameterization
  validity :=
    { validAt := fun channelEnergy regime =>
        channelEnergy.1 = framework.neutronProtonTriplet ∧
          regime = framework.nuclearRegime ∧
            framework.energyInAnalyzedRangeAt channelEnergy.2 regime }
  neutralSWaveChannelAt := framework.neutralSWaveChannelAt
  shortRangeInteractionAt := fun channel regime =>
    framework.shortRangePotentialForAt
      framework.selectedPotential channel regime
  lowEnergyRelativeToInteractionRangeAt :=
    framework.lowEnergyRelativeToForceRangeAt
  zeroEnergyReferenceControlledAt := fun channel zero energy regime =>
    zero = framework.zeroEnergy ∧
      framework.zeroEnergyTrialApproximatesInteriorWaveToOrderK2At
        framework.zeroEnergyTrialWave framework.exactScatteringWave
          channel energy regime
  scatteringLengthDefinedAt := framework.scatteringLengthDefinedAt
  effectiveRangeDefinedAt := framework.effectiveRangeDefinedAt
  twoParameterPhaseLawObtainedAt := fun parameterization channel energy regime =>
    parameterization = framework.shapeIndependentParameterization ∧
      framework.NeutralEffectiveRangeLawAt channel energy ∧
        framework.phaseFunctionMatchesShapeIndependentLawAt
          channel energy regime
  higherOrderCorrectionCalculatedAt := fun channel energy regime =>
    framework.shapeCoefficientCalculatedAt channel energy regime ∧
      framework.ConventionalShapeCoefficientCalculationAt
        channel energy regime
  higherOrderCorrectionSmallAt := fun channel energy regime =>
    framework.shapeIndependentApproximationAccurateAt channel energy regime ∧
      framework.conventionalWellShapeCoefficientSmallAt
        framework.squareWellShape channel regime ∧
      framework.conventionalWellShapeCoefficientSmallAt
        framework.gaussianShape channel regime ∧
      framework.conventionalWellShapeCoefficientSmallAt
        framework.exponentialShape channel regime ∧
      framework.conventionalWellShapeCoefficientSmallAt
        framework.yukawaShape channel regime
  detailedInteractionShapeResolvedAt := fun channel _energy regime =>
    framework.presentDataResolveShapeCoefficientAt
      framework.neutronProtonExperiment channel regime

def effectiveRangeReductionModel
    (framework : ScatteringFramework T) :
    EffectiveRangeReductionCalculationModel
      T.Channel T.Energy T.Regime T.Parameterization :=
  framework.toLowEnergyEffectiveRangeContext.selectedModel

theorem effective_range_reduction_model_retains_paper_semantics
    (framework : ScatteringFramework T) :
    framework.toLowEnergyEffectiveRangeContext
      |>.SelectedEffectiveRangeReductionSemanticsAt
        framework.effectiveRangeReductionModel :=
  rfl

def toLowEnergyEffectiveRangeInterpretation
    (framework : ScatteringFramework T) :
    EffectiveRangeReductionInterpretation
      (ScatteringFramework T) T.Channel
      T.Channel T.Energy T.Regime T.Parameterization where
  theoryUsesEffectiveRangeModel := fun theory model =>
    theory = framework ∧
      model = framework.effectiveRangeReductionModel
  effectiveRangeModelRepresentsWorld := fun model world =>
    model = framework.effectiveRangeReductionModel ∧
      world = model.channel ∧
        framework.neutralSWaveChannelAt world model.regime ∧
          framework.shortRangePotentialForAt
            framework.selectedPotential world model.regime
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.toLowEnergyEffectiveRangeContext.SharedClaimHoldsAt
        model claim
  physicalClaim := fun world model claim =>
    world = model.channel ∧
      framework.toLowEnergyEffectiveRangeContext.SharedClaimHoldsAt
        model claim

/--
Blatt and Jackson's paper-local pre-calculation setup for the shared
reduction. It fixes the neutral S-wave, short-range, analyzed-energy, and
low-energy premises, but assumes neither the Schwinger calculation nor any
two-parameter, higher-order, accuracy, or shape output.
-/
def SharedLowEnergyEffectiveRangeGroundingSetup
    (framework : ScatteringFramework T) : Prop :=
  framework.neutralSWaveChannelAt
      framework.neutronProtonTriplet framework.nuclearRegime ∧
    framework.shortRangePotentialForAt
        framework.selectedPotential framework.neutronProtonTriplet
          framework.nuclearRegime ∧
      framework.energyInAnalyzedRangeAt
          framework.selectedLowEnergy framework.nuclearRegime ∧
        framework.lowEnergyRelativeToForceRangeAt
          framework.neutronProtonTriplet framework.selectedLowEnergy
            framework.nuclearRegime

theorem shared_grounding_setup_selects_low_energy_effective_range_setup
    (framework : ScatteringFramework T)
    (setup : framework.SharedLowEnergyEffectiveRangeGroundingSetup) :
    framework.toLowEnergyEffectiveRangeContext
      |>.SelectedLowEnergyEffectiveRangeSetupAt
        framework.effectiveRangeReductionModel := by
  rcases setup with ⟨neutral, shortRange, analyzedEnergy, lowEnergy⟩
  exact
    ⟨rfl,
      ⟨⟨rfl, rfl, analyzedEnergy⟩, neutral, shortRange, lowEnergy⟩⟩

/--
The shared setup recovers only the neutral S-wave, analyzed-energy,
short-range, and low-energy premises common to both source papers. The
Schwinger functional, exact wave, trial wave, and asymptotic facts remain
paper-local inputs of Blatt-Jackson's reduction.
-/
theorem shared_low_energy_setup_recovers_zero_energy_trial_setup
    (framework : ScatteringFramework T)
    (zeroSetup : framework.ZeroEnergyTrialSetup)
    (sharedSetup :
      framework.effectiveRangeReductionModel.LowEnergySetup) :
    framework.ZeroEnergyTrialSetup := by
  rcases zeroSetup with
    ⟨variational, _storedLowEnergy, zeroWave, normalized, definesLength⟩
  rcases variational with
    ⟨variationalSetup, readout, equations, stationaryPhaseError, noGeneralBound⟩
  rcases variationalSetup with
    ⟨_storedNeutral, analyzedScope, _storedShortRange, radialWave,
      scatteringAsymptotics, integralEquation⟩
  rcases analyzedScope with
    ⟨_storedSelectedEnergy, upperEnergy, belowUpper⟩
  rcases sharedSetup with
    ⟨valid, sharedNeutral, sharedShortRange, sharedLowEnergy⟩
  rcases valid with ⟨_channel, _regime, selectedEnergy⟩
  exact
    ⟨⟨⟨sharedNeutral, ⟨selectedEnergy, upperEnergy, belowUpper⟩,
        sharedShortRange, radialWave, scatteringAsymptotics,
        integralEquation⟩,
      readout, equations, stationaryPhaseError, noGeneralBound⟩,
      sharedLowEnergy, zeroWave, normalized, definesLength⟩

/--
An established shared parent reduction can be replayed back into the
paper-local shape-independent law. The shared certificate supplies the
selected setup, controlled reference, and phase-law output. The paper-local
coefficient and remainder outputs remain explicit without storing the
Blatt-Jackson calculation functions in the completed result.
-/
theorem shared_established_two_parameter_law_recovers_shape_independent_law
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (sharedLaw :
      framework.toLowEnergyEffectiveRangeContext
        |>.EstablishedTwoParameterEffectiveRangeLawAt
          framework.effectiveRangeReductionModel) :
    framework.EstablishedShapeIndependentLaw := by
  rcases law with
    ⟨zeroSetup, _cachedReferenceControlled, _cachedScatteringLength,
      _cachedEffectiveRange, coefficients, _cachedPhaseLaw,
      remainder, _cachedPhaseMatches⟩
  have sharedSetup := sharedLaw.2.1
  have replayedZeroSetup :=
    framework.shared_low_energy_setup_recovers_zero_energy_trial_setup
      zeroSetup sharedSetup
  rcases sharedLaw.2.2.1 with
    ⟨_zeroEnergy, referenceControlled⟩
  have scatteringLength := sharedLaw.2.2.2.1
  have effectiveRange := sharedLaw.2.2.2.2.1
  rcases sharedLaw.2.2.2.2.2 with
    ⟨_parameterization, phaseLaw, phaseMatches⟩
  exact
    ⟨replayedZeroSetup, referenceControlled, scatteringLength,
      effectiveRange, coefficients, phaseLaw, remainder, phaseMatches⟩

/--
Blatt and Jackson's established shape-independent order-`k^2` law supplies the
shared parent used by their bound-state extraction before Section VII's later
shape-term analysis.
-/
theorem established_shape_independent_law_establishes_shared_two_parameter_law
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw) :
    framework.toLowEnergyEffectiveRangeContext
      |>.EstablishedTwoParameterEffectiveRangeLawAt
        framework.effectiveRangeReductionModel := by
  rcases law with
    ⟨zeroSetup, referenceControlled, scatteringLength, effectiveRange,
      _coefficients, phaseLaw, _remainder, phaseMatches⟩
  have variationalSetup := zeroSetup.1.1
  have analyzedScope := variationalSetup.2.1
  exact
    ⟨rfl,
      ⟨⟨rfl, rfl, analyzedScope.1⟩, variationalSetup.1,
        variationalSetup.2.2.1, zeroSetup.2.1⟩,
      ⟨rfl, referenceControlled⟩,
      scatteringLength,
      effectiveRange,
      ⟨rfl, phaseLaw, phaseMatches⟩⟩

/--
Raw paper premises that realize Blatt and Jackson's particular derivation.
The token cannot be supplied merely from an effective-range law with the same
output.
-/
def BlattJacksonEffectiveRangeDerivationObtains
    (framework : ScatteringFramework T) :
    BlattJacksonEffectiveRangeDerivation → Prop
  | .stationaryFunctionalAndZeroEnergyTrial =>
      framework.VariationalSetup ∧
        framework.SchwingerVariationalCalculation ∧
          framework.ZeroEnergyTrialPhysicalSetup ∧
            framework.ZeroEnergyTrialControlCalculation ∧
              framework.EffectiveRangeReductionCalculation ∧
                framework.EffectiveRangeIdentificationBridge ∧
                  framework.HigherOrderShapeCalculation ∧
                    framework.ShapeCoefficientInterpretation

theorem established_local_routes_make_shared_reduction_applicable
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (higher : framework.EstablishedHigherOrderShapeScope) :
    framework.toLowEnergyEffectiveRangeContext
      |>.EffectiveRangeReductionRouteApplicableAt
        framework.effectiveRangeReductionModel := by
  let model := framework.effectiveRangeReductionModel
  rcases framework.established_shape_independent_law_exposes_complete_route law
      with
    ⟨controlCalculation, reductionCalculation, identification⟩
  rcases framework.established_higher_order_shape_scope_exposes_complete_route
      higher with
    ⟨higherCalculation, shapeInterpretation⟩
  rcases law with
    ⟨zeroSetup, _cachedReferenceControlled, _cachedScatteringLength,
      _cachedEffectiveRange, _cachedCoefficients, _cachedPhaseLaw,
      _cachedRemainder, _cachedPhaseMatches⟩
  have variationalSetup := zeroSetup.1.1
  have neutral := variationalSetup.1
  have analyzedScope := variationalSetup.2.1
  have shortRange := variationalSetup.2.2.1
  have lowEnergy := zeroSetup.2.1
  have selected :
      framework.toLowEnergyEffectiveRangeContext
        |>.SelectedEffectiveRangeReductionSemanticsAt model :=
    framework.effective_range_reduction_model_retains_paper_semantics
  have setup : model.LowEnergySetup := by
    exact
      ⟨⟨rfl, rfl, analyzedScope.1⟩, neutral, shortRange, lowEnergy⟩
  refine ⟨selected, setup, ?_, ?_, ?_⟩
  · intro sharedSetup
    have replayedZeroSetup :=
      framework.shared_low_energy_setup_recovers_zero_energy_trial_setup
        zeroSetup sharedSetup
    rcases controlCalculation replayedZeroSetup with
      ⟨referenceControlled, scatteringLength⟩
    exact ⟨⟨rfl, referenceControlled⟩, scatteringLength⟩
  · intro sharedSetup reference scatteringLength
    have replayedZeroSetup :=
      framework.shared_low_energy_setup_recovers_zero_energy_trial_setup
        zeroSetup sharedSetup
    rcases reference with ⟨_zeroEnergy, referenceControlled⟩
    rcases
        framework.effective_range_trial_calculation_derives_the_physical_coefficients
          replayedZeroSetup referenceControlled scatteringLength reductionCalculation
      with
      ⟨effectiveRange, _coefficients, phaseLaw, remainder⟩
    exact
      ⟨effectiveRange, ⟨rfl, phaseLaw, identification phaseLaw remainder⟩⟩
  · intro sharedSetup sharedLaw
    have replayedZeroSetup :=
      framework.shared_low_energy_setup_recovers_zero_energy_trial_setup
        zeroSetup sharedSetup
    rcases sharedLaw with ⟨_parameterization, phaseLaw, phaseMatches⟩
    rcases controlCalculation replayedZeroSetup with
      ⟨replayedReferenceControlled, replayedScatteringLength⟩
    rcases
        framework.effective_range_trial_calculation_derives_the_physical_coefficients
          replayedZeroSetup replayedReferenceControlled replayedScatteringLength reductionCalculation
      with
      ⟨effectiveRange, coefficients, _replayedPhaseLaw,
        remainder⟩
    have lawFromShared : framework.EstablishedShapeIndependentLaw :=
      ⟨replayedZeroSetup, replayedReferenceControlled,
        replayedScatteringLength,
        effectiveRange, coefficients, phaseLaw, remainder, phaseMatches⟩
    rcases higherCalculation lawFromShared with
      ⟨_improvedWave, coefficient, coefficientValues, _firstShapeTerm,
        wellFamily, smallCorrections⟩
    rcases
        shapeInterpretation coefficient coefficientValues wellFamily
          smallCorrections
      with
      ⟨accurate, unresolved, _longTail, _tensorCouldChange, _tensorOpen⟩
    exact
      ⟨⟨coefficient, coefficientValues⟩,
        ⟨accurate, smallCorrections⟩, unresolved⟩

/-
Source: original PDF pp. 20-25, equations (2.11) and (3.8)-(3.9). The
stationary Schwinger functional makes the phase-functional error quadratic;
the zero-energy trial wave then controls the first two low-energy
coefficients, and the separately calculated shape term bounds the scope of
the reduction.
-/
theorem blatt_jackson_source_inputs_make_shared_reduction_applicable
    (framework : ScatteringFramework T)
    (variationalSetup : framework.VariationalSetup)
    (variationalCalculation : framework.SchwingerVariationalCalculation)
    (trialSetup : framework.ZeroEnergyTrialPhysicalSetup)
    (controlCalculation : framework.ZeroEnergyTrialControlCalculation)
    (calculation : framework.EffectiveRangeReductionCalculation)
    (identification : framework.EffectiveRangeIdentificationBridge)
    (higherCalculation : framework.HigherOrderShapeCalculation)
    (shapeInterpretation : framework.ShapeCoefficientInterpretation) :
    framework.toLowEnergyEffectiveRangeContext
      |>.EffectiveRangeReductionRouteApplicableAt
        framework.effectiveRangeReductionModel := by
  have foundation :=
    framework.schwinger_functional_controls_phase_function_error
      variationalSetup variationalCalculation
  have setup : framework.ZeroEnergyTrialSetup :=
    ⟨foundation, trialSetup⟩
  have law :=
    framework.zero_energy_trial_yields_shape_independent_effective_range_law
      setup controlCalculation calculation identification
  have higher :=
    framework.calculated_shape_term_is_small_but_not_a_shape_measurement
      law higherCalculation shapeInterpretation
  exact
    framework.established_local_routes_make_shared_reduction_applicable
      law higher

/--
Blatt-Jackson's raw stationary-functional inputs structurally explain the
selected controlled phase behavior without consuming an established endpoint
or derivational-reduction wrapper.
-/
theorem
    blatt_jackson_source_inputs_realize_structural_effective_range_reduction_explanation
    (framework : ScatteringFramework T)
    (variationalSetup : framework.VariationalSetup)
    (variationalCalculation : framework.SchwingerVariationalCalculation)
    (trialSetup : framework.ZeroEnergyTrialPhysicalSetup)
    (controlCalculation : framework.ZeroEnergyTrialControlCalculation)
    (calculation : framework.EffectiveRangeReductionCalculation)
    (identification : framework.EffectiveRangeIdentificationBridge)
    (higherCalculation : framework.HigherOrderShapeCalculation)
    (shapeInterpretation : framework.ShapeCoefficientInterpretation) :
    framework.toLowEnergyEffectiveRangeContext
      |>.DirectStructuralEffectiveRangeReductionExplanationAt
        framework.effectiveRangeReductionModel :=
  framework.toLowEnergyEffectiveRangeContext
    |>.applicable_route_realizes_structural_effective_range_reduction_explanation
      (framework.blatt_jackson_source_inputs_make_shared_reduction_applicable
        variationalSetup variationalCalculation trialSetup controlCalculation
          calculation identification higherCalculation shapeInterpretation)

/--
Blatt-Jackson's typed stationary-functional source reconstructs the raw
shared route rather than storing an established reduction or explanation.
-/
theorem blatt_jackson_source_derivation_makes_shared_reduction_applicable
    (framework : ScatteringFramework T)
    (source :
      framework.BlattJacksonEffectiveRangeDerivationObtains
        .stationaryFunctionalAndZeroEnergyTrial) :
    framework.toLowEnergyEffectiveRangeContext
      |>.EffectiveRangeReductionRouteApplicableAt
        framework.effectiveRangeReductionModel := by
  rcases source with
    ⟨variationalSetup, variationalCalculation, trialSetup,
      controlCalculation, calculation, identification, higherCalculation,
      shapeInterpretation⟩
  exact
    framework.blatt_jackson_source_inputs_make_shared_reduction_applicable
      variationalSetup variationalCalculation trialSetup controlCalculation
        calculation identification higherCalculation shapeInterpretation

/--
Blatt-Jackson's typed stationary-functional source realizes the stricter
source-sensitive structural explanation without identifying it with Bethe's
comparison-and-replacement route.
-/
theorem
    blatt_jackson_source_inputs_realize_source_structural_effective_range_reduction_explanation
    (framework : ScatteringFramework T)
    (source :
      framework.BlattJacksonEffectiveRangeDerivationObtains
        .stationaryFunctionalAndZeroEnergyTrial) :
    framework.toLowEnergyEffectiveRangeContext
      |>.DirectSourceStructuralEffectiveRangeReductionExplanationAt
        framework.effectiveRangeReductionModel
        .stationaryFunctionalAndZeroEnergyTrial
        framework.BlattJacksonEffectiveRangeDerivationObtains := by
  apply
    framework.toLowEnergyEffectiveRangeContext
      |>.source_derivation_and_applicable_route_realize_source_structural_effective_range_reduction_explanation
        framework.effectiveRangeReductionModel
        .stationaryFunctionalAndZeroEnergyTrial
        framework.BlattJacksonEffectiveRangeDerivationObtains
  · exact source
  · exact
      framework.blatt_jackson_source_derivation_makes_shared_reduction_applicable
        source

/--
The raw stationary-functional route realizes a source-sensitive shared
reduction. No established shared reduction is a premise.
-/
theorem blatt_jackson_source_inputs_realize_source_effective_range_derivational_reduction
    (framework : ScatteringFramework T)
    (variationalSetup : framework.VariationalSetup)
    (variationalCalculation : framework.SchwingerVariationalCalculation)
    (trialSetup : framework.ZeroEnergyTrialPhysicalSetup)
    (controlCalculation : framework.ZeroEnergyTrialControlCalculation)
    (calculation : framework.EffectiveRangeReductionCalculation)
    (identification : framework.EffectiveRangeIdentificationBridge)
    (higherCalculation : framework.HigherOrderShapeCalculation)
    (shapeInterpretation : framework.ShapeCoefficientInterpretation) :
    framework.effectiveRangeReductionModel
      |>.DirectSourceEffectiveRangeDerivationalReductionAt
        .stationaryFunctionalAndZeroEnergyTrial
          framework.BlattJacksonEffectiveRangeDerivationObtains := by
  have applicable :=
    framework.blatt_jackson_source_inputs_make_shared_reduction_applicable
      variationalSetup variationalCalculation trialSetup controlCalculation
        calculation identification higherCalculation shapeInterpretation
  exact
    framework.effectiveRangeReductionModel
      |>.source_derivation_and_technical_route_realize_effective_range_derivational_reduction
        .stationaryFunctionalAndZeroEnergyTrial
          framework.BlattJacksonEffectiveRangeDerivationObtains
            ⟨variationalSetup, variationalCalculation, trialSetup,
              controlCalculation, calculation, identification,
              higherCalculation, shapeInterpretation⟩ applicable.2

/-
Source: original PDF pp. 20-25, especially equations (1.3), (1.4), and
(3.8)-(3.9). The stationary variational route and controlled shape-term
assessment directly realize the shared derivational reduction while retaining
the paper's conclusion that detailed well shape is unresolved.
-/
theorem established_local_routes_realize_derivational_reduction
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (higher : framework.EstablishedHigherOrderShapeScope) :
    framework.effectiveRangeReductionModel
      |>.DirectEffectiveRangeDerivationalReductionAt :=
  framework.toLowEnergyEffectiveRangeContext
    |>.applicable_route_realizes_effective_range_derivational_reduction
      (framework.established_local_routes_make_shared_reduction_applicable
        law higher)

theorem established_local_routes_establish_shared_reduction
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (higher : framework.EstablishedHigherOrderShapeScope) :
    framework.toLowEnergyEffectiveRangeContext
      |>.EstablishedEffectiveRangeReductionAt
        framework.effectiveRangeReductionModel :=
  framework.toLowEnergyEffectiveRangeContext
    |>.applicable_route_establishes_effective_range_reduction
      (framework.established_local_routes_make_shared_reduction_applicable
        law higher)

/-
Source: original PDF pp. 20-25. The stationary low-energy calculation and
its controlled remainder produce an active two-parameter effective-range
law without selecting an interaction shape.
-/
theorem established_local_routes_exhibit_nonvacuous_shared_reduction
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (higher : framework.EstablishedHigherOrderShapeScope) :
    framework.effectiveRangeReductionModel
      |>.NonvacuousEffectiveRangeReductionAt :=
  framework.toLowEnergyEffectiveRangeContext
    |>.established_reduction_exhibits_nonvacuous_effective_range_reduction
      (framework.established_local_routes_establish_shared_reduction
        law higher)

/-
Source: original PDF pp. 20-25. The stationary variational calculation,
quadratic zero-energy trial-wave control, and calculated small shape term make
the selected two-parameter law a controlled finite truncation in the nuclear
low-energy regime. No interaction-shape determination follows.
-/
theorem established_local_routes_realize_controlled_truncation
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (higher : framework.EstablishedHigherOrderShapeScope) :
    framework.effectiveRangeReductionModel
      |>.toEffectiveRangeTruncationAssessmentContext.ControlledAt
        framework.effectiveRangeReductionModel.twoParameterLaw
          framework.effectiveRangeReductionModel.regime :=
  framework.toLowEnergyEffectiveRangeContext
    |>.established_effective_range_reduction_realizes_controlled_truncation
      (framework.established_local_routes_establish_shared_reduction
        law higher)

theorem established_blatt_jackson_reduction_realizes_every_shared_claim
    (framework : ScatteringFramework T)
    (established :
      framework.toLowEnergyEffectiveRangeContext
        |>.EstablishedEffectiveRangeReductionAt
          framework.effectiveRangeReductionModel) :
    ∀ claim,
      framework.toLowEnergyEffectiveRangeContext
        |>.SharedClaimHoldsAt
          framework.effectiveRangeReductionModel claim :=
  framework.toLowEnergyEffectiveRangeContext
    |>.established_reduction_realizes_every_shared_claim established

/--
Ground the named low-energy model in the neutral S-wave, short-range setting
of Blatt-Jackson Section II. This step uses neither the stationary
variational calculation nor the two-parameter and higher-order reductions.
-/
theorem blatt_jackson_effective_range_model_inputs_establish_shared_grounding
    (framework : ScatteringFramework T)
    (setup : framework.SharedLowEnergyEffectiveRangeGroundingSetup) :
    framework.toLowEnergyEffectiveRangeContext
      |>.TheoryModelGroundingAt
        framework.toLowEnergyEffectiveRangeInterpretation
        framework framework.neutronProtonTriplet
          framework.effectiveRangeReductionModel := by
  apply
    framework.toLowEnergyEffectiveRangeContext
      |>.theory_model_inputs_establish_grounding
        framework.toLowEnergyEffectiveRangeInterpretation
  · exact
      framework
        |>.shared_grounding_setup_selects_low_energy_effective_range_setup setup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, setup.1, setup.2.1⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem established_local_routes_establish_grounded_shared_reduction
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (higher : framework.EstablishedHigherOrderShapeScope) :
    framework.toLowEnergyEffectiveRangeContext
      |>.TheoryModelGroundedEffectiveRangeReductionAt
        framework.toLowEnergyEffectiveRangeInterpretation
        framework framework.neutronProtonTriplet
          framework.effectiveRangeReductionModel := by
  have established :=
    framework.established_local_routes_establish_shared_reduction
      law higher
  have zeroSetup := law.1
  have variationalSetup := zeroSetup.1.1
  exact
    framework.toLowEnergyEffectiveRangeContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toLowEnergyEffectiveRangeInterpretation established
        (framework
          |>.blatt_jackson_effective_range_model_inputs_establish_shared_grounding
            ⟨variationalSetup.1, variationalSetup.2.2.1,
              variationalSetup.2.1.1, zeroSetup.2.1⟩)

theorem grounded_blatt_jackson_reduction_transfers_every_shared_claim
    (framework : ScatteringFramework T)
    (grounded :
      framework.toLowEnergyEffectiveRangeContext
        |>.TheoryModelGroundedEffectiveRangeReductionAt
          framework.toLowEnergyEffectiveRangeInterpretation
          framework framework.neutronProtonTriplet
            framework.effectiveRangeReductionModel) :
    ∀ claim,
      (framework.toLowEnergyEffectiveRangeContext.toTheoryModelContext
        framework.toLowEnergyEffectiveRangeInterpretation).theoryEntails
          (LowEnergyEffectiveRangeContext.effectiveRangeTheoryAt
            framework
            framework.effectiveRangeReductionModel)
          claim () ∧
        (framework.toLowEnergyEffectiveRangeContext.toTheoryModelContext
          framework.toLowEnergyEffectiveRangeInterpretation).trueIn
          (LowEnergyEffectiveRangeContext.effectiveRangeWorldAt
            framework.neutronProtonTriplet
            framework.effectiveRangeReductionModel)
          claim () :=
  framework.toLowEnergyEffectiveRangeContext
    |>.grounded_reduction_transfers_all_claims_to_theory_and_world
      framework.toLowEnergyEffectiveRangeInterpretation grounded

/--
Paper-local realization of the repeated bound-state extraction inference.
The Schwinger variational construction and the analytic continuation to the
deuteron pole remain local. The shared component begins with their controlled
low-energy output and the measured inputs on pp. 26-30, equations (5.1)-(5.5).
-/
def toEffectiveRangeBoundStateExtractionContext
    (framework : ScatteringFramework T) :
    EffectiveRangeBoundStateExtractionContext
      T.Channel T.Energy T.Regime T.Parameterization T.Experiment Real where
  reduction := framework.toLowEnergyEffectiveRangeContext
  selectedBoundStateEnergy := framework.deuteronBoundEnergy
  selectedExperiment := framework.neutronProtonExperiment
  selectedExtractedParameter := framework.reportedTripletEffectiveRange
  boundStateAt := framework.deuteronBoundStateAt
  uncoupledSWaveApproximationAt :=
    fun _channel _energy regime =>
      framework.tensorForceExtensionDeferredAt regime
  boundStateRelationCalculatedAt :=
    framework.effectiveRangeBoundStateRelationObtainedAt
  boundStateRelationControlledAt :=
    framework.relationIsControlledApproximationAt
  bindingDatumMeasuredAt := framework.deuteronBindingEnergyMeasuredAt
  lowEnergyScatteringDatumMeasuredAt :=
    fun experiment channel _selectedEnergy regime =>
      framework.epithermalCrossSectionMeasuredAt
          experiment channel regime ∧
        framework.coherentScatteringAmplitudeMeasuredAt
          experiment channel regime
  parameterExtractedAt := framework.tripletEffectiveRangeExtractedAt
  parameterEstimateQualifiedAt :=
    framework.reportedTripletEffectiveRangeQualifiedAt

def effectiveRangeBoundStateExtractionModel
    (framework : ScatteringFramework T) :
    EffectiveRangeBoundStateExtractionModel
      T.Channel T.Energy T.Regime T.Parameterization T.Experiment Real :=
  framework.toEffectiveRangeBoundStateExtractionContext.selectedModel

theorem effective_range_bound_state_extraction_model_retains_paper_semantics
    (framework : ScatteringFramework T) :
    framework.toEffectiveRangeBoundStateExtractionContext
      |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
        framework.effectiveRangeBoundStateExtractionModel :=
  rfl

def toEffectiveRangeBoundStateExtractionInterpretation
    (framework : ScatteringFramework T) :
    EffectiveRangeBoundStateExtractionInterpretation
      (ScatteringFramework T) T.Channel T.Channel T.Energy T.Regime
        T.Parameterization T.Experiment Real where
  theoryUsesExtractionModel := fun theory model =>
    theory = framework ∧
      model = framework.effectiveRangeBoundStateExtractionModel
  extractionModelRepresentsWorld := fun model world =>
    model = framework.effectiveRangeBoundStateExtractionModel ∧
      world = model.reduction.channel ∧
        framework.neutralSWaveChannelAt world model.reduction.regime ∧
          framework.shortRangePotentialForAt
            framework.selectedPotential world model.reduction.regime
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      (framework.toEffectiveRangeBoundStateExtractionContext
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = model.reduction.channel ∧
      (framework.toEffectiveRangeBoundStateExtractionContext
        |>.SharedClaimHoldsAt model claim)

/--
Blatt and Jackson's pre-output setup for the shared bound-state extraction.
The parent order-`k^2` law is established, and the selected deuteron state,
deferred tensor-force scope, epithermal cross section, coherent amplitude, and
binding datum are available. No pole-relation calculation, approximation
control, extracted range, or qualification of that estimate is assumed.
-/
def SharedBoundStateExtractionGroundingSetup
    (framework : ScatteringFramework T) : Prop :=
  (framework.toLowEnergyEffectiveRangeContext
      |>.EstablishedTwoParameterEffectiveRangeLawAt
        framework.effectiveRangeReductionModel) ∧
    framework.TripletExtractionSetup

theorem shared_bound_state_grounding_setup_selects_extraction_setup
    (framework : ScatteringFramework T)
    (setup : framework.SharedBoundStateExtractionGroundingSetup) :
    framework.toEffectiveRangeBoundStateExtractionContext
      |>.SelectedEffectiveRangeBoundStateExtractionSetupAt
        framework.effectiveRangeBoundStateExtractionModel := by
  exact
    ⟨rfl, ⟨setup.1, setup.2.1.1, setup.2.1.2⟩,
      ⟨setup.2.2.2.2, ⟨setup.2.2.1, setup.2.2.2.1⟩⟩⟩

/--
Raw paper premises interpreting Blatt and Jackson's bound-state extraction
token. The stationary functional, zero-energy trial reduction, scattering-
matrix continuation, empirical setup, and extraction remain separate
contracts rather than an established shared endpoint.
-/
def BlattJacksonBoundStateExtractionDerivationObtains
    (framework : ScatteringFramework T) :
    BlattJacksonBoundStateExtractionDerivation → Prop
  | .scatteringMatrixContinuationAndEmpiricalExtraction =>
      framework.VariationalSetup ∧
        framework.SchwingerVariationalCalculation ∧
          framework.ZeroEnergyTrialPhysicalSetup ∧
            framework.ZeroEnergyTrialControlCalculation ∧
              framework.EffectiveRangeReductionCalculation ∧
                framework.EffectiveRangeIdentificationBridge ∧
                  framework.TripletExtractionSetup ∧
                    framework.BoundStateContinuationCalculation ∧
                      framework.TripletExtractionCalculation

theorem established_local_routes_make_shared_bound_state_extraction_applicable
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (boundCalculation : framework.BoundStateContinuationCalculation)
    (setup : framework.TripletExtractionSetup)
    (calculation : framework.TripletExtractionCalculation) :
    framework.toEffectiveRangeBoundStateExtractionContext
      |>.EffectiveRangeBoundStateExtractionRouteApplicableAt
        framework.effectiveRangeBoundStateExtractionModel := by
  let context := framework.toEffectiveRangeBoundStateExtractionContext
  let model := framework.effectiveRangeBoundStateExtractionModel
  have selected :
      context.SelectedEffectiveRangeBoundStateExtractionSemanticsAt model :=
    framework
      |>.effective_range_bound_state_extraction_model_retains_paper_semantics
  have parentLaw :=
    framework
      |>.established_shape_independent_law_establishes_shared_two_parameter_law
        law
  have boundRelation :=
    framework.analytic_continuation_yields_approximate_deuteron_relation
      law boundCalculation
  rcases boundRelation with
    ⟨boundWave, boundAsymptotics, continuation, pole, _cachedRelation,
      boundFormulas, _cachedControlled, boundReadout⟩
  have boundSetup : context.BoundStateSetupAt model :=
    ⟨parentLaw, setup.1.1, setup.1.2⟩
  refine
    context.setup_calculations_and_data_make_route_applicable
      selected boundSetup ?_ ?_ ?_
  · intro sharedBoundSetup
    have replayedLaw :=
      framework.shared_established_two_parameter_law_recovers_shape_independent_law
        law sharedBoundSetup.1
    rcases framework.analytic_continuation_yields_approximate_deuteron_relation
        replayedLaw boundCalculation with
      ⟨_wave, _asymptotics, _continuation, _pole, relation, _formulas,
        controlled, _readout⟩
    exact ⟨relation, controlled⟩
  · exact
      ⟨setup.2.2.2, ⟨setup.2.1, setup.2.2.1⟩⟩
  · intro sharedBoundSetup relation controlled data
    have localSetup : framework.TripletExtractionSetup :=
      ⟨⟨sharedBoundSetup.2.1, sharedBoundSetup.2.2⟩,
        data.2.1, data.2.2, data.1⟩
    have relationFromShared : framework.EstablishedBoundStateRelation :=
      ⟨boundWave, boundAsymptotics, continuation, pole, relation,
        boundFormulas, controlled, boundReadout⟩
    exact (framework.scattering_and_binding_data_extract_triplet_effective_range
      localSetup relationFromShared calculation).2

/-
Source: original PDF pp. 20-29, especially equations (2.11), (3.8)-(3.9),
(5.1)-(5.5), and (6.5)-(6.9). The stationary-functional route supplies the
order-`k^2` law; continuation of the scattering asymptotics to `k = -iγ` and
the condition `S(-iγ) = 0` supply the approximate bound-state relation; the
measured triplet data then determine the qualified effective range.
-/
theorem
    blatt_jackson_bound_state_source_inputs_make_shared_extraction_applicable
    (framework : ScatteringFramework T)
    (variationalSetup : framework.VariationalSetup)
    (variationalCalculation : framework.SchwingerVariationalCalculation)
    (trialSetup : framework.ZeroEnergyTrialPhysicalSetup)
    (controlCalculation : framework.ZeroEnergyTrialControlCalculation)
    (reductionCalculation : framework.EffectiveRangeReductionCalculation)
    (identification : framework.EffectiveRangeIdentificationBridge)
    (tripletSetup : framework.TripletExtractionSetup)
    (boundCalculation : framework.BoundStateContinuationCalculation)
    (extractionCalculation : framework.TripletExtractionCalculation) :
    framework.toEffectiveRangeBoundStateExtractionContext
      |>.EffectiveRangeBoundStateExtractionRouteApplicableAt
        framework.effectiveRangeBoundStateExtractionModel := by
  have foundation :=
    framework.schwinger_functional_controls_phase_function_error
      variationalSetup variationalCalculation
  have zeroEnergySetup : framework.ZeroEnergyTrialSetup :=
    ⟨foundation, trialSetup⟩
  have law :=
    framework.zero_energy_trial_yields_shape_independent_effective_range_law
      zeroEnergySetup controlCalculation reductionCalculation identification
  exact
    framework.established_local_routes_make_shared_bound_state_extraction_applicable
      law boundCalculation tripletSetup extractionCalculation

/--
Blatt and Jackson's raw stationary/continuation/data route realizes the
source-sensitive shared explanation without consuming a terminal shared
extraction, ordinary explanation, or evidence-support endpoint.
-/
theorem
    blatt_jackson_bound_state_source_inputs_realize_source_structural_extraction_explanation
    (framework : ScatteringFramework T)
    (variationalSetup : framework.VariationalSetup)
    (variationalCalculation : framework.SchwingerVariationalCalculation)
    (trialSetup : framework.ZeroEnergyTrialPhysicalSetup)
    (controlCalculation : framework.ZeroEnergyTrialControlCalculation)
    (reductionCalculation : framework.EffectiveRangeReductionCalculation)
    (identification : framework.EffectiveRangeIdentificationBridge)
    (tripletSetup : framework.TripletExtractionSetup)
    (boundCalculation : framework.BoundStateContinuationCalculation)
    (extractionCalculation : framework.TripletExtractionCalculation) :
    framework.toEffectiveRangeBoundStateExtractionContext
      |>.SourceStructuralEffectiveRangeBoundStateExtractionExplanationAt
        framework.effectiveRangeBoundStateExtractionModel
          .scatteringMatrixContinuationAndEmpiricalExtraction
            framework.BlattJacksonBoundStateExtractionDerivationObtains := by
  have applicable :=
    framework
      |>.blatt_jackson_bound_state_source_inputs_make_shared_extraction_applicable
        variationalSetup variationalCalculation trialSetup controlCalculation
          reductionCalculation identification tripletSetup boundCalculation
            extractionCalculation
  exact
    framework.toEffectiveRangeBoundStateExtractionContext
      |>.source_derivation_and_applicable_route_realize_structural_effective_range_bound_state_extraction_explanation
        .scatteringMatrixContinuationAndEmpiricalExtraction
          framework.BlattJacksonBoundStateExtractionDerivationObtains
            ⟨variationalSetup, variationalCalculation, trialSetup,
              controlCalculation, reductionCalculation, identification,
              tripletSetup, boundCalculation, extractionCalculation⟩
                applicable

/--
The independent joining history retains Blatt and Jackson's stationary law,
their printed analytically continued pole equations, the controlled range
approximation, and the measured and qualified triplet extraction.
-/
def blattJacksonEffectiveRangeBoundStateHandoffDerivationObtains
    (framework : ScatteringFramework T) :
    BlattJacksonEffectiveRangeBoundStateHandoffDerivation -> Prop
  | .stationaryFunctionalScatteringMatrixPoleControlledRangeAndTripletEvidence =>
      framework.BlattJacksonEffectiveRangeDerivationObtains
          .stationaryFunctionalAndZeroEnergyTrial ∧
        framework.BlattJacksonBoundStateExtractionDerivationObtains
            .scatteringMatrixContinuationAndEmpiricalExtraction ∧
          framework.EstablishedShapeIndependentLaw ∧
            framework.EstablishedBoundStateRelation ∧
              framework.BoundStateFormulaPackageAt ∧
                framework.TripletExtractionSetup ∧
                  framework.tripletEffectiveRangeExtractedAt
                      framework.neutronProtonExperiment
                        framework.neutronProtonTriplet
                          framework.reportedTripletEffectiveRange
                            framework.nuclearRegime ∧
                    framework.reportedTripletEffectiveRangeQualifiedAt
                      framework.neutronProtonExperiment
                        framework.neutronProtonTriplet
                          framework.reportedTripletEffectiveRange
                            framework.nuclearRegime

/--
The stationary-functional reduction and scattering-pole extraction remain
separate source hypotheses: the latter cannot manufacture the independently
required higher-order shape-control premises of the former.
-/
theorem
    blatt_jackson_stationary_functional_pole_and_triplet_evidence_realize_source_sensitive_bound_state_extraction
    (framework : ScatteringFramework T)
    (reductionSource :
      framework.BlattJacksonEffectiveRangeDerivationObtains
        .stationaryFunctionalAndZeroEnergyTrial)
    (extractionSource :
      framework.BlattJacksonBoundStateExtractionDerivationObtains
        .scatteringMatrixContinuationAndEmpiricalExtraction) :
    framework.toEffectiveRangeBoundStateExtractionContext
      |>.SourceSensitiveEffectiveRangeBoundStateExtractionAt
        framework.effectiveRangeBoundStateExtractionModel
          .stationaryFunctionalAndZeroEnergyTrial
          framework.BlattJacksonEffectiveRangeDerivationObtains
          .scatteringMatrixContinuationAndEmpiricalExtraction
          framework.BlattJacksonBoundStateExtractionDerivationObtains
          .stationaryFunctionalScatteringMatrixPoleControlledRangeAndTripletEvidence
          framework.blattJacksonEffectiveRangeBoundStateHandoffDerivationObtains := by
  rcases extractionSource with
    ⟨variationalSetup, variationalCalculation, trialSetup,
      controlCalculation, reductionCalculation, identification,
      tripletSetup, boundCalculation, extractionCalculation⟩
  have extractionRealized :
      framework.BlattJacksonBoundStateExtractionDerivationObtains
        .scatteringMatrixContinuationAndEmpiricalExtraction :=
    ⟨variationalSetup, variationalCalculation, trialSetup,
      controlCalculation, reductionCalculation, identification,
      tripletSetup, boundCalculation, extractionCalculation⟩
  have route :=
    framework
      |>.blatt_jackson_bound_state_source_inputs_make_shared_extraction_applicable
        variationalSetup variationalCalculation trialSetup controlCalculation
          reductionCalculation identification tripletSetup boundCalculation
            extractionCalculation
  have established :=
    framework.toEffectiveRangeBoundStateExtractionContext
      |>.applicable_route_establishes_effective_range_bound_state_extraction
        route
  have reductionExplanation :
      framework.toEffectiveRangeBoundStateExtractionContext.reduction
        |>.DirectSourceStructuralEffectiveRangeReductionExplanationAt
          framework.effectiveRangeBoundStateExtractionModel.reduction
            .stationaryFunctionalAndZeroEnergyTrial
            framework.BlattJacksonEffectiveRangeDerivationObtains := by
    change
      framework.toLowEnergyEffectiveRangeContext
        |>.DirectSourceStructuralEffectiveRangeReductionExplanationAt
          framework.effectiveRangeReductionModel
            .stationaryFunctionalAndZeroEnergyTrial
            framework.BlattJacksonEffectiveRangeDerivationObtains
    exact
      framework
        |>.blatt_jackson_source_inputs_realize_source_structural_effective_range_reduction_explanation
          reductionSource
  have extractionExplanation :=
    framework
      |>.blatt_jackson_bound_state_source_inputs_realize_source_structural_extraction_explanation
        variationalSetup variationalCalculation trialSetup controlCalculation
          reductionCalculation identification tripletSetup boundCalculation
            extractionCalculation
  have foundation :=
    framework.schwinger_functional_controls_phase_function_error
      variationalSetup variationalCalculation
  have zeroEnergySetup : framework.ZeroEnergyTrialSetup :=
    ⟨foundation, trialSetup⟩
  have law :=
    framework.zero_energy_trial_yields_shape_independent_effective_range_law
      zeroEnergySetup controlCalculation reductionCalculation identification
  have pole :=
    framework.analytic_continuation_yields_approximate_deuteron_relation
      law boundCalculation
  rcases established.2 with
    ⟨parentLaw, boundState, uncoupled, boundRelation,
      controlledRelation, bindingDatum, scatteringDatum,
      extractedParameter, qualifiedEstimate⟩
  have extracted :
      framework.effectiveRangeBoundStateExtractionModel
        |>.NonvacuousEffectiveRangeBoundStateExtractionAt :=
    ⟨parentLaw, boundState, uncoupled, boundRelation,
      controlledRelation, bindingDatum, scatteringDatum,
      extractedParameter, qualifiedEstimate⟩
  have handoff :
      framework.blattJacksonEffectiveRangeBoundStateHandoffDerivationObtains
        .stationaryFunctionalScatteringMatrixPoleControlledRangeAndTripletEvidence :=
    ⟨reductionSource, extractionRealized, law, pole,
      framework.established_bound_state_relation_retains_printed_pole_formulas
        pole,
      tripletSetup, extractedParameter, qualifiedEstimate⟩
  exact
    framework.toEffectiveRangeBoundStateExtractionContext
      |>.reduction_extraction_and_handoff_sources_realize_source_sensitive_bound_state_extraction
        .stationaryFunctionalAndZeroEnergyTrial
        framework.BlattJacksonEffectiveRangeDerivationObtains
        .scatteringMatrixContinuationAndEmpiricalExtraction
        framework.BlattJacksonBoundStateExtractionDerivationObtains
        .stationaryFunctionalScatteringMatrixPoleControlledRangeAndTripletEvidence
        framework.blattJacksonEffectiveRangeBoundStateHandoffDerivationObtains
        framework.effective_range_bound_state_extraction_model_retains_paper_semantics
        extracted reductionExplanation extractionExplanation handoff

theorem established_local_routes_establish_shared_bound_state_extraction
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (boundCalculation : framework.BoundStateContinuationCalculation)
    (setup : framework.TripletExtractionSetup)
    (calculation : framework.TripletExtractionCalculation) :
    framework.toEffectiveRangeBoundStateExtractionContext
      |>.EstablishedEffectiveRangeBoundStateExtractionAt
        framework.effectiveRangeBoundStateExtractionModel :=
  framework.toEffectiveRangeBoundStateExtractionContext
    |>.applicable_route_establishes_effective_range_bound_state_extraction
      (framework
        |>.established_local_routes_make_shared_bound_state_extraction_applicable
          law boundCalculation setup calculation)

/-
Source: original PDF pp. 26-29, especially equations (5.2)-(5.5) and
(6.5)-(6.9). The approximate pole relation, deuteron binding energy, and
triplet scattering data determine the selected triplet effective range. The
result neither exactly solves the approximate equation nor determines the
singlet range or interaction shape.
-/
theorem
    established_local_routes_exhibit_nonvacuous_shared_bound_state_extraction
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (boundCalculation : framework.BoundStateContinuationCalculation)
    (setup : framework.TripletExtractionSetup)
    (calculation : framework.TripletExtractionCalculation) :
    framework.effectiveRangeBoundStateExtractionModel
      |>.NonvacuousEffectiveRangeBoundStateExtractionAt :=
  framework.toEffectiveRangeBoundStateExtractionContext
    |>.established_extraction_exhibits_nonvacuous_bound_state_extraction
      (framework.established_local_routes_establish_shared_bound_state_extraction
        law boundCalculation setup calculation)

/--
Blatt and Jackson's measured binding, epithermal cross-section, and coherent
amplitude package supports the selected qualified triplet effective range only
through the controlled pole continuation and Section VI extraction.
-/
theorem established_local_routes_realize_qualified_parameter_evidence_support
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (boundCalculation : framework.BoundStateContinuationCalculation)
    (setup : framework.TripletExtractionSetup)
    (calculation : framework.TripletExtractionCalculation) :
    framework.effectiveRangeBoundStateExtractionModel
      |>.QualifiedParameterEvidenceSupportAt :=
  framework.toEffectiveRangeBoundStateExtractionContext
    |>.established_extraction_realizes_qualified_parameter_evidence_support
      (framework.established_local_routes_establish_shared_bound_state_extraction
        law boundCalculation setup calculation)

theorem established_blatt_jackson_bound_state_extraction_realizes_every_shared_claim
    (framework : ScatteringFramework T)
    (established :
      framework.toEffectiveRangeBoundStateExtractionContext
        |>.EstablishedEffectiveRangeBoundStateExtractionAt
          framework.effectiveRangeBoundStateExtractionModel) :
    ∀ claim,
      framework.toEffectiveRangeBoundStateExtractionContext
        |>.SharedClaimHoldsAt
          framework.effectiveRangeBoundStateExtractionModel claim :=
  framework.toEffectiveRangeBoundStateExtractionContext
    |>.established_extraction_realizes_every_shared_claim established

/--
Ground the named extraction model from the established parent two-parameter law
and Blatt-Jackson's selected deuteron, deferred tensor-force scope, epithermal
cross section, coherent amplitude, and binding datum. This step uses neither
the Section V pole continuation and control output nor the Section VI parameter
extraction and qualification.
-/
theorem blatt_jackson_bound_state_model_inputs_establish_shared_grounding
    (framework : ScatteringFramework T)
    (setup : framework.SharedBoundStateExtractionGroundingSetup) :
    framework.toEffectiveRangeBoundStateExtractionContext
      |>.TheoryModelGroundingAt
        framework.toEffectiveRangeBoundStateExtractionInterpretation
        framework framework.neutronProtonTriplet
          framework.effectiveRangeBoundStateExtractionModel := by
  apply
    framework.toEffectiveRangeBoundStateExtractionContext
      |>.theory_model_inputs_establish_grounding
        framework.toEffectiveRangeBoundStateExtractionInterpretation
  · exact
      framework
        |>.shared_bound_state_grounding_setup_selects_extraction_setup setup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, setup.1.2.1.2.1, setup.1.2.1.2.2.1⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem established_local_routes_establish_grounded_shared_bound_state_extraction
    (framework : ScatteringFramework T)
    (law : framework.EstablishedShapeIndependentLaw)
    (boundCalculation : framework.BoundStateContinuationCalculation)
    (setup : framework.TripletExtractionSetup)
    (calculation : framework.TripletExtractionCalculation) :
    framework.toEffectiveRangeBoundStateExtractionContext
      |>.TheoryModelGroundedEffectiveRangeBoundStateExtractionAt
        framework.toEffectiveRangeBoundStateExtractionInterpretation
        framework framework.neutronProtonTriplet
          framework.effectiveRangeBoundStateExtractionModel := by
  have established :=
    framework.established_local_routes_establish_shared_bound_state_extraction
      law boundCalculation setup calculation
  have parentLaw :=
    framework
      |>.established_shape_independent_law_establishes_shared_two_parameter_law
        law
  exact
    framework.toEffectiveRangeBoundStateExtractionContext
      |>.established_extraction_and_grounding_establish_grounded_result
        framework.toEffectiveRangeBoundStateExtractionInterpretation
        established
        (framework
          |>.blatt_jackson_bound_state_model_inputs_establish_shared_grounding
            ⟨parentLaw, setup⟩)

theorem grounded_blatt_jackson_bound_state_extraction_transfers_every_shared_claim
    (framework : ScatteringFramework T)
    (grounded :
      framework.toEffectiveRangeBoundStateExtractionContext
        |>.TheoryModelGroundedEffectiveRangeBoundStateExtractionAt
          framework.toEffectiveRangeBoundStateExtractionInterpretation
          framework framework.neutronProtonTriplet
            framework.effectiveRangeBoundStateExtractionModel) :
    ∀ claim,
      (framework.toEffectiveRangeBoundStateExtractionContext
        |>.toTheoryModelContext
          framework.toEffectiveRangeBoundStateExtractionInterpretation
        |>.theoryEntails
          (EffectiveRangeBoundStateExtractionContext.extractionTheoryAt framework
            framework.effectiveRangeBoundStateExtractionModel)
          claim ()) ∧
        (framework.toEffectiveRangeBoundStateExtractionContext
          |>.toTheoryModelContext
            framework.toEffectiveRangeBoundStateExtractionInterpretation
          |>.trueIn
            (EffectiveRangeBoundStateExtractionContext.extractionWorldAt
              framework.neutronProtonTriplet
              framework.effectiveRangeBoundStateExtractionModel)
            claim ()) :=
  framework.toEffectiveRangeBoundStateExtractionContext
    |>.grounded_extraction_transfers_all_claims_to_theory_and_world
      framework.toEffectiveRangeBoundStateExtractionInterpretation grounded

def CompleteScopedResult
    (framework : ScatteringFramework T) : Prop :=
  framework.EstablishedVariationalFoundation ∧
    framework.EstablishedShapeIndependentLaw ∧
      framework.EstablishedIntrinsicRangeScope ∧
        framework.SelectedWellReductionAndAutonomousEmergence ∧
          framework.EstablishedBoundStateRelation ∧
            framework.EstablishedTripletExtraction ∧
              framework.SingletRangeAssessment ∧
                framework.EstablishedHigherOrderShapeScope ∧
                  framework.EstablishedHigherOrderDeuteronAssessment ∧
                    framework.PaperScopeQualifications

theorem independent_routes_establish_complete_scoped_result
    (framework : ScatteringFramework T)
    (variational : framework.EstablishedVariationalFoundation)
    (law : framework.EstablishedShapeIndependentLaw)
    (intrinsic : framework.EstablishedIntrinsicRangeScope)
    (reductionEmergence :
      framework.SelectedWellReductionAndAutonomousEmergence)
    (bound : framework.EstablishedBoundStateRelation)
    (triplet : framework.EstablishedTripletExtraction)
    (singlet : framework.SingletRangeAssessment)
    (higher : framework.EstablishedHigherOrderShapeScope)
    (higherDeuteron : framework.EstablishedHigherOrderDeuteronAssessment)
    (scope : framework.PaperScopeQualifications) :
    framework.CompleteScopedResult :=
  ⟨variational, law, intrinsic, reductionEmergence, bound, triplet, singlet,
    higher, higherDeuteron, scope⟩

namespace Countermodels

/-- At cotangent = i the printed rational S representation has a pole.
Lean's totalized quotient still returns zero, so its denominator guard matters. -/
theorem totalized_cotangent_pole_is_not_the_source_bound_zero :
    (Complex.I + Complex.I) / (Complex.I - Complex.I) = 0 ∧
      ¬Complex.I = -Complex.I := by
  norm_num [Complex.ext_iff]

structure ReducedBoundStatePoleReadout where
  bindingMomentumValue : Real
  continuedMomentumValue : Complex
  scatteringMatrixValue : Complex
  phaseCotangentValue : Complex
  reciprocalScatteringLengthValue : Real
  effectiveRangeValue : Real
  approximationRemainderValue : Real

def ReducedBoundStatePoleReadout.HasNamedBoundStateRelation
    (readout : ReducedBoundStatePoleReadout) : Prop :=
  0 < readout.bindingMomentumValue /\
    readout.continuedMomentumValue =
      -Complex.I * (readout.bindingMomentumValue : Complex)

def ReducedBoundStatePoleReadout.RetainsPrintedPoleFormulas
    (readout : ReducedBoundStatePoleReadout) : Prop :=
  readout.scatteringMatrixValue = 0 /\
    readout.phaseCotangentValue = -Complex.I /\
      readout.bindingMomentumValue =
        readout.reciprocalScatteringLengthValue +
          (1 / 2 : Real) * readout.effectiveRangeValue *
            readout.bindingMomentumValue ^ 2 +
              readout.approximationRemainderValue

noncomputable def namedBoundStateWithoutPrintedPole :
    ReducedBoundStatePoleReadout where
  bindingMomentumValue := 1
  continuedMomentumValue := -Complex.I
  scatteringMatrixValue := 1
  phaseCotangentValue := 0
  reciprocalScatteringLengthValue := 0
  effectiveRangeValue := 0
  approximationRemainderValue := 0

theorem named_bound_state_relation_does_not_supply_printed_pole_formulas :
    namedBoundStateWithoutPrintedPole.HasNamedBoundStateRelation ∧
      ¬namedBoundStateWithoutPrintedPole.RetainsPrintedPoleFormulas := by
  constructor
  · norm_num [ReducedBoundStatePoleReadout.HasNamedBoundStateRelation,
      namedBoundStateWithoutPrintedPole]
  · intro formulas
    have scatteringMatrixZero := formulas.1
    norm_num [namedBoundStateWithoutPrintedPole] at scatteringMatrixZero

/-- An actual symmetric quotient, with both signs of trial error. This is a
method-level operator counterexample, not a fit to a microscopic potential. -/
theorem stationary_functional_does_not_give_a_bound_direction :
    SchwingerFunctional.Controls.indefinite.StationaryAt (SchwingerFunctional.Controls.reference 0) ∧
      ¬SchwingerFunctional.Controls.UpperBoundForEveryTrial
        SchwingerFunctional.Controls.indefinite (SchwingerFunctional.Controls.reference 0) ∧
      ¬SchwingerFunctional.Controls.LowerBoundForEveryTrial
        SchwingerFunctional.Controls.indefinite (SchwingerFunctional.Controls.reference 0) :=
  SchwingerFunctional.Controls.stationarity_does_not_supply_either_bound_direction

theorem zero_energy_trial_control_does_not_remove_k4_remainder :
    SchwingerFunctional.Controls.LowEnergyTrialControlled ∧
      ¬SchwingerFunctional.Controls.TwoParameterLawExactAtAllOrders :=
  SchwingerFunctional.Controls.the_controlled_family_is_not_exact_at_all_orders

structure ReducedWellShapeReadout where
  squareWellReciprocalLengthValue : Real
  longTailReciprocalLengthValue : Real
  squareWellEffectiveRangeValue : Real
  longTailEffectiveRangeValue : Real
  squareWellShapeValue : Real
  longTailShapeValue : Real

def ReducedWellShapeReadout.SameLowEnergyParameters
    (readout : ReducedWellShapeReadout) : Prop :=
  0 < readout.squareWellEffectiveRangeValue /\
    0 < readout.longTailEffectiveRangeValue /\
      readout.squareWellReciprocalLengthValue =
          readout.longTailReciprocalLengthValue /\
        readout.squareWellEffectiveRangeValue =
          readout.longTailEffectiveRangeValue

def ReducedWellShapeReadout.SameWellShape
    (readout : ReducedWellShapeReadout) : Prop :=
  readout.squareWellShapeValue = readout.longTailShapeValue

def identicalParametersForDistinctWells : ReducedWellShapeReadout where
  squareWellReciprocalLengthValue := 1
  longTailReciprocalLengthValue := 1
  squareWellEffectiveRangeValue := 1
  longTailEffectiveRangeValue := 1
  squareWellShapeValue := 0
  longTailShapeValue := 1

theorem two_low_energy_parameters_do_not_determine_well_shape :
    identicalParametersForDistinctWells.SameLowEnergyParameters ∧
      ¬identicalParametersForDistinctWells.SameWellShape := by
  norm_num [ReducedWellShapeReadout.SameLowEnergyParameters,
    ReducedWellShapeReadout.SameWellShape,
    identicalParametersForDistinctWells]

structure ReducedTripletSingletReadout where
  tripletBindingMomentumValue : Real
  tripletReciprocalScatteringLengthValue : Real
  tripletEffectiveRangeValue : Real
  tripletBoundStateRemainderValue : Real
  singletRangeUncertaintyValue : Real
  acceptedSingletUncertaintyValue : Real

def ReducedTripletSingletReadout.TripletExtracted
    (readout : ReducedTripletSingletReadout) : Prop :=
  0 < readout.tripletBindingMomentumValue /\
    0 < readout.tripletEffectiveRangeValue /\
      readout.tripletBindingMomentumValue =
        readout.tripletReciprocalScatteringLengthValue +
          (1 / 2 : Real) * readout.tripletEffectiveRangeValue *
            readout.tripletBindingMomentumValue ^ 2 +
              readout.tripletBoundStateRemainderValue

def ReducedTripletSingletReadout.SingletRangeDetermined
    (readout : ReducedTripletSingletReadout) : Prop :=
  0 < readout.acceptedSingletUncertaintyValue /\
    readout.singletRangeUncertaintyValue ≤
      readout.acceptedSingletUncertaintyValue

noncomputable def tripletExtractionWithUnderdeterminedSinglet :
    ReducedTripletSingletReadout where
  tripletBindingMomentumValue := 1
  tripletReciprocalScatteringLengthValue := 1 / 2
  tripletEffectiveRangeValue := 1
  tripletBoundStateRemainderValue := 0
  singletRangeUncertaintyValue := 2
  acceptedSingletUncertaintyValue := 1

theorem triplet_extraction_does_not_determine_singlet_range :
    tripletExtractionWithUnderdeterminedSinglet.TripletExtracted ∧
      ¬tripletExtractionWithUnderdeterminedSinglet.SingletRangeDetermined := by
  norm_num [ReducedTripletSingletReadout.TripletExtracted,
    ReducedTripletSingletReadout.SingletRangeDetermined,
    tripletExtractionWithUnderdeterminedSinglet]

structure ReducedShapeTensorReadout where
  squareWellShapeCoefficientValue : Real
  longTailShapeCoefficientValue : Real
  centralShapeBoundValue : Real
  tensorCorrectionUncertaintyValue : Real
  acceptedTensorUncertaintyValue : Real

def ReducedShapeTensorReadout.SmallCentralShapeTerms
    (readout : ReducedShapeTensorReadout) : Prop :=
  0 < readout.centralShapeBoundValue /\
    abs readout.squareWellShapeCoefficientValue ≤
        readout.centralShapeBoundValue /\
      abs readout.longTailShapeCoefficientValue ≤
        readout.centralShapeBoundValue

def ReducedShapeTensorReadout.TensorEffectKnown
    (readout : ReducedShapeTensorReadout) : Prop :=
  0 < readout.acceptedTensorUncertaintyValue /\
    readout.tensorCorrectionUncertaintyValue ≤
      readout.acceptedTensorUncertaintyValue

noncomputable def smallCentralTermsWithUnknownTensor :
    ReducedShapeTensorReadout where
  squareWellShapeCoefficientValue := -(1 / 20)
  longTailShapeCoefficientValue := 3 / 20
  centralShapeBoundValue := 1 / 5
  tensorCorrectionUncertaintyValue := 2
  acceptedTensorUncertaintyValue := 1

theorem small_shape_terms_without_tensor_force_do_not_close_tensor_scope :
    smallCentralTermsWithUnknownTensor.SmallCentralShapeTerms ∧
      ¬smallCentralTermsWithUnknownTensor.TensorEffectKnown := by
  norm_num [ReducedShapeTensorReadout.SmallCentralShapeTerms,
    ReducedShapeTensorReadout.TensorEffectKnown,
    smallCentralTermsWithUnknownTensor]

structure ReducedShapeConditionedExtractionReadout where
  squareWellIntrinsicRangeValue : Real
  longTailIntrinsicRangeValue : Real
  squareWellDepthValue : Real
  longTailDepthValue : Real
  squareWellFitResidualValue : Real
  longTailFitResidualValue : Real
  experimentalToleranceValue : Real
  shapeDiscriminationValue : Real

def ReducedShapeConditionedExtractionReadout.ParametersExtracted
    (readout : ReducedShapeConditionedExtractionReadout) : Prop :=
  0 < readout.squareWellIntrinsicRangeValue /\
    0 < readout.longTailIntrinsicRangeValue /\
      0 < readout.squareWellDepthValue /\
        0 < readout.longTailDepthValue /\
          0 < readout.experimentalToleranceValue /\
            abs readout.squareWellFitResidualValue ≤
                readout.experimentalToleranceValue /\
              abs readout.longTailFitResidualValue ≤
                readout.experimentalToleranceValue

def ReducedShapeConditionedExtractionReadout.ShapeSelected
    (readout : ReducedShapeConditionedExtractionReadout) : Prop :=
  readout.experimentalToleranceValue < abs readout.shapeDiscriminationValue

noncomputable def shapeConditionedExtractionWithoutSelection :
    ReducedShapeConditionedExtractionReadout where
  squareWellIntrinsicRangeValue := 1
  longTailIntrinsicRangeValue := 2
  squareWellDepthValue := 1
  longTailDepthValue := 2
  squareWellFitResidualValue := 0
  longTailFitResidualValue := 0
  experimentalToleranceValue := 1
  shapeDiscriminationValue := 0

theorem shape_conditioned_parameter_extraction_does_not_select_shape :
    shapeConditionedExtractionWithoutSelection.ParametersExtracted ∧
      ¬shapeConditionedExtractionWithoutSelection.ShapeSelected := by
  norm_num [ReducedShapeConditionedExtractionReadout.ParametersExtracted,
    ReducedShapeConditionedExtractionReadout.ShapeSelected,
    shapeConditionedExtractionWithoutSelection]

end Countermodels

end ScatteringFramework

namespace BindingIteration.Countermodels

theorem the_large_quadratic_root_does_not_belong_to_the_selected_branch :
    bindingResidual (3 / 8) (4 / 3) = 0 ∧ bindingResidual (3 / 8) 4 = 0 ∧
      PerturbativeBranchAt (3 / 8) (4 / 3) ∧
      ¬PerturbativeBranchAt (3 / 8) 4 := by
  norm_num [bindingResidual, PerturbativeBranchAt]

def cubicRootFamily (thirdCoefficient smallRange : Real) : Real :=
  1 + smallRange / 2 + smallRange ^ 2 / 2 + thirdCoefficient * smallRange ^ 3

theorem the_unresolved_third_coefficient_is_in_the_first_omitted_order
    (thirdCoefficient smallRange : Real) :
    bindingResidual smallRange (cubicRootFamily thirdCoefficient smallRange) =
      smallRange ^ 3 *
        (thirdCoefficient - 5 / 8 - (thirdCoefficient + 1 / 4) * smallRange -
          (thirdCoefficient / 2 + 1 / 8) * smallRange ^ 2 -
          thirdCoefficient / 2 * smallRange ^ 3 -
          thirdCoefficient ^ 2 / 2 * smallRange ^ 4) := by
  unfold bindingResidual cubicRootFamily
  ring

theorem the_next_coefficient_readout_is_computed
    (thirdCoefficient smallRange : Real) (nonzero : smallRange ≠ 0) :
    (cubicRootFamily thirdCoefficient smallRange - secondOrderMomentum smallRange) /
      smallRange ^ 3 = thirdCoefficient := by
  unfold cubicRootFamily secondOrderMomentum
  field_simp [nonzero]
  ring

theorem the_cubic_root_family_stays_on_the_perturbative_branch
    (thirdCoefficient smallRange : Real)
    (coefficient : 0 ≤ thirdCoefficient ∧ thirdCoefficient ≤ 1)
    (parameter : 0 ≤ smallRange ∧ smallRange ≤ 1 / 2) :
    1 ≤ cubicRootFamily thirdCoefficient smallRange ∧
      PerturbativeBranchAt smallRange (cubicRootFamily thirdCoefficient smallRange) := by
  have nonnegative := parameter.1
  have nonnegativeCoefficient := coefficient.1
  have square : smallRange ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg nonnegative (by linarith [parameter.2] : 0 ≤ 1 / 2 - smallRange)]
  have cubic : smallRange ^ 3 ≤ 1 / 8 := by
    have multiplied := mul_le_mul square parameter.2 nonnegative (by norm_num : (0 : Real) ≤ 1 / 4)
    nlinarith
  have correction := mul_le_mul_of_nonneg_right coefficient.2 (pow_nonneg nonnegative 3)
  have lower : 1 ≤ cubicRootFamily thirdCoefficient smallRange := by
    unfold cubicRootFamily
    nlinarith [mul_nonneg nonnegativeCoefficient (pow_nonneg nonnegative 3), sq_nonneg smallRange]
  refine ⟨lower, nonnegative, parameter.2, lt_of_lt_of_le (by norm_num) lower, ?_⟩
  unfold cubicRootFamily
  nlinarith [parameter.2]

theorem the_cubic_root_family_has_a_common_shape_remainder_bound
    (thirdCoefficient smallRange : Real)
    (coefficient : 0 ≤ thirdCoefficient ∧ thirdCoefficient ≤ 1)
    (parameter : 0 ≤ smallRange ∧ smallRange ≤ 1 / 2) :
    ControlledShapeRemainderAt smallRange (cubicRootFamily thirdCoefficient smallRange) 4 := by
  have nonnegative := parameter.1
  have nonnegativeCoefficient := coefficient.1
  have power (n : Nat) : 0 ≤ smallRange ^ n ∧ smallRange ^ n ≤ 1 :=
    ⟨pow_nonneg nonnegative n, pow_le_one₀ nonnegative (by linarith [parameter.2])⟩
  have coefficientSquare : thirdCoefficient ^ 2 ≤ 1 :=
    pow_le_one₀ nonnegativeCoefficient coefficient.2
  have linear := mul_le_mul
    (show thirdCoefficient + 1 / 4 ≤ 5 / 4 by linarith [coefficient.2])
    (show smallRange ≤ 1 by linarith [parameter.2]) nonnegative (by norm_num : (0 : Real) ≤ 5 / 4)
  have quadratic := mul_le_mul
    (show thirdCoefficient / 2 + 1 / 8 ≤ 5 / 8 by linarith [coefficient.2])
    (power 2).2 (power 2).1 (by norm_num : (0 : Real) ≤ 5 / 8)
  have cubic := mul_le_mul
    (show thirdCoefficient / 2 ≤ 1 / 2 by linarith [coefficient.2])
    (power 3).2 (power 3).1 (by norm_num : (0 : Real) ≤ 1 / 2)
  have quartic := mul_le_mul
    (show thirdCoefficient ^ 2 / 2 ≤ 1 / 2 by linarith)
    (power 4).2 (power 4).1 (by norm_num : (0 : Real) ≤ 1 / 2)
  have termsNonnegative :
      0 ≤ (thirdCoefficient + 1 / 4) * smallRange ∧
      0 ≤ (thirdCoefficient / 2 + 1 / 8) * smallRange ^ 2 ∧
      0 ≤ thirdCoefficient / 2 * smallRange ^ 3 ∧
      0 ≤ thirdCoefficient ^ 2 / 2 * smallRange ^ 4 := by
    constructor
    · positivity
    constructor
    · positivity
    constructor <;> positivity
  have polynomial :
      |thirdCoefficient - 5 / 8 - (thirdCoefficient + 1 / 4) * smallRange -
        (thirdCoefficient / 2 + 1 / 8) * smallRange ^ 2 -
        thirdCoefficient / 2 * smallRange ^ 3 -
        thirdCoefficient ^ 2 / 2 * smallRange ^ 4| ≤ 4 := by
    apply abs_le.mpr
    constructor <;> nlinarith [coefficient.2, termsNonnegative.1,
      termsNonnegative.2.1, termsNonnegative.2.2.1, termsNonnegative.2.2.2]
  have raw : |bindingResidual smallRange (cubicRootFamily thirdCoefficient smallRange)| ≤
      4 * smallRange ^ 3 := by
    rw [the_unresolved_third_coefficient_is_in_the_first_omitted_order, abs_mul,
      abs_of_nonneg (pow_nonneg nonnegative 3)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left polynomial (pow_nonneg nonnegative 3)
  have rootLower := (the_cubic_root_family_stays_on_the_perturbative_branch
    thirdCoefficient smallRange coefficient parameter).1
  have fourth : (1 : Real) ≤ cubicRootFamily thirdCoefficient smallRange ^ 4 := one_le_pow₀ rootLower
  refine ⟨by norm_num, raw.trans ?_⟩
  simpa using mul_le_mul_of_nonneg_left fourth (show 0 ≤ 4 * smallRange ^ 3 by positivity)

theorem different_third_coefficients_share_the_same_uniform_source_order
    (thirdCoefficient : Real) (coefficient : 0 ≤ thirdCoefficient ∧ thirdCoefficient ≤ 1) :
    UniformShapeControlledBranch (cubicRootFamily thirdCoefficient) (1 / 2) 4 := by
  refine ⟨by norm_num, le_rfl, by norm_num, ?_⟩
  intro smallRange parameter
  exact ⟨(the_cubic_root_family_stays_on_the_perturbative_branch thirdCoefficient smallRange
    coefficient ⟨parameter.1.le, parameter.2⟩).2,
    the_cubic_root_family_has_a_common_shape_remainder_bound thirdCoefficient smallRange
      coefficient ⟨parameter.1.le, parameter.2⟩⟩

theorem uniformly_controlled_binding_curves_do_not_fix_the_third_coefficient :
    UniformShapeControlledBranch (cubicRootFamily 0) (1 / 2) 4 ∧
      UniformShapeControlledBranch (cubicRootFamily 1) (1 / 2) 4 ∧
      ∀ smallRange ∈ Set.Ioc (0 : Real) (1 / 2),
        (cubicRootFamily 0 smallRange - secondOrderMomentum smallRange) / smallRange ^ 3 = 0 ∧
        (cubicRootFamily 1 smallRange - secondOrderMomentum smallRange) / smallRange ^ 3 = 1 := by
  refine ⟨different_third_coefficients_share_the_same_uniform_source_order 0 (by norm_num),
    different_third_coefficients_share_the_same_uniform_source_order 1 (by norm_num), ?_⟩
  intro smallRange parameter
  exact ⟨the_next_coefficient_readout_is_computed 0 smallRange parameter.1.ne',
    the_next_coefficient_readout_is_computed 1 smallRange parameter.1.ne'⟩

def shapeCoefficient (thirdCoefficient smallRange : Real) : Real :=
  -bindingResidual smallRange (cubicRootFamily thirdCoefficient smallRange) /
    cubicRootFamily thirdCoefficient smallRange ^ 4

def realPhase (thirdCoefficient smallRange momentum : Real) : Real :=
  -1 + smallRange / 2 * momentum ^ 2 + shapeCoefficient thirdCoefficient smallRange * momentum ^ 4

def complexPhase (thirdCoefficient smallRange : Real) (momentum : Complex) : Complex :=
  -1 + (smallRange : Complex) / 2 * momentum ^ 2 +
    (shapeCoefficient thirdCoefficient smallRange : Complex) * momentum ^ 4

def sourceSMatrix (thirdCoefficient smallRange : Real) (momentum : Complex) : Complex :=
  (complexPhase thirdCoefficient smallRange momentum + Complex.I * momentum) /
    (complexPhase thirdCoefficient smallRange momentum - Complex.I * momentum)

theorem the_constructed_phase_is_entire (thirdCoefficient smallRange : Real) :
    Differentiable Complex (complexPhase thirdCoefficient smallRange) := by
  unfold complexPhase
  fun_prop

theorem the_complex_phase_is_real_on_the_physical_axis (thirdCoefficient smallRange momentum : Real) :
    complexPhase thirdCoefficient smallRange momentum =
      (realPhase thirdCoefficient smallRange momentum : Complex) := by
  unfold complexPhase realPhase
  push_cast
  rfl

theorem the_constructed_physical_phase_has_the_same_first_two_coefficients
    (thirdCoefficient smallRange : Real) :
    PhysicsLogic.Framework.EffectiveRangeExpansion.NonvacuousEffectiveRangeExpansionAt
      (realPhase thirdCoefficient smallRange) 1 smallRange := by
  apply PhysicsLogic.Framework.EffectiveRangeExpansion.quartic_control_establishes_nonvacuous_effective_range_expansion
  refine ⟨1, |shapeCoefficient thirdCoefficient smallRange|, by norm_num, abs_nonneg _, ?_⟩
  intro momentum positive _small
  have residual : realPhase thirdCoefficient smallRange momentum -
      PhysicsLogic.Framework.EffectiveRangeExpansion.twoParameterPhaseFunction 1 smallRange momentum =
      shapeCoefficient thirdCoefficient smallRange * momentum ^ 4 := by
    unfold realPhase PhysicsLogic.Framework.EffectiveRangeExpansion.twoParameterPhaseFunction
    ring
  rw [residual, abs_mul, abs_of_nonneg (pow_nonneg positive.le 4)]

theorem the_real_momentum_s_matrix_denominator_is_nonzero
    (thirdCoefficient smallRange momentum : Real) (positive : 0 < momentum) :
    complexPhase thirdCoefficient smallRange momentum - Complex.I * momentum ≠ 0 := by
  rw [the_complex_phase_is_real_on_the_physical_axis]
  intro zero
  have imaginary := congrArg Complex.im zero
  norm_num [Complex.mul_im] at imaginary
  linarith

theorem the_constructed_s_matrix_is_unitary_at_every_positive_momentum
    (thirdCoefficient smallRange momentum : Real) (positive : 0 < momentum) :
    Complex.normSq (sourceSMatrix thirdCoefficient smallRange momentum) = 1 := by
  rw [sourceSMatrix, the_complex_phase_is_real_on_the_physical_axis, Complex.normSq_div]
  have numerator : Complex.normSq
      ((realPhase thirdCoefficient smallRange momentum : Complex) + Complex.I * momentum) =
      realPhase thirdCoefficient smallRange momentum ^ 2 + momentum ^ 2 := by
    norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  have denominator : Complex.normSq
      ((realPhase thirdCoefficient smallRange momentum : Complex) - Complex.I * momentum) =
      realPhase thirdCoefficient smallRange momentum ^ 2 + momentum ^ 2 := by
    norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  rw [numerator, denominator]
  apply div_self
  have := sq_pos_of_pos positive
  nlinarith [sq_nonneg (realPhase thirdCoefficient smallRange momentum)]

theorem the_shape_coefficient_has_the_source_cubic_range_bound
    (thirdCoefficient smallRange : Real)
    (coefficient : 0 ≤ thirdCoefficient ∧ thirdCoefficient ≤ 1)
    (parameter : 0 ≤ smallRange ∧ smallRange ≤ 1 / 2) :
    |shapeCoefficient thirdCoefficient smallRange| ≤ 4 * smallRange ^ 3 := by
  have branch := (the_cubic_root_family_stays_on_the_perturbative_branch
    thirdCoefficient smallRange coefficient parameter).2
  have controlled := the_cubic_root_family_has_a_common_shape_remainder_bound
    thirdCoefficient smallRange coefficient parameter
  rw [shapeCoefficient, abs_div, abs_neg, abs_of_pos (pow_pos branch.2.2.1 4)]
  exact (div_le_iff₀ (pow_pos branch.2.2.1 4)).mpr controlled.2

theorem the_continued_phase_takes_the_bound_state_value
    (thirdCoefficient smallRange : Real)
    (positive : 0 < cubicRootFamily thirdCoefficient smallRange) :
    complexPhase thirdCoefficient smallRange
        (-Complex.I * (cubicRootFamily thirdCoefficient smallRange : Complex)) =
      -(cubicRootFamily thirdCoefficient smallRange : Complex) := by
  have remainder : shapeCoefficient thirdCoefficient smallRange *
      cubicRootFamily thirdCoefficient smallRange ^ 4 =
      -bindingResidual smallRange (cubicRootFamily thirdCoefficient smallRange) := by
    exact div_mul_cancel₀ _ (pow_ne_zero 4 positive.ne')
  have realIdentity : -1 - smallRange / 2 * cubicRootFamily thirdCoefficient smallRange ^ 2 +
      shapeCoefficient thirdCoefficient smallRange * cubicRootFamily thirdCoefficient smallRange ^ 4 =
      -cubicRootFamily thirdCoefficient smallRange := by
    unfold bindingResidual at remainder
    linarith
  apply Complex.ext
  · norm_num [complexPhase, pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
    nlinarith [realIdentity]
  · norm_num [complexPhase, pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]

theorem the_bound_state_is_a_genuine_source_s_matrix_zero
    (thirdCoefficient smallRange : Real)
    (positive : 0 < cubicRootFamily thirdCoefficient smallRange) :
    complexPhase thirdCoefficient smallRange
        (-Complex.I * (cubicRootFamily thirdCoefficient smallRange : Complex)) -
        Complex.I * (-Complex.I * (cubicRootFamily thirdCoefficient smallRange : Complex)) ≠ 0 ∧
      sourceSMatrix thirdCoefficient smallRange
        (-Complex.I * (cubicRootFamily thirdCoefficient smallRange : Complex)) = 0 := by
  have phase := the_continued_phase_takes_the_bound_state_value thirdCoefficient smallRange positive
  have imaginaryProduct : Complex.I * (-Complex.I *
      (cubicRootFamily thirdCoefficient smallRange : Complex)) =
      (cubicRootFamily thirdCoefficient smallRange : Complex) := by
    simp [← mul_assoc]
  constructor
  · rw [phase, imaginaryProduct]
    intro zero
    have realPart := congrArg Complex.re zero
    norm_num at realPart
    linarith
  · rw [sourceSMatrix, phase, imaginaryProduct]
    simp

theorem the_cubic_branch_meets_a_strict_relative_error_budget
    (thirdCoefficient smallRange : Real)
    (coefficient : 0 ≤ thirdCoefficient ∧ thirdCoefficient ≤ 1)
    (parameter : 0 ≤ smallRange ∧ smallRange ≤ 1 / 8) :
    4 * (smallRange * cubicRootFamily thirdCoefficient smallRange) ^ 3 ≤ 1 / 16 := by
  have branch := (the_cubic_root_family_stays_on_the_perturbative_branch
    thirdCoefficient smallRange coefficient ⟨parameter.1, by linarith [parameter.2]⟩).2
  have productNonnegative := mul_nonneg parameter.1 branch.2.2.1.le
  have productBound : smallRange * cubicRootFamily thirdCoefficient smallRange ≤ 1 / 4 := by
    have scaled := mul_le_mul_of_nonneg_left branch.2.2.2 parameter.1
    nlinarith [parameter.2]
  have cubic := pow_le_pow_left₀ productNonnegative productBound 3
  norm_num at cubic
  linarith

/-- Analytic/even effective-range functions with unitary on-shell S matrices
and genuine continued zeros. No finite-range Hamiltonian or regular interior
potential is claimed to realize these diagnostic functions. -/
def ControlledAnalyticPhaseAt (thirdCoefficient smallRange : Real) : Prop :=
  0 < smallRange ∧ smallRange ≤ 1 / 8 ∧
    PerturbativeBranchAt smallRange (cubicRootFamily thirdCoefficient smallRange) ∧
    ControlledShapeRemainderAt smallRange (cubicRootFamily thirdCoefficient smallRange) 4 ∧
    4 * (smallRange * cubicRootFamily thirdCoefficient smallRange) ^ 3 ≤ 1 / 16 ∧
    PhysicsLogic.Framework.EffectiveRangeExpansion.NonvacuousEffectiveRangeExpansionAt
      (realPhase thirdCoefficient smallRange) 1 smallRange ∧
    Differentiable Complex (complexPhase thirdCoefficient smallRange) ∧
    (∀ momentum : Real, 0 < momentum →
      complexPhase thirdCoefficient smallRange momentum - Complex.I * momentum ≠ 0 ∧
      Complex.normSq (sourceSMatrix thirdCoefficient smallRange momentum) = 1) ∧
    complexPhase thirdCoefficient smallRange
        (-Complex.I * (cubicRootFamily thirdCoefficient smallRange : Complex)) -
        Complex.I * (-Complex.I * (cubicRootFamily thirdCoefficient smallRange : Complex)) ≠ 0 ∧
      sourceSMatrix thirdCoefficient smallRange
        (-Complex.I * (cubicRootFamily thirdCoefficient smallRange : Complex)) = 0

theorem the_controlled_branch_is_realized_by_actual_analytic_scattering_functions
    (thirdCoefficient smallRange : Real)
    (coefficient : 0 ≤ thirdCoefficient ∧ thirdCoefficient ≤ 1)
    (parameter : 0 < smallRange ∧ smallRange ≤ 1 / 8) :
    ControlledAnalyticPhaseAt thirdCoefficient smallRange := by
  have range : 0 ≤ smallRange ∧ smallRange ≤ 1 / 2 :=
    ⟨parameter.1.le, by linarith [parameter.2]⟩
  have branch := (the_cubic_root_family_stays_on_the_perturbative_branch
    thirdCoefficient smallRange coefficient range).2
  have boundZero := the_bound_state_is_a_genuine_source_s_matrix_zero
    thirdCoefficient smallRange branch.2.2.1
  exact ⟨parameter.1, parameter.2, branch,
    the_cubic_root_family_has_a_common_shape_remainder_bound thirdCoefficient smallRange coefficient range,
    the_cubic_branch_meets_a_strict_relative_error_budget thirdCoefficient smallRange coefficient
      ⟨parameter.1.le, parameter.2⟩,
    the_constructed_physical_phase_has_the_same_first_two_coefficients thirdCoefficient smallRange,
    the_constructed_phase_is_entire thirdCoefficient smallRange,
    fun momentum positive =>
      ⟨the_real_momentum_s_matrix_denominator_is_nonzero thirdCoefficient smallRange momentum positive,
        the_constructed_s_matrix_is_unitary_at_every_positive_momentum thirdCoefficient smallRange momentum positive⟩,
    boundZero.1, boundZero.2⟩

def AgreesAtThirdBindingOrder (first second : Real) : Prop :=
  ∀ smallRange ∈ Set.Ioc (0 : Real) (1 / 8),
    (cubicRootFamily first smallRange - secondOrderMomentum smallRange) / smallRange ^ 3 =
      (cubicRootFamily second smallRange - secondOrderMomentum smallRange) / smallRange ^ 3

theorem analytic_unitary_phase_data_do_not_determine_the_next_binding_coefficient :
    (∀ smallRange ∈ Set.Ioc (0 : Real) (1 / 8),
      ControlledAnalyticPhaseAt 0 smallRange ∧ ControlledAnalyticPhaseAt 1 smallRange) ∧
      ¬AgreesAtThirdBindingOrder 0 1 := by
  constructor
  · intro smallRange parameter
    exact ⟨the_controlled_branch_is_realized_by_actual_analytic_scattering_functions
      0 smallRange (by norm_num) parameter,
      the_controlled_branch_is_realized_by_actual_analytic_scattering_functions
        1 smallRange (by norm_num) parameter⟩
  · intro same
    have impossible := same (1 / 8) (by norm_num)
    rw [the_next_coefficient_readout_is_computed 0 (1 / 8) (by norm_num),
      the_next_coefficient_readout_is_computed 1 (1 / 8) (by norm_num)] at impossible
    norm_num at impossible

theorem a_controlled_analytic_binding_branch_is_not_an_exact_quadratic_root :
    ControlledAnalyticPhaseAt 0 (1 / 8) ∧
      bindingResidual (1 / 8) (cubicRootFamily 0 (1 / 8)) ≠ 0 := by
  refine ⟨the_controlled_branch_is_realized_by_actual_analytic_scattering_functions
    0 (1 / 8) (by norm_num) (by norm_num), ?_⟩
  norm_num [bindingResidual, cubicRootFamily]

end BindingIteration.Countermodels

end
end PhysicsLogic.Papers.BlattJackson1949
