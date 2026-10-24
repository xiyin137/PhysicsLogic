import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The One-Dimensional Lee-Yang Root Gap

Part II, p. 416, equations (43)-(44). The transfer-matrix calculation is
imported as the root formula, not as absence of accumulation or a phase
transition. The bounds below are its elementary consequences. The parameter
`x = exp(-epsilon/(kT))` is fixed while chain length increases.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LeeYang1952.OneDimensionalRoots

structure ThermalParameters where
  interactionEnergy : ℝ
  thermalEnergy : ℝ

def ThermalParameters.FiniteTemperatureFerromagnet
    (parameters : ThermalParameters) : Prop :=
  0 < parameters.interactionEnergy ∧ 0 < parameters.thermalEnergy

noncomputable def ThermalParameters.boltzmannFactor
    (parameters : ThermalParameters) : ℝ :=
  Real.exp (-parameters.interactionEnergy / parameters.thermalEnergy)

theorem thermal_parameters_give_positive_factor_below_one
    (parameters : ThermalParameters)
    (physical : parameters.FiniteTemperatureFerromagnet) :
    0 < parameters.boltzmannFactor ∧ parameters.boltzmannFactor < 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos physical.1)
    physical.2)

/-- Equation (43), including the closed-chain size and printed index range. -/
def FiniteRootFormula (x : ℝ) (length : ℕ) (root : ℂ) : Prop :=
  0 < length ∧ ∃ j : ℕ, 1 ≤ j ∧ 2 * j ≤ length + 1 ∧
    root.re = -x ^ 2 + (1 - x ^ 2) *
      Real.cos (Real.pi * (2 * (j : ℝ) - 1) / (length : ℝ))

def OnUnitCircle (root : ℂ) : Prop := root.re ^ 2 + root.im ^ 2 = 1

theorem finite_root_formula_bounds_real_part
    (x : ℝ) (length : ℕ) (root : ℂ)
    (nonnegative : 0 ≤ x) (atMostOne : x ≤ 1)
    (formula : FiniteRootFormula x length root) :
    root.re ≤ 1 - 2 * x ^ 2 := by
  obtain ⟨_, j, _, _, value⟩ := formula
  have coefficient : 0 ≤ 1 - x ^ 2 := by nlinarith
  have bound := mul_le_mul_of_nonneg_left
    (Real.cos_le_one (Real.pi * (2 * (j : ℝ) - 1) / (length : ℝ))) coefficient
  rw [value]
  nlinarith

/-- The distance bound is uniform in chain length, not in temperature. -/
theorem root_gap_at_positive_real_activity
    (x y : ℝ) (length : ℕ) (root : ℂ)
    (nonnegative : 0 ≤ x) (atMostOne : x ≤ 1) (positiveActivity : 0 < y)
    (formula : FiniteRootFormula x length root) (circle : OnUnitCircle root) :
    4 * y * x ^ 2 ≤ Complex.normSq (root - (y : ℂ)) := by
  have realBound := finite_root_formula_bounds_real_part
    x length root nonnegative atMostOne formula
  have scaled := mul_le_mul_of_nonneg_left realBound positiveActivity.le
  dsimp [Complex.normSq, OnUnitCircle] at *
  simp only [sub_zero]
  nlinarith [sq_nonneg (y - 1)]

/-- Equation (44), with both complex-conjugate endpoints represented. -/
noncomputable def upperEndpoint (x : ℝ) : ℂ :=
  ⟨1 - 2 * x ^ 2, 2 * x * Real.sqrt (1 - x ^ 2)⟩

noncomputable def lowerEndpoint (x : ℝ) : ℂ :=
  ⟨1 - 2 * x ^ 2, -(2 * x * Real.sqrt (1 - x ^ 2))⟩

theorem endpoints_have_unit_modulus_and_exact_gap
    (x : ℝ) (nonnegative : 0 ≤ x) (atMostOne : x ≤ 1) :
    OnUnitCircle (upperEndpoint x) ∧ OnUnitCircle (lowerEndpoint x) ∧
      Complex.normSq (upperEndpoint x - 1) = 4 * x ^ 2 ∧
      Complex.normSq (lowerEndpoint x - 1) = 4 * x ^ 2 := by
  have square : (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 - x ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  dsimp [OnUnitCircle, upperEndpoint, lowerEndpoint, Complex.normSq]
  constructor
  · nlinarith [sq_nonneg x]
  constructor
  · nlinarith [sq_nonneg x]
  constructor <;> nlinarith [sq_nonneg x]

theorem finite_temperature_has_positive_endpoint_gap
    (parameters : ThermalParameters)
    (physical : parameters.FiniteTemperatureFerromagnet) :
    0 < Complex.normSq (upperEndpoint parameters.boltzmannFactor - 1) := by
  obtain ⟨positive, belowOne⟩ := thermal_parameters_give_positive_factor_below_one
    parameters physical
  rw [(endpoints_have_unit_modulus_and_exact_gap
    parameters.boltzmannFactor positive.le belowOne.le).2.2.1]
  positivity

/-- No common positive gap follows when the Boltzmann factor can approach zero. -/
theorem positive_factors_have_no_uniform_endpoint_gap :
    ∀ gap : ℝ, 0 < gap → ∃ x : ℝ, 0 < x ∧ x < 1 ∧
      OnUnitCircle (upperEndpoint x) ∧
      0 < Complex.normSq (upperEndpoint x - 1) ∧
      Complex.normSq (upperEndpoint x - 1) < gap := by
  intro gap positiveGap
  let x := min (1 / 2 : ℝ) (gap / 8)
  have positive : 0 < x := lt_min (by norm_num) (by positivity)
  have half : x ≤ 1 / 2 := min_le_left _ _
  have small : x ≤ gap / 8 := min_le_right _ _
  have belowOne : x < 1 := by linarith
  have endpoints := endpoints_have_unit_modulus_and_exact_gap
    x positive.le belowOne.le
  refine ⟨x, positive, belowOne, endpoints.1, ?_, ?_⟩
  · rw [endpoints.2.2.1]
    positivity
  · rw [endpoints.2.2.1]
    nlinarith

namespace Countermodels

theorem zero_factor_retains_circle_but_loses_strict_gap :
    OnUnitCircle (upperEndpoint 0) ∧
      ¬0 < Complex.normSq (upperEndpoint 0 - 1) := by
  have endpoints := endpoints_have_unit_modulus_and_exact_gap 0 (by norm_num) (by norm_num)
  refine ⟨endpoints.1, ?_⟩
  rw [endpoints.2.2.1]
  norm_num

set_option backward.isDefEq.respectTransparency false in
theorem factor_above_one_retains_a_root_but_not_the_ferromagnetic_gap :
    FiniteRootFormula 2 1 (-1) ∧ OnUnitCircle (-1) ∧
      ¬4 * (2 : ℝ) ^ 2 ≤ Complex.normSq ((-1 : ℂ) - 1) := by
  refine ⟨⟨by norm_num, 1, by norm_num, by norm_num, ?_⟩, ?_, ?_⟩
  · norm_num
  · simp [OnUnitCircle]
  · simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
    norm_num

set_option backward.isDefEq.respectTransparency false in
theorem real_part_formula_without_circle_can_meet_positive_axis :
    FiniteRootFormula (1 / 2) 3 (1 / 8) ∧
      0 < (1 / 8 : ℝ) ∧ ¬OnUnitCircle (1 / 8) := by
  refine ⟨⟨by norm_num, 1, by norm_num, by norm_num, ?_⟩, by norm_num, ?_⟩
  · norm_num [Real.cos_pi_div_three]
  · norm_num [OnUnitCircle]

end Countermodels

set_option backward.isDefEq.respectTransparency false in
theorem every_positive_factor_below_one_has_thermal_realization
    (x : ℝ) (positive : 0 < x) (belowOne : x < 1) :
    ∃ parameters : ThermalParameters,
      parameters.FiniteTemperatureFerromagnet ∧ parameters.interactionEnergy = 1 ∧
        parameters.boltzmannFactor = x := by
  have negativeLog := Real.log_neg positive belowOne
  refine ⟨⟨1, -1 / Real.log x⟩, ⟨by norm_num, ?_⟩, rfl, ?_⟩
  · exact div_pos_of_neg_of_neg (by norm_num) negativeLog
  · simpa [ThermalParameters.boltzmannFactor, div_div] using Real.exp_log positive

theorem finite_temperatures_have_no_uniform_endpoint_gap :
    ¬∃ gap : ℝ, 0 < gap ∧ ∀ parameters : ThermalParameters,
      parameters.FiniteTemperatureFerromagnet →
        parameters.interactionEnergy = 1 →
        gap ≤ Complex.normSq (upperEndpoint parameters.boltzmannFactor - 1) := by
  rintro ⟨gap, positiveGap, uniform⟩
  obtain ⟨x, positive, belowOne, _, _, small⟩ :=
    positive_factors_have_no_uniform_endpoint_gap gap positiveGap
  obtain ⟨parameters, physical, energy, factor⟩ :=
    every_positive_factor_below_one_has_thermal_realization x positive belowOne
  have bound := uniform parameters physical energy
  rw [factor] at bound
  exact (not_lt_of_ge bound) small

theorem inhabited_finite_temperature_gap_is_not_temperature_uniform :
    (∃ parameters : ThermalParameters,
      parameters.FiniteTemperatureFerromagnet ∧ parameters.interactionEnergy = 1 ∧
        0 < Complex.normSq (upperEndpoint parameters.boltzmannFactor - 1)) ∧
    ¬∃ gap : ℝ, 0 < gap ∧ ∀ parameters : ThermalParameters,
      parameters.FiniteTemperatureFerromagnet → parameters.interactionEnergy = 1 →
        gap ≤ Complex.normSq (upperEndpoint parameters.boltzmannFactor - 1) := by
  refine ⟨?_, finite_temperatures_have_no_uniform_endpoint_gap⟩
  let parameters : ThermalParameters := ⟨1, 1⟩
  have physical : parameters.FiniteTemperatureFerromagnet := ⟨by norm_num, by norm_num⟩
  exact ⟨parameters, physical, rfl, finite_temperature_has_positive_endpoint_gap parameters physical⟩

end PhysicsLogic.Papers.LeeYang1952.OneDimensionalRoots
