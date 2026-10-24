import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ising Field Activity and Gas Fugacity

Lee-Yang Part II, p. 411, equation (11), and p. 414, equations
(23)-(24): z = exp(-2H/kT), y = sigma*z. For a regular nearest-neighbor
lattice of coordination q, sigma = exp(-q*epsilon/kT); the displayed
simple cubic example has q=6. The unit-circle theorem concerns z, not y.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LeeYang1952.ActivityCoordinates

structure Parameters where
  coordination : ℕ
  interactionEnergy : ℝ
  thermalEnergy : ℝ

def Parameters.PhysicalDomain (parameters : Parameters) : Prop :=
  0 < parameters.coordination ∧ 0 < parameters.thermalEnergy

noncomputable def Parameters.fugacityScale (parameters : Parameters) : ℝ :=
  Real.exp (-(parameters.coordination : ℝ) * parameters.interactionEnergy /
    parameters.thermalEnergy)

noncomputable def Parameters.normalizedActivity (parameters : Parameters) (field : ℝ) : ℝ :=
  Real.exp (-2 * field / parameters.thermalEnergy)

noncomputable def Parameters.gasFugacity (parameters : Parameters) (field : ℝ) : ℝ :=
  Real.exp ((-2 * field - (parameters.coordination : ℝ) * parameters.interactionEnergy) /
    parameters.thermalEnergy)

/-- Analytic coordinate change on the complex plane, at fixed model parameters. -/
noncomputable def Parameters.toFugacity (parameters : Parameters) (z : ℂ) : ℂ :=
  (parameters.fugacityScale : ℂ) * z

theorem fugacity_scale_is_positive (parameters : Parameters) :
    0 < parameters.fugacityScale := Real.exp_pos _

theorem field_formulas_give_the_activity_rescaling (parameters : Parameters) (field : ℝ) :
    parameters.gasFugacity field =
      parameters.fugacityScale * parameters.normalizedActivity field := by
  unfold Parameters.gasFugacity Parameters.fugacityScale Parameters.normalizedActivity
  rw [← Real.exp_add]
  congr 1
  ring

theorem zero_field_has_unit_normalized_activity (parameters : Parameters) :
    parameters.normalizedActivity 0 = 1 := by
  simp [Parameters.normalizedActivity]

theorem zero_field_gas_fugacity_is_the_scale (parameters : Parameters) :
    parameters.gasFugacity 0 = parameters.fugacityScale := by
  rw [field_formulas_give_the_activity_rescaling, zero_field_has_unit_normalized_activity,
    mul_one]

theorem unit_normalized_activity_requires_zero_field
    (parameters : Parameters) (physical : parameters.PhysicalDomain) (field : ℝ) :
    parameters.normalizedActivity field = 1 ↔ field = 0 := by
  rw [Parameters.normalizedActivity, Real.exp_eq_one_iff]
  constructor
  · intro zero
    have product := (div_eq_zero_iff.mp zero).resolve_right (ne_of_gt physical.2)
    linarith
  · rintro rfl
    simp

theorem ferromagnetic_scale_is_below_one
    (parameters : Parameters) (physical : parameters.PhysicalDomain)
    (ferromagnetic : 0 < parameters.interactionEnergy) :
    parameters.fugacityScale < 1 := by
  apply Real.exp_lt_one_iff.mpr
  have coordination : (0 : ℝ) < parameters.coordination := by exact_mod_cast physical.1
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos coordination)
    ferromagnetic) physical.2

theorem complex_rescaling_preserves_positive_real_activity
    (parameters : Parameters) (z : ℝ) (positive : 0 < z) :
    0 < parameters.fugacityScale * z ∧
      parameters.toFugacity (z : ℂ) = ((parameters.fugacityScale * z : ℝ) : ℂ) := by
  exact ⟨mul_pos (fugacity_scale_is_positive parameters) positive, by
    simp [Parameters.toFugacity]⟩

theorem squared_fugacity_modulus_is_rescaled
    (parameters : Parameters) (z : ℂ) :
    Complex.normSq (parameters.toFugacity z) =
      parameters.fugacityScale ^ 2 * Complex.normSq z := by
  simp [Parameters.toFugacity, map_mul, Complex.normSq_ofReal, pow_two]

theorem unit_circle_becomes_the_fugacity_circle
    (parameters : Parameters) (z : ℂ) (unitCircle : Complex.normSq z = 1) :
    Complex.normSq (parameters.toFugacity z) = parameters.fugacityScale ^ 2 := by
  rw [squared_fugacity_modulus_is_rescaled, unitCircle, mul_one]

theorem complex_rescaling_is_injective (parameters : Parameters) :
    Function.Injective parameters.toFugacity := by
  intro left right equal
  have nonzero : (parameters.fugacityScale : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (fugacity_scale_is_positive parameters)
  exact mul_left_cancel₀ nonzero equal

theorem chain_scale_is_the_square_of_the_root_parameter
    (energy thermal : ℝ) :
    (Parameters.mk 2 energy thermal).fugacityScale =
      Real.exp (-energy / thermal) ^ 2 := by
  unfold Parameters.fugacityScale
  rw [pow_two, ← Real.exp_add]
  congr 1
  push_cast
  ring

theorem cubic_scale_is_the_sixth_power_of_the_root_parameter
    (energy thermal : ℝ) :
    (Parameters.mk 6 energy thermal).fugacityScale =
      Real.exp (-energy / thermal) ^ 6 := by
  rw [← Real.exp_nat_mul]
  unfold Parameters.fugacityScale
  congr 1
  push_cast
  ring

namespace Countermodels

noncomputable def ferromagnet : Parameters := ⟨6, 1, 1⟩

theorem zero_field_is_not_unit_gas_fugacity :
    ferromagnet.PhysicalDomain ∧ ferromagnet.normalizedActivity 0 = 1 ∧
      0 < ferromagnet.gasFugacity 0 ∧ ¬ferromagnet.gasFugacity 0 = 1 := by
  have physical : ferromagnet.PhysicalDomain := ⟨by decide, by norm_num [ferromagnet]⟩
  have smaller := ferromagnetic_scale_is_below_one ferromagnet physical (by norm_num [ferromagnet])
  rw [zero_field_gas_fugacity_is_the_scale]
  exact ⟨physical, zero_field_has_unit_normalized_activity ferromagnet,
    fugacity_scale_is_positive ferromagnet, ne_of_lt smaller⟩

theorem a_normalized_circle_root_is_not_a_unit_modulus_fugacity :
    Complex.normSq (-1 : ℂ) = 1 ∧
      Complex.normSq (ferromagnet.toFugacity (-1)) = ferromagnet.fugacityScale ^ 2 ∧
      ¬Complex.normSq (ferromagnet.toFugacity (-1)) = 1 := by
  have circle : Complex.normSq (-1 : ℂ) = 1 := by simp
  have scaled := unit_circle_becomes_the_fugacity_circle ferromagnet (-1) circle
  have smaller := ferromagnetic_scale_is_below_one ferromagnet
    ⟨by decide, by norm_num [ferromagnet]⟩ (by norm_num [ferromagnet])
  have positive := fugacity_scale_is_positive ferromagnet
  refine ⟨circle, scaled, ?_⟩
  rw [scaled]
  nlinarith

end Countermodels
end PhysicsLogic.Papers.LeeYang1952.ActivityCoordinates
