import PhysicsLogic.QFT.CFT.TwoDimensional.Examples
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Free Two-Dimensional Boson CFT

This example consumes the theorem-bearing free-boson substrate in
`QFT.CFT.TwoDimensional.Examples`.  The point is deliberately narrow:
the central charge and vertex weights are computed from explicit algebraic
coefficients, and the massless scalar's logarithmic infrared fluctuation is
proved unbounded, rather than supplied as a paper-level field.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.Free2DBosonCFT

open PhysicsLogic.QFT.CFT.TwoDimensional

/-- The fourth-order pole coefficient in the free-boson `T(z)T(w)` OPE is
`1/2`. -/
theorem ttOPE_fourthPoleCoefficient :
    freeBosonStressTensorDoubleContractionCoeff = 1 / 2 :=
  freeBosonStressTensorDoubleContractionCoeff_eq_half

/-- The free-boson stress-tensor OPE gives central charge `c = 1`. -/
theorem centralCharge_from_ttOPE :
    centralChargeFromTTOPEFourthPole freeBosonStressTensorDoubleContractionCoeff =
      free_boson_central_charge :=
  free_boson_central_charge_from_tt_ope

/-- The chiral vertex operator with momentum `sqrt 2` is marginal. -/
theorem sqrtTwoVertex_holomorphicWeight_one :
    vertex_operator_weight (Real.sqrt 2) = 1 :=
  vertex_operator_weight_sqrt_two

/-- At the self-dual radius, the momentum-winding weights reduce to the
displayed left/right-moving squares. -/
theorem selfDualRadius_weights (n m : ℤ) :
    momentum_winding_weight self_dual_radius n m =
      (((n : ℝ) + (m : ℝ)) ^ (2 : Nat) / 2,
        ((n : ℝ) - (m : ℝ)) ^ (2 : Nat) / 2) :=
  momentum_winding_weight_self_dual n m

/-- Momentum/winding exchange with `R -> 1/R` leaves the conformal weights
unchanged. -/
theorem tDuality_preserves_weights
    (R : ℝ) (hR : R ≠ 0) (n m : ℤ) :
    momentum_winding_weight (1 / R) m n =
      momentum_winding_weight R n m :=
  momentum_winding_weight_t_duality R hR n m

/-- The normalized logarithmic infrared fluctuation for a two-dimensional
massless scalar at radius `r`.  The coefficient is conventional; the theorem
below is the Coleman-relevant fact that the logarithm is unbounded. -/
noncomputable def masslessFreeBosonLogFluctuation (r : ℝ) : ℝ :=
  2 * Real.log r

theorem masslessFreeBosonLogFluctuation_at_exponential_scale (M : ℝ) :
    masslessFreeBosonLogFluctuation (Real.exp ((M + 1) / 2)) = M + 1 := by
  unfold masslessFreeBosonLogFluctuation
  rw [Real.log_exp]
  ring

theorem masslessFreeBosonLogFluctuation_unbounded :
    ∀ M : ℝ, ∃ r : ℝ, 0 < r ∧ masslessFreeBosonLogFluctuation r > M := by
  intro M
  refine ⟨Real.exp ((M + 1) / 2), Real.exp_pos _, ?_⟩
  rw [masslessFreeBosonLogFluctuation_at_exponential_scale]
  linarith

end PhysicsLogic.Examples.Free2DBosonCFT
