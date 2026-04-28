import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-!
# String-Theory Convention Formulae

Appendix-A convention data is useful only when downstream modules can compute
with it.  This file therefore keeps explicit formulae and small algebraic
theorems, not source-claim packages over convention tables.
-/

/-- Positive real rational power represented via logarithm/exponential. -/
noncomputable def positiveRealRationalPower (x : ℝ) (num den : ℝ) : ℝ :=
  Real.exp ((num / den) * Real.log x)

/-- Genus/external-state exponent in the bosonic closed-string factor
`g_s^(n + 2h - 2)`. -/
def bosonicAmplitudeGsExponent (genus externalStates : ℕ) : ℤ :=
  (externalStates : ℤ) + 2 * (genus : ℤ) - 2

/-- Adding one handle raises the bosonic closed-string coupling exponent by two. -/
theorem bosonicAmplitudeGsExponent_handle_shift (genus externalStates : ℕ) :
    bosonicAmplitudeGsExponent (genus + 1) externalStates =
      bosonicAmplitudeGsExponent genus externalStates + 2 := by
  calc
    bosonicAmplitudeGsExponent (genus + 1) externalStates =
        (externalStates : ℤ) + 2 * ((genus : ℤ) + 1) - 2 := by
      simp [bosonicAmplitudeGsExponent, Nat.cast_add]
    _ = ((externalStates : ℤ) + 2 * (genus : ℤ) - 2) + 2 := by ring
    _ = bosonicAmplitudeGsExponent genus externalStates + 2 := by rfl

/-- Sphere curvature normalization `8 pi / kappa^2`. -/
noncomputable def sphereCurvatureNormalization (kappa : ℝ) : ℝ :=
  8 * Real.pi / kappa ^ (2 : ℕ)

/-- Bosonic string convention `kappa = 2 pi g_s`. -/
noncomputable def bosonicKappa (gs : ℝ) : ℝ :=
  2 * Real.pi * gs

/-- Type-II string convention `kappa = (pi/2) g_s`. -/
noncomputable def typeIIKappa (gs : ℝ) : ℝ :=
  (Real.pi / 2) * gs

/-- Heterotic string convention `kappa = pi g_s`. -/
noncomputable def heteroticKappa (gs : ℝ) : ℝ :=
  Real.pi * gs

/-- Heterotic Yang-Mills coupling convention `g_YM = 2 pi g_s / sqrt(alpha')`. -/
noncomputable def heteroticYangMillsCoupling (gs alphaPrime : ℝ) : ℝ :=
  2 * Real.pi * gs / Real.sqrt alphaPrime

/-- The heterotic Yang-Mills formula is equivalently `2 kappa / sqrt(alpha')`. -/
theorem heteroticYangMills_eq_two_kappa_over_sqrt (gs alphaPrime : ℝ) :
    heteroticYangMillsCoupling gs alphaPrime =
      2 * heteroticKappa gs / Real.sqrt alphaPrime := by
  calc
    heteroticYangMillsCoupling gs alphaPrime =
        2 * Real.pi * gs / Real.sqrt alphaPrime := by rfl
    _ = 2 * (Real.pi * gs) / Real.sqrt alphaPrime := by ring
    _ = 2 * heteroticKappa gs / Real.sqrt alphaPrime := by rfl

/-- Bosonic open/closed coupling map `g_s = g_o^2`. -/
noncomputable def bosonicClosedCouplingFromOpen (go : ℝ) : ℝ :=
  go ^ (2 : ℕ)

/-- Bosonic D-brane tension from open-string variables. -/
noncomputable def bosonicDbraneTensionFromOpen (alphaPrime go : ℝ) : ℝ :=
  1 / (2 * Real.pi ^ (2 : ℕ) * alphaPrime * go ^ (2 : ℕ))

/-- Nonzero open coupling gives positive closed coupling under `g_s = g_o^2`. -/
theorem bosonicClosedCouplingFromOpen_positive {go : ℝ} (hgo : go ≠ 0) :
    0 < bosonicClosedCouplingFromOpen go := by
  have hsq : 0 < go ^ (2 : ℕ) := sq_pos_of_ne_zero hgo
  calc
    0 < go ^ (2 : ℕ) := hsq
    _ = bosonicClosedCouplingFromOpen go := by rfl

/-- Positive `alpha'` and nonzero open coupling give positive bosonic D-brane tension. -/
theorem bosonicDbraneTensionFromOpen_positive {alphaPrime go : ℝ}
    (h_alpha : 0 < alphaPrime) (h_go : go ≠ 0) :
    0 < bosonicDbraneTensionFromOpen alphaPrime go := by
  have h_pi_sq : 0 < Real.pi ^ (2 : ℕ) := sq_pos_of_ne_zero Real.pi_ne_zero
  have h_go_sq : 0 < go ^ (2 : ℕ) := sq_pos_of_ne_zero h_go
  have h_denom : 0 < 2 * Real.pi ^ (2 : ℕ) * alphaPrime * go ^ (2 : ℕ) := by
    positivity
  calc
    0 < (1 : ℝ) / (2 * Real.pi ^ (2 : ℕ) * alphaPrime * go ^ (2 : ℕ)) :=
      one_div_pos.mpr h_denom
    _ = bosonicDbraneTensionFromOpen alphaPrime go := by rfl

/-- Type-II Dp-brane tension convention. -/
noncomputable def typeIIDbraneTension (p : ℕ) (alphaPrime kappa : ℝ) : ℝ :=
  (Real.sqrt Real.pi / kappa) *
    positiveRealRationalPower (4 * Real.pi ^ (2 : ℕ) * alphaPrime) (3 - (p : ℝ)) 2

/-- The type-II D3-brane tension has zero `alpha'` exponent. -/
theorem typeIID3braneTension_eq_sqrt_pi_over_kappa (alphaPrime kappa : ℝ) :
    typeIIDbraneTension 3 alphaPrime kappa = Real.sqrt Real.pi / kappa := by
  calc
    typeIIDbraneTension 3 alphaPrime kappa =
        (Real.sqrt Real.pi / kappa) *
          positiveRealRationalPower (4 * Real.pi ^ (2 : ℕ) * alphaPrime)
            (3 - (3 : ℝ)) 2 := by
      rfl
    _ = (Real.sqrt Real.pi / kappa) * 1 := by
      simp [positiveRealRationalPower]
    _ = Real.sqrt Real.pi / kappa := by ring

/-- M2-brane tension in terms of the eleven-dimensional Planck mass. -/
noncomputable def mTheoryMembraneTension (planckMass11 : ℝ) : ℝ :=
  planckMass11 ^ (3 : ℕ) / (2 * Real.pi) ^ (2 : ℕ)

/-- M5-brane tension in terms of the eleven-dimensional Planck mass. -/
noncomputable def mTheoryFivebraneTension (planckMass11 : ℝ) : ℝ :=
  planckMass11 ^ (6 : ℕ) / (2 * Real.pi) ^ (5 : ℕ)

/-- The M5 tension is the square of the M2 tension divided by `2 pi`. -/
theorem mTheoryFivebraneTension_eq_membrane_sq_div_two_pi (planckMass11 : ℝ) :
    mTheoryFivebraneTension planckMass11 =
      mTheoryMembraneTension planckMass11 ^ (2 : ℕ) / (2 * Real.pi) := by
  have h_two_pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  calc
    mTheoryFivebraneTension planckMass11 =
        planckMass11 ^ (6 : ℕ) / (2 * Real.pi) ^ (5 : ℕ) := by rfl
    _ = (planckMass11 ^ (3 : ℕ) / (2 * Real.pi) ^ (2 : ℕ)) ^ (2 : ℕ) /
          (2 * Real.pi) := by
      field_simp [h_two_pi_ne]
    _ = mTheoryMembraneTension planckMass11 ^ (2 : ℕ) / (2 * Real.pi) := by rfl

end PhysicsLogic.StringTheory
