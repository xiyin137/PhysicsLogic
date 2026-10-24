import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Error-Resolved Decay-Rate Comparison

Gamow 1928, pp. 211-212, compares a local Coulomb log-rate approximation
with actual decay rates. The intercept belongs to the reference model;
identifying it with the reference nucleus needs a separate calibration.
The following sufficient error margins are a logical refinement, not
numerical accuracy estimates certified by the original paper. Rates use
one common unit, so their ratio is dimensionless. Diagnostics below test
this comparison inference, not solutions of the nuclear wave equation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Gamow1928.LogRateComparison

noncomputable section

structure Data where
  lowerRate : Real
  higherRate : Real
  logBase : Real
  intercept : Real
  slope : Real
  energyIncrement : Real
  lowerError : Real
  higherError : Real

namespace Data

def logRate (data : Data) (rate : Real) : Real := Real.log rate / Real.log data.logBase

def PositiveComparison (data : Data) : Prop :=
  0 < data.lowerRate ∧ 0 < data.higherRate ∧ 1 < data.logBase ∧
    0 < data.slope ∧ 0 < data.energyIncrement ∧
    0 ≤ data.lowerError ∧ 0 ≤ data.higherError

def ReferenceCalibration (data : Data) : Prop :=
  |data.logRate data.lowerRate - data.intercept| ≤ data.lowerError

def HigherApproximation (data : Data) : Prop :=
  |data.logRate data.higherRate -
    (data.intercept + data.slope * data.energyIncrement)| ≤ data.higherError

def CalibratedComparison (data : Data) : Prop :=
  data.PositiveComparison ∧ data.ReferenceCalibration ∧ data.HigherApproximation

def ResolvesTrend (data : Data) : Prop :=
  data.lowerError + data.higherError < data.slope * data.energyIncrement

theorem calibrated_comparison_bounds_the_actual_log_rate_ratio (data : Data)
    (calibrated : data.CalibratedComparison) :
    |data.logRate (data.higherRate / data.lowerRate) -
      data.slope * data.energyIncrement| ≤ data.lowerError + data.higherError := by
  rcases calibrated with ⟨domain, lower, higher⟩
  have ratio : data.logRate (data.higherRate / data.lowerRate) =
      data.logRate data.higherRate - data.logRate data.lowerRate := by
    unfold logRate
    rw [Real.log_div (ne_of_gt domain.2.1) (ne_of_gt domain.1), sub_div]
  rw [ratio]
  unfold ReferenceCalibration at lower
  unfold HigherApproximation at higher
  calc
    _ = |(data.logRate data.higherRate -
        (data.intercept + data.slope * data.energyIncrement)) +
        -(data.logRate data.lowerRate - data.intercept)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_neg]; linarith)

theorem resolved_calibrated_comparison_has_faster_actual_decay (data : Data)
    (calibrated : data.CalibratedComparison) (resolved : data.ResolvesTrend) :
    data.lowerRate < data.higherRate := by
  have estimate := data.calibrated_comparison_bounds_the_actual_log_rate_ratio calibrated
  have domain := calibrated.1
  have positiveLog : 0 < data.logRate (data.higherRate / data.lowerRate) := by
    have lower := (abs_le.mp estimate).1
    unfold ResolvesTrend at resolved
    linarith
  have logarithm : 0 < Real.log (data.higherRate / data.lowerRate) :=
    (div_pos_iff_of_pos_right (Real.log_pos domain.2.2.1)).mp positiveLog
  have ratio : 1 < data.higherRate / data.lowerRate :=
    (Real.log_pos_iff (by exact div_nonneg (le_of_lt domain.2.1) (le_of_lt domain.1))).mp logarithm
  exact (one_lt_div domain.1).mp ratio

end Data

namespace Countermodels

def uncalibrated : Data where
  lowerRate := Real.exp 2
  higherRate := Real.exp 1
  logBase := Real.exp 1
  intercept := 0
  slope := 1
  energyIncrement := 1
  lowerError := 0
  higherError := 0

theorem exact_higher_approximation_does_not_calibrate_the_reference :
    (uncalibrated.PositiveComparison ∧ uncalibrated.HigherApproximation ∧
      uncalibrated.ResolvesTrend) ∧ ¬uncalibrated.ReferenceCalibration := by
  norm_num [uncalibrated, Data.PositiveComparison, Data.HigherApproximation,
    Data.ResolvesTrend, Data.ReferenceCalibration, Data.logRate, Real.exp_pos,
    Real.one_lt_exp_iff]

theorem uncalibrated_positive_slope_can_reverse_the_actual_rate_order :
    (uncalibrated.PositiveComparison ∧ uncalibrated.HigherApproximation ∧
      uncalibrated.ResolvesTrend) ∧ ¬uncalibrated.lowerRate < uncalibrated.higherRate := by
  refine ⟨exact_higher_approximation_does_not_calibrate_the_reference.1, ?_⟩
  norm_num [uncalibrated, Real.exp_lt_exp]

def unresolved : Data :=
  { uncalibrated with
    lowerRate := Real.exp 1
    higherRate := 1
    lowerError := 1
    higherError := 1 }

theorem bounded_two_endpoint_errors_can_reverse_the_actual_rate_order :
    unresolved.CalibratedComparison ∧ ¬unresolved.lowerRate < unresolved.higherRate := by
  norm_num [unresolved, uncalibrated, Data.CalibratedComparison, Data.PositiveComparison,
    Data.ReferenceCalibration, Data.HigherApproximation, Data.logRate,
    Real.exp_pos, Real.one_lt_exp_iff, Real.exp_lt_one_iff]

def threshold : Data :=
  { uncalibrated with lowerRate := Real.exp 1, lowerError := 1 }

theorem a_nonstrict_error_margin_allows_equal_actual_decay_rates :
    (threshold.CalibratedComparison ∧
      threshold.lowerError + threshold.higherError ≤ threshold.slope * threshold.energyIncrement) ∧
      ¬threshold.lowerRate < threshold.higherRate := by
  norm_num [threshold, uncalibrated, Data.CalibratedComparison, Data.PositiveComparison,
    Data.ReferenceCalibration, Data.HigherApproximation, Data.logRate,
    Real.exp_pos, Real.one_lt_exp_iff]

end Countermodels

end
end PhysicsLogic.Papers.Gamow1928.LogRateComparison
