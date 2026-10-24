import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CHSH's Removed-Polarizer Rates

The original pp. 881-882 distinguish the exceptional removed setting from
orientations. The probability identity uses R(a,infinity) and R(infinity,b).
Only the selected orientation rates are then calibrated to constants in (2a).
This is paper-local bookkeeping, not a detector-efficiency assumption.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.CHSH1969

universe u

structure CountingRateData (Setting : Type u) where
  removed : Setting
  correlation : Setting -> Setting -> Real
  coincidence : Setting -> Setting -> Real
  reference : Real
  leftConstant : Real
  rightConstant : Real

namespace CountingRateData

variable {Setting : Type u}

/-- The definition of R0 and the setting-dependent identity on p. 882. -/
def CorrelationRateIdentity (data : CountingRateData Setting) : Prop :=
  data.reference = data.coincidence data.removed data.removed ∧
    ∀ a b, data.correlation a b =
      4 * data.coincidence a b / data.reference -
        2 * data.coincidence a data.removed / data.reference -
        2 * data.coincidence data.removed b / data.reference + 1

/-- Constancy is needed at these four orientations, not at the removed setting. -/
def SelectedSingleRates (data : CountingRateData Setting)
    (a b c bPrime : Setting) : Prop :=
  data.coincidence a data.removed = data.leftConstant ∧
    data.coincidence bPrime data.removed = data.leftConstant ∧
      data.coincidence data.removed b = data.rightConstant ∧
        data.coincidence data.removed c = data.rightConstant

def CountingInequality (data : CountingRateData Setting)
    (a b c bPrime : Setting) : Prop :=
  |data.coincidence a b - data.coincidence a c| +
    data.coincidence bPrime b + data.coincidence bPrime c -
      data.leftConstant - data.rightConstant ≤ 0

/-- The direct substitution of the p. 882 identity, before imposing constant singles. -/
def MarginalCountingInequality (data : CountingRateData Setting)
    (a b c bPrime : Setting) : Prop :=
  |data.coincidence a b - data.coincidence a c -
      (data.coincidence data.removed b - data.coincidence data.removed c) / 2| +
    data.coincidence bPrime b + data.coincidence bPrime c -
      data.coincidence bPrime data.removed -
      (data.coincidence data.removed b + data.coincidence data.removed c) / 2 ≤ 0

theorem varying_marginals_translate_the_correlation_bound
    (data : CountingRateData Setting) (a b c bPrime : Setting)
    (positive : 0 < data.reference)
    (identity : data.CorrelationRateIdentity)
    (bound : |data.correlation a b - data.correlation a c| ≤
      2 - data.correlation bPrime b - data.correlation bPrime c) :
    data.MarginalCountingInequality a b c bPrime := by
  have scaled (x y : Setting) :
      data.reference * data.correlation x y =
        4 * data.coincidence x y - 2 * data.coincidence x data.removed -
          2 * data.coincidence data.removed y + data.reference := by
    rw [identity.2 x y]
    field_simp [ne_of_gt positive]
  have hab := scaled a b
  have hac := scaled a c
  have hbb := scaled bPrime b
  have hbc := scaled bPrime c
  have difference : data.reference * (data.correlation a b - data.correlation a c) =
      4 * (data.coincidence a b - data.coincidence a c -
        (data.coincidence data.removed b - data.coincidence data.removed c) / 2) := by
    linarith
  have absolute := congrArg abs difference
  rw [abs_mul, abs_of_pos positive, abs_mul, abs_of_pos (by norm_num : (0 : Real) < 4)]
    at absolute
  have scaledBound := mul_le_mul_of_nonneg_left bound (le_of_lt positive)
  unfold MarginalCountingInequality
  nlinarith

/-- The original (2a) is a specialization, not the bound for arbitrary marginal rates. -/
theorem selected_marginals_translate_the_correlation_bound
    (data : CountingRateData Setting) (a b c bPrime : Setting)
    (positive : 0 < data.reference)
    (identity : data.CorrelationRateIdentity)
    (singles : data.SelectedSingleRates a b c bPrime)
    (bound : |data.correlation a b - data.correlation a c| ≤
      2 - data.correlation bPrime b - data.correlation bPrime c) :
    data.CountingInequality a b c bPrime := by
  have translated := varying_marginals_translate_the_correlation_bound
    data a b c bPrime positive identity bound
  rcases singles with ⟨_ha, hbPrime, hb, hc⟩
  have half : (data.rightConstant + data.rightConstant) / 2 = data.rightConstant := by ring
  simpa only [MarginalCountingInequality, CountingInequality, hbPrime, hb, hc,
    sub_self, zero_div, sub_zero, half] using translated

end CountingRateData

namespace CountingRateCountermodels

set_option backward.isDefEq.respectTransparency false

/-- A uniform shared bit and a deterministic local binary emergence response. -/
def channel (setting : Option Bool) (hidden : Bool) : Real :=
  if setting.isNone then 1 else if hidden then 1 else -1

def emergence (setting : Option Bool) (hidden : Bool) : Real :=
  (channel setting hidden + 1) / 2

def pairRate (a b : Option Bool) : Real :=
  (emergence a false * emergence b false +
    emergence a true * emergence b true) / 2

def pairCorrelation (a b : Option Bool) : Real :=
  (channel a false * channel b false + channel a true * channel b true) / 2

def correlatedPair : CountingRateData (Option Bool) where
  removed := none
  correlation := pairCorrelation
  coincidence := pairRate
  reference := pairRate none none
  leftConstant := 1 / 2
  rightConstant := 1 / 2

theorem actual_pair_obeys_the_setting_dependent_identity :
    correlatedPair.CorrelationRateIdentity := by
  refine ⟨rfl, ?_⟩
  intro a b
  cases a <;> cases b <;>
    norm_num [correlatedPair, pairRate, pairCorrelation, emergence, channel]

theorem actual_pair_calibrates_the_selected_orientations :
    correlatedPair.SelectedSingleRates (some false) (some false) (some true) (some true) := by
  norm_num [CountingRateData.SelectedSingleRates, correlatedPair, pairRate, emergence, channel]

/-- The old universal constant-marginal substitution fails at (infinity,infinity). -/
theorem orientation_constants_do_not_extend_to_polarizer_removal :
    (correlatedPair.CorrelationRateIdentity ∧
      correlatedPair.SelectedSingleRates (some false) (some false) (some true) (some true)) ∧
      ¬(∀ a b, correlatedPair.correlation a b =
        4 * correlatedPair.coincidence a b / correlatedPair.reference -
          2 * correlatedPair.leftConstant / correlatedPair.reference -
          2 * correlatedPair.rightConstant / correlatedPair.reference + 1) := by
  refine ⟨⟨actual_pair_obeys_the_setting_dependent_identity,
    actual_pair_calibrates_the_selected_orientations⟩, ?_⟩
  intro oldIdentity
  have removed := oldIdentity none none
  norm_num [correlatedPair, pairRate, pairCorrelation, emergence, channel] at removed

theorem actual_pair_obeys_the_translated_counting_bound :
    correlatedPair.CountingInequality (some false) (some false) (some true) (some true) := by
  apply CountingRateData.selected_marginals_translate_the_correlation_bound
    correlatedPair (some false) (some false) (some true) (some true)
  · norm_num [correlatedPair, pairRate, emergence, channel]
  · exact actual_pair_obeys_the_setting_dependent_identity
  · exact actual_pair_calibrates_the_selected_orientations
  · norm_num [correlatedPair, pairCorrelation, channel]

/-- One orientation blocks emergence; the other resolves the actual shared bit. -/
def varyingChannel : Option Bool -> Bool -> Real
  | none, _ => 1
  | some false, _ => -1
  | some true, hidden => if hidden then 1 else -1

def varyingEmergence (setting : Option Bool) (hidden : Bool) : Real :=
  (varyingChannel setting hidden + 1) / 2

def varyingRate (a b : Option Bool) : Real :=
  (varyingEmergence a false * varyingEmergence b false +
    varyingEmergence a true * varyingEmergence b true) / 2

def varyingCorrelation (a b : Option Bool) : Real :=
  (varyingChannel a false * varyingChannel b false +
    varyingChannel a true * varyingChannel b true) / 2

/-- The constants are the actual single rates at the first orientation only. -/
def varyingPair : CountingRateData (Option Bool) where
  removed := none
  correlation := varyingCorrelation
  coincidence := varyingRate
  reference := varyingRate none none
  leftConstant := varyingRate (some false) none
  rightConstant := varyingRate none (some false)

theorem varying_rates_obey_the_probability_identity :
    varyingPair.CorrelationRateIdentity := by
  refine ⟨rfl, ?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;>
    norm_num [varyingPair, varyingRate, varyingCorrelation, varyingEmergence, varyingChannel]

theorem varying_rates_obey_bells_correlation_bound :
    |varyingPair.correlation (some false) (some false) -
      varyingPair.correlation (some false) (some true)| ≤
      2 - varyingPair.correlation (some true) (some false) -
        varyingPair.correlation (some true) (some true) := by
  norm_num [varyingPair, varyingCorrelation, varyingChannel]

theorem varying_rates_obey_the_unspecialized_counting_bound :
    varyingPair.MarginalCountingInequality (some false) (some false) (some true) (some true) := by
  apply CountingRateData.varying_marginals_translate_the_correlation_bound
    varyingPair (some false) (some false) (some true) (some true)
  · norm_num [varyingPair, varyingRate, varyingEmergence, varyingChannel]
  · exact varying_rates_obey_the_probability_identity
  · exact varying_rates_obey_bells_correlation_bound

theorem probability_bookkeeping_does_not_supply_constant_singles :
    (varyingPair.CorrelationRateIdentity ∧ 0 < varyingPair.reference ∧
      varyingPair.coincidence (some false) none = varyingPair.leftConstant ∧
      varyingPair.coincidence none (some false) = varyingPair.rightConstant) ∧
      ¬varyingPair.SelectedSingleRates (some false) (some false) (some true) (some true) := by
  refine ⟨⟨varying_rates_obey_the_probability_identity, ?_, rfl, rfl⟩, ?_⟩
  · norm_num [varyingPair, varyingRate, varyingEmergence, varyingChannel]
  · norm_num [CountingRateData.SelectedSingleRates, varyingPair, varyingRate,
      varyingEmergence, varyingChannel]

theorem unspecialized_bound_does_not_supply_equation_2a_without_calibration :
    (varyingPair.CorrelationRateIdentity ∧ 0 < varyingPair.reference ∧
      varyingPair.MarginalCountingInequality (some false) (some false) (some true) (some true)) ∧
      ¬varyingPair.CountingInequality (some false) (some false) (some true) (some true) := by
  refine ⟨⟨varying_rates_obey_the_probability_identity, ?_,
    varying_rates_obey_the_unspecialized_counting_bound⟩, ?_⟩
  · norm_num [varyingPair, varyingRate, varyingEmergence, varyingChannel]
  · norm_num [CountingRateData.CountingInequality, varyingPair, varyingRate,
      varyingEmergence, varyingChannel]

end CountingRateCountermodels

end PhysicsLogic.Papers.CHSH1969
