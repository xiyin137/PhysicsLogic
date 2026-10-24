import PhysicsLogic.Papers.LeeYang1952.SpinReversal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Magnetization, Root Density, and Coexistence

Part II, p. 415, equations (29)-(38), and p. 417, equation (47).
The thermodynamic limit precedes the one-sided zero-field limits.
The exact magnetization calculation and the boundary values of the angular
integral are separate inputs. Density jumps and specific volumes are derived.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogic.Papers.LeeYang1952.Coexistence

open Filter Topology SpinGasDictionary
open scoped Interval

structure MagneticData where
  magnetization : ℝ → ℝ
  spontaneous : ℝ
  angularRootDensity : ℝ → ℝ

noncomputable def density (data : MagneticData) (field : ℝ) : ℝ :=
  (1 - data.magnetization field) / 2

noncomputable def gasDensity (data : MagneticData) : ℝ := (1 - data.spontaneous) / 2
noncomputable def liquidDensity (data : MagneticData) : ℝ := (1 + data.spontaneous) / 2
noncomputable def specificVolume (data : MagneticData) (field : ℝ) : ℝ := 1 / density data field

def ThermodynamicMagnetizationCalculation {Size : Type*}
    (family : ThermodynamicFamily Size) (data : MagneticData) : Prop :=
  ∀ field, field ≠ 0 → Tendsto (fun size => (family.model field size).magnetization)
    family.sizeFilter (𝓝 (data.magnetization field))

def OneSidedMagnetizationCalculation (data : MagneticData) : Prop :=
  Tendsto data.magnetization (𝓝[>] 0) (𝓝 data.spontaneous) ∧
  Tendsto data.magnetization (𝓝[<] 0) (𝓝 (-data.spontaneous))

def PositiveFieldMagnetizationCalculation (data : MagneticData) : Prop :=
  Tendsto data.magnetization (𝓝[>] 0) (𝓝 data.spontaneous)

def OddMagnetizationAwayFromZero (data : MagneticData) : Prop :=
  ∀ field, field ≠ 0 → data.magnetization (-field) = -data.magnetization field

theorem microscopic_spin_reversal_transports_to_the_nonzero_field_limit {Size : Type*}
    (family : ThermodynamicFamily Size) (data : MagneticData)
    (physical : family.PhysicalDomain)
    (calculation : ThermodynamicMagnetizationCalculation family data) :
    OddMagnetizationAwayFromZero data := by
  letI : family.sizeFilter.NeBot := physical.1
  intro field nonzero
  have reversed := calculation (-field) (neg_ne_zero.mpr nonzero)
  have negative := (calculation field nonzero).neg
  have identity : (fun size => (family.model (-field) size).magnetization) =
      (fun size => -(family.model field size).magnetization) := by
    funext size
    exact SpinReversal.finite_magnetization_is_odd_in_field (family.model field size)
  rw [identity] at reversed
  exact tendsto_nhds_unique reversed negative

theorem spin_reversal_and_the_positive_limit_determine_both_one_sided_limits
    (data : MagneticData) (odd : OddMagnetizationAwayFromZero data)
    (positive : PositiveFieldMagnetizationCalculation data) :
    OneSidedMagnetizationCalculation data := by
  have reversal : Tendsto (fun field : ℝ => -field) (𝓝[<] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · apply eventually_nhdsWithin_of_forall
      intro field negative
      exact neg_pos.mpr (show field < 0 from negative)
  refine ⟨positive, ?_⟩
  apply ((positive.comp reversal).neg).congr'
  apply eventually_nhdsWithin_of_forall
  intro field negative
  simp only [Function.comp_apply, odd field (ne_of_lt negative), neg_neg]

theorem the_microscopic_family_needs_only_the_positive_field_limit {Size : Type*}
    (family : ThermodynamicFamily Size) (data : MagneticData)
    (physical : family.PhysicalDomain)
    (thermodynamic : ThermodynamicMagnetizationCalculation family data)
    (positive : PositiveFieldMagnetizationCalculation data) :
    OneSidedMagnetizationCalculation data :=
  spin_reversal_and_the_positive_limit_determine_both_one_sided_limits data
    (microscopic_spin_reversal_transports_to_the_nonzero_field_limit family data physical thermodynamic)
    positive

theorem setting_zero_field_before_the_volume_limit_gives_zero {Size : Type*}
    (family : ThermodynamicFamily Size) :
    Tendsto (fun size => (family.model 0 size).magnetization) family.sizeFilter (𝓝 0) := by
  have identity : (fun size => (family.model 0 size).magnetization) = fun _ => 0 := by
    funext size
    exact SpinReversal.finite_zero_field_magnetization_vanishes (family.model 0 size) rfl
  rw [identity]
  exact tendsto_const_nhds

theorem a_positive_spontaneous_limit_is_not_the_zero_field_first_limit {Size : Type*}
    (family : ThermodynamicFamily Size) (data : MagneticData)
    (physical : family.PhysicalDomain) (positive : 0 < data.spontaneous) :
    ¬Tendsto (fun size => (family.model 0 size).magnetization)
      family.sizeFilter (𝓝 data.spontaneous) := by
  letI : family.sizeFilter.NeBot := physical.1
  intro limit
  have equal := tendsto_nhds_unique limit (setting_zero_field_before_the_volume_limit_gives_zero family)
  exact (ne_of_gt positive) equal

def DensityCoexistenceLimits (data : MagneticData) : Prop :=
  Tendsto (density data) (𝓝[>] 0) (𝓝 (gasDensity data)) ∧
  Tendsto (density data) (𝓝[<] 0) (𝓝 (liquidDensity data))

theorem microscopic_dictionary_transports_the_density_limit {Size : Type*}
    (family : ThermodynamicFamily Size) (data : MagneticData)
    (physical : family.PhysicalDomain)
    (calculation : ThermodynamicMagnetizationCalculation family data)
    (field : ℝ) (nonzero : field ≠ 0) :
    Tendsto (fun size => (family.model field size).density)
      family.sizeFilter (𝓝 (density data field)) := by
  have identity : (fun size => (family.model field size).density) =
      (fun size => (1 - (family.model field size).magnetization) / 2) := by
    funext size
    exact (family.finite_family_realizes_the_dictionary physical field size).2.2.2.1
  rw [identity]
  exact ((calculation field nonzero).const_sub 1).div_const 2

theorem one_sided_magnetization_limits_determine_gas_and_liquid_densities
    (data : MagneticData) (calculation : OneSidedMagnetizationCalculation data) :
    DensityCoexistenceLimits data := by
  refine ⟨(calculation.1.const_sub 1).div_const 2, ?_⟩
  simpa only [density, liquidDensity, sub_neg_eq_add] using
    (calculation.2.const_sub 1).div_const 2

theorem nonzero_spontaneous_magnetization_excludes_continuity
    (data : MagneticData) (positive : 0 < data.spontaneous)
    (calculation : OneSidedMagnetizationCalculation data) :
    ¬ContinuousAt data.magnetization 0 := by
  intro continuous
  have right := tendsto_nhds_unique calculation.1 (continuous.mono_left nhdsWithin_le_nhds)
  have left := tendsto_nhds_unique calculation.2 (continuous.mono_left nhdsWithin_le_nhds)
  linarith

theorem coexistence_densities_obey_the_constant_diameter_and_jump
    (data : MagneticData) :
    gasDensity data + liquidDensity data = 1 ∧
    liquidDensity data - gasDensity data = data.spontaneous := by
  dsimp [gasDensity, liquidDensity]
  constructor <;> ring

theorem physical_spontaneous_amplitude_gives_distinct_positive_phase_densities
    (data : MagneticData) (positive : 0 < data.spontaneous) (unsaturated : data.spontaneous < 1) :
    0 < gasDensity data ∧ gasDensity data < liquidDensity data ∧ liquidDensity data < 1 := by
  dsimp [gasDensity, liquidDensity]
  constructor
  · linarith
  constructor <;> linarith

theorem positive_phase_densities_transport_the_specific_volume_limits
    (data : MagneticData) (limits : DensityCoexistenceLimits data)
    (gasPositive : 0 < gasDensity data) (liquidPositive : 0 < liquidDensity data) :
    Tendsto (specificVolume data) (𝓝[>] 0) (𝓝 (1 / gasDensity data)) ∧
    Tendsto (specificVolume data) (𝓝[<] 0) (𝓝 (1 / liquidDensity data)) :=
  ⟨tendsto_const_nhds.div limits.1 (ne_of_gt gasPositive),
    tendsto_const_nhds.div limits.2 (ne_of_gt liquidPositive)⟩

def BelowCritical (x : ℝ) : Prop := 0 < x ∧ x < Real.sqrt 2 - 1

/-- The nonnegative eighth-power form of the printed equation (47). -/
def Equation47Calculation (x amplitude : ℝ) : Prop :=
  0 ≤ amplitude ∧ amplitude ^ 8 * (1 - x ^ 2) ^ 4 =
    (1 + x ^ 2) ^ 2 * (1 - 6 * x ^ 2 + x ^ 4)

theorem the_exact_square_lattice_amplitude_is_positive_and_unsaturated
    (x amplitude : ℝ) (low : BelowCritical x) (calculation : Equation47Calculation x amplitude) :
    0 < amplitude ∧ amplitude < 1 := by
  have sqrtSquare := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have sqrtNonnegative := Real.sqrt_nonneg (2 : ℝ)
  have belowOne : x < 1 := by nlinarith [low.2]
  have first : 0 < 1 - 2 * x - x ^ 2 := by nlinarith [low.1, low.2]
  have second : 0 < 1 + 2 * x - x ^ 2 := by nlinarith [low.1]
  have product := mul_pos first second
  have polynomialPositive : 0 < 1 - 6 * x ^ 2 + x ^ 4 := by nlinarith
  have numeratorPositive : 0 < (1 + x ^ 2) ^ 2 * (1 - 6 * x ^ 2 + x ^ 4) := by positivity
  have denominatorPositive : 0 < (1 - x ^ 2) ^ 4 := by
    apply pow_pos
    nlinarith [low.1]
  have nonzero : amplitude ≠ 0 := by
    intro zero
    have equation := calculation.2
    rw [zero] at equation
    simp only [zero_pow (by decide : 8 ≠ 0), zero_mul] at equation
    exact (ne_of_gt numeratorPositive) equation.symm
  have positive := lt_of_le_of_ne calculation.1 (Ne.symm nonzero)
  refine ⟨positive, ?_⟩
  by_contra notBelow
  have power : (1 : ℝ) ≤ amplitude ^ 8 := one_le_pow₀ (le_of_not_gt notBelow)
  have weighted := mul_le_mul_of_nonneg_right power denominatorPositive.le
  have difference : (1 - x ^ 2) ^ 4 -
      (1 + x ^ 2) ^ 2 * (1 - 6 * x ^ 2 + x ^ 4) = 16 * x ^ 4 := by ring
  have strict : 0 < 16 * x ^ 4 := mul_pos (by norm_num) (pow_pos low.1 _)
  rw [calculation.2] at weighted
  nlinarith

noncomputable def normalizedActivity (thermalEnergy field : ℝ) : ℝ :=
  Real.exp (-2 * field / thermalEnergy)

theorem unit_normalized_activity_is_exactly_zero_field
    (thermalEnergy field : ℝ) (positive : 0 < thermalEnergy) :
    normalizedActivity thermalEnergy field = 1 ↔ field = 0 := by
  simp [normalizedActivity, Real.exp_eq_one_iff, div_eq_zero_iff, ne_of_gt positive]

theorem positive_temperature_reverses_the_two_sides_of_zero_field
    (thermalEnergy : ℝ) (positive : 0 < thermalEnergy) :
    Tendsto (normalizedActivity thermalEnergy) (𝓝[>] 0) (𝓝[<] 1) ∧
    Tendsto (normalizedActivity thermalEnergy) (𝓝[<] 0) (𝓝[>] 1) := by
  have continuous : Continuous (normalizedActivity thermalEnergy) := by
    unfold normalizedActivity
    fun_prop
  have atZero : normalizedActivity thermalEnergy 0 = 1 := by simp [normalizedActivity]
  have limit : Tendsto (normalizedActivity thermalEnergy) (𝓝 0) (𝓝 1) := by
    simpa only [atZero] using continuous.tendsto 0
  constructor
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨limit.mono_left nhdsWithin_le_nhds, ?_⟩
    apply eventually_nhdsWithin_of_forall
    intro field fieldPositive
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (by nlinarith [show 0 < field from fieldPositive]) positive
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨limit.mono_left nhdsWithin_le_nhds, ?_⟩
    apply eventually_nhdsWithin_of_forall
    intro field fieldNegative
    apply Real.one_lt_exp_iff.mpr
    exact div_pos (by nlinarith [show field < 0 from fieldNegative]) positive

noncomputable def angularIntegral (rootDensity : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ angle in 0..Real.pi,
    rootDensity angle * (z - Real.cos angle) / (z ^ 2 - 2 * z * Real.cos angle + 1)

def AngularDensityDomain (rootDensity : ℝ → ℝ) : Prop :=
  (∀ angle ∈ Set.Icc 0 Real.pi, 0 ≤ rootDensity angle) ∧
  (∫ angle in 0..Real.pi, rootDensity angle) = 1 / 2 ∧
  ContinuousWithinAt rootDensity (Set.Icc 0 Real.pi) 0

def AngularMagnetizationFormula (thermalEnergy : ℝ) (data : MagneticData) : Prop :=
  ∀ field, field ≠ 0 → data.magnetization field =
    1 - 4 * normalizedActivity thermalEnergy field *
      angularIntegral data.angularRootDensity (normalizedActivity thermalEnergy field)

/-- Boundary values of the actual source integral. The singular-integral
calculation remains external; it does not assume a density jump. -/
def AngularIntegralBoundaryCalculation (rootDensity : ℝ → ℝ) : Prop :=
  AngularDensityDomain rootDensity →
    Tendsto (angularIntegral rootDensity) (𝓝[<] 1) (𝓝 (1 / 4 - Real.pi / 2 * rootDensity 0)) ∧
    Tendsto (angularIntegral rootDensity) (𝓝[>] 1) (𝓝 (1 / 4 + Real.pi / 2 * rootDensity 0))

theorem angular_integral_boundary_values_give_both_magnetization_limits
    (thermalEnergy : ℝ) (data : MagneticData) (positive : 0 < thermalEnergy)
    (formula : AngularMagnetizationFormula thermalEnergy data)
    (domain : AngularDensityDomain data.angularRootDensity)
    (boundary : AngularIntegralBoundaryCalculation data.angularRootDensity) :
    Tendsto data.magnetization (𝓝[>] 0) (𝓝 (2 * Real.pi * data.angularRootDensity 0)) ∧
    Tendsto data.magnetization (𝓝[<] 0) (𝓝 (-2 * Real.pi * data.angularRootDensity 0)) := by
  have orientation := positive_temperature_reverses_the_two_sides_of_zero_field thermalEnergy positive
  have activityLimit := tendsto_nhds_of_tendsto_nhdsWithin orientation.1
  have integralLimit := (boundary domain).1.comp orientation.1
  have computed := ((activityLimit.const_mul 4).mul integralLimit).const_sub 1
  have sourceLimit : Tendsto data.magnetization (𝓝[>] 0)
      (𝓝 (1 - 4 * 1 * (1 / 4 - Real.pi / 2 * data.angularRootDensity 0))) := by
    apply computed.congr'
    apply eventually_nhdsWithin_of_forall
    intro field fieldPositive
    exact (formula field (ne_of_gt fieldPositive)).symm
  have otherActivityLimit := tendsto_nhds_of_tendsto_nhdsWithin orientation.2
  have otherIntegralLimit := (boundary domain).2.comp orientation.2
  have otherComputed := ((otherActivityLimit.const_mul 4).mul otherIntegralLimit).const_sub 1
  have otherSourceLimit : Tendsto data.magnetization (𝓝[<] 0)
      (𝓝 (1 - 4 * 1 * (1 / 4 + Real.pi / 2 * data.angularRootDensity 0))) := by
    apply otherComputed.congr'
    apply eventually_nhdsWithin_of_forall
    intro field fieldNegative
    exact (formula field (ne_of_lt fieldNegative)).symm
  have inside : 1 - 4 * 1 * (1 / 4 - Real.pi / 2 * data.angularRootDensity 0) =
      2 * Real.pi * data.angularRootDensity 0 := by ring
  have outside : 1 - 4 * 1 * (1 / 4 + Real.pi / 2 * data.angularRootDensity 0) =
      -2 * Real.pi * data.angularRootDensity 0 := by ring
  exact ⟨inside ▸ sourceLimit, outside ▸ otherSourceLimit⟩

theorem angular_integral_boundary_values_determine_the_spontaneous_amplitude
    (thermalEnergy : ℝ) (data : MagneticData) (positive : 0 < thermalEnergy)
    (formula : AngularMagnetizationFormula thermalEnergy data)
    (domain : AngularDensityDomain data.angularRootDensity)
    (boundary : AngularIntegralBoundaryCalculation data.angularRootDensity)
    (magnetizationLimits : OneSidedMagnetizationCalculation data) :
    data.spontaneous = 2 * Real.pi * data.angularRootDensity 0 := by
  have limits := angular_integral_boundary_values_give_both_magnetization_limits
    thermalEnergy data positive formula domain boundary
  have same := tendsto_nhds_unique magnetizationLimits.1 limits.1
  nlinarith

theorem root_boundary_and_spin_gas_dictionary_give_the_density_jump
    (data : MagneticData) (calibration : data.spontaneous = 2 * Real.pi * data.angularRootDensity 0) :
    liquidDensity data - gasDensity data = 2 * Real.pi * data.angularRootDensity 0 ∧
    1 / (1 / liquidDensity data) - 1 / (1 / gasDensity data) =
      2 * Real.pi * data.angularRootDensity 0 := by
  have jump := (coexistence_densities_obey_the_constant_diameter_and_jump data).2.trans calibration
  exact ⟨jump, by simpa only [one_div_one_div] using jump⟩

namespace Countermodels

noncomputable def unmatchedSides : MagneticData where
  magnetization := fun field => if 0 < field then 1 / 2 else 0
  spontaneous := 1 / 2
  angularRootDensity := fun _ => 0

theorem a_positive_field_limit_does_not_supply_the_opposite_side :
    PositiveFieldMagnetizationCalculation unmatchedSides ∧
    (∀ field, |unmatchedSides.magnetization field| ≤ 1 / 2) ∧
    ¬OneSidedMagnetizationCalculation unmatchedSides := by
  have right : PositiveFieldMagnetizationCalculation unmatchedSides := by
    apply tendsto_const_nhds.congr'
    apply eventually_nhdsWithin_of_forall
    intro field positive
    simp [unmatchedSides, show 0 < field from positive]
  have left : Tendsto unmatchedSides.magnetization (𝓝[<] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    apply eventually_nhdsWithin_of_forall
    intro field negative
    simp [unmatchedSides, not_lt.mpr (le_of_lt (show field < 0 from negative))]
  refine ⟨right, ?_, ?_⟩
  · intro field
    by_cases positive : 0 < field <;> norm_num [unmatchedSides, positive]
  · intro both
    have equal := tendsto_nhds_unique both.2 left
    norm_num [unmatchedSides] at equal

noncomputable def boundedOddResponse : MagneticData where
  magnetization := fun field => field / (1 + |field|)
  spontaneous := 0
  angularRootDensity := fun _ => 0

theorem an_odd_bounded_response_need_not_have_spontaneous_magnetization :
    OddMagnetizationAwayFromZero boundedOddResponse ∧
    (∀ field, |boundedOddResponse.magnetization field| < 1) ∧
    boundedOddResponse.magnetization 1 = 1 / 2 ∧
    OneSidedMagnetizationCalculation boundedOddResponse ∧
    ¬0 < boundedOddResponse.spontaneous := by
  have odd : OddMagnetizationAwayFromZero boundedOddResponse := by
    intro field _
    simp [boundedOddResponse, abs_neg, neg_div]
  have continuous : ContinuousAt boundedOddResponse.magnetization 0 := by
    exact continuousAt_id.div (continuousAt_const.add continuous_abs.continuousAt) (by norm_num)
  have positive : PositiveFieldMagnetizationCalculation boundedOddResponse := by
    simpa [boundedOddResponse] using continuous.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨odd, ?_, by norm_num [boundedOddResponse],
    spin_reversal_and_the_positive_limit_determine_both_one_sided_limits boundedOddResponse odd positive,
    by norm_num [boundedOddResponse]⟩
  intro field
  have denominator : 0 < 1 + |field| := by positivity
  change |field / (1 + |field|)| < 1
  rw [abs_div, abs_of_pos denominator]
  exact (div_lt_one denominator).mpr (by linarith [abs_nonneg field])

theorem positive_activity_does_not_select_zero_field :
    0 < normalizedActivity 3 1 ∧ ¬normalizedActivity 3 1 = 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  intro unit
  have zero := (unit_normalized_activity_is_exactly_zero_field 3 1 (by norm_num)).mp unit
  norm_num at zero

noncomputable def signedMagnetization (amplitude field : ℝ) : ℝ :=
  if 0 < field then amplitude else if field < 0 then -amplitude else 0

noncomputable def ordered : MagneticData where
  magnetization := signedMagnetization (1 / 2)
  spontaneous := 1 / 2
  angularRootDensity := fun _ => 1 / (4 * Real.pi)

theorem ordered_has_actual_one_sided_magnetization_limits : OneSidedMagnetizationCalculation ordered := by
  constructor
  · apply tendsto_const_nhds.congr'
    apply eventually_nhdsWithin_of_forall
    intro field positive
    simp [ordered, signedMagnetization, show 0 < field from positive]
  · apply tendsto_const_nhds.congr'
    apply eventually_nhdsWithin_of_forall
    intro field negative
    simp [ordered, signedMagnetization, show field < 0 from negative,
      not_lt.mpr (le_of_lt (show field < 0 from negative))]

theorem zero_field_value_does_not_remove_a_one_sided_jump :
    ordered.magnetization 0 = 0 ∧ OneSidedMagnetizationCalculation ordered ∧
    ¬ContinuousAt ordered.magnetization 0 := by
  exact ⟨by norm_num [ordered, signedMagnetization],
    ordered_has_actual_one_sided_magnetization_limits,
    nonzero_spontaneous_magnetization_excludes_continuity ordered (by norm_num [ordered])
      ordered_has_actual_one_sided_magnetization_limits⟩

theorem density_jump_is_not_the_full_magnetization_jump :
    DensityCoexistenceLimits ordered ∧ gasDensity ordered = 1 / 4 ∧
    liquidDensity ordered = 3 / 4 ∧
    ¬liquidDensity ordered - gasDensity ordered = 2 * ordered.spontaneous := by
  refine ⟨one_sided_magnetization_limits_determine_gas_and_liquid_densities ordered
    ordered_has_actual_one_sided_magnetization_limits, ?_, ?_, ?_⟩ <;>
    norm_num [gasDensity, liquidDensity, ordered]

theorem reciprocal_root_density_normalization_disagrees_with_equation_thirty_eight :
    0 < ordered.spontaneous ∧
    ordered.spontaneous = 2 * Real.pi * ordered.angularRootDensity 0 ∧
    ¬ordered.spontaneous = ordered.angularRootDensity 0 / (2 * Real.pi) := by
  have piPositive := Real.pi_pos
  have piLarge := Real.pi_gt_three
  refine ⟨by norm_num [ordered], ?_, ?_⟩
  · dsimp [ordered]
    field_simp
    ring
  · intro wrong
    dsimp [ordered] at wrong
    field_simp at wrong
    nlinarith

noncomputable def critical : MagneticData where
  magnetization := fun _ => 0
  spontaneous := 0
  angularRootDensity := fun _ => 0

theorem critical_formula_does_not_give_distinct_phase_densities :
    Equation47Calculation (Real.sqrt 2 - 1) critical.spontaneous ∧
    OneSidedMagnetizationCalculation critical ∧
    gasDensity critical = liquidDensity critical ∧
    ¬0 < critical.spontaneous := by
  have square := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have polynomial : 1 - 6 * (Real.sqrt 2 - 1) ^ 2 + (Real.sqrt 2 - 1) ^ 4 = 0 := by
    nlinarith
  refine ⟨?_, ⟨tendsto_const_nhds, ?_⟩, ?_, ?_⟩
  · simp [Equation47Calculation, critical, polynomial]
  · simpa only [critical, neg_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] 0) (𝓝 0))
  · norm_num [gasDensity, liquidDensity, critical]
  · norm_num [critical]

end Countermodels

end PhysicsLogic.Papers.LeeYang1952.Coexistence
