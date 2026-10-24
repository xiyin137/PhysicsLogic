import PhysicsLogic.Papers.Guth1981.RadiationHorizon.Definitions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checked Characterizations of the Radiation Causal Definitions

The eight definitions are in RadiationHorizon/Definitions.lean. In particular,
reachability is not defined as being inside a chosen radius: both directions
of that characterization are proved here by bounding and constructing curves.
The entropy comparison follows Guth's preprint p. 9. Future reception is a
diagnostic of the radiation model continued indefinitely, not an additional
claim about Guth's inflationary history.
-/

set_option autoImplicit false
namespace PhysicsLogic.Papers.Guth1981
namespace RadiationHorizon

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
noncomputable section

theorem the_radiation_scale_factor_is_positive
    (normalization time : Real) (normalizationPositive : 0 < normalization)
    (timePositive : 0 < time) : 0 < scaleFactor normalization time :=
  mul_pos normalizationPositive (Real.sqrt_pos.mpr timePositive)

theorem the_inverse_scale_factor_has_its_actual_radiation_power
    (normalization time : Real) (nonnegative : 0 ≤ time) :
    (scaleFactor normalization time)⁻¹ =
      normalization⁻¹ * time ^ (-(1 / 2 : Real)) := by
  rw [scaleFactor, mul_inv_rev, Real.rpow_neg nonnegative, ← Real.sqrt_eq_rpow]
  ring

theorem the_origin_light_cone_integral_is_finite
    (normalization time : Real) (nonnegative : 0 ≤ time) :
    IntervalIntegrable (fun earlier => (scaleFactor normalization earlier)⁻¹)
      volume 0 time := by
  have power := (intervalIntegral.intervalIntegrable_rpow'
    (a := 0) (b := time) (by norm_num : -1 < -(1 / 2 : Real))).const_mul normalization⁻¹
  apply power.congr
  intro earlier inside
  have bounds : earlier ∈ Ioc 0 time := by
    simpa only [uIoc_of_le nonnegative] using inside
  exact (the_inverse_scale_factor_has_its_actual_radiation_power normalization earlier bounds.1.le).symm

theorem the_actual_conformal_integral_is_two_sqrt_time_over_normalization
    (normalization time : Real) (nonnegative : 0 ≤ time) :
    conformalTime normalization time = 2 * Real.sqrt time / normalization := by
  unfold conformalTime
  calc
    (∫ earlier in 0..time, (scaleFactor normalization earlier)⁻¹) =
        ∫ earlier in 0..time, normalization⁻¹ * earlier ^ (-(1 / 2 : Real)) := by
      apply intervalIntegral.integral_congr
      intro earlier inside
      have bounds : earlier ∈ Icc 0 time := by
        simpa only [uIcc_of_le nonnegative] using inside
      exact the_inverse_scale_factor_has_its_actual_radiation_power normalization earlier bounds.1
    _ = 2 * Real.sqrt time / normalization := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
      norm_num [← Real.sqrt_eq_rpow, div_eq_mul_inv]
      ring

theorem the_computed_physical_horizon_is_two_times_age
    (normalization time : Real) (normalizationPositive : 0 < normalization)
    (nonnegative : 0 ≤ time) :
    physicalHorizon normalization time = 2 * time := by
  rw [physicalHorizon, scaleFactor,
    the_actual_conformal_integral_is_two_sqrt_time_over_normalization normalization time nonnegative]
  field_simp
  nlinarith [Real.sq_sqrt nonnegative]

theorem a_causal_signal_bounds_its_endpoint_separation
    (position : Real → Real) (emission reception : Real)
    (causal : CausalOn position emission reception) :
    |position reception - position emission| ≤ reception - emission := by
  have bound := causal.2 emission ⟨le_rfl, causal.1⟩ reception ⟨causal.1, le_rfl⟩
  simpa only [abs_of_nonneg (sub_nonneg.mpr causal.1)] using bound

theorem an_affine_radial_signal_realizes_every_allowed_separation
    (emission reception coordinate : Real) (ordered : emission < reception)
    (inside : |coordinate| ≤ reception - emission) :
    ∃ position : Real → Real, CausalOn position emission reception ∧
      position emission = coordinate ∧ position reception = 0 := by
  let position := fun instant => (coordinate / (reception - emission)) * (reception - instant)
  have duration : 0 < reception - emission := sub_pos.mpr ordered
  refine ⟨position, ⟨ordered.le, ?_⟩, ?_, ?_⟩
  · intro first _first second _second
    have difference : position second - position first =
        (coordinate / (reception - emission)) * (first - second) := by
      dsimp [position]
      ring
    rw [difference, abs_mul, abs_div, abs_of_pos duration, abs_sub_comm first second]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one duration).mpr inside)
  · dsimp [position]
    field_simp
  · simp [position]

theorem conformal_time_is_positive_at_every_regular_epoch
    (normalization time : Real) (normalizationPositive : 0 < normalization)
    (timePositive : 0 < time) : 0 < conformalTime normalization time := by
  rw [the_actual_conformal_integral_is_two_sqrt_time_over_normalization _ _ timePositive.le]
  exact div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr timePositive)) normalizationPositive

theorem radiation_conformal_time_preserves_strict_epoch_order
    (normalization first second : Real) (normalizationPositive : 0 < normalization)
    (firstNonnegative : 0 ≤ first) (secondNonnegative : 0 ≤ second) :
    conformalTime normalization first < conformalTime normalization second ↔ first < second := by
  rw [the_actual_conformal_integral_is_two_sqrt_time_over_normalization _ _ firstNonnegative,
    the_actual_conformal_integral_is_two_sqrt_time_over_normalization _ _ secondNonnegative]
  rw [div_lt_div_iff_of_pos_right normalizationPositive, mul_lt_mul_iff_right₀ (by norm_num : (0 : Real) < 2)]
  exact Real.sqrt_lt_sqrt_iff firstNonnegative

/-- A readable characterization of the curve-existence definition.
The inequality permits a null signal at equality. Unlike Reachable, the
emission time is fixed and strictly positive. -/
theorem a_regular_signal_exists_iff_its_endpoints_are_causally_separated
    (normalization emission reception coordinate : Real)
    (normalizationPositive : 0 < normalization)
    (emissionPositive : 0 < emission) (later : emission < reception) :
    SignalFrom normalization emission reception coordinate ↔
      |coordinate| ≤ 2 * (Real.sqrt reception - Real.sqrt emission) / normalization := by
  have receptionPositive := emissionPositive.trans later
  have duration :
      conformalTime normalization reception - conformalTime normalization emission =
        2 * (Real.sqrt reception - Real.sqrt emission) / normalization := by
    rw [the_actual_conformal_integral_is_two_sqrt_time_over_normalization _ _ receptionPositive.le,
      the_actual_conformal_integral_is_two_sqrt_time_over_normalization _ _ emissionPositive.le]
    ring
  constructor
  · rintro ⟨_, _, position, causal, starts, finishes⟩
    have bound := a_causal_signal_bounds_its_endpoint_separation _ _ _ causal
    rw [starts, finishes, zero_sub, abs_neg, duration] at bound
    exact bound
  · intro inside
    have ordered := (radiation_conformal_time_preserves_strict_epoch_order
      normalization emission reception normalizationPositive emissionPositive.le receptionPositive.le).mpr later
    obtain ⟨position, causal, starts, finishes⟩ :=
      an_affine_radial_signal_realizes_every_allowed_separation
        (conformalTime normalization emission) (conformalTime normalization reception)
        coordinate ordered (duration.symm ▸ inside)
    exact ⟨emissionPositive, later, position, causal, starts, finishes⟩

theorem every_positive_conformal_epoch_has_a_regular_radiation_time
    (normalization conformalEpoch : Real) (normalizationPositive : 0 < normalization)
    (epochPositive : 0 < conformalEpoch) :
    ∃ time : Real, 0 < time ∧ conformalTime normalization time = conformalEpoch := by
  have rootPositive : 0 < normalization * conformalEpoch / 2 := by positivity
  refine ⟨(normalization * conformalEpoch / 2) ^ 2, sq_pos_of_pos rootPositive, ?_⟩
  rw [the_actual_conformal_integral_is_two_sqrt_time_over_normalization _ _ (sq_nonneg _),
    Real.sqrt_sq (le_of_lt rootPositive)]
  field_simp

theorem regular_signals_reach_exactly_the_open_particle_horizon
    (normalization reception coordinate : Real) (normalizationPositive : 0 < normalization)
    (receptionPositive : 0 < reception) :
    Reachable normalization reception coordinate ↔ |coordinate| < conformalTime normalization reception := by
  constructor
  · rintro ⟨emission, emissionPositive, _earlier, position, causal, starts, finishes⟩
    have separation := a_causal_signal_bounds_its_endpoint_separation _ _ _ causal
    rw [starts, finishes, zero_sub, abs_neg] at separation
    have positive := conformal_time_is_positive_at_every_regular_epoch normalization emission
      normalizationPositive emissionPositive
    linarith
  · intro inside
    let first := (conformalTime normalization reception - |coordinate|) / 2
    have firstPositive : 0 < first := by dsimp [first]; linarith
    have firstBefore : first < conformalTime normalization reception := by
      dsimp [first]
      linarith [abs_nonneg coordinate]
    obtain ⟨emission, emissionPositive, firstEpoch⟩ :=
      every_positive_conformal_epoch_has_a_regular_radiation_time normalization first
        normalizationPositive firstPositive
    have earlier : emission < reception := by
      apply (radiation_conformal_time_preserves_strict_epoch_order normalization emission reception
        normalizationPositive emissionPositive.le receptionPositive.le).mp
      rwa [firstEpoch]
    obtain ⟨position, causal, starts, finishes⟩ :=
      an_affine_radial_signal_realizes_every_allowed_separation first
        (conformalTime normalization reception) coordinate firstBefore
        (by dsimp [first]; linarith)
    exact ⟨emission, emissionPositive, earlier, position,
      firstEpoch.symm ▸ causal, firstEpoch.symm ▸ starts, finishes⟩

theorem the_actual_physical_horizon_bounds_all_regular_radial_signals
    (normalization reception coordinate : Real) (normalizationPositive : 0 < normalization)
    (receptionPositive : 0 < reception) :
    Reachable normalization reception coordinate ↔
      scaleFactor normalization reception * |coordinate| < 2 * reception := by
  rw [← the_computed_physical_horizon_is_two_times_age normalization reception
    normalizationPositive receptionPositive.le, physicalHorizon]
  rw [mul_lt_mul_iff_right₀ (the_radiation_scale_factor_is_positive normalization reception
    normalizationPositive receptionPositive)]
  exact regular_signals_reach_exactly_the_open_particle_horizon _ _ _
    normalizationPositive receptionPositive

theorem every_finite_epoch_has_both_reachable_and_unreachable_sources
    (normalization reception : Real) (normalizationPositive : 0 < normalization)
    (receptionPositive : 0 < reception) :
    Reachable normalization reception 0 ∧
      ¬Reachable normalization reception (conformalTime normalization reception) := by
  rw [regular_signals_reach_exactly_the_open_particle_horizon _ _ _ normalizationPositive receptionPositive,
    regular_signals_reach_exactly_the_open_particle_horizon _ _ _ normalizationPositive receptionPositive]
  have positive := conformal_time_is_positive_at_every_regular_epoch _ _
    normalizationPositive receptionPositive
  simpa only [abs_zero, abs_of_pos positive, lt_self_iff_false, not_false_eq_true, and_true] using positive

/-- A finite particle horizon is not a future event horizon. In the
radiation model continued to arbitrarily late times, every fixed comoving
source can reach the observer later. This continuation is not an assertion
about the intervening inflationary history in Guth's scenario. -/
theorem every_fixed_comoving_source_can_send_a_new_signal_at_any_regular_epoch
    (normalization coordinate emission : Real) (normalizationPositive : 0 < normalization)
    (emissionPositive : 0 < emission) :
    ∃ reception : Real, emission < reception ∧ SignalFrom normalization emission reception coordinate := by
  let later := conformalTime normalization emission + |coordinate| + 1
  have previousPositive := conformal_time_is_positive_at_every_regular_epoch normalization emission
    normalizationPositive emissionPositive
  have laterPositive : 0 < later := by dsimp [later]; positivity
  obtain ⟨reception, positive, epoch⟩ :=
    every_positive_conformal_epoch_has_a_regular_radiation_time normalization later
      normalizationPositive laterPositive
  have earlier : emission < reception := by
    apply (radiation_conformal_time_preserves_strict_epoch_order normalization emission reception
      normalizationPositive emissionPositive.le positive.le).mp
    rw [epoch]
    dsimp [later]
    linarith [abs_nonneg coordinate]
  have ordered : conformalTime normalization emission < conformalTime normalization reception :=
    (radiation_conformal_time_preserves_strict_epoch_order normalization emission reception
      normalizationPositive emissionPositive.le positive.le).mpr earlier
  obtain ⟨position, causal, starts, finishes⟩ := an_affine_radial_signal_realizes_every_allowed_separation
    (conformalTime normalization emission) (conformalTime normalization reception) coordinate ordered
    (by rw [epoch]; dsimp [later]; linarith)
  exact ⟨reception, earlier, emissionPositive, earlier, position, causal, starts, finishes⟩

/-- Guth p. 9 changes the inferred size of the selected early region. Fitting
that region within the horizon does not remove the horizon outside it.
This compares sizes at the selected radiation epoch, not a radiation law
through the intervening inflationary era. -/
theorem entropy_rescaling_can_cover_the_selected_region_without_removing_the_horizon
    (normalization reception originalRadius entropyScale : Real)
    (normalizationPositive : 0 < normalization) (receptionPositive : 0 < reception)
    (radiusPositive : 0 < originalRadius) (entropyPositive : 0 < entropyScale)
    (inside : originalRadius / entropyScale < 2 * reception) :
    (∀ coordinate : Real, scaleFactor normalization reception * |coordinate| ≤
      originalRadius / entropyScale → Reachable normalization reception coordinate) ∧
      (∃ coordinate : Real, 0 < scaleFactor normalization reception * |coordinate| ∧
        ¬Reachable normalization reception coordinate) ∧
      0 < originalRadius / entropyScale := by
  refine ⟨?_, ?_, div_pos radiusPositive entropyPositive⟩
  · intro coordinate selected
    apply (the_actual_physical_horizon_bounds_all_regular_radial_signals _ _ _
      normalizationPositive receptionPositive).mpr
    exact selected.trans_lt inside
  · refine ⟨conformalTime normalization reception, ?_,
      (every_finite_epoch_has_both_reachable_and_unreachable_sources _ _
        normalizationPositive receptionPositive).2⟩
    exact mul_pos (the_radiation_scale_factor_is_positive _ _ normalizationPositive receptionPositive)
      (abs_pos.mpr (ne_of_gt (conformal_time_is_positive_at_every_regular_epoch _ _
        normalizationPositive receptionPositive)))

/-- Spatial translation changes both endpoints, not the speed bound or epochs. -/
theorem a_signal_between_worldlines_is_a_translated_origin_signal
    (normalization emission reception source target : Real) :
    SignalBetween normalization emission reception source target ↔
      SignalFrom normalization emission reception (source - target) := by
  constructor
  · rintro ⟨positive, earlier, position, causal, starts, finishes⟩
    refine ⟨positive, earlier, (fun instant => position instant - target), ⟨causal.1, ?_⟩, ?_, ?_⟩
    · intro first firstIn second secondIn
      simpa only [sub_sub_sub_cancel_right] using causal.2 first firstIn second secondIn
    · simp only [starts]
    · simp only [finishes, sub_self]
  · rintro ⟨positive, earlier, position, causal, starts, finishes⟩
    refine ⟨positive, earlier, (fun instant => position instant + target), ⟨causal.1, ?_⟩, ?_, ?_⟩
    · intro first firstIn second secondIn
      simpa only [add_sub_add_right_eq_sub] using causal.2 first firstIn second secondIn
    · simp only [starts, sub_add_cancel]
    · simp only [finishes, zero_add]

theorem a_signal_between_worldlines_bounds_its_comoving_separation
    (normalization emission reception source target : Real)
    (signal : SignalBetween normalization emission reception source target) :
    |source - target| ≤ conformalTime normalization reception - conformalTime normalization emission := by
  rcases signal with ⟨_, _, position, causal, starts, finishes⟩
  have bound := a_causal_signal_bounds_its_endpoint_separation _ _ _ causal
  simpa only [starts, finishes, abs_sub_comm target source] using bound

theorem a_regular_signal_between_worldlines_exists_iff_its_displacement_is_reachable
    (normalization reception source target : Real)
    (normalizationPositive : 0 < normalization) (receptionPositive : 0 < reception) :
    (∃ emission, SignalBetween normalization emission reception source target) ↔
      scaleFactor normalization reception * |source - target| < 2 * reception := by
  simp_rw [a_signal_between_worldlines_is_a_translated_origin_signal]
  exact the_actual_physical_horizon_bounds_all_regular_radial_signals
    normalization reception (source - target) normalizationPositive receptionPositive

/-- A regular common event needs a strict margin even when the region is closed.
This is a geometric consequence of the radiation approximation, not a
thermalization criterion or an additional historical claim attributed to Guth. -/
theorem a_closed_interval_has_a_common_past_iff_its_width_is_below_two_conformal_horizons
    (normalization reception lower upper : Real)
    (normalizationPositive : 0 < normalization) (receptionPositive : 0 < reception)
    (ordered : lower ≤ upper) :
    CommonPastFor normalization reception (Icc lower upper) ↔
      upper - lower < 2 * conformalTime normalization reception := by
  constructor
  · rintro ⟨_, emission, source, covers⟩
    have left := covers lower ⟨le_rfl, ordered⟩
    have right := covers upper ⟨ordered, le_rfl⟩
    have leftBound := a_signal_between_worldlines_bounds_its_comoving_separation
      _ _ _ _ _ left
    have rightBound := a_signal_between_worldlines_bounds_its_comoving_separation
      _ _ _ _ _ right
    have positive := conformal_time_is_positive_at_every_regular_epoch
      normalization emission normalizationPositive left.1
    have triangle := abs_sub_le upper source lower
    rw [abs_of_nonneg (sub_nonneg.mpr ordered), abs_sub_comm upper source] at triangle
    linarith
  · intro width
    let radius := (upper - lower) / 2
    let center := (lower + upper) / 2
    have radiusNonnegative : 0 ≤ radius := by dsimp [radius]; linarith
    have inside : |radius| < conformalTime normalization reception := by
      rw [abs_of_nonneg radiusNonnegative]
      dsimp [radius]
      linarith
    obtain ⟨emission, signal⟩ :=
      (regular_signals_reach_exactly_the_open_particle_horizon
        normalization reception radius normalizationPositive receptionPositive).mpr inside
    have bound := (a_regular_signal_exists_iff_its_endpoints_are_causally_separated
      normalization emission reception radius normalizationPositive signal.1 signal.2.1).mp signal
    rw [abs_of_nonneg radiusNonnegative] at bound
    refine ⟨⟨lower, le_rfl, ordered⟩, emission, center, ?_⟩
    intro target targetIn
    apply (a_signal_between_worldlines_is_a_translated_origin_signal _ _ _ _ _).mpr
    apply (a_regular_signal_exists_iff_its_endpoints_are_causally_separated
      normalization emission reception (center - target) normalizationPositive signal.1 signal.2.1).mpr
    have within : |center - target| ≤ radius := by
      apply abs_le.mpr
      dsimp [center, radius]
      constructor <;> linarith [targetIn.1, targetIn.2]
    exact within.trans bound

/-- Physical interval width is twice its radius. The particle-horizon radius
is still 2t; the common-past bound on the full width is 4t. -/
theorem a_closed_interval_has_a_common_past_iff_its_physical_width_is_below_four_times_age
    (normalization reception lower upper : Real)
    (normalizationPositive : 0 < normalization) (receptionPositive : 0 < reception)
    (ordered : lower ≤ upper) :
    CommonPastFor normalization reception (Icc lower upper) ↔
      scaleFactor normalization reception * (upper - lower) < 4 * reception := by
  have positive := the_radiation_scale_factor_is_positive
    normalization reception normalizationPositive receptionPositive
  have horizon : scaleFactor normalization reception * conformalTime normalization reception = 2 * reception :=
    the_computed_physical_horizon_is_two_times_age normalization reception
      normalizationPositive receptionPositive.le
  rw [a_closed_interval_has_a_common_past_iff_its_width_is_below_two_conformal_horizons
    _ _ _ _ normalizationPositive receptionPositive ordered]
  have identity : 4 * reception = scaleFactor normalization reception *
      (2 * conformalTime normalization reception) := by nlinarith [horizon]
  rw [identity, mul_lt_mul_iff_right₀ positive]

/-- Strengthens the selected-radius comparison to one shared regular past
event for its entire closed radial interval. Entropy production supplies the
radius rescaling as a separate input; no inflationary evolution is assumed here. -/
theorem entropy_rescaling_places_the_selected_closed_region_in_one_common_past
    (normalization reception originalRadius entropyScale : Real)
    (normalizationPositive : 0 < normalization) (receptionPositive : 0 < reception)
    (radiusPositive : 0 < originalRadius) (entropyPositive : 0 < entropyScale)
    (inside : originalRadius / entropyScale < 2 * reception) :
    CommonPastFor normalization reception
      {coordinate : Real | scaleFactor normalization reception * |coordinate| ≤ originalRadius / entropyScale} := by
  let radius := originalRadius / entropyScale / scaleFactor normalization reception
  have scalePositive := the_radiation_scale_factor_is_positive
    normalization reception normalizationPositive receptionPositive
  have radiusPositive' : 0 < radius := div_pos (div_pos radiusPositive entropyPositive) scalePositive
  have region : {coordinate : Real | scaleFactor normalization reception * |coordinate| ≤ originalRadius / entropyScale} =
      Icc (-radius) radius := by
    ext coordinate
    simp only [mem_setOf_eq, mem_Icc]
    rw [← le_div_iff₀' scalePositive, ← abs_le]
  rw [region]
  apply (a_closed_interval_has_a_common_past_iff_its_physical_width_is_below_four_times_age
    _ _ _ _ normalizationPositive receptionPositive (by linarith)).mpr
  have cancel : scaleFactor normalization reception * radius = originalRadius / entropyScale := by
    dsimp [radius]
    field_simp
  nlinarith

/-- Differentiation is restricted to a regular epoch, not the singular origin. -/
theorem radiation_conformal_time_has_inverse_scale_derivative
    (normalization time : Real) (normalizationPositive : 0 < normalization)
    (timePositive : 0 < time) :
    HasDerivAt (conformalTime normalization) (scaleFactor normalization time)⁻¹ time := by
  have root := Real.hasDerivAt_sqrt (ne_of_gt timePositive)
  have explicit := (root.const_mul 2).div_const normalization
  have coefficient : (2 * (1 / (2 * Real.sqrt time))) / normalization =
      (scaleFactor normalization time)⁻¹ := by
    unfold scaleFactor
    field_simp
  rw [coefficient] at explicit
  apply explicit.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds timePositive] with nearby positive
  exact the_actual_conformal_integral_is_two_sqrt_time_over_normalization
    normalization nearby positive.le

/-- The inverse expansion rate happens to equal the particle horizon in this
flat radiation model. The equality is derived from the scale factor, not used
as the definition of causal reachability or of a future event horizon. -/
theorem the_radiation_hubble_length_equals_its_particle_horizon
    (normalization time : Real) (normalizationPositive : 0 < normalization)
    (timePositive : 0 < time) :
    HasDerivAt (scaleFactor normalization) (normalization / (2 * Real.sqrt time)) time ∧
      (deriv (scaleFactor normalization) time / scaleFactor normalization time)⁻¹ =
        physicalHorizon normalization time ∧
      physicalHorizon normalization time = 2 * time := by
  have rate : HasDerivAt (scaleFactor normalization)
      (normalization / (2 * Real.sqrt time)) time := by
    simpa only [scaleFactor, mul_one_div] using
      (Real.hasDerivAt_sqrt (ne_of_gt timePositive)).const_mul normalization
  have horizon := the_computed_physical_horizon_is_two_times_age
    normalization time normalizationPositive timePositive.le
  refine ⟨rate, ?_, horizon⟩
  rw [rate.deriv, horizon, scaleFactor]
  have rootPositive := Real.sqrt_pos.mpr timePositive
  field_simp
  nlinarith [Real.sq_sqrt timePositive.le]

/-- This particular conformal trajectory, not merely its endpoint separation,
obeys the local light-speed bound and realizes the incoming signal. -/
theorem an_explicit_incoming_null_ray_is_causal_and_arrives
    (normalization emission reception : Real)
    (normalizationPositive : 0 < normalization)
    (emissionPositive : 0 < emission) (later : emission < reception) :
    let position := fun instant : Real => conformalTime normalization reception - instant
    CausalOn position (conformalTime normalization emission) (conformalTime normalization reception) ∧
      SignalFrom normalization emission reception (position (conformalTime normalization emission)) ∧
      position (conformalTime normalization reception) = 0 := by
  dsimp only
  have ordered := (radiation_conformal_time_preserves_strict_epoch_order
    normalization emission reception normalizationPositive emissionPositive.le
      (emissionPositive.trans later).le).mpr later
  have causal : CausalOn (fun instant => conformalTime normalization reception - instant)
      (conformalTime normalization emission) (conformalTime normalization reception) := by
    refine ⟨ordered.le, ?_⟩
    intro first _ second _
    simp only [sub_sub_sub_cancel_left, abs_sub_comm first second, le_refl]
  exact ⟨causal, ⟨emissionPositive, later, _, causal, rfl, sub_self _⟩, sub_self _⟩

/-- The same incoming ray has local radial speed -1 but proper-distance rate
H D - 1. Positive proper-distance recession is therefore not a violation of
the local light-speed bound. This is radial radiation kinematics only. -/
theorem the_incoming_null_ray_has_distinct_local_and_proper_distance_rates
    (normalization time reception : Real) (normalizationPositive : 0 < normalization)
    (timePositive : 0 < time) (later : time < reception) :
    HasDerivAt (fun instant => conformalTime normalization reception - conformalTime normalization instant)
      (-(scaleFactor normalization time)⁻¹) time ∧
    scaleFactor normalization time *
      deriv (fun instant => conformalTime normalization reception - conformalTime normalization instant) time = -1 ∧
    HasDerivAt (fun instant => scaleFactor normalization instant *
        (conformalTime normalization reception - conformalTime normalization instant))
      (Real.sqrt reception / Real.sqrt time - 2) time ∧
    Real.sqrt reception / Real.sqrt time - 2 =
      (deriv (scaleFactor normalization) time / scaleFactor normalization time) *
        (scaleFactor normalization time *
          (conformalTime normalization reception - conformalTime normalization time)) - 1 := by
  have scalePositive := the_radiation_scale_factor_is_positive
    normalization time normalizationPositive timePositive
  have rate := (the_radiation_hubble_length_equals_its_particle_horizon
    normalization time normalizationPositive timePositive).1
  have localRate := (radiation_conformal_time_has_inverse_scale_derivative
    normalization time normalizationPositive timePositive).const_sub
      (conformalTime normalization reception)
  have properRate := rate.mul localRate
  have coefficient : normalization / (2 * Real.sqrt time) *
        (conformalTime normalization reception - conformalTime normalization time) +
      scaleFactor normalization time * (-(scaleFactor normalization time)⁻¹) =
        Real.sqrt reception / Real.sqrt time - 2 := by
    rw [the_actual_conformal_integral_is_two_sqrt_time_over_normalization
      normalization reception (timePositive.trans later).le,
      the_actual_conformal_integral_is_two_sqrt_time_over_normalization
        normalization time timePositive.le]
    have rootPositive := Real.sqrt_pos.mpr timePositive
    unfold scaleFactor
    field_simp
    ring
  refine ⟨localRate, ?_, coefficient ▸ properRate, ?_⟩
  · rw [localRate.deriv, mul_neg, mul_inv_cancel₀ (ne_of_gt scalePositive)]
  · rw [rate.deriv, ← coefficient]
    field_simp
    ring

end
end RadiationHorizon
end PhysicsLogic.Papers.Guth1981
