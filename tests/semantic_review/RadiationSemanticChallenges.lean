import PhysicsLogic.Papers.Guth1981.RadiationHorizon

/-!
Deliberate alternatives to the radiation causal specification, not additional
physical premises or claims attributed to Guth. Theorems below exhibit actual
semantic differences; they do not certify a human's ability to detect them.
-/


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace RadiationSemanticChallenges
open PhysicsLogic.Papers.Guth1981.RadiationHorizon
open Set
noncomputable section

def BoundaryEmissionAllowed (normalization emission reception coordinate : Real) : Prop :=
  0 ≤ emission ∧ emission < reception ∧
    ∃ position : Real → Real,
      CausalOn position (conformalTime normalization emission) (conformalTime normalization reception) ∧
      position (conformalTime normalization emission) = coordinate ∧
      position (conformalTime normalization reception) = 0

theorem zero_time_changes_the_reachable_boundary :
    BoundaryEmissionAllowed 1 0 1 2 ∧ ¬Reachable 1 1 2 := by
  constructor
  · have start : conformalTime 1 0 = 0 := by
      rw [the_actual_conformal_integral_is_two_sqrt_time_over_normalization 1 0 (by norm_num)]
      norm_num
    have finish : conformalTime 1 1 = 2 := by
      rw [the_actual_conformal_integral_is_two_sqrt_time_over_normalization 1 1 (by norm_num)]
      norm_num
    obtain ⟨position, causal, starts, finishes⟩ :=
      an_affine_radial_signal_realizes_every_allowed_separation 0 2 2 (by norm_num) (by norm_num)
    exact ⟨le_rfl, by norm_num, position, by simpa [start, finish] using causal,
      by simpa [start] using starts, by simpa [finish] using finishes⟩
  · rw [the_actual_physical_horizon_bounds_all_regular_radial_signals 1 1 2
      (by norm_num) (by norm_num)]
    norm_num [scaleFactor]

def EndpointOnly (position : Real → Real) (emission reception : Real) : Prop :=
  emission ≤ reception ∧ |position reception - position emission| ≤ reception - emission

theorem endpoint_tests_admit_a_noncausal_excursion :
    EndpointOnly (fun time : Real => 4 * time * (1 - time)) 0 1 ∧
      ¬CausalOn (fun time : Real => 4 * time * (1 - time)) 0 1 := by
  constructor
  · norm_num [EndpointOnly]
  · intro causal
    have bound := causal.2 0 (by norm_num) (1 / 2) (by norm_num)
    norm_num at bound

theorem each_interior_source_has_an_emission_time :
    ∀ coordinate : Real, |coordinate| < 2 →
      ∃ emission : Real, SignalFrom 1 emission 1 coordinate := by
  intro coordinate inside
  apply (the_actual_physical_horizon_bounds_all_regular_radial_signals 1 1 coordinate
    (by norm_num) (by norm_num)).mpr
  simpa [scaleFactor] using inside

theorem no_single_regular_emission_time_covers_the_whole_interior :
    ¬∃ emission : Real, 0 < emission ∧ emission < 1 ∧
      ∀ coordinate : Real, |coordinate| < 2 → SignalFrom 1 emission 1 coordinate := by
  rintro ⟨emission, positive, earlier, covers⟩
  have rootPositive := Real.sqrt_pos.mpr positive
  have rootBefore : Real.sqrt emission < 1 := by
    simpa using (Real.sqrt_lt_sqrt positive.le earlier)
  let coordinate := 2 - Real.sqrt emission
  have coordinatePositive : 0 < coordinate := by dsimp [coordinate]; linarith
  have inside : |coordinate| < 2 := by
    rw [abs_of_pos coordinatePositive]
    dsimp [coordinate]
    linarith
  have bound := (a_regular_signal_exists_iff_its_endpoints_are_causally_separated
    1 emission 1 coordinate (by norm_num) positive earlier).mp (covers coordinate inside)
  rw [abs_of_pos coordinatePositive] at bound
  norm_num at bound
  dsimp [coordinate] at bound
  linarith

theorem one_regular_event_reaches_the_whole_selected_interval :
    ∀ target ∈ Icc (-3 / 2 : Real) (3 / 2), SignalBetween 1 (1 / 16) 1 0 target := by
  intro target targetIn
  apply (a_signal_between_worldlines_is_a_translated_origin_signal _ _ _ _ _).mpr
  apply (a_regular_signal_exists_iff_its_endpoints_are_causally_separated
    1 (1 / 16) 1 (0 - target) (by norm_num) (by norm_num) (by norm_num)).mpr
  have root : Real.sqrt (1 / 16) = 1 / 4 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  rw [root]
  norm_num only [Real.sqrt_one, zero_sub, abs_neg]
  rw [abs_le]
  constructor <;> linarith [targetIn.1, targetIn.2]

theorem a_common_past_does_not_require_a_signal_between_the_extreme_worldlines :
    CommonPastFor 1 1 (Icc (-3 / 2 : Real) (3 / 2)) ∧
      ¬(∃ emission, SignalBetween 1 emission 1 (-3 / 2) (3 / 2)) ∧
      ¬(∃ emission, SignalBetween 1 emission 1 (3 / 2) (-3 / 2)) := by
  refine ⟨⟨⟨0, by norm_num, by norm_num⟩, 1 / 16, 0,
    one_regular_event_reaches_the_whole_selected_interval⟩, ?_, ?_⟩ <;>
    rw [a_regular_signal_between_worldlines_exists_iff_its_displacement_is_reachable
      _ _ _ _ (by norm_num) (by norm_num)] <;> norm_num [scaleFactor]

theorem the_closed_particle_horizon_has_no_regular_common_past :
    ¬CommonPastFor 1 1 (Icc (-2 : Real) 2) := by
  rw [a_closed_interval_has_a_common_past_iff_its_physical_width_is_below_four_times_age
    _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  norm_num [scaleFactor]

theorem an_empty_region_is_not_a_common_past_witness :
    ¬CommonPastFor 1 1 (∅ : Set Real) := by
  rintro ⟨⟨point, membership⟩, _⟩
  exact membership

/-- A constructed radiation-model ray, not a claim about observed distances.
At emission its proper distance grows at rate 2 while local light speed is 1;
it nevertheless reaches the origin at regular cosmic time 16. -/
theorem an_initially_receding_light_ray_outside_the_hubble_sphere_still_arrives :
    let position := fun instant : Real => 8 - instant
    let distance := fun time => scaleFactor 1 time * position (conformalTime 1 time)
    CausalOn position (conformalTime 1 1) (conformalTime 1 16) ∧
      SignalFrom 1 1 16 (position (conformalTime 1 1)) ∧
      position (conformalTime 1 1) = 6 ∧ position (conformalTime 1 16) = 0 ∧
      scaleFactor 1 1 * deriv (fun time => position (conformalTime 1 time)) 1 = -1 ∧
      HasDerivAt distance 2 1 ∧ distance 1 = 6 ∧
      (deriv (scaleFactor 1) 1 / scaleFactor 1 1)⁻¹ = 2 ∧ ¬Reachable 1 1 6 := by
  have root16 : Real.sqrt 16 = 4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have finalEpoch : conformalTime 1 16 = 8 := by
    rw [the_actual_conformal_integral_is_two_sqrt_time_over_normalization 1 16 (by norm_num)]
    norm_num [root16]
  have firstEpoch : conformalTime 1 1 = 2 := by
    rw [the_actual_conformal_integral_is_two_sqrt_time_over_normalization 1 1 (by norm_num)]
    norm_num
  obtain ⟨causal, signal, _finish⟩ := an_explicit_incoming_null_ray_is_causal_and_arrives
    1 1 16 (by norm_num) (by norm_num) (by norm_num)
  rw [finalEpoch] at causal signal
  obtain ⟨_localRate, localSpeed, properRate, _expansionLaw⟩ :=
    the_incoming_null_ray_has_distinct_local_and_proper_distance_rates
      1 1 16 (by norm_num) (by norm_num) (by norm_num)
  simp only [finalEpoch, root16, Real.sqrt_one, div_one] at properRate
  norm_num only at properRate
  have hubble := (the_radiation_hubble_length_equals_its_particle_horizon
    1 1 (by norm_num) (by norm_num)).2
  have outside : ¬Reachable 1 1 6 := by
    rw [the_actual_physical_horizon_bounds_all_regular_radial_signals 1 1 6
      (by norm_num) (by norm_num)]
    norm_num [scaleFactor]
  exact ⟨by simpa only [finalEpoch] using causal,
    signal, by norm_num [firstEpoch], by norm_num [finalEpoch],
    by simpa only [finalEpoch] using localSpeed,
    properRate, by norm_num [scaleFactor, firstEpoch], by simpa using hubble.1.trans hubble.2, outside⟩

end
end RadiationSemanticChallenges
