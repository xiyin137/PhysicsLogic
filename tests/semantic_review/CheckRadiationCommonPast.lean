import PhysicsLogic.Papers.Guth1981.RadiationHorizon

/-! Exact signatures for curve translation, worldline access, and common pasts. -/

set_option autoImplicit false
open PhysicsLogic.Papers.Guth1981.RadiationHorizon
open Set

example (normalization emission reception source target : Real) :
    SignalBetween normalization emission reception source target ↔
      SignalFrom normalization emission reception (source - target) :=
  a_signal_between_worldlines_is_a_translated_origin_signal _ _ _ _ _

example (normalization emission reception source target : Real)
    (signal : SignalBetween normalization emission reception source target) :
    |source - target| ≤ conformalTime normalization reception - conformalTime normalization emission :=
  a_signal_between_worldlines_bounds_its_comoving_separation _ _ _ _ _ signal

example : ∀ (normalization reception source target : Real),
    0 < normalization → 0 < reception →
    ((∃ emission, SignalBetween normalization emission reception source target) ↔
      scaleFactor normalization reception * |source - target| < 2 * reception) :=
  a_regular_signal_between_worldlines_exists_iff_its_displacement_is_reachable

example (normalization reception lower upper : Real)
    (positive : 0 < normalization) (regular : 0 < reception) (ordered : lower ≤ upper) :
    CommonPastFor normalization reception (Icc lower upper) ↔
      upper - lower < 2 * conformalTime normalization reception :=
  a_closed_interval_has_a_common_past_iff_its_width_is_below_two_conformal_horizons _ _ _ _ positive regular ordered

example (normalization reception lower upper : Real)
    (positive : 0 < normalization) (regular : 0 < reception) (ordered : lower ≤ upper) :
    CommonPastFor normalization reception (Icc lower upper) ↔
      scaleFactor normalization reception * (upper - lower) < 4 * reception :=
  a_closed_interval_has_a_common_past_iff_its_physical_width_is_below_four_times_age _ _ _ _ positive regular ordered

example : ∀ (normalization reception originalRadius entropyScale : Real),
    0 < normalization → 0 < reception → 0 < originalRadius → 0 < entropyScale →
    originalRadius / entropyScale < 2 * reception →
    CommonPastFor normalization reception
      {coordinate : Real | scaleFactor normalization reception * |coordinate| ≤ originalRadius / entropyScale} :=
  entropy_rescaling_places_the_selected_closed_region_in_one_common_past
