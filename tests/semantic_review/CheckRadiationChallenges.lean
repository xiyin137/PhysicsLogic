import RadiationSemanticChallenges

/-! Independent signatures for the review exercises and their alternatives. -/

set_option autoImplicit false
open PhysicsLogic.Papers.Guth1981.RadiationHorizon
open RadiationSemanticChallenges

example (normalization emission reception coordinate : Real) :
    BoundaryEmissionAllowed normalization emission reception coordinate ↔
      0 ≤ emission ∧ emission < reception ∧
        ∃ position : Real → Real,
          CausalOn position (conformalTime normalization emission) (conformalTime normalization reception) ∧
          position (conformalTime normalization emission) = coordinate ∧
          position (conformalTime normalization reception) = 0 := Iff.rfl

example (position : Real → Real) (emission reception : Real) :
    EndpointOnly position emission reception ↔
      emission ≤ reception ∧ |position reception - position emission| ≤ reception - emission := Iff.rfl

example : BoundaryEmissionAllowed 1 0 1 2 ∧ ¬Reachable 1 1 2 :=
  zero_time_changes_the_reachable_boundary

example : EndpointOnly (fun time : Real => 4 * time * (1 - time)) 0 1 ∧
    ¬CausalOn (fun time : Real => 4 * time * (1 - time)) 0 1 :=
  endpoint_tests_admit_a_noncausal_excursion

example : ∀ coordinate : Real, |coordinate| < 2 →
    ∃ emission : Real, SignalFrom 1 emission 1 coordinate :=
  each_interior_source_has_an_emission_time

example : ¬∃ emission : Real, 0 < emission ∧ emission < 1 ∧
    ∀ coordinate : Real, |coordinate| < 2 → SignalFrom 1 emission 1 coordinate :=
  no_single_regular_emission_time_covers_the_whole_interior

example : ∀ target ∈ Set.Icc (-3 / 2 : Real) (3 / 2),
    SignalBetween 1 (1 / 16) 1 0 target :=
  one_regular_event_reaches_the_whole_selected_interval

example : CommonPastFor 1 1 (Set.Icc (-3 / 2 : Real) (3 / 2)) ∧
    ¬(∃ emission, SignalBetween 1 emission 1 (-3 / 2) (3 / 2)) ∧
    ¬(∃ emission, SignalBetween 1 emission 1 (3 / 2) (-3 / 2)) :=
  a_common_past_does_not_require_a_signal_between_the_extreme_worldlines

example : ¬CommonPastFor 1 1 (Set.Icc (-2 : Real) 2) :=
  the_closed_particle_horizon_has_no_regular_common_past

example : ¬CommonPastFor 1 1 (∅ : Set Real) :=
  an_empty_region_is_not_a_common_past_witness

example :
    let position := fun instant : Real => 8 - instant
    let distance := fun time => scaleFactor 1 time * position (conformalTime 1 time)
    CausalOn position (conformalTime 1 1) (conformalTime 1 16) ∧
      SignalFrom 1 1 16 (position (conformalTime 1 1)) ∧
      position (conformalTime 1 1) = 6 ∧ position (conformalTime 1 16) = 0 ∧
      scaleFactor 1 1 * deriv (fun time => position (conformalTime 1 time)) 1 = -1 ∧
      HasDerivAt distance 2 1 ∧ distance 1 = 6 ∧
      (deriv (scaleFactor 1) 1 / scaleFactor 1 1)⁻¹ = 2 ∧ ¬Reachable 1 1 6 :=
  an_initially_receding_light_ray_outside_the_hubble_sphere_still_arrives
