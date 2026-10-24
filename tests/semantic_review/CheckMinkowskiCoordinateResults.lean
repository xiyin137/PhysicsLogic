import PhysicsLogic.Papers.Minkowski1908.CausalCoordinates

open PhysicsLogic.Papers.Minkowski1908.CausalCoordinates
open PhysicsLogic.Paradigm.CausalLocality

example : ∀ (c : Real), 0 < c → ∀ p q : Event,
    FutureReach c p q ↔ 0 ≤ q.1 - p.1 ∧ 0 ≤ interval c p q :=
  future_reach_iff_oriented_nonnegative_interval
example : ∀ (c : Real), 0 < c → ∀ p q : Event,
    FutureTimelike c p q ↔ 0 < q.1 - p.1 ∧ 0 < interval c p q :=
  future_timelike_iff_oriented_positive_interval
example : ∀ (c : Real), 0 < c → ∀ p q : Event,
    Spacelike c p q ↔ interval c p q < 0 := spacelike_iff_negative_interval
example : ∀ (c : Real), 0 < c → ∀ p q : Event,
    FutureNull c p q ↔ 0 < q.1 - p.1 ∧ interval c p q = 0 :=
  future_null_iff_oriented_zero_interval
example : ∀ {Point : Type} (s : PropagationContext Point) (x : Point → Event) (c : Real),
    Calibrates s x c → s.NoSuperluminalSignalling :=
  calibrated_signals_cannot_cross_spacelike_separation
example : ∀ {Point : Type} (s : PropagationContext Point) (x : Point → Event) (c : Real),
    Calibrates s x c → ∀ p q, s.signalPossible p q →
      0 < (x q).1 - (x p).1 ∧ dist (x p).2 (x q).2 / ((x q).1 - (x p).1) = c :=
  every_calibrated_signal_has_positive_time_and_the_actual_light_speed
example : ∀ {Point : Type} (s : PropagationContext Point) (x : Point → Event) (c : Real),
    Calibrates s x c → ∀ p q, s.causallyReachable p q → s.causallyReachable q p → p = q :=
  calibrated_causal_reach_is_antisymmetric
example : ∀ {Point : Type} (s : PropagationContext Point) (x : Point → Event) (c : Real),
    Calibrates s x c → ∃ p q, p ≠ q ∧ s.spacelike p q :=
  a_global_calibration_has_actual_spacelike_pairs
example : ∀ (c : Real), 0 < c →
    (idealLightGeometry c).NonvacuousFinitePropagation ∧
    (idealLightGeometry c).NonvacuousSpacelikeExcludesCausalReach ∧
    (idealLightGeometry c).NonvacuousNoSuperluminalSignalling :=
  ideal_geometry_has_nonvacuous_signal_exclusion
example :
    Calibrates (idealLightGeometry 1) id 1 ∧
    (idealLightGeometry 1).causallyReachable (0, 0) (1, 0) ∧
    ¬(idealLightGeometry 1).signalPossible (0, 0) (1, 0) :=
  calibrated_geometry_does_not_make_every_causal_pair_null
example :
    FutureTimelike 1 (-1, 0) (0, 0) ∧ FutureTimelike 1 (0, 0) (1, 0) ∧
    FutureNull 1 (-1, EuclideanSpace.single 0 1) (0, 0) ∧
    FutureNull 1 (0, 0) (1, EuclideanSpace.single 0 1) ∧
    Spacelike 1 (0, EuclideanSpace.single 1 1) (0, 0) :=
  strict_interiors_and_null_boundaries_are_jointly_realized
example :
    let restricted : PropagationContext Event :=
      { idealLightGeometry 1 with signalPossible := fun p q => FutureNull 1 p q ∧ p.1 < 0 }
    Calibrates restricted id 1 ∧ restricted.NonvacuousFinitePropagation ∧
    FutureNull 1 (0, 0) (1, EuclideanSpace.single 0 1) ∧
    ¬restricted.signalPossible (0, 0) (1, EuclideanSpace.single 0 1) :=
  Diagnostics.calibrated_light_geometry_does_not_supply_every_null_signal
example :
    Diagnostics.stationarySignals.NonvacuousFinitePropagation ∧
    Diagnostics.stationarySignals.NonvacuousSpacelikeExcludesCausalReach ∧
    Diagnostics.stationarySignals.NoSuperluminalSignalling ∧
    ¬Calibrates Diagnostics.stationarySignals id 1 :=
  Diagnostics.causal_signal_exclusion_does_not_identify_vacuum_light
example :
    Diagnostics.axisOnlySignals.NonvacuousFinitePropagation ∧
    Diagnostics.axisOnlySignals.NonvacuousSpacelikeExcludesCausalReach ∧
    Diagnostics.axisOnlySignals.causallyReachable (0, 0) (0, EuclideanSpace.single 1 1) ∧
    Spacelike 1 (0, 0) (0, EuclideanSpace.single 1 1) ∧
    ¬Calibrates Diagnostics.axisOnlySignals id 1 :=
  Diagnostics.a_longitudinal_cone_misses_actual_transverse_separation
