import PhysicsLogic.Papers.Minkowski1908

open PhysicsLogic.Papers.Minkowski1908

example : ∀ {T : MinkowskiTypes} (s : SpacetimeContext T)
    (x y : T.WorldPoint → CausalCoordinates.Event),
    s.SourceCoordinateCalibration x → s.SourceCoordinateCalibration y → x = y :=
  SpacetimeContext.source_coordinate_calibration_determines_the_same_first_frame_chart
example : ∀ {T : MinkowskiTypes} (s : SpacetimeContext T),
    s.HasCausalCoordinateRealization →
    s.LightSignalsRespectCausalReach ∧ s.OutsideBothConesExcludeCausalReach :=
  SpacetimeContext.coordinate_realization_recovers_the_original_propagation_clauses
example : ∀ {T : MinkowskiTypes} (s : SpacetimeContext T),
    s.CausalGeometrySetup → s.EstablishedCausalProperTimeGeometry →
    ∃ x : T.WorldPoint → CausalCoordinates.Event,
      s.SourceCoordinateCalibration x ∧
      CausalCoordinates.Calibrates s.toLightSignalPropagationContext x s.finiteCParameterValue ∧
      CausalCoordinates.FutureTimelike s.finiteCParameterValue (x s.pastPoint) (x s.originPoint) ∧
      CausalCoordinates.FutureTimelike s.finiteCParameterValue (x s.originPoint) (x s.futurePoint) ∧
      CausalCoordinates.FutureNull s.finiteCParameterValue (x s.pastLightPoint) (x s.originPoint) ∧
      CausalCoordinates.FutureNull s.finiteCParameterValue (x s.originPoint) (x s.futureLightPoint) ∧
      CausalCoordinates.Spacelike s.finiteCParameterValue (x s.spacelikePoint) (x s.originPoint) :=
  SpacetimeContext.the_source_setup_has_actual_timelike_null_and_spacelike_coordinates
example : ∀ {T : MinkowskiTypes} (s : SpacetimeContext T),
    s.CausalGeometrySetup → s.EstablishedCausalProperTimeGeometry →
    s.pastPoint ≠ s.pastLightPoint ∧ s.futurePoint ≠ s.futureLightPoint :=
  SpacetimeContext.the_source_setup_requires_distinct_timelike_and_light_endpoints
example : ∀ {T : MinkowskiTypes} (s : SpacetimeContext T),
    s.HasCausalCoordinateRealization → ∀ p q,
    s.lightSignalPossibleAt p q s.relativisticRegime →
    ∃ x : T.WorldPoint → CausalCoordinates.Event,
      s.SourceCoordinateCalibration x ∧
      (∀ y, s.SourceCoordinateCalibration y → x = y) ∧
      0 < (x q).1 - (x p).1 ∧
      dist (x p).2 (x q).2 / ((x q).1 - (x p).1) = s.finiteCParameterValue :=
  SpacetimeContext.source_light_signals_have_the_actual_speed_in_the_unique_first_frame_chart
