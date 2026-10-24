import PhysicsLogic.Papers.Minkowski1908

open PhysicsLogic.Papers.Minkowski1908
open OriginalConeProperTimeReadout

example : physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder.RetainsOriginalConeProperTimeAccelerationAndOrder :=
  original_cones_have_real_proper_time_orthogonal_acceleration_and_reversible_spacelike_order
example :
    let r := { physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder with futureTimeSecondFrameValue := 7 }
    0 < r.futureTimeFirstFrameValue ∧ 0 < r.futureTimeSecondFrameValue ∧
      r.spacelikeTimeSecondFrameValue = r.boostFactorValue *
        (r.spacelikeTimeFirstFrameValue - r.boostValue * r.spacelikeSpaceValue / r.lightSpeedValue) ∧
      ¬r.HasOriginalInvariantTimelikeAndReversedSpacelikeOrder :=
  Countermodels.positive_time_labels_do_not_identify_the_same_boosted_event
example :
    let r := { physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder with boostValue := 2, boostFactorValue := 1 / 12 }
    0 < r.futureTimeFirstFrameValue ∧ 0 < r.futureTimeSecondFrameValue ∧
      r.spacelikeTimeSecondFrameValue = r.boostFactorValue *
        (r.spacelikeTimeFirstFrameValue - r.boostValue * r.spacelikeSpaceValue / r.lightSpeedValue) ∧
      r.spacelikeTimeSecondFrameValue < 0 ∧ ¬r.HasOriginalInvariantTimelikeAndReversedSpacelikeOrder :=
  Countermodels.a_selected_spacelike_reversal_does_not_make_a_boost_admissible
example : ∀ {T : MinkowskiTypes} (c : SpacetimeContext T), c.CausalGeometrySetup →
    c.EstablishedCausalProperTimeGeometry →
    c.toLightSignalPropagationContext.NonvacuousFinitePropagation ∧
    c.toLightSignalPropagationContext.NonvacuousSpacelikeExcludesCausalReach ∧
    c.toLightSignalPropagationContext.NonvacuousNoSuperluminalSignalling :=
  SpacetimeContext.causal_setup_and_geometry_realize_nonvacuous_shared_signal_exclusion
