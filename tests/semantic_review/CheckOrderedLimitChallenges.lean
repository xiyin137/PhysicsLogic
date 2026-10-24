import OrderedLimitChallenges

open Filter Topology PhysicsLogic.Paradigm.OrderedLimits
open PhysicsLogic.Papers.MerminWagner1966
open MagneticLimitControls OrderedLimitChallenges

example : twoPhaseFamily.HasFirstThenSecondLimitAt 1 ∧
    twoPhaseFamily.swap.HasFirstThenSecondLimitAt 0 ∧
      twoPhaseFamily.NoncommutingLimitsAt :=
  the_actual_two_phase_family_has_distinct_iterated_magnetizations

example (bias : Real) :
    0 < upWeight bias ∧ 0 < downWeight bias ∧ upWeight bias + downWeight bias = 1 :=
  the_two_gibbs_weights_are_positive_and_normalized bias

example : ¬∃ delta > 0, ∃ cutoff : Nat, ∀ size, cutoff ≤ size ->
    ∀ field, 0 < field -> field < delta ->
      |twoPhaseFamily.valueAt size field - 1| < (1 / 2 : Real) :=
  no_volume_cutoff_is_uniform_near_zero_field

example : (∀ size, changedZeroField.valueAt size 0 = 37) ∧
    changedZeroField.HasFirstThenSecondLimitAt 1 ∧
      changedZeroField.swap.HasFirstThenSecondLimitAt 0 :=
  the_zero_field_value_is_not_the_positive_field_limit

example : (∀ size field, emptyVolumeApproach.valueAt size field =
    twoPhaseFamily.valueAt size field) ∧
      ¬∃ value, emptyVolumeApproach.HasFirstThenSecondLimitAt value :=
  an_empty_approach_does_not_certify_a_magnetic_limit

example :
    ((toOrderedMagnetizationLimitContext noninteractingMagneticLimitControl
      |>.EstablishedOrderedValueAt .ferromagnetic .infiniteVolume .zeroField
        .ferromagnetic 0 .sourceScope) ∧
      (magneticObservableFamily noninteractingMagneticLimitControl .ferromagnetic).CommutingLimitsAt) ∧
        ¬∃ value,
          toOrderedMagnetizationLimitContext noninteractingMagneticLimitControl
            |>.EstablishedOrderedValueAt .ferromagnetic .zeroField .infiniteVolume
              .ferromagnetic value .sourceScope :=
  source_selected_magnetic_limit_does_not_certify_reversed_order

#print axioms no_volume_cutoff_is_uniform_near_zero_field
#print axioms the_zero_field_value_is_not_the_positive_field_limit
#print axioms an_empty_approach_does_not_certify_a_magnetic_limit
