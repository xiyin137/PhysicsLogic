import MeasurementRecordChallenges

open PhysicsLogic.Framework.CoherentRecordMeasurement MeasurementRecordChallenges

example : linearProcess.ComparisonInputs :=
  the_input_is_normalized_and_both_maps_are_calibrated

example : linearProcess.NonvacuousRecordComparisonAt ∧
    squaredNorm linearProcess.comparedState = 1 ∧
      ¬∃ outcome, linearProcess.HasCertainComparedOutcome outcome :=
  calibrated_communication_retains_agreement_without_a_single_outcome

example : linearProcess.comparedState (true, true, true) = Complex.mk 0 (4 / 5) :=
  the_imaginary_amplitude_is_preserved_in_the_compared_state

example : ∀ outcome : Bool,
    nonlinearRecording (Pi.single outcome 1) = Pi.single (outcome, outcome) 1 :=
  the_nonlinear_rule_calibrates_every_basis_input

example : ∀ (amplitude : Bool -> Complex) (_ : squaredNorm amplitude = 1),
    squaredNorm (nonlinearRecording amplitude) = 1 ∧
      ∃ outcome, HasCertainOutcome (nonlinearRecording amplitude) outcome :=
  the_nonlinear_rule_preserves_normalization_and_selects_a_sector

example : nonlinearRecording (Pi.single false 1 + Pi.single true 1) ≠
    nonlinearRecording (Pi.single false 1) + nonlinearRecording (Pi.single true 1) :=
  the_nonlinear_rule_does_not_preserve_superposition

#print axioms calibrated_communication_retains_agreement_without_a_single_outcome
#print axioms the_nonlinear_rule_preserves_normalization_and_selects_a_sector
#print axioms the_nonlinear_rule_does_not_preserve_superposition
