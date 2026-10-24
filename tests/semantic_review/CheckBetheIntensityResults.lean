import PhysicsLogic.Papers.Bethe1949.IntensityExtraction

open PhysicsLogic.Framework PhysicsLogic.Philosophy.Measurement
open PhysicsLogic.Papers.BlattJackson1949.ThresholdExtraction
open PhysicsLogic.Papers.Bethe1949.IntensityExtraction

example : intensityRecords =
    { admissible := PhysicalSignBranch,
      recordAt := fun _ lengths => (crossSection lengths, parahydrogenIntensity lengths),
      valueAt := Lengths.triplet } :=
  processed_intensity_records_retain_the_original_physical_description

example : ∀ (lengths : Lengths), PhysicalSignBranch lengths → ∀ property : Real → Prop,
    intensityRecords.RecordConstrainsValueAt () (intensityRecords.recordAt () lengths) property →
      records.RecordConstrainsValueAt () (records.recordAt () lengths) property :=
  intensity_constraints_were_already_supported_by_signed_records

example : ∀ (lengths : Lengths), coherentAmplitude lengths ≤ 0 → ∀ property : Real → Prop,
    let signed : PhysicsLogic.Philosophy.Measurement.RecordAccessContext Lengths Unit (Real × Real) Real :=
      { records with admissible := fun alternative =>
          records.admissible alternative ∧ coherentAmplitude alternative ≤ 0 }
    negativeAmplitudeRecords.RecordConstrainsValueAt ()
        (negativeAmplitudeRecords.recordAt () lengths) property ↔
      signed.RecordConstrainsValueAt () (signed.recordAt () lengths) property :=
  the_negative_sign_makes_signed_and_squared_constraints_equivalent

example : ∀ (l : Lengths), parahydrogenIntensity l = 4 * coherentAmplitude l ^ 2 :=
  the_squared_readout_is_four_times_the_amplitude_squared

example : ∀ (l : Lengths), PhysicalSignBranch l → coherentAmplitude l ≤ 0 →
    negativeAmplitudeRecords.RecordDeterminesValueAt ()
      (negativeAmplitudeRecords.recordAt () l) l.triplet :=
  the_restricted_intensity_record_determines_the_triplet

example : ∀ (l m : Lengths), PhysicalSignBranch l → PhysicalSignBranch m →
    coherentAmplitude l ≤ 0 → coherentAmplitude m ≤ 0 →
    intensityRecords.recordAt () l = intensityRecords.recordAt () m → l = m :=
  same_intensity_records_determine_both_lengths_with_the_coherent_sign

example : ∀ (l : Lengths) (g rho : Real), PhysicalSignBranch l → coherentAmplitude l ≤ 0 →
    0 < g → l.triplet⁻¹ = g - g ^ 2 / 2 * rho →
    NeutralBoundState.extractedRange (negativeBranchTriplet (intensityRecords.recordAt () l))⁻¹ g = rho :=
  selected_intensity_recovers_the_bound_energy_range

example : ∀ (l : Lengths) (g r d : Real), PhysicalSignBranch l → coherentAmplitude l ≤ 0 →
    0 < g → |NeutralBoundState.effectiveRangeResidual l.triplet⁻¹ r g| ≤ d →
    |NeutralBoundState.extractedRange (negativeBranchTriplet (intensityRecords.recordAt () l))⁻¹ g - r| ≤
      2 / g ^ 2 * d := selected_intensity_and_binding_residual_control_the_inferred_range

open Countermodels

example : ¬∃ r, intensityRecords.RecordDeterminesValueAt ()
    (intensityRecords.recordAt () negativePair) r :=
  squared_data_do_not_determine_a_triplet_on_the_channel_sign_branch

example : negativeBranchTriplet (intensityRecords.recordAt () positivePair) = 1 ∧
    positivePair.triplet = 3 ∧ ¬negativeAmplitudeRecords.admissible positivePair :=
  choosing_the_negative_decoder_is_not_evidence_for_the_negative_sign

example : intensityRecords.recordAt () negativePair = intensityRecords.recordAt () positivePair ∧
    (0 : Real) < 4 / 3 ∧
    NeutralBoundState.extractedRange negativePair.triplet⁻¹ (4 / 3) = 3 / 8 ∧
    NeutralBoundState.extractedRange positivePair.triplet⁻¹ (4 / 3) = 9 / 8 ∧
    (0 : Real) < 3 / 8 ∧ (0 : Real) < 9 / 8 ∧ (3 / 8 : Real) ≠ 9 / 8 :=
  equal_squared_data_and_binding_momentum_can_give_different_positive_ranges

#print axioms selected_intensity_and_binding_residual_control_the_inferred_range
#print axioms squared_data_do_not_determine_a_triplet_on_the_channel_sign_branch
