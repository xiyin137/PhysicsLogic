import PhysicsLogic.Papers.BlattJackson1949.ThresholdExtraction

/-!
Bethe, journal p. 40, (20c)-(21), gives the squared quantity (3 a_t + a_s)^2.
Blatt and Jackson, p. 28, (6.6)-(6.8), retain the signed amplitude
f = (3 a_t + a_s)/2 and report its negative branch. Selecting that sign is
additional information, not a consequence of squaring. These are ideal-value
or central-value reductions, not exact knowledge from finite-error data.
The diagnostic pairs below test this information boundary; they are not
asserted to arise from nuclear potentials or to describe the deuteron.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogic.Papers.Bethe1949.IntensityExtraction

open PhysicsLogic.Philosophy.Measurement PhysicsLogic.Framework
open PhysicsLogic.Papers.BlattJackson1949.ThresholdExtraction

noncomputable section

def parahydrogenIntensity (lengths : Lengths) : Real :=
  (3 * lengths.triplet + lengths.singlet) ^ 2

def intensityRecords : RecordAccessContext Lengths Unit (Real × Real) Real :=
  records.mapRecords (fun record => (record.1, 4 * record.2 ^ 2))

/-- The coherent sign is a restriction on the admitted alternatives. -/
def negativeAmplitudeRecords : RecordAccessContext Lengths Unit (Real × Real) Real :=
  { intensityRecords with
    admissible := fun lengths => intensityRecords.admissible lengths ∧ coherentAmplitude lengths ≤ 0 }

def negativeBranchTriplet (record : Real × Real) : Real :=
  centralTriplet (record.1, -Real.sqrt record.2 / 2)

theorem the_squared_readout_is_four_times_the_amplitude_squared (lengths : Lengths) :
    parahydrogenIntensity lengths = 4 * coherentAmplitude lengths ^ 2 := by
  dsimp [parahydrogenIntensity, coherentAmplitude]
  ring

/-- The shared data processing retains Bethe's original squared formula,
both channel signs, and the same physical quantity to be inferred. -/
theorem processed_intensity_records_retain_the_original_physical_description :
    intensityRecords =
      { admissible := PhysicalSignBranch,
        recordAt := fun _ lengths => (crossSection lengths, parahydrogenIntensity lengths),
        valueAt := Lengths.triplet } := by
  unfold intensityRecords records RecordAccessContext.mapRecords
  congr 1
  funext observer lengths
  exact Prod.ext rfl (the_squared_readout_is_four_times_the_amplitude_squared lengths).symm

theorem intensity_constraints_were_already_supported_by_signed_records
    (lengths : Lengths) (branch : PhysicalSignBranch lengths) (property : Real → Prop)
    (constrained : intensityRecords.RecordConstrainsValueAt ()
      (intensityRecords.recordAt () lengths) property) :
    records.RecordConstrainsValueAt () (records.recordAt () lengths) property :=
  records.record_processing_cannot_strengthen_realized_constraints
    (fun record => (record.1, 4 * record.2 ^ 2)) () lengths branch property constrained

/-- The extra coherent-sign restriction, not the squaring operation, makes
the two readouts equally informative on this restricted physical domain. -/
theorem the_negative_sign_makes_signed_and_squared_constraints_equivalent
    (lengths : Lengths) (negative : coherentAmplitude lengths ≤ 0) (property : Real → Prop) :
    let signed : RecordAccessContext Lengths Unit (Real × Real) Real :=
      { records with admissible := fun alternative =>
          records.admissible alternative ∧ coherentAmplitude alternative ≤ 0 }
    negativeAmplitudeRecords.RecordConstrainsValueAt ()
        (negativeAmplitudeRecords.recordAt () lengths) property ↔
      signed.RecordConstrainsValueAt () (signed.recordAt () lengths) property := by
  let signed : RecordAccessContext Lengths Unit (Real × Real) Real :=
    { records with admissible := fun alternative =>
        records.admissible alternative ∧ coherentAmplitude alternative ≤ 0 }
  change (signed.mapRecords (fun record => (record.1, 4 * record.2 ^ 2))).RecordConstrainsValueAt
      () ((signed.mapRecords (fun record => (record.1, 4 * record.2 ^ 2))).recordAt () lengths) property ↔ _
  apply signed.record_constraints_iff_of_record_fiber_reflection
  intro alternative admitted same
  have rate := congrArg Prod.fst same
  have intensity := congrArg Prod.snd same
  change crossSection alternative = crossSection lengths at rate
  change (crossSection alternative, coherentAmplitude alternative) =
    (crossSection lengths, coherentAmplitude lengths)
  apply Prod.ext rate
  change coherentAmplitude alternative = coherentAmplitude lengths
  change 4 * coherentAmplitude alternative ^ 2 = 4 * coherentAmplitude lengths ^ 2 at intensity
  have square : coherentAmplitude alternative ^ 2 = coherentAmplitude lengths ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with equal | opposite
  · exact equal
  · have allowed := admitted.2
    change coherentAmplitude alternative ≤ 0 at allowed
    linarith

theorem equal_signed_records_imply_equal_squared_records (first second : Lengths)
    (same : records.recordAt () first = records.recordAt () second) :
    intensityRecords.recordAt () first = intensityRecords.recordAt () second :=
  congrArg (fun record : Real × Real => (record.1, 4 * record.2 ^ 2)) same

theorem the_negative_amplitude_is_recovered_only_after_selecting_its_sign
    (lengths : Lengths) (negative : coherentAmplitude lengths ≤ 0) :
    -Real.sqrt (parahydrogenIntensity lengths) / 2 = coherentAmplitude lengths := by
  rw [the_squared_readout_is_four_times_the_amplitude_squared,
    show 4 * coherentAmplitude lengths ^ 2 = (-2 * coherentAmplitude lengths) ^ 2 by ring,
    Real.sqrt_sq (by nlinarith : 0 ≤ -2 * coherentAmplitude lengths)]
  ring

theorem the_additional_coherent_sign_calibrates_the_intensity_decoder
    (lengths : Lengths) (branch : PhysicalSignBranch lengths)
    (negative : coherentAmplitude lengths ≤ 0) :
    negativeBranchTriplet (intensityRecords.recordAt () lengths) = lengths.triplet := by
  rw [processed_intensity_records_retain_the_original_physical_description]
  change centralTriplet (crossSection lengths, -Real.sqrt (parahydrogenIntensity lengths) / 2) = _
  rw [the_negative_amplitude_is_recovered_only_after_selecting_its_sign lengths negative]
  exact the_selected_branch_calibrates_the_triplet_decoder lengths branch

theorem the_restricted_intensity_record_determines_the_triplet
    (lengths : Lengths) (branch : PhysicalSignBranch lengths)
    (negative : coherentAmplitude lengths ≤ 0) :
    negativeAmplitudeRecords.RecordDeterminesValueAt ()
      (negativeAmplitudeRecords.recordAt () lengths) lengths.triplet := by
  apply negativeAmplitudeRecords.calibrated_decoder_determines_record_value () negativeBranchTriplet
  · intro alternative admissible
    exact the_additional_coherent_sign_calibrates_the_intensity_decoder
      alternative admissible.1 admissible.2
  · exact ⟨branch, negative⟩

theorem same_intensity_records_determine_both_lengths_with_the_coherent_sign
    (first second : Lengths) (firstBranch : PhysicalSignBranch first)
    (secondBranch : PhysicalSignBranch second)
    (firstNegative : coherentAmplitude first ≤ 0) (secondNegative : coherentAmplitude second ≤ 0)
    (same : intensityRecords.recordAt () first = intensityRecords.recordAt () second) :
    first = second := by
  rw [processed_intensity_records_retain_the_original_physical_description] at same
  have rate := congrArg Prod.fst same
  change crossSection first = crossSection second at rate
  have intensity := congrArg Prod.snd same
  change parahydrogenIntensity first = parahydrogenIntensity second at intensity
  apply the_same_two_records_determine_both_lengths_on_the_selected_branch
    first second firstBranch secondBranch
  apply Prod.ext rate
  change coherentAmplitude first = coherentAmplitude second
  rw [← the_negative_amplitude_is_recovered_only_after_selecting_its_sign first firstNegative,
    ← the_negative_amplitude_is_recovered_only_after_selecting_its_sign second secondNegative, intensity]

theorem selected_intensity_recovers_the_bound_energy_range
    (lengths : Lengths) (bindingMomentum boundEnergyRange : Real)
    (branch : PhysicalSignBranch lengths) (negative : coherentAmplitude lengths ≤ 0)
    (bindingPositive : 0 < bindingMomentum)
    (relation : lengths.triplet⁻¹ =
      bindingMomentum - bindingMomentum ^ 2 / 2 * boundEnergyRange) :
    NeutralBoundState.extractedRange
      (negativeBranchTriplet (intensityRecords.recordAt () lengths))⁻¹ bindingMomentum =
        boundEnergyRange := by
  rw [the_additional_coherent_sign_calibrates_the_intensity_decoder lengths branch negative]
  unfold NeutralBoundState.extractedRange
  rw [relation]
  field_simp
  ring

/-- Identifiability and the range approximation are separate premises. A bound
on the actual binding residual gives an error bound, not exact range equality. -/
theorem selected_intensity_and_binding_residual_control_the_inferred_range
    (lengths : Lengths) (bindingMomentum effectiveRange residualBound : Real)
    (branch : PhysicalSignBranch lengths) (negative : coherentAmplitude lengths ≤ 0)
    (bindingPositive : 0 < bindingMomentum)
    (controlled : |NeutralBoundState.effectiveRangeResidual lengths.triplet⁻¹
      effectiveRange bindingMomentum| ≤ residualBound) :
    |NeutralBoundState.extractedRange
      (negativeBranchTriplet (intensityRecords.recordAt () lengths))⁻¹ bindingMomentum -
      effectiveRange| ≤ 2 / bindingMomentum ^ 2 * residualBound := by
  rw [the_additional_coherent_sign_calibrates_the_intensity_decoder lengths branch negative]
  exact NeutralBoundState.controlled_binding_residual_bounds_range_error
    lengths.triplet⁻¹ effectiveRange bindingMomentum residualBound bindingPositive controlled

namespace Countermodels

def negativePair : Lengths := ⟨1, -7⟩
def positivePair : Lengths := ⟨3, -5⟩

theorem the_same_squared_data_admit_both_amplitude_signs_on_the_channel_sign_branch :
    PhysicalSignBranch negativePair ∧ PhysicalSignBranch positivePair ∧
      intensityRecords.recordAt () negativePair = intensityRecords.recordAt () positivePair ∧
      coherentAmplitude negativePair = -2 ∧ coherentAmplitude positivePair = 2 ∧
      negativePair.triplet ≠ positivePair.triplet := by
  rw [processed_intensity_records_retain_the_original_physical_description]
  norm_num [PhysicalSignBranch, negativePair, positivePair,
    parahydrogenIntensity, crossSection, coherentAmplitude]
  ring

theorem squared_data_do_not_determine_a_triplet_on_the_channel_sign_branch :
    ¬∃ value, intensityRecords.RecordDeterminesValueAt ()
      (intensityRecords.recordAt () negativePair) value := by
  have alternatives := the_same_squared_data_admit_both_amplitude_signs_on_the_channel_sign_branch
  exact intensityRecords.ambiguous_record_does_not_determine_a_value () negativePair positivePair
    alternatives.1 alternatives.2.1 alternatives.2.2.1 alternatives.2.2.2.2.2

theorem choosing_the_negative_decoder_is_not_evidence_for_the_negative_sign :
    negativeBranchTriplet (intensityRecords.recordAt () positivePair) = 1 ∧
      positivePair.triplet = 3 ∧
      ¬negativeAmplitudeRecords.admissible positivePair := by
  have same := the_same_squared_data_admit_both_amplitude_signs_on_the_channel_sign_branch.2.2.1
  rw [← same]
  rw [the_additional_coherent_sign_calibrates_the_intensity_decoder negativePair
    (by norm_num [PhysicalSignBranch, negativePair]) (by norm_num [coherentAmplitude, negativePair])]
  norm_num [negativePair, positivePair, negativeAmplitudeRecords, PhysicalSignBranch, coherentAmplitude]

/-- A shared positive binding momentum and positive inferred ranges still do
not remove this algebraic ambiguity. No weak-range regime is asserted. -/
theorem equal_squared_data_and_binding_momentum_can_give_different_positive_ranges :
    intensityRecords.recordAt () negativePair = intensityRecords.recordAt () positivePair ∧
      (0 : Real) < 4 / 3 ∧
      NeutralBoundState.extractedRange negativePair.triplet⁻¹ (4 / 3) = 3 / 8 ∧
      NeutralBoundState.extractedRange positivePair.triplet⁻¹ (4 / 3) = 9 / 8 ∧
      (0 : Real) < 3 / 8 ∧ (0 : Real) < 9 / 8 ∧ (3 / 8 : Real) ≠ 9 / 8 := by
  refine ⟨the_same_squared_data_admit_both_amplitude_signs_on_the_channel_sign_branch.2.2.1, ?_⟩
  norm_num [NeutralBoundState.extractedRange, negativePair, positivePair]

end Countermodels
end
end PhysicsLogic.Papers.Bethe1949.IntensityExtraction
