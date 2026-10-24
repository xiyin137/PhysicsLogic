import PhysicsLogic.Philosophy.Measurement
import Mathlib.Tactic

/-!
# Frequency Ratios and Reference Control

Independent measurement models motivated by the reference warning on p. 343
of Hughes, Robinson, and Beltran-Lopez (1960). Frequencies are normalized to
their respective baseline values, so the normalized comparison is f/r. These
are possible measurement configurations, not the paper's observed data or a
calculation of the cesium/proton response to a particular anisotropy.

Access to r in the second record means independently calibrated reference
information, not the instrument's own nominal label. With only a finite
reference allowance, the result is a finite constraint, not exact constancy.
-/

set_option autoImplicit false
noncomputable section

namespace PhysicsLogicConsumer.FrequencyReference

open PhysicsLogic.Philosophy.Measurement

def frequencyRecords : RecordAccessContext (Real × Real) Bool (Real × Real) Real where
  admissible := fun configuration => 0 < configuration.1 /\ 0 < configuration.2
  recordAt := fun referenceAccess configuration =>
    if referenceAccess then (configuration.1 / configuration.2, configuration.2)
      else (configuration.1 / configuration.2, 0)
  valueAt := Prod.fst

theorem a_common_scale_change_is_invisible_to_the_ratio
    (signal reference scale : Real) (signalPositive : 0 < signal)
    (referencePositive : 0 < reference) (scalePositive : 0 < scale)
    (changed : scale ≠ 1) :
    frequencyRecords.admissible (signal, reference) /\
      frequencyRecords.admissible (scale * signal, scale * reference) /\
        frequencyRecords.recordAt false (signal, reference) =
          frequencyRecords.recordAt false (scale * signal, scale * reference) /\
        frequencyRecords.valueAt (signal, reference) ≠
          frequencyRecords.valueAt (scale * signal, scale * reference) := by
  refine ⟨⟨signalPositive, referencePositive⟩,
    ⟨mul_pos scalePositive signalPositive, mul_pos scalePositive referencePositive⟩, ?_, ?_⟩
  · dsimp [frequencyRecords]
    congr 1
    field_simp
  · change signal ≠ scale * signal
    intro equal
    apply changed
    nlinarith

theorem the_library_rejects_frequency_determination_from_a_ratio
    (ratio : Real) (positive : 0 < ratio) :
    ¬∃ value, frequencyRecords.RecordDeterminesValueAt false (ratio, 0) value := by
  have result := frequencyRecords.ambiguous_record_does_not_determine_a_value
    false (ratio, 1) (2 * ratio, 2)
    (by change 0 < ratio /\ (0 : Real) < 1; exact ⟨positive, by norm_num⟩)
    (by change 0 < 2 * ratio /\ (0 : Real) < 2; constructor <;> positivity)
    (by norm_num [frequencyRecords])
    (by change ratio ≠ 2 * ratio; intro equal; linarith)
  simpa [frequencyRecords] using result

theorem the_library_recovers_frequency_with_independent_reference_access
    (actual : Real × Real) (realized : frequencyRecords.admissible actual) :
    frequencyRecords.RecordDeterminesValueAt true
      (frequencyRecords.recordAt true actual) actual.1 := by
  apply frequencyRecords.calibrated_decoder_determines_record_value true
    (fun record => record.1 * record.2) _ actual realized
  intro configuration admitted
  change configuration.1 / configuration.2 * configuration.2 = configuration.1
  exact div_mul_cancel₀ _ (ne_of_gt admitted.2)

theorem an_exact_null_ratio_does_not_bound_the_signal (bound : Real) :
    ∃ actual, frequencyRecords.admissible actual /\
      frequencyRecords.recordAt false actual = (1, 0) /\
        bound < frequencyRecords.valueAt actual := by
  have positive : 0 < |bound| + 1 := by positivity
  refine ⟨(|bound| + 1, |bound| + 1), ⟨positive, positive⟩, ?_, ?_⟩
  · simp [frequencyRecords, ne_of_gt positive]
  · change bound < |bound| + 1
    linarith [le_abs_self bound]

def boundedReferenceRecords (referenceError : Real) :
    RecordAccessContext (Real × Real) Bool (Real × Real) Real :=
  { frequencyRecords with
    admissible := fun configuration => frequencyRecords.admissible configuration /\
      |configuration.2 - 1| ≤ referenceError }

/-- Finite relative allowances retain their product term; no linearization
or independence of statistical errors is assumed. -/
theorem finite_reference_control_bounds_every_compatible_frequency
    (referenceError ratioError : Real)
    (ratioNonnegative : 0 ≤ ratioError) (actual : Real × Real)
    (realized : (boundedReferenceRecords referenceError).admissible actual)
    (ratioBound : |actual.1 / actual.2 - 1| ≤ ratioError) :
    (boundedReferenceRecords referenceError).RecordConstrainsValueAt false
      ((boundedReferenceRecords referenceError).recordAt false actual)
      (fun frequency => |frequency - 1| ≤
        ratioError + referenceError + ratioError * referenceError) := by
  refine ⟨⟨actual, realized, rfl⟩, ?_⟩
  intro configuration compatible
  have admitted := compatible.1
  have ratioEqual : configuration.1 / configuration.2 = actual.1 / actual.2 :=
    congrArg Prod.fst compatible.2
  have ratioLimit : |configuration.1 / configuration.2 - 1| ≤ ratioError := by
    rw [ratioEqual]
    exact ratioBound
  have referenceLimit : |configuration.2 - 1| ≤ referenceError := admitted.2
  have referencePositive : 0 < configuration.2 := admitted.1.2
  have upper : |configuration.2| ≤ 1 + referenceError := by
    rw [abs_of_pos referencePositive]
    linarith [(abs_le.mp referenceLimit).2]
  have identity : configuration.1 - 1 =
      (configuration.1 / configuration.2 - 1) * configuration.2 +
        (configuration.2 - 1) := by
    field_simp
    ring
  change |configuration.1 - 1| ≤ _
  rw [identity]
  calc
    _ ≤ |configuration.1 / configuration.2 - 1| * |configuration.2| +
        |configuration.2 - 1| := by
          simpa only [abs_mul] using (abs_add_le
            ((configuration.1 / configuration.2 - 1) * configuration.2)
            (configuration.2 - 1))
    _ ≤ ratioError * (1 + referenceError) + referenceError :=
      add_le_add (mul_le_mul ratioLimit upper (abs_nonneg _) ratioNonnegative) referenceLimit
    _ = _ := by ring

theorem finite_allowances_can_saturate_without_exact_stability :
    (boundedReferenceRecords (1 / 10)).admissible (231 / 200, 11 / 10) /\
      frequencyRecords.recordAt false (231 / 200, 11 / 10) = (21 / 20, 0) /\
        |(231 / 200 : Real) - 1| = 1 / 20 + 1 / 10 + (1 / 20) * (1 / 10) /\
          (231 / 200 : Real) ≠ 1 := by
  norm_num [boundedReferenceRecords, frequencyRecords]

end PhysicsLogicConsumer.FrequencyReference
