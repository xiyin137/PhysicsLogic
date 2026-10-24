import PhysicsLogic.Framework.LinearRelativeStateMeasurement

/-!
Exact two-outcome diagnostics for linear calibration and record access.
The nonlinear rule is not standard quantum dynamics or a model attributed
to Everett. It tests why normalization and basis calibration do not supply
the linear-superposition premise. Neither rule supplies conscious experience
or a probability interpretation of the coefficients.
-/

set_option autoImplicit false
noncomputable section

namespace MeasurementRecordChallenges

open PhysicsLogic.Framework.CoherentRecordMeasurement

def coherentInput : Bool -> Complex
  | false => Complex.mk (3 / 5) 0
  | true => Complex.mk 0 (4 / 5)

def linearProcess : Process Bool where
  inputAmplitude := coherentInput
  measurement := recordingMap
  communication := communicationMap

theorem the_input_is_normalized_and_both_maps_are_calibrated :
    linearProcess.ComparisonInputs := by
  refine ⟨⟨?_, recording_map_is_calibrated⟩, communication_map_is_calibrated⟩
  norm_num [Process.NormalizedInput, linearProcess, coherentInput,
    Fintype.sum_bool, Complex.normSq_apply]
  rfl

theorem calibrated_communication_retains_agreement_without_a_single_outcome :
    linearProcess.NonvacuousRecordComparisonAt ∧
      squaredNorm linearProcess.comparedState = 1 ∧
        ¬∃ outcome, linearProcess.HasCertainComparedOutcome outcome := by
  have inputs := the_input_is_normalized_and_both_maps_are_calibrated
  refine ⟨linearProcess.comparison_inputs_derive_nonvacuous_record_result inputs,
    (linearProcess.calibration_preserves_normalization inputs).2, ?_⟩
  rintro ⟨outcome, certain⟩
  apply linearProcess.two_supported_alternatives_exclude_certain_compared_outcome
    inputs.1.2 inputs.2 false true (by decide) ?_ ?_ outcome certain
  all_goals norm_num [linearProcess, coherentInput, Complex.ext_iff]

theorem the_imaginary_amplitude_is_preserved_in_the_compared_state :
    linearProcess.comparedState (true, true, true) = Complex.mk 0 (4 / 5) :=
  (linearProcess.calibration_preserves_the_same_input_coefficients
    the_input_is_normalized_and_both_maps_are_calibrated.1.2
    the_input_is_normalized_and_both_maps_are_calibrated.2 true).2

def nonlinearRecording (amplitude : Bool -> Complex) : JointState Bool :=
  if amplitude false ≠ 0 then Pi.single (false, false) 1
  else if amplitude true ≠ 0 then Pi.single (true, true) 1 else 0

theorem the_nonlinear_rule_calibrates_every_basis_input (outcome : Bool) :
    nonlinearRecording (Pi.single outcome 1) = Pi.single (outcome, outcome) 1 := by
  cases outcome <;> simp [nonlinearRecording]

theorem the_nonlinear_rule_preserves_normalization_and_selects_a_sector
    (amplitude : Bool -> Complex) (normalized : squaredNorm amplitude = 1) :
    squaredNorm (nonlinearRecording amplitude) = 1 ∧
      ∃ outcome, HasCertainOutcome (nonlinearRecording amplitude) outcome := by
  by_cases first : amplitude false ≠ 0
  · have chosen : nonlinearRecording amplitude = Pi.single (false, false) 1 := by
      simp [nonlinearRecording, first]
    rw [chosen]
    refine ⟨by norm_num [squaredNorm, Fintype.sum_prod_type, Fintype.sum_bool, Pi.single_apply],
      false, ⟨(false, false), by simp⟩, ?_⟩
    intro pair supported
    by_cases same : pair = (false, false)
    · exact congrArg Prod.fst same
    · simp [same] at supported
  · by_cases second : amplitude true ≠ 0
    · have chosen : nonlinearRecording amplitude = Pi.single (true, true) 1 := by
        simp [nonlinearRecording, first, second]
      rw [chosen]
      refine ⟨by norm_num [squaredNorm, Fintype.sum_prod_type, Fintype.sum_bool, Pi.single_apply],
        true, ⟨(true, true), by simp⟩, ?_⟩
      intro pair supported
      by_cases same : pair = (true, true)
      · exact congrArg Prod.fst same
      · simp [same] at supported
    · have zero : amplitude = 0 := by
        funext outcome
        cases outcome <;> simp_all
      simp [zero, squaredNorm] at normalized

theorem the_nonlinear_rule_does_not_preserve_superposition :
    nonlinearRecording (Pi.single false 1 + Pi.single true 1) ≠
      nonlinearRecording (Pi.single false 1) + nonlinearRecording (Pi.single true 1) := by
  intro equal
  have atSecond := congrFun equal (true, true)
  norm_num [nonlinearRecording, Pi.single_apply] at atSecond

end MeasurementRecordChallenges
