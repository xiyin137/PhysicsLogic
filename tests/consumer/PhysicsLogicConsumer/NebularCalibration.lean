import PhysicsLogic.Framework.NebularDistanceVelocityCalibration
import PhysicsLogic.Philosophy.Evidence
import Mathlib.Tactic

/-!
Independent three-object radial data in fixed numerical units. These are not
either historical catalog. The client supplies its own distances, velocities,
projected corrections, coefficient, and weights; it imports no paper or
production countermodel. It tests the common kinematic arithmetic only.
Paired offsets are not asserted to be a physically realized observer boost.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogicConsumer.NebularCalibration

open PhysicsLogic.Framework
open scoped BigOperators

def data : NebularRadialData (Fin 3) where
  distance object := if object = 0 then 1 else if object = 1 then 3 else 4
  observedVelocity object := if object = 0 then 11 else if object = 1 then 17 else 32
  solarReflex object := if object = 0 then 2 else if object = 1 then -3 else 1
  coefficient := 7

def weight (object : Fin 3) : Real := if object = 0 then 1 else if object = 1 then 2 else 4

theorem the_selected_data_have_positive_distances : data.PositiveFiniteDistances Finset.univ := by
  refine ⟨⟨0, Finset.mem_univ 0⟩, ?_⟩
  intro object _member
  fin_cases object <;> norm_num [data]

set_option backward.isDefEq.respectTransparency false in
theorem the_actual_residuals_and_weighted_loss_are_nonzero :
    data.residual 0 = 2 ∧ data.residual 1 = -1 ∧ data.residual 2 = 3 ∧
      data.fixedWeightLoss Finset.univ weight = 42 := by
  have lastNeFirst : (2 : Fin 3) ≠ 0 := by decide
  have lastNeSecond : (2 : Fin 3) ≠ 1 := by decide
  norm_num [NebularRadialData.residual, NebularRadialData.correctedVelocity,
    NebularRadialData.fixedWeightLoss, data, weight,
    Fin.sum_univ_three, lastNeFirst, lastNeSecond]

theorem the_library_certifies_the_nonempty_positive_scale_comparison :
    data.NonvacuousScaleComparisonAt Finset.univ 2 :=
  NebularRadialData.positive_calibration_realizes_nonvacuous_scale_comparison
    data Finset.univ 2 the_selected_data_have_positive_distances (by norm_num)

theorem the_library_exhibits_an_actual_compared_object :
    ∃ object ∈ (Finset.univ : Finset (Fin 3)), 0 < data.distance object ∧
      0 < (data.rescaleDistance 2).distance object ∧
        (data.rescaleDistance 2).residual object = data.residual object :=
  NebularRadialData.nonvacuous_scale_comparison_exhibits_an_actual_object
    data Finset.univ 2 the_library_certifies_the_nonempty_positive_scale_comparison

theorem the_library_preserves_each_actual_residual (object : Fin 3) :
    (data.rescaleDistance 2).residual object = data.residual object :=
  NebularRadialData.reciprocal_distance_calibration_preserves_every_residual
    data 2 (by norm_num) object

theorem the_library_preserves_the_loss_with_a_changed_coefficient :
    (data.rescaleDistance 2).coefficient = 7 / 2 ∧
      (data.rescaleDistance 2).coefficient ≠ data.coefficient ∧
        (data.rescaleDistance 2).fixedWeightLoss Finset.univ weight = 42 := by
  refine ⟨rfl, ?_, ?_⟩
  · exact NebularRadialData.a_nontrivial_positive_scale_changes_a_nonzero_coefficient
      data 2 (by norm_num) (by norm_num [data]) (by norm_num)
  · rw [NebularRadialData.reciprocal_distance_calibration_preserves_fixed_weight_loss
      data 2 (by norm_num)]
    exact the_actual_residuals_and_weighted_loss_are_nonzero.2.2.2

theorem the_library_preserves_corrected_data_under_paired_offsets (object : Fin 3) :
    (data.shiftReference (fun _ => 1)).correctedVelocity object = data.correctedVelocity object ∧
      (data.shiftReference (fun _ => 1)).residual object = data.residual object :=
  NebularRadialData.paired_reference_offsets_preserve_corrected_velocities_and_residuals
    data (fun _ => 1) object

theorem the_library_preserves_the_fixed_weight_loss_under_paired_offsets :
    (data.shiftReference (fun _ => 1)).fixedWeightLoss Finset.univ weight = 42 := by
  rw [NebularRadialData.paired_reference_offsets_preserve_fixed_weight_loss]
  exact the_actual_residuals_and_weighted_loss_are_nonzero.2.2.2

set_option backward.isDefEq.respectTransparency false in
theorem shifting_only_observed_velocities_changes_the_actual_residual :
    ({ data with observedVelocity := fun object => data.observedVelocity object - 1 } :
      NebularRadialData (Fin 3)).residual 0 = 1 ∧
        ({ data with observedVelocity := fun object => data.observedVelocity object - 1 } :
          NebularRadialData (Fin 3)).residual 0 ≠ data.residual 0 := by
  norm_num [NebularRadialData.residual, NebularRadialData.correctedVelocity, data]

set_option backward.isDefEq.respectTransparency false in
theorem scaling_only_distances_changes_the_actual_residual :
    ({ data with distance := fun object => 2 * data.distance object } :
      NebularRadialData (Fin 3)).residual 0 = -5 ∧
        ({ data with distance := fun object => 2 * data.distance object } :
          NebularRadialData (Fin 3)).residual 0 ≠ data.residual 0 := by
  norm_num [NebularRadialData.residual, NebularRadialData.correctedVelocity, data]

set_option backward.isDefEq.respectTransparency false in
theorem zero_scale_loses_positive_distances_and_the_residual_identity :
    ¬(data.rescaleDistance 0).PositiveFiniteDistances Finset.univ ∧
      (data.rescaleDistance 0).residual 0 = 9 ∧
        (data.rescaleDistance 0).residual 0 ≠ data.residual 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro physical
    have positive := physical.2 0 (Finset.mem_univ 0)
    norm_num [NebularRadialData.rescaleDistance, data] at positive
  · norm_num [NebularRadialData.residual, NebularRadialData.correctedVelocity,
      NebularRadialData.rescaleDistance, data]
  · norm_num [NebularRadialData.residual, NebularRadialData.correctedVelocity,
      NebularRadialData.rescaleDistance, data]

theorem negative_scale_preserves_algebra_but_not_positive_distances :
    (∀ object, (data.rescaleDistance (-1)).residual object = data.residual object) ∧
      ¬(data.rescaleDistance (-1)).PositiveFiniteDistances Finset.univ := by
  constructor
  · exact NebularRadialData.reciprocal_distance_calibration_preserves_every_residual
      data (-1) (by norm_num)
  · intro physical
    have positive := physical.2 0 (Finset.mem_univ 0)
    norm_num [NebularRadialData.rescaleDistance, data] at positive

theorem an_empty_sample_cannot_supply_the_nonvacuous_comparison :
    ¬data.NonvacuousScaleComparisonAt ∅ 2 := by
  intro comparison
  exact Finset.not_nonempty_empty comparison.1.1

/-- At the anchor distance itself, an error budget of one does not keep the
positive scale away from zero. All synthetic radial residuals stay fixed. -/
theorem an_unresolved_anchor_allows_unbounded_coefficients_with_the_same_loss
    (bound : Real) :
    ∃ scale : Real, 0 < scale ∧ scale < 1 ∧
      |(data.rescaleDistance scale).distance 0 - data.distance 0| < 1 ∧
      (data.rescaleDistance scale).PositiveFiniteDistances Finset.univ ∧
      (data.rescaleDistance scale).fixedWeightLoss Finset.univ weight = 42 ∧
      bound < (data.rescaleDistance scale).coefficient := by
  let scale : Real := 7 / (|bound| + 8)
  have denominatorPositive : 0 < |bound| + 8 := by positivity
  have positive : 0 < scale := div_pos (by norm_num) denominatorPositive
  have small : scale < 1 := by
    dsimp [scale]
    apply (div_lt_one denominatorPositive).mpr
    linarith [abs_nonneg bound]
  refine ⟨scale, positive, small, ?_, ?_, ?_, ?_⟩
  · change |scale * 1 - 1| < 1
    rw [mul_one, abs_of_neg (sub_neg.mpr small)]
    linarith
  · exact NebularRadialData.positive_calibration_preserves_finite_positive_distances
      data scale positive Finset.univ the_selected_data_have_positive_distances
  · rw [NebularRadialData.reciprocal_distance_calibration_preserves_fixed_weight_loss
      data scale positive.ne']
    exact the_actual_residuals_and_weighted_loss_are_nonzero.2.2.2
  · change bound < 7 / scale
    have value : 7 / scale = |bound| + 8 := by
      dsimp [scale]
      field_simp
    rw [value]
    linarith [le_abs_self bound]

theorem a_small_anchor_error_admits_distinct_coefficients_with_the_same_loss :
    |(data.rescaleDistance (9 / 10)).distance 0 - data.distance 0| = 1 / 10 ∧
      |(data.rescaleDistance (11 / 10)).distance 0 - data.distance 0| = 1 / 10 ∧
      (data.rescaleDistance (9 / 10)).coefficient = 70 / 9 ∧
      (data.rescaleDistance (11 / 10)).coefficient = 70 / 11 ∧
      (data.rescaleDistance (9 / 10)).coefficient ≠
        (data.rescaleDistance (11 / 10)).coefficient ∧
      (data.rescaleDistance (9 / 10)).fixedWeightLoss Finset.univ weight = 42 ∧
      (data.rescaleDistance (11 / 10)).fixedWeightLoss Finset.univ weight = 42 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (solve | norm_num [NebularRadialData.rescaleDistance, data])
  all_goals
    rw [NebularRadialData.reciprocal_distance_calibration_preserves_fixed_weight_loss
      data _ (by norm_num)]
    exact the_actual_residuals_and_weighted_loss_are_nonzero.2.2.2

/-!
An idealized evidence record carries either an object and a radial readout, or
an absolute distance readout for object zero. Readout ranges and a residual
tolerance are specified here, not taken from Hubble's errors. The Bool records
whether the independent distance result has been obtained; it does not change
the data, candidate predictions, or availability of a readable record.
-/
namespace EvidenceComparison

open PhysicsLogic.Philosophy.Evidence

abbrev Record := (Fin 3 × Real) ⊕ Real

def evidence : ModelEvidenceContext Real Record Bool where
  accessible record _ := match record with
    | .inl observation => |observation.2| ≤ 100
    | .inr distance => 0 < distance ∧ distance ≤ 10
  obtains record anchorObtained := match record with
    | .inl observation => observation.2 = data.observedVelocity observation.1
    | .inr distance => anchorObtained = true ∧ distance = 1
  supportsModel record scale _ := 0 < scale ∧ match record with
    | .inl observation =>
        |observation.2 - data.solarReflex observation.1 -
          (data.rescaleDistance scale).coefficient *
            (data.rescaleDistance scale).distance observation.1| ≤ 3
    | .inr distance => (data.rescaleDistance scale).distance 0 = distance

set_option backward.isDefEq.respectTransparency false in
theorem every_positive_scale_supports_the_observed_radial_records
    (scale : Real) (positive : 0 < scale) (anchorObtained : Bool) (object : Fin 3) :
    evidence.SupportsModel (.inl (object, data.observedVelocity object)) scale anchorObtained := by
  refine ⟨?_, rfl, positive, ?_⟩
  · fin_cases object <;> norm_num [evidence, data]
  · change |(data.rescaleDistance scale).residual object| ≤ 3
    rw [NebularRadialData.reciprocal_distance_calibration_preserves_every_residual
      data scale positive.ne']
    fin_cases object
    · change |data.residual (0 : Fin 3)| ≤ (3 : Real)
      rw [the_actual_residuals_and_weighted_loss_are_nonzero.1]
      norm_num
    · change |data.residual (1 : Fin 3)| ≤ (3 : Real)
      rw [the_actual_residuals_and_weighted_loss_are_nonzero.2.1]
      norm_num
    · change |data.residual (2 : Fin 3)| ≤ (3 : Real)
      rw [the_actual_residuals_and_weighted_loss_are_nonzero.2.2.1]
      norm_num

theorem radial_records_underdetermine_the_two_positive_scales :
    evidence.EmpiricallyUnderdetermined 1 2 false := by
  apply (empirical_underdetermination_iff_explicit_obtained_support evidence 1 2 false).mpr
  refine ⟨by norm_num, ?_, ?_⟩
  · have first := every_positive_scale_supports_the_observed_radial_records 1 (by norm_num) false 0
    have second := every_positive_scale_supports_the_observed_radial_records 2 (by norm_num) false 0
    exact ⟨.inl (0, data.observedVelocity 0), first.1, first.2.1, first.2.2, second.2.2⟩
  · intro record _accessible obtained
    cases record with
    | inl observation =>
      have value : observation.2 = data.observedVelocity observation.1 := obtained
      rcases observation with ⟨object, velocity⟩
      dsimp at value
      subst velocity
      exact ⟨fun _ => (every_positive_scale_supports_the_observed_radial_records
          2 (by norm_num) false object).2.2,
        fun _ => (every_positive_scale_supports_the_observed_radial_records
          1 (by norm_num) false object).2.2⟩
    | inr distance => simp [evidence] at obtained

theorem an_accessible_unobtained_anchor_is_not_discriminating_evidence :
    evidence.accessible (.inr 1) false ∧ ¬evidence.obtains (.inr 1) false ∧
      evidence.supportsModel (.inr 1) 1 false ∧
      ¬evidence.supportsModel (.inr 1) 2 false ∧
      ¬evidence.Discriminates (.inr 1) 1 2 false := by
  norm_num [evidence, ModelEvidenceContext.Discriminates, ModelEvidenceContext.SupportsModel,
    NebularRadialData.rescaleDistance, data]

theorem the_obtained_distance_anchor_discriminates_the_same_models :
    evidence.Discriminates (.inr 1) 1 2 true := by
  left
  norm_num [evidence, ModelEvidenceContext.SupportsModel, NebularRadialData.rescaleDistance, data]

theorem the_library_excludes_underdetermination_after_the_anchor_is_obtained :
    ¬evidence.EmpiricallyUnderdetermined 1 2 true :=
  discriminating_evidence_excludes_empirical_underdetermination evidence (.inr 1) 1 2 true
    the_obtained_distance_anchor_discriminates_the_same_models

theorem changing_obtainment_preserves_support_and_access_relations :
    (∀ record, evidence.accessible record false ↔ evidence.accessible record true) ∧
      (∀ record scale, evidence.supportsModel record scale false ↔
        evidence.supportsModel record scale true) ∧
      (data.rescaleDistance 1).coefficient = 7 ∧
      (data.rescaleDistance 2).coefficient = 7 / 2 := by
  refine ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl, ?_, rfl⟩
  norm_num [NebularRadialData.rescaleDistance, data]

end EvidenceComparison

end PhysicsLogicConsumer.NebularCalibration

end
