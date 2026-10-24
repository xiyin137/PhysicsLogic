import PhysicsLogicConsumer.NebularCalibration

set_option autoImplicit false
noncomputable section
open PhysicsLogic.Framework
open PhysicsLogicConsumer.NebularCalibration

example (model : NebularRadialData (Fin 3))
    (sample : Finset (Fin 3)) (scale : Real)
    (comparison : model.NonvacuousScaleComparisonAt sample scale) :
    ∃ object ∈ sample, 0 < model.distance object ∧
      0 < (model.rescaleDistance scale).distance object ∧
      (model.rescaleDistance scale).residual object = model.residual object :=
  model.nonvacuous_scale_comparison_exhibits_an_actual_object sample scale comparison

example : (data.rescaleDistance 2).coefficient = 7 / 2 ∧
    (data.rescaleDistance 2).coefficient ≠ data.coefficient ∧
    (data.rescaleDistance 2).fixedWeightLoss Finset.univ weight = 42 :=
  the_library_preserves_the_loss_with_a_changed_coefficient

example : ({data with observedVelocity := fun object => data.observedVelocity object - 1} :
      NebularRadialData (Fin 3)).residual 0 = 1 ∧
    ({data with observedVelocity := fun object => data.observedVelocity object - 1} :
      NebularRadialData (Fin 3)).residual 0 ≠ data.residual 0 :=
  shifting_only_observed_velocities_changes_the_actual_residual

example : ({data with distance := fun object => 2 * data.distance object} :
      NebularRadialData (Fin 3)).residual 0 = -5 ∧
    ({data with distance := fun object => 2 * data.distance object} :
      NebularRadialData (Fin 3)).residual 0 ≠ data.residual 0 :=
  scaling_only_distances_changes_the_actual_residual

example : ¬(data.rescaleDistance 0).PositiveFiniteDistances Finset.univ ∧
    (data.rescaleDistance 0).residual 0 = 9 ∧ (data.rescaleDistance 0).residual 0 ≠ data.residual 0 :=
  zero_scale_loses_positive_distances_and_the_residual_identity

example : (∀ object, (data.rescaleDistance (-1)).residual object = data.residual object) ∧
    ¬(data.rescaleDistance (-1)).PositiveFiniteDistances Finset.univ :=
  negative_scale_preserves_algebra_but_not_positive_distances

example : ¬data.NonvacuousScaleComparisonAt ∅ 2 := an_empty_sample_cannot_supply_the_nonvacuous_comparison

example : ∀ (bound : Real),
    ∃ scale : Real, 0 < scale ∧ scale < 1 ∧
      |(data.rescaleDistance scale).distance 0 - data.distance 0| < 1 ∧
      (data.rescaleDistance scale).PositiveFiniteDistances Finset.univ ∧
      (data.rescaleDistance scale).fixedWeightLoss Finset.univ weight = 42 ∧
      bound < (data.rescaleDistance scale).coefficient :=
  an_unresolved_anchor_allows_unbounded_coefficients_with_the_same_loss

example : |(data.rescaleDistance (9 / 10)).distance 0 - data.distance 0| = 1 / 10 ∧
    |(data.rescaleDistance (11 / 10)).distance 0 - data.distance 0| = 1 / 10 ∧
    (data.rescaleDistance (9 / 10)).coefficient = 70 / 9 ∧
    (data.rescaleDistance (11 / 10)).coefficient = 70 / 11 ∧
    (data.rescaleDistance (9 / 10)).coefficient ≠ (data.rescaleDistance (11 / 10)).coefficient ∧
    (data.rescaleDistance (9 / 10)).fixedWeightLoss Finset.univ weight = 42 ∧
    (data.rescaleDistance (11 / 10)).fixedWeightLoss Finset.univ weight = 42 :=
  a_small_anchor_error_admits_distinct_coefficients_with_the_same_loss

#print axioms an_unresolved_anchor_allows_unbounded_coefficients_with_the_same_loss
#print axioms a_small_anchor_error_admits_distinct_coefficients_with_the_same_loss
