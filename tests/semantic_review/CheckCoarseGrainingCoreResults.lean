import PhysicsLogic.Framework.CoarseGrainedScaling

set_option autoImplicit false
noncomputable section

open MeasureTheory PhysicsLogic.Framework.StatisticalCoarseGraining

universe u v
variable {Micro : Type u} {Retained : Type v}
  [MeasurableSpace Micro] [MeasurableSpace Retained]

example (data : Data Micro Retained) (observable : Retained -> Real) :
    data.NonvacuousRetainedPredictionAt observable ↔
      IsProbabilityMeasure data.microscopicLaw ∧ Measurable data.retain ∧ Measurable observable :=
  data.nonvacuous_retained_predictions_iff_normalized_measurable_projection observable

example (data : Data Micro Retained) (microscopic : Micro -> Real) (left right : Micro)
    (leftNonNull : data.microscopicLaw {left} ≠ 0) (rightNonNull : data.microscopicLaw {right} ≠ 0)
    (sameRetainedState : data.retain left = data.retain right)
    (differentValues : microscopic left ≠ microscopic right) :
    ¬∃ observable : Retained -> Real,
      microscopic =ᵐ[data.microscopicLaw] observable ∘ data.retain :=
  data.non_null_fiber_values_obstruct_almost_sure_observable_reconstruction
    microscopic left right leftNonNull rightNonNull sameRetainedState differentValues

#print axioms PhysicsLogic.Framework.StatisticalCoarseGraining.Data.nonvacuous_retained_predictions_iff_normalized_measurable_projection
#print axioms PhysicsLogic.Framework.StatisticalCoarseGraining.Data.non_null_fiber_values_obstruct_almost_sure_observable_reconstruction
