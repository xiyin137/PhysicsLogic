import PhysicsLogicConsumer.NebularCalibration

open PhysicsLogicConsumer.NebularCalibration
open PhysicsLogicConsumer.NebularCalibration.EvidenceComparison

example : ∀ scale : Real, 0 < scale → ∀ (obtained : Bool) (object : Fin 3),
    evidence.SupportsModel (.inl (object, data.observedVelocity object)) scale obtained :=
  every_positive_scale_supports_the_observed_radial_records
example : evidence.EmpiricallyUnderdetermined 1 2 false :=
  radial_records_underdetermine_the_two_positive_scales
example : evidence.accessible (.inr 1) false ∧ ¬evidence.obtains (.inr 1) false ∧
    evidence.supportsModel (.inr 1) 1 false ∧ ¬evidence.supportsModel (.inr 1) 2 false ∧
    ¬evidence.Discriminates (.inr 1) 1 2 false :=
  an_accessible_unobtained_anchor_is_not_discriminating_evidence
example : evidence.Discriminates (.inr 1) 1 2 true :=
  the_obtained_distance_anchor_discriminates_the_same_models
example : ¬evidence.EmpiricallyUnderdetermined 1 2 true :=
  the_library_excludes_underdetermination_after_the_anchor_is_obtained
example : (∀ record, evidence.accessible record false ↔ evidence.accessible record true) ∧
    (∀ record scale, evidence.supportsModel record scale false ↔ evidence.supportsModel record scale true) ∧
    (data.rescaleDistance 1).coefficient = 7 ∧ (data.rescaleDistance 2).coefficient = 7 / 2 :=
  changing_obtainment_preserves_support_and_access_relations

#print axioms radial_records_underdetermine_the_two_positive_scales
#print axioms the_library_excludes_underdetermination_after_the_anchor_is_obtained
