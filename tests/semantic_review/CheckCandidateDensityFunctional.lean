import PhysicsLogicConsumer.CondensedMatter.DensityVariational

open PhysicsLogic.Framework
open PhysicsLogicConsumer.CondensedMatter.DensityVariational

example : ∀ coupling : Real, 0 ≤ coupling →
    (penalizedDensityModel coupling).NonvacuousGroundDensityVariationalAt :=
  a_nonnegative_penalty_preserves_the_actual_ground_density_minimum

example : ∀ coupling : Real,
    AdmissibleAt ![1 / 2, 1 / 4, 1 / 4] ∧
    (∀ site : Fin 3, 0 < (![1 / 2, 1 / 4, 1 / 4] : Density) site) ∧
    NormalizedAt (positiveWave ![1 / 2, 1 / 4, 1 / 4]) ∧
    density (positiveWave ![1 / 2, 1 / 4, 1 / 4]) = ![1 / 2, 1 / 4, 1 / 4] ∧
    (penalizedDensityModel coupling).TotalEnergy () ![1 / 2, 1 / 4, 1 / 4] =
      context.selectedModel.TotalEnergy () ![1 / 2, 1 / 4, 1 / 4] + coupling / 36 :=
  a_strictly_positive_density_realizes_the_functional_error

example : ∀ coupling : Real,
    context.selectedModel.toAdmissibleDensityCompletenessContext.CompleteAt
      (penalizedDensityModel coupling) 1 ↔ coupling = 0 :=
  candidate_functional_completeness_iff_zero_penalty

example : ∀ coupling : Real,
    (penalizedDensityModel coupling).toAdmissibleDensityCompletenessContext.CompleteAt
      (penalizedDensityModel coupling) 1 :=
  self_completeness_holds_for_every_functional_penalty

example : ∀ coupling : Real, coupling ≠ 0 →
    ¬context.EstablishedGroundDensityVariationalAt (penalizedDensityModel coupling) :=
  the_selected_route_rejects_a_nonzero_functional_penalty

example : ∀ coupling : Real, 0 < coupling →
    context.selectedModel.NonvacuousGroundDensityVariationalAt ∧
    (penalizedDensityModel coupling).NonvacuousGroundDensityVariationalAt ∧
    (penalizedDensityModel coupling).density = context.selectedModel.density ∧
    (penalizedDensityModel coupling).toAdmissibleDensityCompletenessContext.CompleteAt
      (penalizedDensityModel coupling) 1 ∧
    context.selectedModel.toAdmissibleDensityCompletenessContext.IncompleteAt
      (penalizedDensityModel coupling) 1 :=
  an_exact_ground_minimum_and_self_coverage_do_not_certify_the_functional

#print axioms a_nonnegative_penalty_preserves_the_actual_ground_density_minimum
#print axioms a_strictly_positive_density_realizes_the_functional_error
#print axioms candidate_functional_completeness_iff_zero_penalty
#print axioms self_completeness_holds_for_every_functional_penalty
#print axioms the_selected_route_rejects_a_nonzero_functional_penalty
#print axioms an_exact_ground_minimum_and_self_coverage_do_not_certify_the_functional
