import PhysicsLogic.Papers.Bell1964

set_option autoImplicit false
noncomputable section
open PhysicsLogic.Papers.Bell1964
open PhysicsLogic.Papers.Bell1964.BellFramework

universe u v w x y
variable {S : Type u} {H : Type v} {M : Type w} {V : Type x} {E : Type y}

-- Read locality as equations on actual response functions, not a principle flag.
example (framework : BellFramework S H M V E) (model : M) :
    framework.DeterministicSupplementReproducesQuantumCorrelations model =
      (framework.hiddenStateDistributionIsNormalized model ∧
        framework.correlationIsAverageOfBipartiteResponses
          (framework.bipartiteResponses model) (framework.modelCorrelation model) ∧
        framework.ReproducesQuantumCorrelation model) := rfl

example : ∀ (framework : BellFramework S H M V E) (model : M),
    framework.DeterministicSupplementReproducesQuantumCorrelations model ↔
      framework.ResponsesAreDichotomic model ∧
        framework.hiddenStateDistributionIsNormalized model ∧
        framework.correlationIsAverageOfBipartiteResponses
          (framework.bipartiteResponses model) (framework.modelCorrelation model) ∧
        framework.ReproducesQuantumCorrelation model :=
  deterministic_correlation_supplement_iff_source_conditions

example (framework : BellFramework S H M V E) (model : M) :
    ¬((∃ a b c h, (framework.bipartiteResponses model).left a b h ≠
        (framework.bipartiteResponses model).left a c h) ∨
      (∃ a b c h, (framework.bipartiteResponses model).right a c h ≠
        (framework.bipartiteResponses model).right b c h)) ↔
    ∃ left : S → H → Outcome, ∃ right : S → H → Outcome,
      ∀ a b h, (framework.bipartiteResponses model).left a b h = left a h ∧
        (framework.bipartiteResponses model).right a b h = right b h := by
  change ¬framework.DistantSettingInfluencesRemoteOutcome model ↔ _
  rw [framework.no_distant_setting_influence_iff_local_response_dependence model]
  constructor
  · rintro ⟨responses, equalities⟩
    exact ⟨responses.left, responses.right, equalities⟩
  · rintro ⟨left, right, equalities⟩
    exact ⟨⟨left, right⟩, equalities⟩

example : ∀ (framework : BellFramework S H M V E),
    framework.FactorizedBipartiteAverageGivesLocalCorrelation →
    ∀ model, framework.DeterministicSupplementReproducesQuantumCorrelations model →
      ¬framework.DistantSettingInfluencesRemoteOutcome model →
      framework.IsLocalHiddenVariableModel model :=
  deterministic_supplement_without_distant_influence_is_local

example : ∀ (framework : BellFramework S H M V E),
    ¬framework.HasExactLocalRepresentation →
    framework.FactorizedBipartiteAverageGivesLocalCorrelation →
    ∀ model, framework.DeterministicSupplementReproducesQuantumCorrelations model →
      framework.DistantSettingInfluencesRemoteOutcome model :=
  reproducing_completion_requires_distant_influence

-- The extra physical bridges are still required; response dependence is not a speed or frame law.
example : ∀ (framework : BellFramework S H M V E),
    ¬framework.HasExactLocalRepresentation →
    framework.FactorizedBipartiteAverageGivesLocalCorrelation →
    ∀ separated : Prop, separated → framework.SeparatedInfluenceIsInstantaneous separated →
    ∀ model, framework.DeterministicSupplementReproducesQuantumCorrelations model →
      framework.InfluenceIsInstantaneous model :=
  reproducing_completion_requires_instantaneous_influence

example : ∀ (framework : BellFramework S H M V E),
    ¬framework.HasExactLocalRepresentation →
    framework.FactorizedBipartiteAverageGivesLocalCorrelation →
    ∀ separated : Prop, separated → framework.SeparatedInfluenceIsInstantaneous separated →
      framework.LorentzInvariantInfluencePreservesCausalDirection →
    ∀ model, framework.DeterministicSupplementReproducesQuantumCorrelations model →
      ¬framework.lorentzInvariant model :=
  reproducing_completion_is_not_lorentz_invariant

#print axioms no_distant_setting_influence_iff_local_response_dependence
#print axioms deterministic_correlation_supplement_iff_source_conditions
#print axioms reproducing_completion_requires_distant_influence
#print axioms reproducing_completion_is_not_lorentz_invariant
