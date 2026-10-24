import PhysicsLogic.Framework.DensityFunctional

open PhysicsLogic.Framework

variable {P S D : Type}

example : ∀ (model candidate : GroundDensityModel P S D) (number : Nat),
    model.toAdmissibleDensityCompletenessContext.CompleteAt candidate number ↔
    (∃ density, model.admissibleDensityAt density number) ∧
      candidate.potential = model.potential ∧ candidate.particleNumber = number ∧
      ∀ density, model.admissibleDensityAt density number →
        candidate.admissibleDensityAt density number ∧
        candidate.externalPotentialEnergy candidate.potential density + candidate.universalInternalEnergy density =
          model.externalPotentialEnergy model.potential density + model.universalInternalEnergy density :=
  GroundDensityModel.density_completeness_iff_domain_coverage_and_energy_agreement

example : ∀ (model : GroundDensityModel P S D) (number : Nat),
    model.toAdmissibleDensityCompletenessContext.CompleteAt model number ↔
    (∃ density, model.admissibleDensityAt density number) ∧ model.particleNumber = number :=
  GroundDensityModel.self_density_completeness_iff_inhabited_selected_domain

#print axioms GroundDensityModel.density_completeness_iff_domain_coverage_and_energy_agreement
#print axioms GroundDensityModel.self_density_completeness_iff_inhabited_selected_domain
