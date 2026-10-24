import PhysicsLogicConsumer.CondensedMatter.DensityVariational

/- Independent specification and result signatures, not human approval. -/
set_option autoImplicit false

open PhysicsLogic.Framework
open PhysicsLogicConsumer.CondensedMatter.DensityVariational
open scoped BigOperators

example : context.selectedModel.NonvacuousGroundDensityVariationalAt :=
  the_library_retains_a_nonvacuous_density_minimum

example : ∀ (wave : Wave) (number : Nat),
    (context.modelAt wave () number).NonvacuousGroundDensityVariationalAt ↔
      number = 1 ∧ mass wave = 1 ∧ kineticMatrix.mulVec wave = 0 ∧
        ((∀ site, 0 ≤ density wave site) ∧ (∑ site, density wave site) = 1) ∧
          constrainedKinetic (density wave) = kineticEnergy uniformWave ∧
            ∀ candidate : Density,
              ((∀ site, 0 ≤ candidate site) ∧ (∑ site, candidate site) = 1) →
                constrainedKinetic (density wave) ≤ constrainedKinetic candidate :=
  the_density_minimum_has_an_explicit_fixed_number_readback

example : NormalizedAt phaseChangedWave ∧ density phaseChangedWave = uniformDensity ∧
    constrainedKinetic uniformDensity = 0 ∧ kineticEnergy phaseChangedWave = 8 / 3 :=
  the_same_density_does_not_assign_the_constrained_value_to_every_wave

example : ∀ (wave : Wave), NormalizedAt wave →
    (kineticMatrix.mulVec wave = 0 ↔ GlobalPhaseEquivalent uniformWave wave) :=
  normalized_ground_vectors_are_exactly_one_global_phase_orbit

example : NormalizedAt uniformWave ∧ NormalizedAt globallyNegatedWave ∧
    kineticMatrix.mulVec uniformWave = 0 ∧ kineticMatrix.mulVec globallyNegatedWave = 0 ∧
      uniformWave ≠ globallyNegatedWave ∧ density globallyNegatedWave = density uniformWave ∧
        GlobalPhaseEquivalent uniformWave globallyNegatedWave ∧
          kineticEnergy globallyNegatedWave = kineticEnergy uniformWave ∧
            ¬kineticEnergy uniformWave < kineticEnergy globallyNegatedWave :=
  global_phase_freedom_refutes_literal_ground_wave_uniqueness

example : constrainedKinetic ![4, 0, 0] < constrainedKinetic uniformDensity ∧
    ¬AdmissibleAt ![4, 0, 0] :=
  a_lower_value_outside_the_particle_number_domain_does_not_refute_the_minimum

example : AdmissibleAt localizedDensity ∧ NormalizedAt localizedWave ∧
    density localizedWave = localizedDensity ∧
      ¬∃ (potential : Fin 3 → Real) (energy : Real) (wave : Wave),
        density wave = localizedDensity ∧ LocalPotentialEigenstateAt potential energy wave :=
  an_actual_normalized_density_has_no_local_potential_eigenstate

example : AdmissibleAt uniformDensity ∧ NormalizedAt uniformWave ∧ density uniformWave = uniformDensity ∧
    LocalPotentialEigenstateAt (fun _ => 0) 0 uniformWave :=
  the_uniform_density_has_an_actual_local_potential_eigenstate

example (potential : Fin 3 → Real) (energy : Real) (wave : Wave) :
    LocalPotentialEigenstateAt potential energy wave ↔
      ∀ site, (∑ other, kineticMatrix site other * wave other) +
          (potential site : Complex) * wave site = (energy : Complex) * wave site := Iff.rfl

example (charge : Density) :
    AdmissibleAt charge ↔ (∀ site, 0 ≤ charge site) ∧ (∑ site, charge site) = 1 := Iff.rfl

example (wave : Wave) (site : Fin 3) : density wave site = Complex.normSq (wave site) := rfl

example (wave : Wave) :
    kineticEnergy wave = (∑ site, star (wave site) * ∑ other, kineticMatrix site other * wave other).re := rfl
