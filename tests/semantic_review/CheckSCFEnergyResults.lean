import PhysicsLogic.Papers.KohnSham1965

open PhysicsLogic.Papers.KohnSham1965.Countermodels.OrbitalDiagnostics

example : NormalizedAt siteOne ∧ RayleighStationaryAt exactHamiltonian siteOne ∧
    ¬MinimizesAt exactHamiltonian siteOne := a_stationary_normalized_state_need_not_minimize_the_energy

example : ∀ charge : Fin 2 → Real, ∀ direction : Fin 2 → Real,
    HasDerivAt (fun parameter => hartreeEnergy (fun site => charge site + parameter * direction site))
      (∑ site, direction site * hartreePotential charge site) 0 :=
  the_finite_hartree_potential_is_the_actual_energy_derivative

example : ∀ charge : Fin 2 → Real, (hartreeHamiltonian charge).IsHermitian :=
  the_hartree_hamiltonian_is_hermitian

example : density leftHeavy = ![9 / 10, 1 / 10] ∧ density rightHeavy = ![1 / 10, 9 / 10] :=
  the_trial_charge_profiles_are_computed

example : MinimizesAt (hartreeHamiltonian (density leftHeavy)) rightHeavy ∧
    MinimizesAt (hartreeHamiltonian (density rightHeavy)) leftHeavy ∧
    MinimizesAt (hartreeHamiltonian (density equalPhase)) equalPhase := each_update_really_selects_a_ground_state

example : SelfConsistentAt equalPhase ∧ NormalizedAt equalPhase ∧
    ∀ candidate, NormalizedAt candidate → totalEnergy equalPhase ≤ totalEnergy candidate :=
  the_balanced_fixed_point_minimizes_the_actual_total_energy

example : ∀ charge : Fin 2 → Real,
    hartreeEnergy charge = (7 / 4) * (charge 0 + charge 1) ^ 2 + (5 / 4) * (charge 0 - charge 1) ^ 2 :=
  the_hartree_quadratic_form_separates_number_and_imbalance

example : ∀ charge : Fin 2 → Real, ∀ wave : Wave, ∀ eigenvalue : Real,
    NormalizedAt wave → EigenvectorAt (hartreeHamiltonian charge) wave eigenvalue →
      totalEnergy wave - (eigenvalue - hartreeEnergy charge) = hartreeEnergy (fun site => density wave site - charge site) :=
  a_frozen_density_eigenpair_has_an_exact_total_energy_defect

example : ∀ charge : Fin 2 → Real, ∀ wave : Wave, ∀ eigenvalue : Real,
    NormalizedAt wave → EigenvectorAt (hartreeHamiltonian charge) wave eigenvalue →
      (totalEnergy wave = eigenvalue - hartreeEnergy charge ↔ density wave = charge) :=
  the_hartree_energy_correction_is_exact_iff_the_input_density_is_reproduced

example : ∀ charge : Fin 2 → Real, ∀ wave : Wave, ∀ eigenvalue : Real,
    charge 0 + charge 1 = 1 → NormalizedAt wave → EigenvectorAt (hartreeHamiltonian charge) wave eigenvalue →
      totalEnergy wave - (eigenvalue - hartreeEnergy charge) = 5 * (density wave 0 - charge 0) ^ 2 :=
  fixed_number_energy_defect_is_five_times_the_site_density_residual_squared

example : ∀ charge : Fin 2 → Real, ∀ wave : Wave, ∀ eigenvalue tolerance : Real,
    charge 0 + charge 1 = 1 → NormalizedAt wave → EigenvectorAt (hartreeHamiltonian charge) wave eigenvalue →
    |density wave 0 - charge 0| ≤ tolerance →
      0 ≤ totalEnergy wave - (eigenvalue - hartreeEnergy charge) ∧
      totalEnergy wave - (eigenvalue - hartreeEnergy charge) ≤ 5 * tolerance ^ 2 :=
  a_density_residual_bound_controls_the_total_energy_defect

example : EigenvectorAt (hartreeHamiltonian (density leftHeavy)) rightHeavy (5 / 2) ∧
    (5 / 2 : Real) - hartreeEnergy (density leftHeavy) = -(1 / 20) ∧ totalEnergy rightHeavy = 63 / 20 ∧
    (5 / 2 : Real) - hartreeEnergy (density leftHeavy) ≠ totalEnergy rightHeavy :=
  the_nonselfconsistent_eigenvalue_cannot_be_used_in_the_total_energy_formula

example : SelfConsistentAt equalPhase ∧ totalEnergy equalPhase = (7 / 2 : Real) - hartreeEnergy (density equalPhase) ∧
    totalEnergy equalPhase ≠ (7 / 2 : Real) := the_selfconsistent_total_energy_removes_the_actual_hartree_double_count

example : (∀ step, NormalizedAt (iteration step)) ∧
    (∀ step, MinimizesAt (hartreeHamiltonian (density (iteration step))) (iteration (step + 1))) ∧
    (∀ step, totalEnergy (iteration (step + 1)) = totalEnergy (iteration step)) ∧
    (∀ step, |density (iteration (step + 1)) 0 - density (iteration step) 0| = 4 / 5) ∧
    (∀ step, totalEnergy (iteration step) - totalEnergy equalPhase = 7 / 5) ∧
    ∀ limit : Real, ¬Filter.Tendsto (fun step => density (iteration step) 0) Filter.atTop (nhds limit) :=
  zero_energy_changes_do_not_certify_self_consistency

#print axioms the_hartree_quadratic_form_separates_number_and_imbalance
#print axioms a_frozen_density_eigenpair_has_an_exact_total_energy_defect
#print axioms the_hartree_energy_correction_is_exact_iff_the_input_density_is_reproduced
#print axioms fixed_number_energy_defect_is_five_times_the_site_density_residual_squared
#print axioms a_density_residual_bound_controls_the_total_energy_defect
#print axioms zero_energy_changes_do_not_certify_self_consistency
