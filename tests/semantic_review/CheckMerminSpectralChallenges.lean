import OrderedLimitChallenges

open PhysicsLogic.Papers.MerminWagner1966 MerminSpectralBasisChallenges

example : SourceGibbsThermalStateAt model 1 .ferromagnetic 7 ∧
    SourceGibbsThermalStateAt model 1 .ferromagnetic (-7) ∧
    hamiltonian 7 * hamiltonian (-7) ≠ hamiltonian (-7) * hamiltonian 7 :=
  complete_gibbs_states_do_not_force_different_fields_to_commute

example : SourceGibbsThermalStateAt model 1 .ferromagnetic 7 ∧
    readout.inEnergyBasis .ferromagnetic 7 (hamiltonian 7) (0 : Fin 2) (1 : Fin 2) = 0 ∧
    hamiltonian 7 0 1 = 24 := energy_basis_coordinates_are_not_fixed_operator_entries

example :
    let observable : Matrix (Fin 2) (Fin 2) Complex := !![1, 0; 0, -1]
    SourceGibbsThermalStateAt model 1 .ferromagnetic 7 ∧
      readout.thermalAverageAt .ferromagnetic 7 observable =
        (7 / 25 : Complex) * Complex.ofReal (weight 0 - weight 1) ∧
      readout.thermalAverageAt .ferromagnetic 7 observable ≠
        ∑ i : Fin 2, Complex.ofReal (weight i) * observable i i :=
  ignoring_eigenvectors_changes_the_thermal_expectation

example : SourceGibbsThermalStateAt model 1 .ferromagnetic 7 ∧
    SourceBogoliubovSpectralInnerProductAt model 1 .ferromagnetic 7 ∧
    readout.innerProductAt .ferromagnetic 7 (hamiltonian 7) (hamiltonian 7) = 0 ∧
    hamiltonian 7 0 1 ≠ 0 := the_hamiltonian_has_zero_source_spectral_seminorm

#print axioms complete_gibbs_states_do_not_force_different_fields_to_commute
#print axioms energy_basis_coordinates_are_not_fixed_operator_entries
#print axioms ignoring_eigenvectors_changes_the_thermal_expectation
#print axioms the_hamiltonian_has_zero_source_spectral_seminorm
