import PhysicsLogic.Framework.SupersymmetricVacuumEnergy
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
Independent finite-Hilbert-space tests of the vacuum and pairing logic in
Witten 1981, pp. 515-516, and Witten 1982, pp. 255-258. All matrices, normalized
states, energy expectations, and finite traces are constructed here.

These finite models test public operator semantics, not a finite-volume
Yang-Mills Hilbert space or its continuum spectrum. No paper module or
production countermodel is imported. A nontrivial even observable is not
being identified with a relativistic scalar field.
-/

set_option autoImplicit false

namespace PhysicsLogicConsumer.Supersymmetry

open PhysicsLogic.Framework.SupersymmetricOperator

noncomputable section

abbrev Ket (dimension : Nat) := EuclideanSpace Complex (Fin dimension)

theorem hermitian_matrix_gives_a_symmetric_operator {dimension : Nat}
    (matrix : Matrix (Fin dimension) (Fin dimension) Complex)
    (hermitian : matrix.conjTranspose = matrix) : matrix.toEuclideanLin.IsSymmetric := by
  apply (LinearMap.eq_adjoint_iff matrix.toEuclideanLin matrix.toEuclideanLin).mp
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hermitian]

def chargeMatrix : Matrix (Fin 3) (Fin 3) Complex :=
  !![0, 0, 0; 0, 0, 2; 0, 2, 0]

def gradingMatrix : Matrix (Fin 3) (Fin 3) Complex :=
  !![1, 0, 0; 0, 1, 0; 0, 0, -1]

def threeState : GradedChargeData (Ket 3) where
  charge := chargeMatrix.toEuclideanLin
  grading := gradingMatrix.toEuclideanLin

def vacuum : Ket 3 := EuclideanSpace.single 0 1
def boson : Ket 3 := EuclideanSpace.single 1 1
def fermion : Ket 3 := EuclideanSpace.single 2 1

theorem the_three_state_operators_satisfy_the_actual_algebra : threeState.AlgebraAt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hermitian_matrix_gives_a_symmetric_operator
    ext first second
    fin_cases first <;> fin_cases second <;>
      norm_num [chargeMatrix, Matrix.conjTranspose_apply]
  · apply hermitian_matrix_gives_a_symmetric_operator
    ext first second
    fin_cases first <;> fin_cases second <;>
      norm_num [gradingMatrix, Matrix.conjTranspose_apply]
  · ext state index
    fin_cases index <;>
      simp [threeState, gradingMatrix, Module.End.mul_apply,
        Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_succ]
  · ext state index
    fin_cases index <;>
      simp [threeState, gradingMatrix, chargeMatrix, Module.End.mul_apply,
        Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_succ, mul_comm]

theorem all_three_basis_states_are_normalized :
    NormalizedAt vacuum ∧ NormalizedAt boson ∧ NormalizedAt fermion := by
  simp [NormalizedAt, vacuum, boson, fermion]

theorem the_independent_charge_has_an_actual_zero_mode_and_excited_pair :
    threeState.charge vacuum = 0 ∧ threeState.charge boson = (2 : Complex) • fermion ∧
      threeState.charge fermion = (2 : Complex) • boson := by
  refine ⟨?_, ?_, ?_⟩ <;> ext index <;> fin_cases index <;>
    simp [threeState, chargeMatrix, vacuum, boson, fermion,
      Matrix.toLpLin_apply, Fin.isValue]

theorem basis_parities_and_excitation_energy_are_computed :
    threeState.EvenAt vacuum ∧ threeState.EvenAt boson ∧ threeState.OddAt fermion ∧
      threeState.HasEnergyAt 4 boson ∧ threeState.HasEnergyAt 4 fermion := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    ext index <;> fin_cases index <;>
    simp [GradedChargeData.hamiltonian,
      threeState, chargeMatrix, gradingMatrix, vacuum, boson, fermion,
      Module.End.mul_apply, Matrix.toLpLin_apply, dotProduct,
      Fin.sum_univ_succ, Fin.isValue]
  all_goals norm_num

theorem library_derives_a_nonvacuous_normalizable_vacuum :
    threeState.energyData.NonvacuousUnbrokenChargeVacuumAt vacuum := by
  exact threeState.energyData.actual_normalized_kernel_realizes_nonvacuous_unbroken_vacuum
    (by norm_num [GradedChargeData.energyData])
    (fun _ => the_three_state_operators_satisfy_the_actual_algebra.1)
    vacuum all_three_basis_states_are_normalized.1
    (fun _ => the_independent_charge_has_an_actual_zero_mode_and_excited_pair.1)

theorem library_derives_a_nonvacuous_positive_energy_pair :
    threeState.NonvacuousPositivePairAt 4 boson :=
  threeState.actual_supersymmetry_algebra_derives_a_nonvacuous_positive_pair
    the_three_state_operators_satisfy_the_actual_algebra 4 (by norm_num) boson
    all_three_basis_states_are_normalized.2.1
    basis_parities_and_excitation_energy_are_computed.2.1
    basis_parities_and_excitation_energy_are_computed.2.2.2.1

theorem the_library_partner_is_the_independently_selected_fermion :
    threeState.partner 4 boson = fermion := by
  unfold GradedChargeData.partner
  rw [the_independent_charge_has_an_actual_zero_mode_and_excited_pair.2.1]
  norm_num [smul_smul]
  change (1 : Complex) • fermion = fermion
  exact one_smul _ _

theorem the_library_pairing_is_involutive_and_orthogonal :
    threeState.partner 4 (threeState.partner 4 boson) = boson ∧
      inner Complex boson (threeState.partner 4 boson) = 0 := by
  exact ⟨threeState.applying_the_normalized_positive_energy_partner_twice_recovers_the_state
      4 (by norm_num) boson basis_parities_and_excitation_energy_are_computed.2.2.2.1,
    library_derives_a_nonvacuous_positive_energy_pair.2.2.2.2.2.2.2.2.2.2⟩

theorem an_energy_origin_shift_does_not_preserve_the_supersymmetric_zero_energy_criterion :
    (inner Complex vacuum (threeState.energyData.shiftedHamiltonian (3 / 2) vacuum)).re = 3 / 2 ∧
      threeState.charge vacuum = 0 := by
  have energy := library_derives_a_nonvacuous_normalizable_vacuum.2.2.2.2.2.1
  rw [threeState.energyData.changing_the_energy_origin_changes_the_actual_expectation,
    energy, all_three_basis_states_are_normalized.1]
  norm_num
  exact the_independent_charge_has_an_actual_zero_mode_and_excited_pair.1

theorem invariant_vacuum_has_zero_anticommutator_expectation_for_every_operator
    (operator : Module.End Complex (Ket 3)) :
    inner Complex vacuum
      ((threeState.charge * operator + operator * threeState.charge) vacuum) = 0 :=
  threeState.energyData.an_annihilated_state_has_zero_charge_anticommutator_expectation
    (fun _ => the_three_state_operators_satisfy_the_actual_algebra.1)
    vacuum (fun _ => the_independent_charge_has_an_actual_zero_mode_and_excited_pair.1)
    () operator


def bosonicObservable : Module.End Complex (Ket 3) :=
  (!![2, 0, 0; 0, 5, 0; 0, 0, 5] : Matrix (Fin 3) (Fin 3) Complex).toEuclideanLin

theorem the_observable_is_symmetric_even_and_not_a_multiple_of_identity :
    bosonicObservable.IsSymmetric ∧
      bosonicObservable * threeState.grading = threeState.grading * bosonicObservable ∧
      ¬∃ value : Complex, bosonicObservable = value • LinearMap.id := by
  refine ⟨?_, ?_, ?_⟩
  · apply hermitian_matrix_gives_a_symmetric_operator
    ext first second
    fin_cases first <;> fin_cases second <;>
      simp [Matrix.conjTranspose_apply, Fin.isValue]
  · ext state index
    fin_cases index <;>
      simp [bosonicObservable, threeState, gradingMatrix, Module.End.mul_apply,
        Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_succ, mul_comm]
  · rintro ⟨value, scalar⟩
    have first := congrArg (fun operator : Module.End Complex (Ket 3) => (operator vacuum) 0) scalar
    have second := congrArg (fun operator : Module.End Complex (Ket 3) => (operator boson) 1) scalar
    simp [bosonicObservable, vacuum, boson, Matrix.toLpLin_apply, Fin.isValue] at first second
    rw [← first] at second
    norm_num at second

theorem nonzero_even_observables_and_excited_state_expectations_do_not_break_the_vacuum :
    (inner Complex vacuum (bosonicObservable vacuum)).re = 2 ∧
      (inner Complex boson
        ((threeState.charge * threeState.charge + threeState.charge * threeState.charge) boson)).re = 8 ∧
      threeState.energyData.HasSupersymmetricState := by
  refine ⟨?_, ?_, vacuum, all_three_basis_states_are_normalized.1,
    fun _ => the_independent_charge_has_an_actual_zero_mode_and_excited_pair.1⟩
  · have action : bosonicObservable vacuum = (2 : Complex) • vacuum := by
      ext index
      fin_cases index <;>
        simp [bosonicObservable, vacuum, Matrix.toLpLin_apply, Fin.isValue]
    rw [action, inner_smul_right, inner_self_eq_norm_sq_to_K,
      all_three_basis_states_are_normalized.1]
    norm_num
  · have eigen := basis_parities_and_excitation_energy_are_computed.2.2.2.1
    change threeState.charge (threeState.charge boson) = (4 : Complex) • boson at eigen
    change (inner Complex boson
      (threeState.charge (threeState.charge boson) +
        threeState.charge (threeState.charge boson))).re = 8
    rw [eigen, ← add_smul, inner_smul_right, inner_self_eq_norm_sq_to_K,
      all_three_basis_states_are_normalized.2.1]
    norm_num


def basisKet (index : Fin 3) : Ket 3 := EuclideanSpace.single index 1

def basisEnergy : Fin 3 -> Real :=
  fun index => threeState.energyData.energy (basisKet index)

def basisParity : Fin 3 -> Real :=
  fun index => (inner Complex (basisKet index) (threeState.grading (basisKet index))).re

theorem the_complete_basis_has_computed_energies_and_parities :
    basisEnergy = ![0, 4, 4] ∧ basisParity = ![1, 1, -1] := by
  have vacuumEnergy := library_derives_a_nonvacuous_normalizable_vacuum.2.2.2.2.2.1
  have bosonEnergy : threeState.energyData.energy boson = 4 := by
    rw [threeState.actual_eigenstate_has_its_energy_expectation
      4 boson basis_parities_and_excitation_energy_are_computed.2.2.2.1,
      all_three_basis_states_are_normalized.2.1]
    norm_num
  have fermionEnergy : threeState.energyData.energy fermion = 4 := by
    rw [threeState.actual_eigenstate_has_its_energy_expectation
      4 fermion basis_parities_and_excitation_energy_are_computed.2.2.2.2,
      all_three_basis_states_are_normalized.2.2]
    norm_num
  constructor
  · funext index
    fin_cases index
    · exact vacuumEnergy
    · exact bosonEnergy
    · exact fermionEnergy
  · funext index
    fin_cases index <;>
      simp [basisParity, basisKet, threeState, gradingMatrix,
        EuclideanSpace.inner_single_left, Matrix.toLpLin_apply, Fin.isValue]

def calculatedSupertrace (beta : Real) : Real :=
  ∑ index, basisParity index * Real.exp (-beta * basisEnergy index)

def calculatedHeatTrace (beta : Real) : Real :=
  ∑ index, Real.exp (-beta * basisEnergy index)

def calculatedThermalParity (beta : Real) : Real :=
  calculatedSupertrace beta / calculatedHeatTrace beta

theorem the_actual_finite_supertrace_is_constant_but_the_heat_trace_is_not (beta : Real) :
    calculatedSupertrace beta = 1 ∧
      calculatedHeatTrace beta = 1 + 2 * Real.exp (-beta * 4) := by
  obtain ⟨energies, parities⟩ := the_complete_basis_has_computed_energies_and_parities
  constructor
  · simp [calculatedSupertrace, energies, parities, Fin.sum_univ_succ]
  · simp [calculatedHeatTrace, energies, Fin.sum_univ_succ]
    ring

theorem independently_computed_thermal_parity_is_not_the_index :
    0 < Real.log 2 / 4 ∧ 0 < Real.log 2 / 2 ∧
      calculatedSupertrace (Real.log 2 / 4) = 1 ∧
      calculatedSupertrace (Real.log 2 / 2) = 1 ∧
      calculatedThermalParity (Real.log 2 / 4) = 1 / 2 ∧
      calculatedThermalParity (Real.log 2 / 2) = 2 / 3 := by
  have positive : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have first := the_actual_finite_supertrace_is_constant_but_the_heat_trace_is_not (Real.log 2 / 4)
  have second := the_actual_finite_supertrace_is_constant_but_the_heat_trace_is_not (Real.log 2 / 2)
  have firstExponent : -(Real.log 2 / 4) * 4 = -Real.log 2 := by ring
  have secondExponent : -(Real.log 2 / 2) * 4 = -(Real.log 2 + Real.log 2) := by ring
  refine ⟨by positivity, by positivity, first.1, second.1, ?_, ?_⟩
  · rw [calculatedThermalParity, first.1, first.2, firstExponent]
    norm_num [Real.exp_neg, Real.exp_log]
    change ((1 : Real) + 1)⁻¹ = 1 / 2
    norm_num
  · rw [calculatedThermalParity, second.1, second.2, secondExponent]
    norm_num [Real.exp_neg, Real.exp_add, Real.exp_log]


def positiveOnly : GradedChargeData (Ket 2) where
  charge := (!![0, 3; 3, 0] : Matrix (Fin 2) (Fin 2) Complex).toEuclideanLin
  grading := (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) Complex).toEuclideanLin

def balancedVacua : GradedChargeData (Ket 4) where
  charge := (!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 3; 0, 0, 3, 0] :
    Matrix (Fin 4) (Fin 4) Complex).toEuclideanLin
  grading := (!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] :
    Matrix (Fin 4) (Fin 4) Complex).toEuclideanLin

theorem the_positive_only_operators_satisfy_the_actual_algebra : positiveOnly.AlgebraAt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hermitian_matrix_gives_a_symmetric_operator
    ext first second
    fin_cases first <;> fin_cases second <;>
      simp [Matrix.conjTranspose_apply, Fin.isValue]
  · apply hermitian_matrix_gives_a_symmetric_operator
    ext first second
    fin_cases first <;> fin_cases second <;>
      simp [Matrix.conjTranspose_apply, Fin.isValue]
  · ext state index
    fin_cases index <;>
      simp [positiveOnly, Module.End.mul_apply, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_succ]
  · ext state index
    fin_cases index <;>
      simp [positiveOnly, Module.End.mul_apply, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_succ, mul_comm]

theorem the_balanced_operators_satisfy_the_actual_algebra : balancedVacua.AlgebraAt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hermitian_matrix_gives_a_symmetric_operator
    ext first second
    fin_cases first <;> fin_cases second <;>
      simp [Matrix.conjTranspose_apply, Fin.isValue]
  · apply hermitian_matrix_gives_a_symmetric_operator
    ext first second
    fin_cases first <;> fin_cases second <;>
      simp [Matrix.conjTranspose_apply, Fin.isValue]
  · ext state index
    fin_cases index <;>
      simp [balancedVacua, Module.End.mul_apply, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_succ]
  · ext state index
    fin_cases index <;>
      simp [balancedVacua, Module.End.mul_apply, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_succ, mul_comm]

theorem the_positive_only_hamiltonian_is_nine_times_identity :
    positiveOnly.hamiltonian = (9 : Complex) • LinearMap.id := by
  ext state index
  fin_cases index <;>
    simp [GradedChargeData.hamiltonian, positiveOnly, Module.End.mul_apply,
      Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_succ] <;> ring

theorem every_positive_only_normalized_state_has_energy_nine
    (state : Ket 2) (normalized : NormalizedAt state) :
    positiveOnly.energyData.energy state = 9 := by
  have eigen : positiveOnly.HasEnergyAt 9 state := by
    rw [GradedChargeData.HasEnergyAt, the_positive_only_hamiltonian_is_nine_times_identity]
    rfl
  rw [positiveOnly.actual_eigenstate_has_its_energy_expectation 9 state eigen, normalized]
  norm_num

theorem the_positive_only_system_has_no_normalizable_supersymmetric_state :
    ¬positiveOnly.energyData.HasSupersymmetricState := by
  rintro ⟨state, normalized, kernel⟩
  have zero :=
    (positiveOnly.energyData.zero_energy_iff_every_actual_charge_annihilates
      (by norm_num [GradedChargeData.energyData])
      (fun _ => the_positive_only_operators_satisfy_the_actual_algebra.1) state).mpr kernel
  rw [every_positive_only_normalized_state_has_energy_nine state normalized] at zero
  norm_num at zero

theorem the_positive_only_ground_energy_is_actually_attained :
    positiveOnly.energyData.AttainedGroundEnergyAt 9 := by
  let state : Ket 2 := EuclideanSpace.single 0 1
  have normalized : NormalizedAt state := by simp [state, NormalizedAt]
  refine ⟨state, ⟨normalized, ?_⟩,
    every_positive_only_normalized_state_has_energy_nine state normalized⟩
  intro candidate candidateNormalized
  rw [every_positive_only_normalized_state_has_energy_nine state normalized,
    every_positive_only_normalized_state_has_energy_nine candidate candidateNormalized]

theorem the_library_derives_positive_ground_energy_for_the_zero_index_broken_system :
    positiveOnly.energyData.AttainedGroundEnergyAt 9 ∧
      0 < positiveOnly.energyData.energy (EuclideanSpace.single 0 1) := by
  refine ⟨the_positive_only_ground_energy_is_actually_attained, ?_⟩
  rw [every_positive_only_normalized_state_has_energy_nine _ (by simp [NormalizedAt])]
  exact positiveOnly.energyData.absence_of_a_supersymmetric_state_gives_positive_attained_ground_energy
    (by norm_num [GradedChargeData.energyData])
    (fun _ => the_positive_only_operators_satisfy_the_actual_algebra.1) 9
    the_positive_only_ground_energy_is_actually_attained
    the_positive_only_system_has_no_normalizable_supersymmetric_state

theorem the_balanced_system_has_both_normalized_bosonic_and_fermionic_vacua :
    balancedVacua.energyData.NonvacuousUnbrokenChargeVacuumAt (EuclideanSpace.single 0 1) ∧
      balancedVacua.energyData.NonvacuousUnbrokenChargeVacuumAt (EuclideanSpace.single 1 1) ∧
      balancedVacua.EvenAt (EuclideanSpace.single 0 1) ∧
      balancedVacua.OddAt (EuclideanSpace.single 1 1) := by
  have vacuumAt (index : Fin 4)
      (kernel : balancedVacua.charge (EuclideanSpace.single index 1) = 0) :
      balancedVacua.energyData.NonvacuousUnbrokenChargeVacuumAt (EuclideanSpace.single index 1) :=
    balancedVacua.energyData.actual_normalized_kernel_realizes_nonvacuous_unbroken_vacuum
      (by norm_num [GradedChargeData.energyData])
      (fun _ => the_balanced_operators_satisfy_the_actual_algebra.1) _
      (by simp [NormalizedAt]) (fun _ => kernel)
  refine ⟨vacuumAt 0 ?_, vacuumAt 1 ?_, ?_, ?_⟩ <;>
    ext index <;> fin_cases index <;>
    simp [balancedVacua, Matrix.toLpLin_apply, Fin.isValue]

def finiteBasisSupertrace {dimension : Nat} (data : GradedChargeData (Ket dimension))
    (beta : Real) : Real :=
  ∑ index : Fin dimension,
    (inner Complex (EuclideanSpace.single index 1)
      (data.grading (EuclideanSpace.single index 1))).re *
        Real.exp (-beta * data.energyData.energy (EuclideanSpace.single index 1))

theorem the_balanced_basis_has_two_zero_levels_and_one_positive_pair (index : Fin 4) :
    balancedVacua.energyData.energy (EuclideanSpace.single index 1) = ![0, 0, 9, 9] index := by
  have eigen : balancedVacua.HasEnergyAt (![0, 0, 9, 9] index) (EuclideanSpace.single index 1) := by
    fin_cases index <;> ext coordinate <;> fin_cases coordinate <;>
      simp [GradedChargeData.hamiltonian, balancedVacua,
        Module.End.mul_apply, Matrix.toLpLin_apply, Fin.isValue,
        dotProduct, Fin.sum_univ_succ] <;> norm_num
  rw [balancedVacua.actual_eigenstate_has_its_energy_expectation _ _ eigen]
  simp

theorem the_two_distinct_systems_have_identical_zero_supertrace (beta : Real) :
    finiteBasisSupertrace positiveOnly beta = 0 ∧ finiteBasisSupertrace balancedVacua beta = 0 := by
  have positiveEnergy (index : Fin 2) :
      positiveOnly.energyData.energy (EuclideanSpace.single index 1) = 9 :=
    every_positive_only_normalized_state_has_energy_nine _ (by simp [NormalizedAt])
  constructor
  · unfold finiteBasisSupertrace
    simp only [positiveEnergy]
    simp [positiveOnly,
      EuclideanSpace.inner_single_left, Matrix.toLpLin_apply, Fin.sum_univ_succ, Fin.isValue]
  · unfold finiteBasisSupertrace
    simp only [the_balanced_basis_has_two_zero_levels_and_one_positive_pair]
    simp [balancedVacua, EuclideanSpace.inner_single_left, Matrix.toLpLin_apply,
      Fin.sum_univ_succ, Fin.isValue]

theorem a_zero_computed_index_does_not_decide_whether_a_normalizable_vacuum_exists
    (beta : Real) :
    finiteBasisSupertrace positiveOnly beta = 0 ∧
      finiteBasisSupertrace balancedVacua beta = 0 ∧
      ¬positiveOnly.energyData.HasSupersymmetricState ∧
      balancedVacua.energyData.HasSupersymmetricState ∧
      positiveOnly.energyData.AttainedGroundEnergyAt 9 := by
  have vacua := the_balanced_system_has_both_normalized_bosonic_and_fermionic_vacua
  exact ⟨(the_two_distinct_systems_have_identical_zero_supertrace beta).1,
    (the_two_distinct_systems_have_identical_zero_supertrace beta).2,
    the_positive_only_system_has_no_normalizable_supersymmetric_state,
    ⟨EuclideanSpace.single 0 1, vacua.1.2.2.1, vacua.1.2.2.2.1⟩,
    the_positive_only_ground_energy_is_actually_attained⟩

namespace ScalarDifferential

open PhysicsLogic.Framework.ScalarSupersymmetricZeroMode
open MeasureTheory

/-! Independent differential clients use hbar=2, a frequency-three Gaussian,
and wells at -2 and 2. They construct their own potentials and L2 tests, and
do not import a paper witness or identify the formal kernel with a regulated
trace or a self-adjoint Hamiltonian realization. -/

def gaussian : Data where
  planck := 2
  potential := fun position => 3 * position
  primitive := fun position => 3 * position ^ 2 / 2

def twoWell : Data where
  planck := 2
  potential := fun position => position ^ 2 - 4
  primitive := fun position => position ^ 3 / 3 - 4 * position

theorem the_two_client_primitives_differentiate_to_their_actual_potentials :
    gaussian.PrimitiveAt ∧ twoWell.PrimitiveAt := by
  constructor
  · refine ⟨by norm_num [gaussian], ?_⟩
    intro position
    convert ((hasDerivAt_id position).pow 2 |>.const_mul 3).div_const 2 using 1
    dsimp [gaussian]
    ring
  · refine ⟨by norm_num [twoWell], ?_⟩
    intro position
    convert ((hasDerivAt_id position).pow 3 |>.div_const 3).sub
      ((hasDerivAt_id position).const_mul 4) using 1
    dsimp [twoWell]
    ring

theorem the_gaussian_client_has_square_integrable_negative_profile :
    MemLp (gaussian.profile (-1)) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (show
    AEStronglyMeasurable (gaussian.profile (-1)) volume from by
      unfold Data.profile Data.exponent gaussian
      fun_prop)).mpr
  convert integrable_exp_neg_mul_sq (by norm_num : (0 : Real) < 3 / 2) using 1
  funext position
  simp only [Data.profile, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    pow_two, ← Real.exp_add]
  congr 1
  dsimp [Data.exponent, gaussian]
  ring

theorem the_gaussian_client_has_an_actual_normalizable_charge_zero_mode :
    gaussian.NormalizableZeroModeAt (-1) (gaussian.profile (-1)) :=
  gaussian.an_integrable_profile_is_an_actual_nonzero_normalizable_zero_mode
    the_two_client_primitives_differentiate_to_their_actual_potentials.1 (-1)
    the_gaussian_client_has_square_integrable_negative_profile

theorem the_gaussian_client_positive_profile_is_obstructed :
    gaussian.NonvacuousZeroModeObstructionAt 1 := by
  apply gaussian.a_nondecaying_positive_tail_excludes_normalizable_zero_modes
    the_two_client_primitives_differentiate_to_their_actual_potentials.1 1 0
  intro position _positive
  dsimp [Data.exponent, gaussian]
  ring_nf
  positivity

theorem the_gaussian_client_kernel_dimensions_and_index_are_computed :
    gaussian.zeroModeCount (-1) = 1 ∧ gaussian.zeroModeCount 1 = 0 ∧
      gaussian.gradedKernelIndex = 1 := by
  have negative := gaussian.an_integrable_profile_has_exactly_one_normalizable_zero_mode
    the_two_client_primitives_differentiate_to_their_actual_potentials.1 (-1)
    the_gaussian_client_has_square_integrable_negative_profile
  have positive := gaussian.an_obstruction_has_no_normalizable_zero_modes
    1 the_gaussian_client_positive_profile_is_obstructed
  exact ⟨negative, positive, by simp [Data.gradedKernelIndex, negative, positive]⟩

theorem the_distinct_two_well_client_has_actual_classical_zeros :
    twoWell.potential 2 = 0 ∧ twoWell.potential (-2) = 0 ∧ (2 : Real) ≠ -2 := by
  norm_num [twoWell]
  rfl

theorem the_two_well_positive_profile_is_not_square_integrable :
    twoWell.NonvacuousZeroModeObstructionAt 1 := by
  apply twoWell.a_nondecaying_positive_tail_excludes_normalizable_zero_modes
    the_two_client_primitives_differentiate_to_their_actual_potentials.2 1 4
  intro position beyond
  have bound := mul_nonneg (by nlinarith : 0 ≤ position ^ 2 - 12) (by linarith : 0 ≤ position)
  dsimp [Data.exponent, twoWell]
  ring_nf
  nlinarith

theorem the_two_well_negative_profile_is_not_square_integrable :
    twoWell.NonvacuousZeroModeObstructionAt (-1) := by
  apply twoWell.a_nondecaying_negative_tail_excludes_normalizable_zero_modes
    the_two_client_primitives_differentiate_to_their_actual_potentials.2 (-1) (-4)
  intro position beyond
  have bound := mul_nonpos_of_nonneg_of_nonpos
    (by nlinarith : 0 ≤ position ^ 2 - 12) (by linarith : position ≤ 0)
  dsimp [Data.exponent, twoWell]
  ring_nf
  change 0 ≤ position * (2 : Real) + position ^ 3 * ((-1 : Real) / 6)
  nlinarith

theorem the_two_well_actual_normalizable_kernels_are_zero :
    twoWell.zeroModeSpace (-1) = ⊥ ∧ twoWell.zeroModeSpace 1 = ⊥ ∧
      twoWell.gradedKernelIndex = 0 := by
  have negative := twoWell.an_obstruction_has_no_normalizable_zero_modes
    (-1) the_two_well_negative_profile_is_not_square_integrable
  have positive := twoWell.an_obstruction_has_no_normalizable_zero_modes
    1 the_two_well_positive_profile_is_not_square_integrable
  exact ⟨twoWell.an_obstruction_makes_the_actual_normalizable_kernel_zero
      (-1) the_two_well_negative_profile_is_not_square_integrable,
    twoWell.an_obstruction_makes_the_actual_normalizable_kernel_zero
      1 the_two_well_positive_profile_is_not_square_integrable,
    by simp [Data.gradedKernelIndex, negative, positive]⟩

theorem the_zero_mode_equation_remembers_the_clients_planck_constant :
    gaussian.profile (-1) 1 = (Real.exp (-(3 / 4 : Real)) : Complex) ∧
      HasDerivAt (gaussian.profile (-1))
        ((-(3 / 2 : Real) : Complex) * gaussian.profile (-1) 1) 1 := by
  constructor
  · have exponent : gaussian.exponent (-1) 1 = -(3 / 4 : Real) := by
      norm_num [Data.exponent, gaussian]
      ring_nf
      change ((-3 : Real) / 4 + 0 * (1 / 2)) = (-3 : Real) / 4
      norm_num
    rw [Data.profile, exponent]
  · have equation := gaussian.the_exponential_profile_solves_the_actual_zero_mode_equation
      the_two_client_primitives_differentiate_to_their_actual_potentials.1 (-1) 1
    convert equation using 1
    dsimp [gaussian]
    push_cast
    ring

theorem the_client_zero_mode_pair_is_annihilated_by_the_actual_charge :
    gaussian.supercharge (gaussian.profile (-1), 0) = 0 := by
  apply gaussian.two_actual_zero_mode_equations_annihilate_the_first_order_charge
    the_two_client_primitives_differentiate_to_their_actual_potentials.1
    _ _ the_gaussian_client_has_an_actual_normalizable_charge_zero_mode.1
  intro position
  simpa using hasDerivAt_const position (0 : Complex)

theorem the_actual_first_order_charge_remains_odd_for_both_clients
    (wave : (Real -> Complex) × (Real -> Complex)) :
    gaussian.supercharge (Data.grading wave) = -Data.grading (gaussian.supercharge wave) ∧
      twoWell.supercharge (Data.grading wave) = -Data.grading (twoWell.supercharge wave) :=
  ⟨gaussian.the_actual_first_order_charge_reverses_the_grading wave,
    twoWell.the_actual_first_order_charge_reverses_the_grading wave⟩

theorem a_nonzero_formal_solution_does_not_supply_a_physical_normalizable_state :
    twoWell.ZeroEquationAt 1 (twoWell.profile 1) ∧ twoWell.profile 1 0 = 1 ∧
      ¬MemLp (twoWell.profile 1) 2 volume ∧
        ¬∃ wave, twoWell.NormalizableZeroModeAt 1 wave := by
  have obstruction := the_two_well_positive_profile_is_not_square_integrable
  refine ⟨obstruction.2.1, obstruction.2.2.1, obstruction.2.2.2.1, ?_⟩
  rintro ⟨wave, equation, integrable, nonzero⟩
  exact nonzero (congrFun (obstruction.2.2.2.2 wave equation integrable) 0)

end ScalarDifferential

end

end PhysicsLogicConsumer.Supersymmetry
