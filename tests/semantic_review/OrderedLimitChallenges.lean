import PhysicsLogic.Papers.MerminWagner1966

/-!
Readback diagnostics for the ordered-limit paradigm. The normalized
two-orientation family is not a short-range Heisenberg model. Its purpose is
to distinguish an iterated limit from uniform control near zero field.
-/

set_option autoImplicit false

namespace OrderedLimitChallenges

open Filter Topology PhysicsLogic.Paradigm.OrderedLimits
open PhysicsLogic.Papers.MerminWagner1966.MagneticLimitControls

noncomputable section

theorem no_volume_cutoff_is_uniform_near_zero_field :
    ¬∃ delta > 0, ∃ cutoff : Nat, ∀ size, cutoff ≤ size ->
      ∀ field, 0 < field -> field < delta ->
        |twoPhaseFamily.valueAt size field - 1| < (1 / 2 : Real) := by
  rintro ⟨delta, positive, cutoff, uniform⟩
  have small := (Metric.tendsto_nhds.mp
    (every_finite_two_phase_system_has_zero_field_limit_zero cutoff))
      (1 / 4) (by norm_num)
  have near : ∀ᶠ field in nhdsWithin (0 : Real) (Set.Ioi 0),
      0 < field ∧ field < delta := Ioo_mem_nhdsGT positive
  obtain ⟨field, near, smallValue⟩ :=
    (near.and small).exists
  have nearZero : |twoPhaseFamily.valueAt cutoff field| < (1 / 4 : Real) := by
    simpa only [Real.dist_eq, sub_zero] using smallValue
  have nearOne := uniform cutoff le_rfl field near.1 near.2
  have zeroUpper := (abs_lt.mp nearZero).2
  have oneLower := (abs_lt.mp nearOne).1
  linarith

/-- Altering the value at zero field does not alter the punctured approach. -/
def changedZeroField : ObservableLimitFamily Nat Real Real :=
  { twoPhaseFamily with valueAt := fun size field =>
      if field = 0 then 37 else twoPhaseFamily.valueAt size field }

theorem the_zero_field_value_is_not_the_positive_field_limit :
    (∀ size, changedZeroField.valueAt size 0 = 37) ∧
      changedZeroField.HasFirstThenSecondLimitAt 1 ∧
        changedZeroField.swap.HasFirstThenSecondLimitAt 0 := by
  have forward := the_actual_two_phase_family_has_distinct_iterated_magnetizations.1
  have reverse := the_actual_two_phase_family_has_distinct_iterated_magnetizations.2.1
  refine ⟨fun _ => by simp [changedZeroField], ?_, ?_⟩
  · apply twoPhaseFamily.eventual_reexpression_preserves_the_same_iterated_value
      changedZeroField.valueAt 1 ?_ forward
    filter_upwards [self_mem_nhdsWithin] with field positive
    change (0 : Real) < field at positive
    exact Eventually.of_forall (fun _ => by simp [changedZeroField, ne_of_gt positive])
  · apply twoPhaseFamily.swap.eventual_reexpression_preserves_the_same_iterated_value
      changedZeroField.swap.valueAt 0 ?_ reverse
    apply Eventually.of_forall
    intro size
    filter_upwards [self_mem_nhdsWithin] with field positive
    change (0 : Real) < field at positive
    simp [changedZeroField, ObservableLimitFamily.swap, ne_of_gt positive]

def emptyVolumeApproach : ObservableLimitFamily Nat Real Real :=
  { twoPhaseFamily with firstApproach := ⊥ }

theorem an_empty_approach_does_not_certify_a_magnetic_limit :
    (∀ size field, emptyVolumeApproach.valueAt size field =
      twoPhaseFamily.valueAt size field) ∧
      ¬∃ value, emptyVolumeApproach.HasFirstThenSecondLimitAt value := by
  refine ⟨fun _ _ => rfl, ?_⟩
  rintro ⟨value, realized⟩
  exact (emptyVolumeApproach.a_realized_order_requires_both_nontrivial_approaches
    value realized).1.ne rfl

end
end OrderedLimitChallenges

/-!
Finite spectral-coordinate diagnostics for original p. 1134. The Hamiltonian
is 24 sigma_x + h sigma_z. These are two selected finite Gibbs systems, not
a Heisenberg lattice or an additional Mermin-Wagner no-order calculation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace MerminSpectralBasisChallenges

open PhysicsLogic.Papers.MerminWagner1966

noncomputable section

def energy : Fin 2 → Real := ![25, -25]

def basis (field : Real) : Matrix (Fin 2) (Fin 2) Complex :=
  if field = 7 then !![4 / 5, -3 / 5; 3 / 5, 4 / 5]
  else !![3 / 5, -4 / 5; 4 / 5, 3 / 5]

def hamiltonian (field : Real) : Matrix (Fin 2) (Fin 2) Complex :=
  !![Complex.ofReal field, 24; 24, -Complex.ofReal field]

def partition : Real := Real.exp (-25) + Real.exp 25

def weight (i : Fin 2) : Real := Real.exp (-energy i) / partition

def readout : SourceOperatorReadout where
  hilbertDimension := 2
  latticeSites := ∅
  reciprocalWaveVectors := ∅
  spinAt := fun _ _ => 0
  spinFourierAt := fun _ _ => 0
  exchangeFourierAt := fun _ => 0
  orderingWaveVector := fun _ => []
  hamiltonianAt := fun _ => hamiltonian
  energyBasisAt := fun _ => basis
  energyAt := fun _ _ => energy
  partitionFunctionAt := fun _ _ => partition
  gibbsWeightAt := fun _ _ => weight
  thermalAverageAt := fun _ field observable =>
    ∑ i : Fin 2, Complex.ofReal (weight i) *
      (Matrix.conjTranspose (basis field) * observable * basis field) i i
  innerProductAt := fun _ field firstOperator secondOperator =>
    ∑ i : Fin 2, ∑ j : Fin 2,
      if energy i = energy j then 0 else
        star ((Matrix.conjTranspose (basis field) * firstOperator * basis field) i j) *
          (Matrix.conjTranspose (basis field) * secondOperator * basis field) i j *
            Complex.ofReal ((weight i - weight j) / (energy j - energy i))
  selectedCAt := fun _ _ => 0
  selectedAAt := fun _ _ => 0

def model : Model :=
  { assignedFiniteAndThermodynamicMagnetization with
    boltzmann := 1, temperature := 1, sourceOperatorsAt := fun _ => readout }

theorem both_selected_fields_have_complete_gibbs_states
    (field : Real) (selected : field = 7 ∨ field = -7) :
    SourceGibbsThermalStateAt model 1 .ferromagnetic field := by
  refine ⟨by norm_num [model], ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · change partition = ∑ i : Fin 2, Real.exp (-(1 / (1 * 1)) * energy i)
    norm_num [energy, partition, Fin.sum_univ_two]
  · exact add_pos (Real.exp_pos _) (Real.exp_pos _)
  · intro i
    simp [model, readout, weight]
  · change Matrix.conjTranspose (basis field) * basis field = 1
    rcases selected with rfl | rfl <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [model, readout, basis, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.one_apply, map_ofNat]
  · change basis field * Matrix.conjTranspose (basis field) = 1
    rcases selected with rfl | rfl <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [model, readout, basis, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.one_apply, map_ofNat]
  · intro i j
    change (Matrix.conjTranspose (basis field) * hamiltonian field * basis field) i j =
      if i = j then Complex.ofReal (energy i) else 0
    rcases selected with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      norm_num [SourceOperatorReadout.inEnergyBasis, model, readout, energy,
        basis, hamiltonian, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]
  · intro observable
    rfl

theorem complete_gibbs_states_do_not_force_different_fields_to_commute :
    SourceGibbsThermalStateAt model 1 .ferromagnetic 7 ∧
      SourceGibbsThermalStateAt model 1 .ferromagnetic (-7) ∧
      hamiltonian 7 * hamiltonian (-7) ≠ hamiltonian (-7) * hamiltonian 7 := by
  refine ⟨both_selected_fields_have_complete_gibbs_states 7 (Or.inl rfl),
    both_selected_fields_have_complete_gibbs_states (-7) (Or.inr rfl), ?_⟩
  intro commute
  have entry := congrFun (congrFun commute 0) 1
  norm_num [hamiltonian, Matrix.mul_apply, Fin.sum_univ_two] at entry

theorem energy_basis_coordinates_are_not_fixed_operator_entries :
    SourceGibbsThermalStateAt model 1 .ferromagnetic 7 ∧
      readout.inEnergyBasis .ferromagnetic 7 (hamiltonian 7) (0 : Fin 2) (1 : Fin 2) = 0 ∧
      hamiltonian 7 0 1 = 24 := by
  refine ⟨both_selected_fields_have_complete_gibbs_states 7 (Or.inl rfl), ?_, rfl⟩
  change (Matrix.conjTranspose (basis 7) * hamiltonian 7 * basis 7) (0 : Fin 2) 1 = 0
  norm_num [SourceOperatorReadout.inEnergyBasis, readout, basis, hamiltonian,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]

theorem ignoring_eigenvectors_changes_the_thermal_expectation :
    let observable : Matrix (Fin 2) (Fin 2) Complex := !![1, 0; 0, -1]
    SourceGibbsThermalStateAt model 1 .ferromagnetic 7 ∧
      readout.thermalAverageAt .ferromagnetic 7 observable =
        (7 / 25 : Complex) * Complex.ofReal (weight 0 - weight 1) ∧
      readout.thermalAverageAt .ferromagnetic 7 observable ≠
        ∑ i : Fin 2, Complex.ofReal (weight i) * observable i i := by
  dsimp only
  have lower : weight 0 < weight 1 := by
    apply (div_lt_div_iff_of_pos_right (add_pos (Real.exp_pos _) (Real.exp_pos _))).mpr
    apply Real.exp_lt_exp.mpr
    norm_num [energy]
  have average : readout.thermalAverageAt .ferromagnetic 7
      (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) Complex) =
      (7 / 25 : Complex) * Complex.ofReal (weight 0 - weight 1) := by
    change (∑ i : Fin 2, Complex.ofReal (weight i) *
      (Matrix.conjTranspose (basis 7) *
        (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) Complex) * basis 7) i i) = _
    norm_num [basis, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]
    ring
  refine ⟨both_selected_fields_have_complete_gibbs_states 7 (Or.inl rfl), average, ?_⟩
  rw [average]
  intro wrong
  have realPart := congrArg Complex.re wrong
  norm_num [Fin.sum_univ_two] at realPart
  linarith

theorem both_selected_fields_have_the_source_spectral_inner_product
    (field : Real) (selected : field = 7 ∨ field = -7) :
    SourceBogoliubovSpectralInnerProductAt model 1 .ferromagnetic field := by
  have weights := source_gibbs_weights_are_positive_and_normalized model 1 .ferromagnetic field
    (both_selected_fields_have_complete_gibbs_states field selected)
  change (∀ i : Fin 2, 0 < weight i) ∧ (∑ i : Fin 2, weight i) = 1 at weights
  have total : weight 0 + weight 1 = 1 := by simpa [Fin.sum_univ_two] using weights.2
  have lower : weight 0 < weight 1 := by
    apply (div_lt_div_iff_of_pos_right (add_pos (Real.exp_pos _) (Real.exp_pos _))).mpr
    apply Real.exp_lt_exp.mpr
    norm_num [energy]
  refine ⟨?_, fun _ _ => rfl⟩
  intro i j different
  change energy i ≠ energy j at different
  change 0 < (weight i - weight j) / (energy j - energy i) ∧
    (weight i - weight j) / (energy j - energy i) ≤
      (1 / (1 * 1)) / 2 * (weight i + weight j)
  fin_cases i <;> fin_cases j <;> simp only [energy] at different ⊢ <;>
    try contradiction
  all_goals
    norm_num
    constructor <;> linarith [weights.1 0, weights.1 1]

theorem the_hamiltonian_has_zero_source_spectral_seminorm :
    SourceGibbsThermalStateAt model 1 .ferromagnetic 7 ∧
      SourceBogoliubovSpectralInnerProductAt model 1 .ferromagnetic 7 ∧
      readout.innerProductAt .ferromagnetic 7 (hamiltonian 7) (hamiltonian 7) = 0 ∧
      hamiltonian 7 0 1 ≠ 0 := by
  refine ⟨both_selected_fields_have_complete_gibbs_states 7 (Or.inl rfl),
    both_selected_fields_have_the_source_spectral_inner_product 7 (Or.inl rfl), ?_, by norm_num [hamiltonian]⟩
  change (∑ i : Fin 2, ∑ j : Fin 2,
    if energy i = energy j then 0 else
      star ((Matrix.conjTranspose (basis 7) * hamiltonian 7 * basis 7) i j) *
        (Matrix.conjTranspose (basis 7) * hamiltonian 7 * basis 7) i j *
          Complex.ofReal ((weight i - weight j) / (energy j - energy i))) = 0
  norm_num [energy, basis, hamiltonian, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, map_ofNat]

end
end MerminSpectralBasisChallenges

/-!
Spin-observable diagnostics for original pp. 1134-1135. A nonunitary
similarity preserves the spin algebra but not the fixed Hilbert inner
product. These one-site matrix tests are not a Heisenberg no-order proof.
-/
namespace MerminSpinObservableChallenges

open PhysicsLogic.Papers.MerminWagner1966

noncomputable section

def physicalComponents : SpinComponent → Matrix (Fin 2) (Fin 2) Complex
  | .x => spinHalfX
  | .y => spinHalfY
  | .z => spinHalfZ
  | .raising => spinHalfX + Complex.I • spinHalfY
  | .lowering => spinHalfX - Complex.I • spinHalfY

/-- D S D^-1 with D=diag(2,1), in the original inner product. -/
def skewComponents : SpinComponent → Matrix (Fin 2) (Fin 2) Complex
  | .x => !![0, 1; 1 / 4, 0]
  | .y => !![0, -Complex.I; Complex.I / 4, 0]
  | .z => !![1 / 2, 0; 0, -1 / 2]
  | .raising => !![0, 2; 0, 0]
  | .lowering => !![0, 0; 1 / 2, 0]

def operators (components : SpinComponent → Matrix (Fin 2) (Fin 2) Complex) :
    SourceOperatorReadout where
  hilbertDimension := 2
  latticeSites := {[0, 0]}
  reciprocalWaveVectors := {[0, 0]}
  spinAt := fun _ => components
  spinFourierAt := fun _ _ => 0
  exchangeFourierAt := fun _ => 0
  orderingWaveVector := fun _ => [0, 0]
  hamiltonianAt := fun _ _ => 0
  energyBasisAt := fun _ _ => 1
  energyAt := fun _ _ _ => 0
  partitionFunctionAt := fun _ _ => 2
  gibbsWeightAt := fun _ _ _ => 1 / 2
  thermalAverageAt := fun _ _ observable => Matrix.trace observable / 2
  innerProductAt := fun _ _ _ _ => 0
  selectedCAt := fun _ _ => 0
  selectedAAt := fun _ _ => 0

def model (components : SpinComponent → Matrix (Fin 2) (Fin 2) Complex) : Model :=
  { assignedFiniteAndThermodynamicMagnetization with
    sourceOperatorsAt := fun _ => operators components }

theorem skew_components_retain_commutators_ladders_and_casimir :
    operatorCommutator (skewComponents .x) (skewComponents .y) = Complex.I • skewComponents .z ∧
      operatorCommutator (skewComponents .y) (skewComponents .z) = Complex.I • skewComponents .x ∧
      operatorCommutator (skewComponents .z) (skewComponents .x) = Complex.I • skewComponents .y ∧
      skewComponents .raising = skewComponents .x + Complex.I • skewComponents .y ∧
      skewComponents .lowering = skewComponents .x - Complex.I • skewComponents .y ∧
      skewComponents .x * skewComponents .x + skewComponents .y * skewComponents .y +
        skewComponents .z * skewComponents .z = (3 / 4 : Complex) • 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [skewComponents, operatorCommutator, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.I_mul_I, Matrix.one_apply, map_ofNat] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem the_skew_x_component_is_not_hermitian :
    Matrix.conjTranspose (skewComponents .x) ≠ skewComponents .x := by
  intro equal
  have entry := congrFun (congrFun equal 0) 1
  norm_num [skewComponents, Matrix.conjTranspose_apply, map_ofNat] at entry

theorem physical_spin_components_satisfy_the_source_contract :
    SourceFiniteSpinAlgebraAt (model physicalComponents) 1 := by
  intro site member
  dsimp [model, operators, assignedFiniteAndThermodynamicMagnetization]
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact spin_half_matrices_realize_noncommutative_physical_spin_algebra.1
  · exact spin_half_matrices_realize_noncommutative_physical_spin_algebra.2.1
  · exact spin_half_matrices_realize_noncommutative_physical_spin_algebra.2.2.1
  · exact spin_half_matrices_realize_noncommutative_physical_spin_algebra.2.2.2
  · intro other otherMember distinct
    have same : other = site := by
      have origin : site = [0, 0] := by simpa [model, operators] using member
      simpa [origin] using otherMember
    exact False.elim (distinct same)
  all_goals
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [physicalComponents, spinHalfX, spinHalfY, spinHalfZ, Complex.star_def, map_ofNat]

theorem zero_hamiltonian_gibbs_state_exists_for_any_components
    (components : SpinComponent → Matrix (Fin 2) (Fin 2) Complex) :
    SourceGibbsThermalStateAt (model components) 1 .ferromagnetic 0 := by
  dsimp [SourceGibbsThermalStateAt, model, operators,
    assignedFiniteAndThermodynamicMagnetization, SourceOperatorReadout.inEnergyBasis]
  norm_num [Fin.sum_univ_two, Matrix.one_mul, Matrix.mul_one, Matrix.trace, Matrix.diag]
  intro observable
  ring

theorem nonunitary_spin_algebra_is_rejected_despite_a_valid_gibbs_state :
    SourceFiniteBravaisBoxAt (model skewComponents) 1 ∧
      SourceGibbsThermalStateAt (model skewComponents) 1 .ferromagnetic 0 ∧
      SourceHeisenbergHamiltonianAt (model skewComponents) 1 .ferromagnetic 0 ∧
      ¬SourceFiniteSpinAlgebraAt (model skewComponents) 1 := by
  refine ⟨?_, zero_hamiltonian_gibbs_state_exists_for_any_components skewComponents, ?_, ?_⟩
  · norm_num [SourceFiniteBravaisBoxAt, FirstBrillouinZoneAt, model, operators,
      assignedFiniteAndThermodynamicMagnetization]
  · simp [SourceHeisenbergHamiltonianAt, model, operators, assignedFiniteAndThermodynamicMagnetization]
  · intro algebra
    exact the_skew_x_component_is_not_hermitian
      ((algebra [0, 0] (by simp [model, operators])).2.2.2.2.2.2.2.1).eq

theorem the_skew_x_component_has_a_nonreal_normalized_state_expectation :
    let state : Fin 2 → Complex := ![3 / 5, 4 * Complex.I / 5]
    (∑ i, Complex.normSq (state i)) = 1 ∧
      (∑ i, star (state i) * (∑ j, skewComponents .x i j * state j)) = 9 * Complex.I / 25 ∧
      (∑ i, star (state i) * (∑ j, skewComponents .x i j * state j)).im ≠ 0 ∧
      Matrix.conjTranspose (skewComponents .raising) ≠ skewComponents .lowering := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_two, Complex.normSq_apply]
  · norm_num [Fin.sum_univ_two, skewComponents, Complex.star_def, map_ofNat]
    ring
  · norm_num [Fin.sum_univ_two, skewComponents, Complex.star_def, Complex.mul_im, Complex.div_im, map_ofNat]
  · intro equal
    have entry := congrFun (congrFun equal 1) 0
    norm_num [skewComponents, Matrix.conjTranspose_apply, map_ofNat] at entry

end
end MerminSpinObservableChallenges
