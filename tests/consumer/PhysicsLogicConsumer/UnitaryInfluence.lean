import PhysicsLogic.Framework.SpectralGapClustering
import Mathlib.Tactic

/-!
An independent pair of qubits with H = |11><11|. Initially the first qubit is
in |0> and the second in |+>. A first-site bit flip changes the later second-
site Y expectation under the same Hamiltonian. This finite diagnostic tests
operational influence, not an infinite-lattice Lieb-Robinson estimate or
relativistic spacelike separation. Time is in inverse interaction-energy units.
The two sites are assigned unit separation when comparing a candidate front.
Readouts are vector-state expectations, not guaranteed individual outcomes or
a claim of detectability with a fixed experimental sample budget.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace PhysicsLogicConsumer.UnitaryInfluence

open PhysicsLogic.Framework.QuantumCommutator
open PhysicsLogic.Framework.QuantumGroundSector
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

abbrev Qubit := Fin 2
abbrev Basis := Qubit × Qubit
abbrev StateSpace := EuclideanSpace Complex Basis
abbrev Op := StateSpace →L[Complex] StateSpace
abbrev toOp := Matrix.toEuclideanCLM (n := Basis) (𝕜 := Complex)

def flipMatrix : Matrix Qubit Qubit Complex := !![0, 1; 1, 0]
def yMatrix : Matrix Qubit Qubit Complex := !![0, -Complex.I; Complex.I, 0]
def operationMatrix : Matrix Basis Basis Complex := flipMatrix ⊗ₖ 1
def readoutMatrix : Matrix Basis Basis Complex := 1 ⊗ₖ yMatrix
def hamiltonianMatrix : Matrix Basis Basis Complex :=
  Matrix.diagonal (fun state => if state = (1, 1) then 1 else 0)
def hamiltonian : Op := toOp hamiltonianMatrix
def readout : Op := toOp readoutMatrix
def inputVector (first : Qubit) : StateSpace := WithLp.toLp 2
  (fun state => if state.1 = first then ((Real.sqrt (1 / 2) : Real) : Complex) else 0)
def initial : StateSpace := inputVector 0

theorem operation_matrix_is_unitary : operationMatrix ∈ unitary (Matrix Basis Basis Complex) := by
  have hermitian : flipMatrixᴴ = flipMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [flipMatrix, Matrix.conjTranspose_apply]
  have square : flipMatrix * flipMatrix = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [flipMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  change operationMatrixᴴ * operationMatrix = 1 ∧ operationMatrix * operationMatrixᴴ = 1
  simp [operationMatrix, Matrix.conjTranspose_kronecker, hermitian, ← Matrix.mul_kronecker_mul, square]

def operation : unitary Op :=
  ⟨toOp operationMatrix, by
    constructor <;> simp only [← map_star, ← map_mul,
      Unitary.star_mul_self_of_mem operation_matrix_is_unitary,
      Unitary.mul_star_self_of_mem operation_matrix_is_unitary, map_one]⟩

theorem hamiltonian_is_selfadjoint : IsSelfAdjoint hamiltonian := by
  have hermitian : IsSelfAdjoint hamiltonianMatrix := by
    change hamiltonianMatrixᴴ = hamiltonianMatrix
    ext i j
    rcases i with ⟨a, b⟩
    rcases j with ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [hamiltonianMatrix, Matrix.conjTranspose_apply, Matrix.diagonal]
  exact hermitian.map toOp

def dynamics : TimeEvolution (Operator := Op) :=
  hamiltonianTimeEvolution ⟨hamiltonian, hamiltonian_is_selfadjoint⟩

def unitaryMatrix (time : Real) : Matrix Basis Basis Complex :=
  Matrix.diagonal (fun state => if state = (1, 1) then Complex.exp (Complex.I * time) else 1)

def before (time : Real) : Complex := vectorState initial (evolve dynamics time readout)
def after (time : Real) : Complex :=
  vectorState ((operation : Op) initial) (evolve dynamics time readout)

theorem the_initial_vector_is_normalized : ‖initial‖ = 1 := by
  have square : ‖initial‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [initial, inputVector, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.norm_real, Real.norm_eq_abs, Real.sq_sqrt]
  nlinarith [norm_nonneg initial]

theorem the_library_preserves_the_prepared_state :
    ‖(operation : Op) initial‖ = 1 ∧
      vectorState ((operation : Op) initial) 1 = 1 ∧
      ∀ observable : Op, 0 ≤ vectorState ((operation : Op) initial) (star observable * observable) :=
  a_unitary_preserves_vector_state_normalization initial the_initial_vector_is_normalized operation

theorem the_two_tensor_factors_commute : Commute readout (operation : Op) := by
  change toOp readoutMatrix * toOp operationMatrix = toOp operationMatrix * toOp readoutMatrix
  rw [← map_mul, ← map_mul]
  congr 1
  simp [readoutMatrix, operationMatrix, ← Matrix.mul_kronecker_mul]

theorem actual_equal_time_locality : commutatorNorm dynamics readout operation 0 = 0 :=
  equal_time_locality dynamics readout operation the_two_tensor_factors_commute

theorem the_library_excludes_an_immediate_change : after 0 = before 0 := by
  simp only [after, before, evolve_zero, vector_state_after_unitary]
  rw [a_commuting_unitary_preserves_the_observable operation readout the_two_tensor_factors_commute]

theorem exp_hamiltonian (time : Real) :
    NormedSpace.exp ((Complex.I * (time : Complex)) • hamiltonian) = toOp (unitaryMatrix time) := by
  letI : NormedAlgebra Rat (Matrix Basis Basis Complex) := .restrictScalars Rat Complex _
  letI : NormedAlgebra Rat Op := .restrictScalars Rat Complex _
  have transport := NormedSpace.map_exp toOp toOp.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    ((Complex.I * (time : Complex)) • hamiltonianMatrix)
  rw [hamiltonian, ← map_smul]
  rw [← transport]
  congr 1
  rw [hamiltonianMatrix, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  unfold unitaryMatrix
  congr 1
  funext state
  simp only [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ]
  split_ifs <;> simp

theorem actual_evolution_is_diagonal_conjugation (time : Real) :
    evolve dynamics time readout = toOp (unitaryMatrix time * readoutMatrix * unitaryMatrix (-time)) := by
  rw [dynamics, selfadjoint_hamiltonian_gives_actual_heisenberg_evolution]
  unfold finiteVolumeHeisenberg
  rw [exp_hamiltonian]
  have backwards : (-Complex.I * (time : Complex)) = Complex.I * ((-time : Real) : Complex) := by simp
  rw [backwards, exp_hamiltonian]
  simp only [readout, map_mul]

theorem the_operation_flips_only_the_first_qubit : (operation : Op) initial = inputVector 1 := by
  ext state
  rcases state with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [operation, initial, inputVector, toOp, Matrix.toEuclideanCLM_toLp,
      Matrix.mulVec, dotProduct, operationMatrix, flipMatrix, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

theorem the_product_vector_reads_its_actual_block (first : Qubit)
    (observable : Matrix Basis Basis Complex) :
    vectorState (inputVector first) (toOp observable) =
      (observable (first, 0) (first, 0) + observable (first, 0) (first, 1) +
        observable (first, 1) (first, 0) + observable (first, 1) (first, 1)) / 2 := by
  have square : (((Real.sqrt (1 / 2) : Real) : Complex)) ^ 2 = 1 / 2 := by
    norm_cast
    norm_num [Real.sq_sqrt]
  calc
    _ = (((Real.sqrt (1 / 2) : Real) : Complex)) ^ 2 *
        (observable (first, 0) (first, 0) + observable (first, 0) (first, 1) +
          observable (first, 1) (first, 0) + observable (first, 1) (first, 1)) := by
      fin_cases first <;>
        simp [vector_state_apply, inputVector, Matrix.toEuclideanCLM_toLp,
          PiLp.inner_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring
    _ = _ := by rw [square]; ring

theorem actual_before_and_after_expectations (time : Real) :
    before time = 0 ∧ after time = -(Real.sin time : Complex) := by
  constructor
  · rw [before, actual_evolution_is_diagonal_conjugation, initial,
      the_product_vector_reads_its_actual_block]
    simp [unitaryMatrix, readoutMatrix, yMatrix, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  · rw [after, the_operation_flips_only_the_first_qubit,
      actual_evolution_is_diagonal_conjugation, the_product_vector_reads_its_actual_block]
    have phase (s : Real) : Complex.exp (Complex.I * (s : Complex)) =
        (Real.cos s : Complex) + Complex.I * (Real.sin s : Complex) := by
      rw [mul_comm, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]
    simp only [unitaryMatrix, phase]
    simp [readoutMatrix, yMatrix, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring_nf
    simp [Complex.I_sq]

theorem the_library_controls_the_actual_readout_change (time bound : Real)
    (estimate : commutatorNorm dynamics readout operation time ≤ bound) :
    ‖after time - before time‖ ≤ bound :=
  normalized_vector_intervention_bound initial the_initial_vector_is_normalized dynamics
    readout operation time bound estimate

theorem the_readout_is_selfadjoint : IsSelfAdjoint readout := by
  have hermitian : IsSelfAdjoint readoutMatrix := by
    change readoutMatrixᴴ = readoutMatrix
    have single : yMatrixᴴ = yMatrix := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [yMatrix, Matrix.conjTranspose_apply]
    simp [readoutMatrix, Matrix.conjTranspose_kronecker, single]
  exact hermitian.map toOp

theorem the_commutator_norm_is_continuous :
    Continuous (fun time => commutatorNorm dynamics readout operation time) := by
  have unitaryContinuous : Continuous unitaryMatrix := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases equal : i = j
    · subst j
      by_cases selected : i = (1, 1) <;>
        simp [unitaryMatrix, Matrix.diagonal, selected] <;> fun_prop
    · simpa [unitaryMatrix, Matrix.diagonal, equal] using (continuous_const : Continuous (fun _ : Real => (0 : Complex)))
  have evolutionContinuous : Continuous (fun time => evolve dynamics time readout) := by
    simp_rw [actual_evolution_is_diagonal_conjugation]
    exact toOp.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional.comp
      ((unitaryContinuous.mul continuous_const).mul (unitaryContinuous.comp continuous_neg))
  unfold commutatorNorm evolvedCommutator PhysicsLogic.Framework.QuantumCommutator.commutator
  exact ((evolutionContinuous.mul continuous_const).sub
    (continuous_const.mul evolutionContinuous)).norm

theorem every_time_between_zero_and_pi_changes_the_readout (time : Real)
    (positive : 0 < time) (belowPi : time < Real.pi) : after time ≠ before time := by
  rw [(actual_before_and_after_expectations time).1, (actual_before_and_after_expectations time).2]
  apply neg_ne_zero.mpr
  exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi positive belowPi).ne'

theorem small_bounds_do_not_supply_an_exact_propagation_front :
    ‖initial‖ = 1 ∧ IsSelfAdjoint readout ∧
      commutatorNorm dynamics readout operation 0 = 0 ∧
      ∀ epsilon velocity : Real, 0 < epsilon → 0 < velocity →
        ∃ time : Real, 0 < time ∧ velocity * time < 1 ∧
          commutatorNorm dynamics readout operation time < epsilon ∧
          after time ≠ before time ∧ ‖after time - before time‖ < epsilon := by
  refine ⟨the_initial_vector_is_normalized, the_readout_is_selfadjoint, actual_equal_time_locality, ?_⟩
  intro epsilon velocity epsilonPositive velocityPositive
  obtain ⟨delta, deltaPositive, small⟩ :=
    Metric.continuousAt_iff.mp the_commutator_norm_is_continuous.continuousAt epsilon epsilonPositive
  let time := min (delta / 2) (min (Real.pi / 2) (1 / (2 * velocity)))
  have timePositive : 0 < time := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have timeDelta : time < delta := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have timePi : time < Real.pi :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith [Real.pi_pos])
  have timeVelocity : time ≤ 1 / (2 * velocity) := (min_le_right _ _).trans (min_le_right _ _)
  have cone : velocity * time < 1 := by
    have bound := mul_le_mul_of_nonneg_left timeVelocity velocityPositive.le
    have product : velocity * (1 / (2 * velocity)) = 1 / 2 := by
      field_simp
    rw [product] at bound
    linarith
  have commutatorSmall : commutatorNorm dynamics readout operation time < epsilon := by
    have near : dist time 0 < delta := by simpa [Real.dist_eq, abs_of_pos timePositive] using timeDelta
    have bounded := small near
    rw [actual_equal_time_locality, Real.dist_eq, sub_zero] at bounded
    exact (le_abs_self _).trans_lt bounded
  refine ⟨time, timePositive, cone, commutatorSmall,
    every_time_between_zero_and_pi_changes_the_readout time timePositive timePi, ?_⟩
  exact (the_library_controls_the_actual_readout_change time
    (commutatorNorm dynamics readout operation time) le_rfl).trans_lt commutatorSmall

end PhysicsLogicConsumer.UnitaryInfluence
