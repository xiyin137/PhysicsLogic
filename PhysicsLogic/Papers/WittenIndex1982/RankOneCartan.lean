import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The SU(2) Cartan fermions and the residual gauge constraint

Original source: Witten 1982, pp. 291-295, (65)-(70) and Fig. 11.
The ordered basis is vacuum, first occupied mode, second occupied mode,
and both occupied modes. The two creation matrices satisfy CAR with their
adjoints; occupation, grading, and the residual Weyl projector are actual
operators. The empty-state Weyl sign remains an unresolved choice.

This is the rank-one kinematics of the zero-mode approximation, not a
constructed four-dimensional SYM Hilbert space or a representation of every
SU(2) gauge transformation. Identifying this finite sector with the physical
zero-energy sector, the unique constant bosonic wavefunction, and its proper
gauge measure remains imported physics. No L2 normalization of the bosonic
profile or infinite-volume state is asserted.
-/

set_option autoImplicit false
set_option maxRecDepth 2048

namespace PhysicsLogic.Papers.WittenIndex1982.RankOneCartan

noncomputable section

abbrev State := Fin 4 → Complex
abbrev CartanCoordinates := Fin 3 → Real

def basisState (label : Fin 4) : State := Pi.single label 1

/-- The sign of the empty Cartan Fock state under the residual Weyl action.
The source does not establish which choice the full gauge theory realizes. -/
inductive VacuumCharacter where
  | invariant
  | pseudoInvariant
deriving DecidableEq, Repr

def vacuumSign : VacuumCharacter → Int
  | .invariant => 1
  | .pseudoInvariant => -1

/-- The second creator acquires the sign required by fermionic ordering. -/
def creator (spin : Fin 2) : Matrix (Fin 4) (Fin 4) Complex :=
  ![!![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, -1, 0, 0]] spin

/-- The rank-one U contraction, with the source's antisymmetric spin
normalization retained. Rank-one V components are the creators themselves. -/
def pairOperator : Matrix (Fin 4) (Fin 4) Complex :=
  creator 0 * creator 1 - creator 1 * creator 0

def numberOperator : Matrix (Fin 4) (Fin 4) Complex :=
  creator 0 * (creator 0).conjTranspose + creator 1 * (creator 1).conjTranspose

def occupation : Fin 4 → Nat := ![0, 1, 1, 2]

def grading : Matrix (Fin 4) (Fin 4) Complex :=
  Matrix.diagonal (fun label => (-1 : Complex) ^ occupation label)

/-- The source's G reverses both fermion modes. Its overall sign on the
empty state is not selected here. -/
def weyl (character : VacuumCharacter) : Matrix (Fin 4) (Fin 4) Complex :=
  (vacuumSign character : Complex) • grading

def physicalProjector (character : VacuumCharacter) : Matrix (Fin 4) (Fin 4) Complex :=
  (1 / 2 : Complex) • (1 + weyl character)

def projectedSupertrace (character : VacuumCharacter) : Complex :=
  Matrix.trace (grading * physicalProjector character)

def translatedCoordinates (length : Real) (winding : Fin 3 → Int)
    (coordinates : CartanCoordinates) : CartanCoordinates :=
  fun axis => coordinates axis + (2 * Real.pi / length) * winding axis

def PeriodicAt (length : Real) (profile : CartanCoordinates → State) : Prop :=
  ∀ winding coordinates,
    profile (translatedCoordinates length winding coordinates) = profile coordinates

/-- Invariance is imposed on the total bosonic-coordinate/fermionic state.
It is not invariance of the bosonic scalar factor by itself. -/
def WeylInvariantAt (character : VacuumCharacter)
    (profile : CartanCoordinates → State) : Prop :=
  ∀ coordinates, (weyl character).mulVec (profile (-coordinates)) = profile coordinates

def constantProfile (state : State) : CartanCoordinates → State := fun _ => state

def SourceGaugeStateAt (length : Real) (character : VacuumCharacter)
    (profile : CartanCoordinates → State) : Prop :=
  0 < length ∧ PeriodicAt length profile ∧ WeylInvariantAt character profile

set_option maxHeartbeats 1600000 in
theorem the_two_creators_and_adjoints_satisfy_canonical_anticommutation :
    (∀ spin other, creator spin * creator other + creator other * creator spin = 0) ∧
      ∀ spin other, (creator spin).conjTranspose * creator other +
        creator other * (creator spin).conjTranspose = if spin = other then 1 else 0 := by
  constructor <;> intro spin other <;> ext row column <;>
    fin_cases spin <;> fin_cases other <;> fin_cases row <;> fin_cases column <;>
    simp [creator, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ]

theorem number_is_the_actual_occupation_operator :
    numberOperator = Matrix.diagonal (fun label => (occupation label : Complex)) := by
  ext row column
  fin_cases row <;> fin_cases column <;>
    simp [numberOperator, creator, occupation, Matrix.vecMul,
      dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_succ, Matrix.diagonal,
      Fin.ext_iff, one_add_one_eq_two]

/-- These are equations of the existing CAR representation, not support
labels or a construction of the physical SYM Hilbert space. -/
theorem the_pair_is_nonzero_but_its_second_power_vanishes :
    pairOperator ≠ 0 ∧ pairOperator ^ 2 = 0 := by
  constructor
  · intro zero
    have entry := congrArg (fun operator => operator 3 0) zero
    norm_num [pairOperator, creator, Matrix.mul_apply, Fin.sum_univ_succ] at entry
    change (1 : Complex) - (-1) = 0 at entry
    norm_num at entry
  · ext row column
    fin_cases row <;> fin_cases column <;>
      simp [pairOperator, creator, pow_two, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      norm_num [Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;> rfl

theorem nonzero_components_have_zero_mixed_products :
    (∀ spin, creator spin ≠ 0) ∧
      ∀ spin, pairOperator * creator spin = 0 ∧ creator spin * pairOperator = 0 := by
  constructor
  · intro spin
    fin_cases spin
    · intro zero
      have entry := congrArg (fun operator => operator 1 0) zero
      change (1 : Complex) = 0 at entry
      exact one_ne_zero entry
    · intro zero
      have entry := congrArg (fun operator => operator 2 0) zero
      change (1 : Complex) = 0 at entry
      exact one_ne_zero entry
  · intro spin
    constructor <;> ext row column <;>
      fin_cases spin <;> fin_cases row <;> fin_cases column <;>
      simp [pairOperator, creator, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      norm_num [Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;> rfl

set_option maxHeartbeats 800000 in
theorem every_three_creator_word_vanishes_in_the_two_mode_sector :
    (∀ spin, creator spin ≠ 0) ∧
      ∀ spins : Fin 3 → Fin 2,
        creator (spins 0) * creator (spins 1) * creator (spins 2) = 0 := by
  refine ⟨nonzero_components_have_zero_mixed_products.1, ?_⟩
  intro spins
  generalize spins 0 = first
  generalize spins 1 = second
  generalize spins 2 = third
  ext row column
  fin_cases first <;> fin_cases second <;> fin_cases third <;>
    fin_cases row <;> fin_cases column <;>
    simp [creator, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    norm_num [Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;> rfl

theorem v_products_depend_on_both_spin_components :
    creator 0 * creator 1 = (1 / 2 : Complex) • pairOperator ∧
      creator 1 * creator 0 = (-1 / 2 : Complex) • pairOperator ∧
        ∀ spin, creator spin * creator spin = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext row column
    fin_cases row <;> fin_cases column <;>
      simp [pairOperator, creator, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      norm_num [Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;> rfl
  · ext row column
    fin_cases row <;> fin_cases column <;>
      simp [pairOperator, creator, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      norm_num [Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;> rfl
  · intro spin
    ext row column
    fin_cases spin <;> fin_cases row <;> fin_cases column <;>
      simp [creator, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      norm_num [Matrix.vecHead, Matrix.vecTail, Fin.ext_iff] <;> rfl

theorem the_empty_state_and_successive_creations_give_the_source_basis :
    (∀ spin, (creator spin).conjTranspose.mulVec (basisState 0) = 0) ∧
      (creator 0).mulVec (basisState 0) = basisState 1 ∧
      (creator 1).mulVec (basisState 0) = basisState 2 ∧
      (creator 0 * creator 1).mulVec (basisState 0) = basisState 3 ∧
      (creator 1).mulVec (basisState 1) = -basisState 3 := by
  constructor
  · intro spin
    ext row
    fin_cases spin <;> fin_cases row <;>
      simp [creator, basisState, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, Pi.single_apply]
  · repeat' constructor
    all_goals
      ext row
      fin_cases row <;>
        simp [creator, basisState, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_succ, Pi.single_apply]

set_option maxHeartbeats 800000 in
theorem weyl_reverses_each_actual_creator (character : VacuumCharacter) :
    ∀ spin, weyl character * creator spin = -(creator spin * weyl character) := by
  intro spin
  ext row column
  simp only [weyl, grading, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
    smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
  cases character <;> fin_cases spin <;> fin_cases row <;> fin_cases column <;>
    simp [vacuumSign, occupation, creator]

set_option maxHeartbeats 800000 in
theorem the_average_is_a_hermitian_projector (character : VacuumCharacter) :
    (physicalProjector character).conjTranspose = physicalProjector character ∧
      physicalProjector character * physicalProjector character = physicalProjector character ∧
        weyl character * physicalProjector character = physicalProjector character := by
  cases character <;> repeat' constructor
  all_goals
    ext row column
    fin_cases row <;> fin_cases column <;>
      simp [physicalProjector, weyl, vacuumSign, grading, occupation,
        Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_succ, Matrix.diagonal] <;>
      norm_num [Matrix.vecHead, Matrix.vecTail, Matrix.one_apply, Fin.ext_iff] <;> rfl

theorem constant_profiles_obey_the_full_coordinate_constraint_iff
    (length : Real) (character : VacuumCharacter) (state : State) :
    SourceGaugeStateAt length character (constantProfile state) ↔
      0 < length ∧ (weyl character).mulVec state = state := by
  constructor
  · intro source
    exact ⟨source.1, source.2.2 0⟩
  · rintro ⟨positive, invariant⟩
    exact ⟨positive, fun _ _ => rfl, fun _ => invariant⟩

theorem the_projector_selects_exactly_the_gauge_invariant_states
    (character : VacuumCharacter) (state : State) :
    (physicalProjector character).mulVec state = state ↔
      (weyl character).mulVec state = state := by
  constructor
  · intro fixed
    calc
      (weyl character).mulVec state =
          (weyl character).mulVec ((physicalProjector character).mulVec state) :=
        congrArg (weyl character).mulVec fixed.symm
      _ = (weyl character * physicalProjector character).mulVec state :=
        Matrix.mulVec_mulVec state _ _
      _ = (physicalProjector character).mulVec state :=
        congrArg (fun matrix => matrix.mulVec state)
          (the_average_is_a_hermitian_projector character).2.2
      _ = state := fixed
  · intro fixed
    rw [physicalProjector, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, fixed]
    ext label
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring

theorem invariant_vacuum_selects_the_even_occupation_subspace (state : State) :
    (weyl .invariant).mulVec state = state ↔ state 1 = 0 ∧ state 2 = 0 := by
  simp [weyl, vacuumSign, grading, occupation, Matrix.mulVec, dotProduct,
    Matrix.diagonal, funext_iff, Fin.forall_fin_succ, neg_eq_self]

theorem pseudo_invariant_vacuum_selects_the_odd_occupation_subspace (state : State) :
    (weyl .pseudoInvariant).mulVec state = state ↔ state 0 = 0 ∧ state 3 = 0 := by
  simp [weyl, vacuumSign, grading, occupation, Matrix.mulVec, dotProduct,
    Matrix.diagonal, funext_iff, Fin.forall_fin_succ, neg_eq_self]

/-- The unprojected four-state trace is zero. Gauss' law changes the counted
space, rather than changing the fermion grading or assigning an index. -/
theorem the_gauge_projected_traces_are_computed_not_assigned :
    Matrix.trace grading = 0 ∧ projectedSupertrace .invariant = 2 ∧
      projectedSupertrace .pseudoInvariant = -2 := by
  norm_num [projectedSupertrace, physicalProjector, weyl, vacuumSign, grading,
    occupation, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal]

theorem periodicity_alone_does_not_select_the_physical_constant_states
    (length : Real) (positive : 0 < length) :
    PeriodicAt length (constantProfile (basisState 0)) ∧ basisState 0 ≠ 0 ∧
      ¬SourceGaugeStateAt length .pseudoInvariant (constantProfile (basisState 0)) ∧
        SourceGaugeStateAt length .pseudoInvariant (constantProfile (basisState 1)) := by
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro zero
    have atVacuum := congrFun zero 0
    norm_num [basisState, Pi.single_apply] at atVacuum
  · rw [constant_profiles_obey_the_full_coordinate_constraint_iff,
      pseudo_invariant_vacuum_selects_the_odd_occupation_subspace]
    simp [basisState]
  · rw [constant_profiles_obey_the_full_coordinate_constraint_iff,
      pseudo_invariant_vacuum_selects_the_odd_occupation_subspace]
    exact ⟨positive, by simp [basisState]⟩

/-- A gauge-invariant profile need not have an even fermionic factor: its
odd bosonic coordinate dependence can compensate the fermionic Weyl sign.
This excited profile is not asserted to have zero energy. -/
def oddCoordinateProfile (length : Real) : CartanCoordinates → State :=
  fun coordinates => (Real.sin (length * coordinates 0) : Complex) • basisState 1

theorem the_joint_gauge_constraint_allows_odd_fermions_with_odd_coordinate_dependence
    (length : Real) (positive : 0 < length) :
    SourceGaugeStateAt length .invariant (oddCoordinateProfile length) ∧
      oddCoordinateProfile length 0 = 0 ∧
        ∃ coordinates, oddCoordinateProfile length coordinates ≠ 0 := by
  refine ⟨⟨positive, ?_, ?_⟩, ?_, ?_⟩
  · intro winding coordinates
    have shifted : length * (coordinates 0 + (2 * Real.pi / length) * winding 0) =
        length * coordinates 0 + (winding 0 : Real) * (2 * Real.pi) := by
      field_simp [ne_of_gt positive]
    dsimp [oddCoordinateProfile, translatedCoordinates]
    rw [shifted, Real.sin_add_int_mul_two_pi]
  · intro coordinates
    ext label
    fin_cases label <;>
      simp [oddCoordinateProfile, weyl, vacuumSign, grading, occupation, Matrix.mulVec,
        dotProduct, basisState, Pi.single_apply, mul_neg, Real.sin_neg]
  · simp [oddCoordinateProfile]
  · refine ⟨![Real.pi / (2 * length), 0, 0], ?_⟩
    have phase : length * (Real.pi / (2 * length)) = Real.pi / 2 := by
      field_simp [ne_of_gt positive]
    intro zero
    have selected := congrFun zero 1
    norm_num [oddCoordinateProfile, phase, Real.sin_pi_div_two, basisState] at selected

end
end PhysicsLogic.Papers.WittenIndex1982.RankOneCartan
