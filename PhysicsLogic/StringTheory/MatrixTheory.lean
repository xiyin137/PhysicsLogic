import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

open scoped BigOperators

set_option autoImplicit false

/-- Finite real matrix used for the bosonic BFSS matrix coordinates. -/
abbrev RealMatrix (rankN : ℕ) := Matrix (Fin rankN) (Fin rankN) ℝ

/-- A finite BFSS bosonic configuration: one matrix for each transverse direction. -/
abbrev BFSSBosonicConfiguration (rankN transverseDim : ℕ) :=
  Fin transverseDim → RealMatrix rankN

/-- Matrix commutator for finite BFSS coordinate matrices. -/
def matrixCommutator {rankN : ℕ} (A B : RealMatrix rankN) : RealMatrix rankN :=
  A * B - B * A

/-- Frobenius square used as the positive commutator contribution. -/
def matrixEntryNormSq {rankN : ℕ} (A : RealMatrix rankN) : ℝ :=
  ∑ a, ∑ b, A a b ^ (2 : ℕ)

/-- Bosonic BFSS quartic commutator potential, without an overall coupling. -/
def bfssBosonicCommutatorPotential {rankN transverseDim : ℕ}
    (X : BFSSBosonicConfiguration rankN transverseDim) : ℝ :=
  ∑ I, ∑ J, matrixEntryNormSq (matrixCommutator (X I) (X J))

/-- Diagonal matrix of D0-brane transverse positions. -/
def diagonalD0Matrix {rankN : ℕ} (x : Fin rankN → ℝ) : RealMatrix rankN :=
  Matrix.diagonal x

/-- A separated D0 background: every transverse coordinate matrix is diagonal. -/
def diagonalD0Configuration {rankN transverseDim : ℕ}
    (positions : Fin transverseDim → Fin rankN → ℝ) :
    BFSSBosonicConfiguration rankN transverseDim :=
  fun I => diagonalD0Matrix (positions I)

/-- Multiplication of diagonal D0 matrices stays diagonal with pointwise products. -/
lemma diagonalD0Matrix_mul_apply {rankN : ℕ}
    (x y : Fin rankN → ℝ) (a b : Fin rankN) :
    (diagonalD0Matrix x * diagonalD0Matrix y) a b =
      if a = b then x a * y a else 0 := by
  by_cases hab : a = b
  · subst b
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single a]
    · simp [diagonalD0Matrix]
    · intro c _ hc
      have hac : a ≠ c := by exact Ne.symm hc
      simp [diagonalD0Matrix, Matrix.diagonal_apply_ne _ hac]
    · intro h_univ
      exfalso
      exact h_univ (Finset.mem_univ a)
  · rw [Matrix.mul_apply]
    rw [Finset.sum_eq_zero]
    · simp [hab]
    · intro c _
      by_cases hac : a = c
      · subst c
        simp [diagonalD0Matrix, Matrix.diagonal_apply_ne _ hab]
      · simp [diagonalD0Matrix, Matrix.diagonal_apply_ne _ hac]

/-- Separated D0-brane coordinate matrices commute because they are diagonal. -/
theorem diagonalD0Matrix_commutator_zero {rankN : ℕ}
    (x y : Fin rankN → ℝ) :
    matrixCommutator (diagonalD0Matrix x) (diagonalD0Matrix y) = 0 := by
  ext a b
  unfold matrixCommutator
  change ((diagonalD0Matrix x * diagonalD0Matrix y) a b -
    (diagonalD0Matrix y * diagonalD0Matrix x) a b) = 0
  rw [diagonalD0Matrix_mul_apply x y a b,
    diagonalD0Matrix_mul_apply y x a b]
  by_cases hab : a = b
  · simp [hab, mul_comm]
  · simp [hab]

/-- The BFSS quartic commutator potential vanishes on separated diagonal D0 backgrounds. -/
theorem diagonalD0Configuration_bfssPotential_zero {rankN transverseDim : ℕ}
    (positions : Fin transverseDim → Fin rankN → ℝ) :
    bfssBosonicCommutatorPotential (diagonalD0Configuration positions) = 0 := by
  unfold bfssBosonicCommutatorPotential diagonalD0Configuration
  apply Finset.sum_eq_zero
  intro I _
  apply Finset.sum_eq_zero
  intro J _
  have h_comm :
      matrixCommutator (diagonalD0Matrix (positions I))
        (diagonalD0Matrix (positions J)) = 0 :=
    diagonalD0Matrix_commutator_zero (positions I) (positions J)
  rw [h_comm]
  simp [matrixEntryNormSq]

/-- First Pauli-like real coordinate matrix for a two-D0 noncommuting test. -/
def twoD0SigmaX : RealMatrix 2 :=
  fun a b => if a = b then 0 else 1

/-- Second Pauli-like real coordinate matrix for a two-D0 noncommuting test. -/
def twoD0SigmaZ : RealMatrix 2 :=
  fun a b => if a = b then if a = (0 : Fin 2) then 1 else -1 else 0

/-- Concrete two-matrix BFSS configuration with nonzero commutator. -/
def twoD0NoncommutingConfiguration : BFSSBosonicConfiguration 2 2
  | 0 => twoD0SigmaZ
  | 1 => twoD0SigmaX

/-- The two Pauli-like coordinate matrices have the expected off-diagonal commutator. -/
lemma twoD0SigmaZ_sigmaX_commutator_entries :
    matrixCommutator twoD0SigmaZ twoD0SigmaX = fun a b =>
      if a = (0 : Fin 2) ∧ b = (1 : Fin 2) then 2
      else if a = (1 : Fin 2) ∧ b = (0 : Fin 2) then -2
      else 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [matrixCommutator, twoD0SigmaZ, twoD0SigmaX, Matrix.mul_apply]

/-- The squared commutator norm of the noncommuting two-D0 pair is `8`. -/
lemma twoD0SigmaZ_sigmaX_commutator_normSq :
    matrixEntryNormSq (matrixCommutator twoD0SigmaZ twoD0SigmaX) = 8 := by
  rw [twoD0SigmaZ_sigmaX_commutator_entries]
  unfold matrixEntryNormSq
  simp [Fin.sum_univ_two]
  norm_num

/-- The noncommuting two-D0 configuration has strictly nonzero quartic potential. -/
theorem twoD0NoncommutingConfiguration_bfssPotential_eq_sixteen :
    bfssBosonicCommutatorPotential twoD0NoncommutingConfiguration = 16 := by
  unfold bfssBosonicCommutatorPotential matrixEntryNormSq matrixCommutator
  simp [twoD0NoncommutingConfiguration, twoD0SigmaZ, twoD0SigmaX,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

end PhysicsLogic.StringTheory
