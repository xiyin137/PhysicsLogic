import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Tactic
import PhysicsLogic.SpaceTime.Minkowski
import PhysicsLogic.SpaceTime.Causality

namespace PhysicsLogic.Symmetries

open SpaceTime

/-- View the matrix field of a four-dimensional Lorentz transform as a Mathlib matrix. -/
noncomputable def lorentzMatrix (Λ : LorentzTransform) : Matrix (Fin 4) (Fin 4) ℝ :=
  Λ.matrix

/-- Diagonal signs of the four-dimensional Minkowski metric. -/
noncomputable def minkowskiSign (μ : Fin 4) : ℝ :=
  if μ = (0 : Fin 4) then -1 else 1

/-- η-adjoint matrix `η Mᵀ η` for the Minkowski metric. -/
noncomputable def lorentzAdjointMatrix
    (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν => minkowskiSign μ * M ν μ * minkowskiSign ν

lemma minkowskiSign_sq (μ : Fin 4) : minkowskiSign μ * minkowskiSign μ = 1 := by
  fin_cases μ <;> simp [minkowskiSign]

lemma minkowskiInnerProduct_single (μ ν : Fin 4) :
    minkowskiInnerProduct (Pi.single μ (1 : ℝ)) (Pi.single ν (1 : ℝ)) =
      if μ = ν then minkowskiSign μ else 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [minkowskiInnerProduct, minkowskiSign]

/-- Target proposition for composition preserving the Minkowski metric. -/
def LorentzComposePreservesMetric (Λ₁ Λ₂ : LorentzTransform) : Prop :=
  ∀ x y : SpaceTimePoint,
    minkowskiInnerProduct x y = minkowskiInnerProduct
      (fun μ => ∑ ν, (∑ κ, Λ₁.matrix μ κ * Λ₂.matrix κ ν) * x ν)
      (fun μ => ∑ ν, (∑ κ, Λ₁.matrix μ κ * Λ₂.matrix κ ν) * y ν)

/-- Composition of metric-preserving Lorentz transforms is metric-preserving. -/
theorem lorentz_compose_preserves_metric
    (Λ₁ Λ₂ : LorentzTransform) :
    LorentzComposePreservesMetric Λ₁ Λ₂ := by
  intro x y
  let x' : SpaceTimePoint := fun κ => ∑ ν, Λ₂.matrix κ ν * x ν
  let y' : SpaceTimePoint := fun κ => ∑ ν, Λ₂.matrix κ ν * y ν
  have h₂ : minkowskiInnerProduct x y = minkowskiInnerProduct x' y' := by
    simpa [x', y'] using Λ₂.preserves_metric x y
  have h₁ :
      minkowskiInnerProduct x' y' =
      minkowskiInnerProduct
        (fun μ => ∑ κ, Λ₁.matrix μ κ * x' κ)
        (fun μ => ∑ κ, Λ₁.matrix μ κ * y' κ) := by
    simpa [x', y'] using Λ₁.preserves_metric x' y'
  have hx :
      (fun μ => ∑ κ, Λ₁.matrix μ κ * x' κ) =
      (fun μ => ∑ ν, (∑ κ, Λ₁.matrix μ κ * Λ₂.matrix κ ν) * x ν) := by
    ext μ
    unfold x'
    calc
      ∑ κ, Λ₁.matrix μ κ * (∑ ν, Λ₂.matrix κ ν * x ν)
          = ∑ κ, ∑ ν, Λ₁.matrix μ κ * (Λ₂.matrix κ ν * x ν) := by
              simp [Finset.mul_sum]
      _ = ∑ κ, ∑ ν, x ν * (Λ₁.matrix μ κ * Λ₂.matrix κ ν) := by
            simp [mul_left_comm, mul_comm]
      _ = ∑ ν, ∑ κ, x ν * (Λ₁.matrix μ κ * Λ₂.matrix κ ν) := by
            rw [Finset.sum_comm]
      _ = ∑ ν, (∑ κ, Λ₁.matrix μ κ * Λ₂.matrix κ ν) * x ν := by
            simp [mul_comm, Finset.mul_sum]
  have hy :
      (fun μ => ∑ κ, Λ₁.matrix μ κ * y' κ) =
      (fun μ => ∑ ν, (∑ κ, Λ₁.matrix μ κ * Λ₂.matrix κ ν) * y ν) := by
    ext μ
    unfold y'
    calc
      ∑ κ, Λ₁.matrix μ κ * (∑ ν, Λ₂.matrix κ ν * y ν)
          = ∑ κ, ∑ ν, Λ₁.matrix μ κ * (Λ₂.matrix κ ν * y ν) := by
              simp [Finset.mul_sum]
      _ = ∑ κ, ∑ ν, y ν * (Λ₁.matrix μ κ * Λ₂.matrix κ ν) := by
            simp [mul_left_comm, mul_comm]
      _ = ∑ ν, ∑ κ, y ν * (Λ₁.matrix μ κ * Λ₂.matrix κ ν) := by
            rw [Finset.sum_comm]
      _ = ∑ ν, (∑ κ, Λ₁.matrix μ κ * Λ₂.matrix κ ν) * y ν := by
            simp [mul_comm, Finset.mul_sum]
  exact h₂.trans (h₁.trans (by simp [hx, hy]))

/-- Target proposition for inverse preserving the Minkowski metric. -/
def LorentzInversePreservesMetric (Λ : LorentzTransform) : Prop :=
  ∀ x y : SpaceTimePoint,
    minkowskiInnerProduct x y = minkowskiInnerProduct
      (fun μ =>
        ∑ ν,
          (let s_μ : ℝ := if μ = (0 : Fin 4) then -1 else 1
           let s_ν : ℝ := if ν = (0 : Fin 4) then -1 else 1
           s_μ * Λ.matrix ν μ * s_ν) * x ν)
      (fun μ =>
        ∑ ν,
          (let s_μ : ℝ := if μ = (0 : Fin 4) then -1 else 1
           let s_ν : ℝ := if ν = (0 : Fin 4) then -1 else 1
           s_μ * Λ.matrix ν μ * s_ν) * y ν)

/-- Metric preservation on basis vectors gives the column orthogonality relation
`ΛᵀηΛ = η`. -/
lemma lorentz_inner_product_columns (Λ : LorentzTransform) (μ ν : Fin 4) :
    (∑ κ : Fin 4, minkowskiSign κ * Λ.matrix κ μ * Λ.matrix κ ν) =
      if μ = ν then minkowskiSign μ else 0 := by
  have h := Λ.preserves_metric (Pi.single μ (1 : ℝ)) (Pi.single ν (1 : ℝ))
  rw [minkowskiInnerProduct_single] at h
  fin_cases μ <;> fin_cases ν <;>
    simp [minkowskiInnerProduct, minkowskiSign, Fin.sum_univ_four] at h ⊢ <;>
    ring_nf at h ⊢ <;>
    exact h.symm

/-- The η-adjoint of a Lorentz matrix is a left inverse. -/
theorem lorentzAdjointMatrix_mul_self (Λ : LorentzTransform) :
    lorentzAdjointMatrix (lorentzMatrix Λ) * lorentzMatrix Λ = 1 := by
  ext μ ν
  rw [Matrix.mul_apply]
  calc
    ∑ κ : Fin 4, lorentzAdjointMatrix (lorentzMatrix Λ) μ κ * lorentzMatrix Λ κ ν
        = minkowskiSign μ *
            (∑ κ : Fin 4, minkowskiSign κ * Λ.matrix κ μ * Λ.matrix κ ν) := by
            simp [lorentzMatrix, lorentzAdjointMatrix, Finset.mul_sum,
              mul_assoc, mul_left_comm, mul_comm]
    _ = minkowskiSign μ * (if μ = ν then minkowskiSign μ else 0) := by
            rw [lorentz_inner_product_columns]
    _ = (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν := by
            by_cases h : μ = ν
            · subst h
              simp [minkowskiSign_sq]
            · simp [h]

lemma matrix_mul_apply_vector (A B : Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (μ : Fin 4) :
    (∑ ν : Fin 4, A μ ν * (∑ κ : Fin 4, B ν κ * x κ)) =
      ∑ κ : Fin 4, (A * B) μ κ * x κ := by
  calc
    ∑ ν : Fin 4, A μ ν * (∑ κ : Fin 4, B ν κ * x κ)
        = ∑ ν : Fin 4, ∑ κ : Fin 4, A μ ν * (B ν κ * x κ) := by
            simp [Finset.mul_sum]
    _ = ∑ ν : Fin 4, ∑ κ : Fin 4, (A μ ν * B ν κ) * x κ := by
            simp [mul_assoc]
    _ = ∑ κ : Fin 4, ∑ ν : Fin 4, (A μ ν * B ν κ) * x κ := by
            rw [Finset.sum_comm]
    _ = ∑ κ : Fin 4, (∑ ν : Fin 4, A μ ν * B ν κ) * x κ := by
            simp [Finset.sum_mul]
    _ = ∑ κ : Fin 4, (A * B) μ κ * x κ := by
            simp [Matrix.mul_apply]

lemma matrix_one_apply_vector (x : Fin 4 → ℝ) (μ : Fin 4) :
    (∑ κ : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) μ κ * x κ) = x μ := by
  simp [Matrix.one_apply]

/-- The η-adjoint of a Lorentz transformation preserves the Minkowski metric,
so it is the genuine inverse Lorentz transform. -/
theorem lorentzInverse_preserves_metric (Λ : LorentzTransform) :
    LorentzInversePreservesMetric Λ := by
  intro x y
  let invM := lorentzAdjointMatrix (lorentzMatrix Λ)
  have h_right : lorentzMatrix Λ * invM = 1 := by
    exact mul_eq_one_comm.mp (by simpa [invM] using lorentzAdjointMatrix_mul_self Λ)
  have hx :
      (fun μ => ∑ ν : Fin 4, Λ.matrix μ ν * (∑ κ : Fin 4, invM ν κ * x κ)) = x := by
    ext μ
    change (∑ ν : Fin 4, lorentzMatrix Λ μ ν * (∑ κ : Fin 4, invM ν κ * x κ)) = x μ
    rw [matrix_mul_apply_vector (A := lorentzMatrix Λ) (B := invM)]
    rw [h_right]
    exact matrix_one_apply_vector x μ
  have hy :
      (fun μ => ∑ ν : Fin 4, Λ.matrix μ ν * (∑ κ : Fin 4, invM ν κ * y κ)) = y := by
    ext μ
    change (∑ ν : Fin 4, lorentzMatrix Λ μ ν * (∑ κ : Fin 4, invM ν κ * y κ)) = y μ
    rw [matrix_mul_apply_vector (A := lorentzMatrix Λ) (B := invM)]
    rw [h_right]
    exact matrix_one_apply_vector y μ
  have hΛ := Λ.preserves_metric
    (fun μ => ∑ ν : Fin 4, invM μ ν * x ν)
    (fun μ => ∑ ν : Fin 4, invM μ ν * y ν)
  have htarget :
      minkowskiInnerProduct
        (fun μ => ∑ ν : Fin 4, invM μ ν * x ν)
        (fun μ => ∑ ν : Fin 4, invM μ ν * y ν) = minkowskiInnerProduct x y := by
    simpa [hx, hy] using hΛ
  simpa [LorentzInversePreservesMetric, invM, lorentzAdjointMatrix, minkowskiSign]
    using htarget.symm

/-- Lorentz composition -/
noncomputable def lorentzCompose (Λ₁ Λ₂ : LorentzTransform) :
    LorentzTransform where
  matrix := fun μ ν => ∑ κ, Λ₁.matrix μ κ * Λ₂.matrix κ ν
  preserves_metric := by
    exact lorentz_compose_preserves_metric Λ₁ Λ₂

/-- Lorentz inverse: Λ⁻¹ = η Λᵀ η

    For a Lorentz transformation satisfying Λᵀ η Λ = η, the inverse is:
    (Λ⁻¹)^μ_ν = η^{μμ} Λ^ν_μ η_{νν} = sign(μ) · Λ^ν_μ · sign(ν) -/
noncomputable def lorentzInverse (Λ : LorentzTransform) :
    LorentzTransform where
  matrix := lorentzAdjointMatrix (lorentzMatrix Λ)
  preserves_metric := lorentzInverse_preserves_metric Λ

noncomputable def lorentzMul :
    LorentzTransform → LorentzTransform → LorentzTransform :=
  fun Λ₁ Λ₂ => lorentzCompose Λ₁ Λ₂

theorem lorentz_mul_assoc (a b c : LorentzTransform) :
    lorentzMul (lorentzMul a b) c = lorentzMul a (lorentzMul b c) := by
  ext μ ν
  change
    ∑ j, (∑ i, a.matrix μ i * b.matrix i j) * c.matrix j ν =
      ∑ i, a.matrix μ i * (∑ j, b.matrix i j * c.matrix j ν)
  calc
    ∑ j, (∑ i, a.matrix μ i * b.matrix i j) * c.matrix j ν
        = ∑ j, ∑ i, (a.matrix μ i * b.matrix i j) * c.matrix j ν := by
            simp [Finset.sum_mul]
    _ = ∑ j, ∑ i, a.matrix μ i * b.matrix i j * c.matrix j ν := by
          simp [mul_assoc]
    _ = ∑ i, ∑ j, a.matrix μ i * b.matrix i j * c.matrix j ν := by
          rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, a.matrix μ i * (b.matrix i j * c.matrix j ν) := by
          simp [mul_assoc]
    _ = ∑ i, a.matrix μ i * (∑ j, b.matrix i j * c.matrix j ν) := by
          simp [Finset.mul_sum]

theorem lorentz_one_mul (a : LorentzTransform) :
    lorentzMul LorentzTransform.id a = a := by
  ext μ ν
  simp [lorentzMul, lorentzCompose, LorentzTransform.id]

theorem lorentz_mul_one (a : LorentzTransform) :
    lorentzMul a LorentzTransform.id = a := by
  ext μ ν
  simp [lorentzMul, lorentzCompose, LorentzTransform.id]

noncomputable def lorentzInv : LorentzTransform → LorentzTransform :=
  fun Λ => lorentzInverse Λ

theorem lorentz_inv_mul_cancel (a : LorentzTransform) :
    lorentzMul (lorentzInv a) a = LorentzTransform.id := by
  ext μ ν
  change (lorentzAdjointMatrix (lorentzMatrix a) * lorentzMatrix a) μ ν =
    (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν
  rw [lorentzAdjointMatrix_mul_self]

/-- Lorentz group structure -/
noncomputable def lorentzGroup :
    Group LorentzTransform where
  mul := lorentzMul
  one := LorentzTransform.id
  inv := lorentzInv
  mul_assoc := lorentz_mul_assoc
  one_mul := lorentz_one_mul
  mul_one := lorentz_mul_one
  inv_mul_cancel := lorentz_inv_mul_cancel

end PhysicsLogic.Symmetries
