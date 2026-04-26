import PhysicsLogic.Quantum.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Basic

namespace PhysicsLogic.Quantum

/-- Tensor product of two quantum systems.

This is an abstract Hilbert-space tensor interface, but it is not an
independent reinvention of the algebraic tensor product.  The field
`algebraicTensorMap` connects the displayed elementary tensor operation to
Mathlib's algebraic tensor product and therefore to its universal property.
The extra `inner_tensor` law records the Hilbert-space semantics needed for
entanglement, partial trace, and Bell-state reasoning. -/
structure TensorProductSpace (H₁ H₂ : Type _) [QuantumStateSpace H₁] [QuantumStateSpace H₂] where
  /-- The carrier type of the tensor product -/
  carrier : Type _
  /-- The tensor product has QuantumStateSpace structure -/
  [inst : QuantumStateSpace carrier]
  /-- The tensor product operation -/
  tensor : H₁ → H₂ → carrier
  /-- The linear map induced from Mathlib's algebraic tensor product. -/
  algebraicTensorMap : _root_.TensorProduct ℂ H₁ H₂ →ₗ[ℂ] carrier
  /-- Agreement of the Mathlib algebraic tensor on elementary tensors with `tensor`. -/
  algebraicTensorMap_tmul :
    ∀ (ψ : H₁) (φ : H₂), algebraicTensorMap (_root_.TensorProduct.tmul ℂ ψ φ) = tensor ψ φ
  /-- Tensor product is bilinear in first argument -/
  tensor_add_left : ∀ (ψ₁ ψ₂ : H₁) (φ : H₂), tensor (ψ₁ + ψ₂) φ = tensor ψ₁ φ + tensor ψ₂ φ
  /-- Tensor product is bilinear in second argument -/
  tensor_add_right : ∀ (ψ : H₁) (φ₁ φ₂ : H₂), tensor ψ (φ₁ + φ₂) = tensor ψ φ₁ + tensor ψ φ₂
  /-- Scalar multiplication in first argument -/
  tensor_smul_left : ∀ (a : ℂ) (ψ : H₁) (φ : H₂), tensor (a • ψ) φ = a • tensor ψ φ
  /-- Scalar multiplication in second argument -/
  tensor_smul_right : ∀ (a : ℂ) (ψ : H₁) (φ : H₂), tensor ψ (a • φ) = a • tensor ψ φ
  /-- Inner product on elementary tensors:
      `⟪ψ₁ ⊗ φ₁, ψ₂ ⊗ φ₂⟫ = ⟪ψ₁, ψ₂⟫ ⟪φ₁, φ₂⟫`. -/
  inner_tensor :
    ∀ (ψ₁ ψ₂ : H₁) (φ₁ φ₂ : H₂),
      @inner ℂ carrier _ (tensor ψ₁ φ₁) (tensor ψ₂ φ₂) =
        @inner ℂ H₁ _ ψ₁ ψ₂ * @inner ℂ H₂ _ φ₁ φ₂

attribute [instance] TensorProductSpace.inst

/-- Preferred completion-aware Hilbert tensor-product interface.

`TensorProductSpace` records the algebraic universal-property bridge and the
elementary-tensor inner-product law.  This strengthened interface is what new
analytic quantum-information or QFT code should ask for when it needs the
Hilbert tensor product itself: the image of the algebraic tensor product must
be dense in the carrier, so the carrier is not allowed to contain unrelated
extra Hilbert-space directions. -/
structure HilbertTensorProductSpace (H₁ H₂ : Type _)
    [QuantumStateSpace H₁] [QuantumStateSpace H₂]
    extends TensorProductSpace H₁ H₂ where
  /-- Algebraic elementary tensors span a dense subspace of the Hilbert carrier. -/
  algebraicTensorMap_denseRange :
    closure (Set.range algebraicTensorMap) = Set.univ

/-- Abbreviation for the carrier of a tensor product space -/
abbrev TensorProduct {H₁ H₂ : Type _} [QuantumStateSpace H₁] [QuantumStateSpace H₂]
    (T : TensorProductSpace H₁ H₂) : Type _ := T.carrier

/-- Tensor product notation -/
notation:100 ψ " ⊗[" T "] " φ => TensorProductSpace.tensor T ψ φ

theorem TensorProductSpace.tensor_zero_left {H₁ H₂ : Type _}
    [QuantumStateSpace H₁] [QuantumStateSpace H₂]
    (T : TensorProductSpace H₁ H₂) (φ : H₂) :
    T.tensor 0 φ = 0 := by
  have h := T.tensor_add_left 0 0 φ
  simpa using h

theorem TensorProductSpace.tensor_zero_right {H₁ H₂ : Type _}
    [QuantumStateSpace H₁] [QuantumStateSpace H₂]
    (T : TensorProductSpace H₁ H₂) (ψ : H₁) :
    T.tensor ψ 0 = 0 := by
  have h := T.tensor_add_right ψ 0 0
  simpa using h

theorem TensorProductSpace.tensor_neg_left {H₁ H₂ : Type _}
    [QuantumStateSpace H₁] [QuantumStateSpace H₂]
    (T : TensorProductSpace H₁ H₂) (ψ : H₁) (φ : H₂) :
    T.tensor (-ψ) φ = -T.tensor ψ φ := by
  simpa using T.tensor_smul_left (-1 : ℂ) ψ φ

theorem TensorProductSpace.tensor_neg_right {H₁ H₂ : Type _}
    [QuantumStateSpace H₁] [QuantumStateSpace H₂]
    (T : TensorProductSpace H₁ H₂) (ψ : H₁) (φ : H₂) :
    T.tensor ψ (-φ) = -T.tensor ψ φ := by
  simpa using T.tensor_smul_right (-1 : ℂ) ψ φ

/-- For qubits, we use the 4-dimensional space as the tensor product.
    The actual tensor product construction is left abstract. -/
abbrev QubitPair := FiniteDimQuantum 4

/-- QubitPair is a quantum state space -/
noncomputable instance : QuantumStateSpace QubitPair := inferInstance

/-- Bilinear elementary tensor map for the concrete two-qubit basis
`|00⟩, |01⟩, |10⟩, |11⟩`. -/
noncomputable def qubitTensorBilinear : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] QubitPair :=
  LinearMap.mk₂ ℂ
    (fun ψ φ => (ψ 0 * φ 0) • EuclideanSpace.single 0 1 +
      (ψ 0 * φ 1) • EuclideanSpace.single 1 1 +
      (ψ 1 * φ 0) • EuclideanSpace.single 2 1 +
      (ψ 1 * φ 1) • EuclideanSpace.single 3 1)
    (by
      intro ψ₁ ψ₂ φ
      ext i
      fin_cases i <;> simp [EuclideanSpace.single_apply, add_mul])
    (by
      intro a ψ φ
      ext i
      fin_cases i <;> simp [EuclideanSpace.single_apply, smul_eq_mul] <;> ring)
    (by
      intro ψ φ₁ φ₂
      ext i
      fin_cases i <;> simp [EuclideanSpace.single_apply, mul_add])
    (by
      intro a ψ φ
      ext i
      fin_cases i <;> simp [EuclideanSpace.single_apply, smul_eq_mul] <;> ring)

/-- Concrete tensor product structure for qubits in the computational basis. -/
noncomputable def qubitTensorProduct : TensorProductSpace Qubit Qubit where
  carrier := QubitPair
  inst := inferInstance
  tensor := fun ψ φ => qubitTensorBilinear ψ φ
  algebraicTensorMap := _root_.TensorProduct.lift qubitTensorBilinear
  algebraicTensorMap_tmul := by
    intro ψ φ
    exact _root_.TensorProduct.lift.tmul ψ φ
  tensor_add_left := by
    intros ψ₁ ψ₂ φ
    have h :=
      congrArg (fun L : Qubit →ₗ[ℂ] QubitPair => L φ)
        (qubitTensorBilinear.map_add ψ₁ ψ₂)
    exact h
  tensor_add_right := by
    intros ψ φ₁ φ₂
    exact (qubitTensorBilinear ψ).map_add φ₁ φ₂
  tensor_smul_left := by
    intros a ψ φ
    have h :=
      congrArg (fun L : Qubit →ₗ[ℂ] QubitPair => L φ)
        (qubitTensorBilinear.map_smul a ψ)
    exact h
  tensor_smul_right := by
    intros a ψ φ
    exact (qubitTensorBilinear ψ).map_smul a φ
  inner_tensor := by
    intro ψ₁ ψ₂ φ₁ φ₂
    simp [qubitTensorBilinear, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_four,
      Fin.sum_univ_two, EuclideanSpace.single_apply]
    ring_nf

/-- A Bell state specification for a given qubit basis and tensor product structure.
    This captures the structure of maximally entangled two-qubit states. -/
structure BellState (basis : QubitBasis) (T : TensorProductSpace Qubit Qubit) where
  /-- The Bell state vector in the tensor product space -/
  state : T.carrier
  /-- Bell state has unit norm -/
  normalized : ‖state‖ = 1
  /-- Bell state has the singlet structure (|01⟩ - |10⟩)/√2 -/
  singlet_form : ∃ (c : ℂ), Complex.normSq c = 1 / 2 ∧
    state = c • ((basis.ket0 ⊗[T] basis.ket1) + ((-1 : ℂ) • (basis.ket1 ⊗[T] basis.ket0)))

/-- Bell state as a pure state -/
def BellState.toPureState {basis : QubitBasis} {T : TensorProductSpace Qubit Qubit}
    (b : BellState basis T) : PureState T.carrier :=
  ⟨b.state, b.normalized⟩

end PhysicsLogic.Quantum
