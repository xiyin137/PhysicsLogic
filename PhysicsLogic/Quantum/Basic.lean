import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic

namespace PhysicsLogic.Quantum

set_option autoImplicit false

/-- A quantum state space (abstract Hilbert space) -/
class QuantumStateSpace (H : Type _) extends
  NormedAddCommGroup H,
  InnerProductSpace ℂ H,
  CompleteSpace H

/-- 2-dimensional complex Hilbert space (qubit) -/
abbrev Qubit := EuclideanSpace ℂ (Fin 2)

/-- n-dimensional complex Hilbert space -/
abbrev FiniteDimQuantum (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Qubit is a quantum state space -/
noncomputable instance : QuantumStateSpace Qubit := {}

/-- Finite dimensional systems are quantum state spaces -/
noncomputable instance (n : ℕ) : QuantumStateSpace (FiniteDimQuantum n) := {}

/-- Pure state (normalized vector) -/
structure PureState (H : Type _) [QuantumStateSpace H] where
  vec : H
  normalized : ‖vec‖ = 1

/-- Two nonzero state vectors represent the same pure quantum state when they
differ by a unit complex phase. This keeps the library from confusing a Hilbert
space vector representative with the physical ray it represents. -/
def PhaseEquivalent {H : Type _} [QuantumStateSpace H] (ψ φ : H) : Prop :=
  ∃ phase : ℂ, ‖phase‖ = 1 ∧ φ = phase • ψ

def PureState.phaseEquivalent {H : Type _} [QuantumStateSpace H]
    (ψ φ : PureState H) : Prop :=
  PhaseEquivalent ψ.vec φ.vec

theorem PureState.phaseEquivalent_refl {H : Type _} [QuantumStateSpace H]
    (ψ : PureState H) : ψ.phaseEquivalent ψ := by
  exact ⟨1, norm_one, by simp⟩

theorem PhaseEquivalent.symm {H : Type _} [QuantumStateSpace H]
    {ψ φ : H} (h : PhaseEquivalent ψ φ) : PhaseEquivalent φ ψ := by
  rcases h with ⟨phase, hnorm, hvec⟩
  have hphase_ne : phase ≠ 0 := by
    intro hzero
    have hnorm0 : ‖phase‖ = 0 := by
      rw [hzero]
      exact norm_zero
    rw [hnorm] at hnorm0
    norm_num at hnorm0
  refine ⟨phase⁻¹, ?_, ?_⟩
  · simp [hnorm]
  · rw [hvec]
    simp [hphase_ne]

theorem PhaseEquivalent.trans {H : Type _} [QuantumStateSpace H]
    {ψ φ χ : H}
    (h₁ : PhaseEquivalent ψ φ) (h₂ : PhaseEquivalent φ χ) :
    PhaseEquivalent ψ χ := by
  rcases h₁ with ⟨phase₁, hnorm₁, hvec₁⟩
  rcases h₂ with ⟨phase₂, hnorm₂, hvec₂⟩
  refine ⟨phase₂ * phase₁, ?_, ?_⟩
  · rw [norm_mul, hnorm₂, hnorm₁]
    norm_num
  · rw [hvec₂, hvec₁]
    simp [mul_smul]

theorem PureState.phaseEquivalent_symm {H : Type _} [QuantumStateSpace H]
    {ψ φ : PureState H} (h : ψ.phaseEquivalent φ) : φ.phaseEquivalent ψ :=
  PhaseEquivalent.symm h

theorem PureState.phaseEquivalent_trans {H : Type _} [QuantumStateSpace H]
    {ψ φ χ : PureState H}
    (h₁ : ψ.phaseEquivalent φ) (h₂ : φ.phaseEquivalent χ) :
    ψ.phaseEquivalent χ :=
  PhaseEquivalent.trans h₁ h₂

/-- The setoid implementing the physical ray quotient for pure states. -/
def PureState.phaseSetoid (H : Type _) [QuantumStateSpace H] :
    Setoid (PureState H) where
  r := PureState.phaseEquivalent
  iseqv :=
    { refl := PureState.phaseEquivalent_refl
      symm := by
        intro ψ φ h
        exact PureState.phaseEquivalent_symm h
      trans := by
        intro ψ φ χ h₁ h₂
        exact PureState.phaseEquivalent_trans h₁ h₂ }

/-- A pure physical state is a quotient of normalized Hilbert-space vectors by
unit complex phase. This deliberately has quotient semantics: arbitrary
user-supplied predicates cannot enlarge the physical equivalence class. -/
def PureStateRay (H : Type _) [QuantumStateSpace H] : Type _ :=
  Quotient (PureState.phaseSetoid H)

namespace PureStateRay

/-- Form the physical ray represented by a normalized vector. -/
def mk {H : Type _} [QuantumStateSpace H] (ψ : PureState H) : PureStateRay H :=
  Quotient.mk (PureState.phaseSetoid H) ψ

theorem mk_eq_of_phaseEquivalent {H : Type _} [QuantumStateSpace H]
    {ψ φ : PureState H} (h : ψ.phaseEquivalent φ) :
    mk ψ = mk φ :=
  Quotient.sound h

theorem mk_eq_iff_phaseEquivalent {H : Type _} [QuantumStateSpace H]
    {ψ φ : PureState H} :
    mk ψ = mk φ ↔ ψ.phaseEquivalent φ :=
  Quotient.eq

end PureStateRay

def PureState.toRay {H : Type _} [QuantumStateSpace H] (ψ : PureState H) :
    PureStateRay H :=
  PureStateRay.mk ψ

/-- Inner product (probability amplitude).

Convention: this is Mathlib's complex inner product, conjugate-linear in the
first argument and linear in the second:
`⟪a • ψ, φ⟫ = star a * ⟪ψ, φ⟫` and
`⟪ψ, a • φ⟫ = a * ⟪ψ, φ⟫`. This matches bra-ket amplitudes when
`ψ` is read as the bra representative and `φ` as the ket representative. -/
noncomputable def innerProduct {H : Type _} [QuantumStateSpace H] (ψ φ : H) : ℂ :=
  @inner ℂ H _ ψ φ

/-- Superposition principle -/
noncomputable def superposition {H : Type _} [QuantumStateSpace H]
    (α β : ℂ) (ψ φ : H) : H :=
  α • ψ + β • φ

/-- A computational basis for a qubit consists of two orthonormal vectors
    that span the space. -/
structure QubitBasis where
  /-- The |0⟩ basis state -/
  ket0 : Qubit
  /-- The |1⟩ basis state -/
  ket1 : Qubit
  /-- |0⟩ is normalized -/
  ket0_normalized : ‖ket0‖ = 1
  /-- |1⟩ is normalized -/
  ket1_normalized : ‖ket1‖ = 1
  /-- Orthogonality: ⟨0|1⟩ = 0 -/
  orthogonal : @inner ℂ Qubit _ ket0 ket1 = 0
  /-- Completeness: any qubit can be written as a superposition -/
  complete : ∀ (ψ : Qubit), ∃ (α β : ℂ), ψ = superposition α β ket0 ket1

/-- The standard computational basis using the canonical basis vectors -/
noncomputable def standardBasis : QubitBasis where
  ket0 := EuclideanSpace.single 0 1
  ket1 := EuclideanSpace.single 1 1
  ket0_normalized := by simp [EuclideanSpace.norm_single]
  ket1_normalized := by simp [EuclideanSpace.norm_single]
  orthogonal := by
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]
    simp
  complete := fun ψ => by
    use ψ 0, ψ 1
    ext i
    simp only [superposition]
    fin_cases i <;> simp

namespace QubitBasis

variable (basis : QubitBasis)

/-- Get |0⟩ as a pure state -/
def pureKet0 : PureState Qubit := ⟨basis.ket0, basis.ket0_normalized⟩

/-- Get |1⟩ as a pure state -/
def pureKet1 : PureState Qubit := ⟨basis.ket1, basis.ket1_normalized⟩

/-- Decompose a qubit into basis coefficients -/
noncomputable def decompose (ψ : Qubit) : ℂ × ℂ :=
  (@inner ℂ Qubit _ basis.ket0 ψ, @inner ℂ Qubit _ basis.ket1 ψ)

end QubitBasis

end PhysicsLogic.Quantum
