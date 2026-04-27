import PhysicsLogic.Quantum.Basic
import PhysicsLogic.Units.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

namespace PhysicsLogic.Quantum

/-- Density operator for mixed states.
    A density operator ρ is a positive semi-definite, trace-one operator. -/
structure DensityOperator (H : Type _) [QuantumStateSpace H] where
  /-- The operator as a function -/
  op : H → H
  /-- Linearity -/
  linear : ∀ (a : ℂ) (ψ φ : H), op (a • ψ + φ) = a • op ψ + op φ
  /-- Self-adjoint: ⟨ψ|ρφ⟩ = ⟨ρψ|φ⟩ -/
  self_adjoint : ∀ (ψ φ : H), @inner ℂ H _ ψ (op φ) = @inner ℂ H _ (op ψ) φ
  /-- Positive semi-definite: ⟨ψ|ρ|ψ⟩ ≥ 0 -/
  positive : ∀ (ψ : H), 0 ≤ (@inner ℂ H _ ψ (op ψ)).re
  /-- Abstract trace functional used in this interface. -/
  traceFunctional : (H → H) → ℝ
  /-- Unit-trace normalization. -/
  trace_one : traceFunctional op = 1

/- Convert pure state to density operator: ρ = |ψ⟩⟨ψ|. -/
/-- Rank-one operator underlying the pure-state density construction. -/
noncomputable def pureToDensityOp {H : Type _} [QuantumStateSpace H]
    (ψ : PureState H) (φ : H) : H :=
  (@inner ℂ H _ ψ.vec φ) • ψ.vec

/-- The rank-one pure-state density operator is complex-linear. -/
theorem pureToDensityOp_linear {H : Type _} [QuantumStateSpace H]
    (ψ : PureState H) :
    ∀ (a : ℂ) (φ₁ φ₂ : H),
      pureToDensityOp ψ (a • φ₁ + φ₂) =
        a • pureToDensityOp ψ φ₁ + pureToDensityOp ψ φ₂ := by
  intros a φ₁ φ₂
  simp [pureToDensityOp, inner_add_right, inner_smul_right, add_smul, smul_smul]

/-- The rank-one pure-state density operator is self-adjoint. -/
theorem pureToDensityOp_self_adjoint {H : Type _} [QuantumStateSpace H]
    (ψ : PureState H) :
    ∀ (φ₁ φ₂ : H),
      @inner ℂ H _ φ₁ (pureToDensityOp ψ φ₂) =
        @inner ℂ H _ (pureToDensityOp ψ φ₁) φ₂ := by
  intro φ₁ φ₂
  simp [pureToDensityOp, inner_smul_right, inner_smul_left]
  ring

/-- The rank-one pure-state density operator is positive semidefinite. -/
theorem pureToDensityOp_positive {H : Type _} [QuantumStateSpace H]
    (ψ : PureState H) :
    ∀ (φ : H), 0 ≤ (@inner ℂ H _ φ (pureToDensityOp ψ φ)).re := by
  intro φ
  have hre : (@inner ℂ H _ φ ψ.vec).re = (@inner ℂ H _ ψ.vec φ).re := by
    exact inner_re_symm (𝕜 := ℂ) φ ψ.vec
  have him : (@inner ℂ H _ φ ψ.vec).im = -(@inner ℂ H _ ψ.vec φ).im := by
    exact inner_im_symm (𝕜 := ℂ) φ ψ.vec
  simp [pureToDensityOp, inner_smul_right, hre, him]
  nlinarith [sq_nonneg (@inner ℂ H _ ψ.vec φ).re,
    sq_nonneg (@inner ℂ H _ ψ.vec φ).im]

/-- Trace data for a pure-state density operator.

Self-adjointness and positivity are derived from `pureToDensityOp`; the only
remaining datum is the trace functional's normalization on this rank-one
operator. -/
structure PureDensityTrace {H : Type _} [QuantumStateSpace H]
    (ψ : PureState H) where
  traceFunctional : (H → H) → ℝ
  trace_one : traceFunctional (pureToDensityOp ψ) = 1

/-- Convert pure state to density operator: ρ = |ψ⟩⟨ψ| -/
noncomputable def pureToDensity {H : Type _} [QuantumStateSpace H]
    (ψ : PureState H) (trace : PureDensityTrace ψ) :
    DensityOperator H where
  op := pureToDensityOp ψ
  linear := pureToDensityOp_linear ψ
  self_adjoint := pureToDensityOp_self_adjoint ψ
  positive := pureToDensityOp_positive ψ
  traceFunctional := trace.traceFunctional
  trace_one := trace.trace_one

/-- Unitary operator preserves inner products.
    U is unitary if ⟨Uψ|Uφ⟩ = ⟨ψ|φ⟩ for all ψ, φ. -/
structure UnitaryOp (H : Type _) [QuantumStateSpace H] where
  /-- The unitary operator as a function -/
  op : H → H
  /-- Linearity -/
  linear : ∀ (a : ℂ) (ψ φ : H), op (a • ψ + φ) = a • op ψ + op φ
  /-- Unitarity: preserves inner product -/
  unitary : ∀ (ψ φ : H), @inner ℂ H _ (op ψ) (op φ) = @inner ℂ H _ ψ φ

/-- Apply unitary operator to a state -/
def applyUnitary {H : Type _} [QuantumStateSpace H] (U : UnitaryOp H) (ψ : H) : H :=
  U.op ψ

/-- Antiunitary operator on a quantum state space.

Time reversal, CPT/PCT, and Tomita-Takesaki modular conjugation are antilinear,
not unitary-linear, operations. Keeping this as a separate structure prevents
the library from silently encoding antiunitary symmetries as ordinary unitary
maps. -/
structure AntiUnitaryOp (H : Type _) [QuantumStateSpace H] where
  /-- The antiunitary operator as a function. -/
  op : H → H
  /-- Antilinearity over complex scalars. -/
  antilinear :
    ∀ (a : ℂ) (ψ φ : H), op (a • ψ + φ) = (starRingEnd ℂ a) • op ψ + op φ
  /-- Antiunitarity: inner products are complex-conjugated. -/
  antiunitary :
    ∀ (ψ φ : H), @inner ℂ H _ (op ψ) (op φ) =
      (starRingEnd ℂ) (@inner ℂ H _ ψ φ)

/-- Apply an antiunitary operator to a state. -/
def applyAntiUnitary {H : Type _} [QuantumStateSpace H]
    (A : AntiUnitaryOp H) (ψ : H) : H :=
  A.op ψ

/-- Unitary operators preserve norms -/
theorem unitary_preserves_norm {H : Type _} [QuantumStateSpace H]
    (U : UnitaryOp H) (ψ : H) :
    ‖applyUnitary U ψ‖ = ‖ψ‖ := by
  have h_inner :
      @inner ℂ H _ (applyUnitary U ψ) (applyUnitary U ψ) = @inner ℂ H _ ψ ψ := by
    simpa [applyUnitary] using U.unitary ψ ψ
  have h_sq : ‖applyUnitary U ψ‖ ^ (2 : ℕ) = ‖ψ‖ ^ (2 : ℕ) := by
    calc
      ‖applyUnitary U ψ‖ ^ (2 : ℕ) =
          (@inner ℂ H _ (applyUnitary U ψ) (applyUnitary U ψ)).re := by
            simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) (x := applyUnitary U ψ))
      _ = (@inner ℂ H _ ψ ψ).re := by
            simpa using congrArg Complex.re h_inner
      _ = ‖ψ‖ ^ (2 : ℕ) := by
            simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) (x := ψ)).symm
  exact (sq_eq_sq₀ (norm_nonneg (applyUnitary U ψ)) (norm_nonneg ψ)).1 h_sq

/-- Unitary operators map pure states to pure states -/
def UnitaryOp.applyPure {H : Type _} [QuantumStateSpace H]
    (U : UnitaryOp H) (ψ : PureState H) :
    PureState H where
  vec := U.op ψ.vec
  normalized := by
    have h := unitary_preserves_norm U ψ.vec
    unfold applyUnitary at h
    rw [h, ψ.normalized]

/-- Time evolution structure: a one-parameter family of unitaries satisfying group law -/
structure TimeEvolution (H : Type _) [QuantumStateSpace H] where
  /-- Unitary at time t -/
  U : TimeScale → UnitaryOp H
  /-- U(0) = I -/
  at_zero : ∀ ψ : H, (U 0).op ψ = ψ
  /-- Group law: U(s+t) = U(s)U(t) -/
  composition : ∀ (s t : TimeScale) (ψ : H), (U (s + t)).op ψ = (U s).op ((U t).op ψ)

/-- Apply time evolution to a state -/
def TimeEvolution.evolve {H : Type _} [QuantumStateSpace H]
    (T : TimeEvolution H) (t : TimeScale) (ψ : H) : H :=
  (T.U t).op ψ

/-- Dimensionless one-parameter unitary evolution.

This is the Stone-theorem-facing structural object: a real-parameter group of
unitaries. The Hamiltonian/generator may be imported later as mathematical
support; the group law itself is part of the physics interface. -/
structure UnitaryEvolution (H : Type _) [QuantumStateSpace H] where
  evolution : ℝ → UnitaryOp H
  at_zero : ∀ ψ : H, (evolution 0).op ψ = ψ
  composition : ∀ (s t : ℝ) (ψ : H),
    (evolution (s + t)).op ψ = (evolution s).op ((evolution t).op ψ)

/-- Apply a one-parameter unitary evolution to a state. -/
def UnitaryEvolution.evolve {H : Type _} [QuantumStateSpace H]
    (U : UnitaryEvolution H) (t : ℝ) (ψ : H) : H :=
  (U.evolution t).op ψ

end PhysicsLogic.Quantum
