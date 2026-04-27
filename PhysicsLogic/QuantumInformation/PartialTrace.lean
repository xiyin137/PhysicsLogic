import PhysicsLogic.Quantum
import Mathlib.Tactic

namespace PhysicsLogic.QuantumInformation

open Quantum

/-- Partial trace over second subsystem.
    Given a density operator on the tensor product space, trace out the second subsystem. -/
structure PartialTrace2 {H1 H2 : Type _} [QuantumStateSpace H1] [QuantumStateSpace H2]
    (T : TensorProductSpace H1 H2) where
  /-- The partial trace operation -/
  trace : DensityOperator T.carrier → DensityOperator H1

/-- Partial trace over first subsystem.
    Given a density operator on the tensor product space, trace out the first subsystem. -/
structure PartialTrace1 {H1 H2 : Type _} [QuantumStateSpace H1] [QuantumStateSpace H2]
    (T : TensorProductSpace H1 H2) where
  /-- The partial trace operation -/
  trace : DensityOperator T.carrier → DensityOperator H2

/-- Matrix kernel for a single qubit operator in the computational
basis.  This finite substrate is separate from the abstract `DensityOperator`
interface so partial-trace examples can compute entries explicitly. -/
abbrev QubitMatrixKernel := Fin 2 → Fin 2 → ℂ

/-- Matrix kernel for a two-qubit density operator with row indices `(a,b)` and
column indices `(a',b')`. -/
abbrev TwoQubitMatrixKernel := Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ

/-- Matrix trace on a qubit density kernel. -/
noncomputable def qubitMatrixTrace (ρ : QubitMatrixKernel) : ℂ :=
  ∑ a : Fin 2, ρ a a

/-- Partial trace over the second qubit, written as the finite matrix sum
`ρ_A(a,a') = Σ_b ρ(a,b,a',b)`. -/
noncomputable def partialTraceSecondMatrix
    (ρ : TwoQubitMatrixKernel) : QubitMatrixKernel :=
  fun a a' => ∑ b : Fin 2, ρ a b a' b

/-- Partial trace over the first qubit, written as the finite matrix sum
`ρ_B(b,b') = Σ_a ρ(a,b,a,b')`. -/
noncomputable def partialTraceFirstMatrix
    (ρ : TwoQubitMatrixKernel) : QubitMatrixKernel :=
  fun b b' => ∑ a : Fin 2, ρ a b a b'

/-- The maximally mixed one-qubit matrix `I / 2`. -/
noncomputable def maximallyMixedQubitKernel : QubitMatrixKernel :=
  fun a a' => if a = a' then (1 / 2 : ℂ) else 0

/-- Density matrix of the Bell state `Φ+ = (|00⟩ + |11⟩)/√2`, written as
the outer product in the computational basis. -/
noncomputable def bellPhiPlusKernel : TwoQubitMatrixKernel :=
  fun a b a' b' => if a = b ∧ a' = b' then (1 / 2 : ℂ) else 0

/-- The maximally mixed qubit density has trace one. -/
theorem maximallyMixedQubitKernel_trace_one :
    qubitMatrixTrace maximallyMixedQubitKernel = 1 := by
  simp [qubitMatrixTrace, maximallyMixedQubitKernel]

/-- Tracing out the second qubit of `Φ+` gives the maximally mixed state on
the first qubit. -/
theorem partialTraceSecond_bellPhiPlus_eq_maximallyMixed :
    partialTraceSecondMatrix bellPhiPlusKernel = maximallyMixedQubitKernel := by
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [partialTraceSecondMatrix, bellPhiPlusKernel, maximallyMixedQubitKernel,
      Fin.sum_univ_two]

/-- Tracing out the first qubit of `Φ+` gives the maximally mixed state on the
second qubit. -/
theorem partialTraceFirst_bellPhiPlus_eq_maximallyMixed :
    partialTraceFirstMatrix bellPhiPlusKernel = maximallyMixedQubitKernel := by
  ext b b'
  fin_cases b <;> fin_cases b' <;>
    simp [partialTraceFirstMatrix, bellPhiPlusKernel, maximallyMixedQubitKernel,
      Fin.sum_univ_two]

/-- The Bell `Φ+` reduced state on either qubit has trace one after the finite
partial-trace computation. -/
theorem partialTraceSecond_bellPhiPlus_trace_one :
    qubitMatrixTrace (partialTraceSecondMatrix bellPhiPlusKernel) = 1 := by
  rw [partialTraceSecond_bellPhiPlus_eq_maximallyMixed]
  exact maximallyMixedQubitKernel_trace_one

/-- The Bell `Φ+` reduced state on the second qubit has trace one after the
finite partial-trace computation. -/
theorem partialTraceFirst_bellPhiPlus_trace_one :
    qubitMatrixTrace (partialTraceFirstMatrix bellPhiPlusKernel) = 1 := by
  rw [partialTraceFirst_bellPhiPlus_eq_maximallyMixed]
  exact maximallyMixedQubitKernel_trace_one

end PhysicsLogic.QuantumInformation
