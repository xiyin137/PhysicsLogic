import PhysicsLogic.Quantum
import PhysicsLogic.QuantumInformation.Correlations
import PhysicsLogic.QuantumInformation.PartialTrace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace PhysicsLogic.QuantumInformation

open Quantum

/-- Structure for quantum channel theory between two Hilbert spaces -/
structure ChannelTheory (H1 H2 : Type _)
    [QuantumStateSpace H1] [QuantumStateSpace H2] where
  /-- Type of quantum channels (CPTP maps) -/
  QuantumChannel : Type _
  /-- Apply quantum channel -/
  applyChannel : QuantumChannel → DensityOperator H1 → DensityOperator H2
  /-- Classical capacity of a quantum channel -/
  classicalCapacity : QuantumChannel → ℝ
  /-- Quantum capacity of a channel -/
  quantumCapacity : QuantumChannel → ℝ

/-- Structure for channel operations on a single Hilbert space -/
structure SingleSpaceChannelTheory (H : Type _) [QuantumStateSpace H] where
  /-- Channel theory from H to H -/
  theory : ChannelTheory H H
  /-- Identity channel -/
  identityChannel : theory.QuantumChannel
  /-- Effective finite-dimensional sector used for capacity normalization. -/
  stateDimension : ℕ
  stateDimension_pos : stateDimension > 0
  /-- Maximally mixed state on the chosen finite-dimensional sector. -/
  maximallyMixed : DensityOperator H
  /-- Completely dephased state -/
  dephase : DensityOperator H → DensityOperator H

/-- Structure for composable channels -/
structure ComposableChannels {H1 H2 H3 : Type _}
    [QuantumStateSpace H1] [QuantumStateSpace H2] [QuantumStateSpace H3]
    (ct12 : ChannelTheory H1 H2)
    (ct23 : ChannelTheory H2 H3)
    (ct13 : ChannelTheory H1 H3) where
  /-- Composition of channels -/
  composeChannels : ct23.QuantumChannel → ct12.QuantumChannel → ct13.QuantumChannel

/-- Structure for partial trace as quantum channel -/
structure PartialTraceChannel {H1 H2 : Type _}
    [QuantumStateSpace H1] [QuantumStateSpace H2]
    (T : TensorProductSpace H1 H2)
    (ct : ChannelTheory T.carrier H1) where
  /-- Partial trace is a quantum channel -/
  partialTrace_channel : ct.QuantumChannel

variable {H : Type _} [QuantumStateSpace H]

/-- Holevo bound for the identity channel in a finite-dimensional sector. -/
def HolevoIdentityCapacityBound (sct : SingleSpaceChannelTheory H) : Prop :=
  sct.theory.classicalCapacity sct.identityChannel ≤
    Real.log sct.stateDimension

/-- Explicit imported-mathematics boundary for the Holevo capacity bound. -/
structure HolevoBoundedIdentityChannel (sct : SingleSpaceChannelTheory H) where
  bound : HolevoIdentityCapacityBound sct

/-- Build a qubit vector from its two computational-basis amplitudes. -/
def qubitOfAmplitudes (f : Fin 2 → ℂ) : Qubit :=
  (WithLp.equiv 2 (Fin 2 → ℂ)).symm f

/-- Pure-state Pauli `X` action in the computational basis. -/
def pauliX (ψ : Qubit) : Qubit :=
  qubitOfAmplitudes fun i : Fin 2 =>
    if i = (0 : Fin 2) then ψ (1 : Fin 2) else ψ (0 : Fin 2)

/-- Pure-state Pauli `Z` action in the computational basis. -/
def pauliZ (ψ : Qubit) : Qubit :=
  qubitOfAmplitudes fun i : Fin 2 =>
    if i = (0 : Fin 2) then ψ (0 : Fin 2) else -ψ (1 : Fin 2)

theorem pauliX_add (ψ φ : Qubit) :
    pauliX (ψ + φ) = pauliX ψ + pauliX φ := by
  ext i
  fin_cases i <;> simp [pauliX, qubitOfAmplitudes]

theorem pauliX_smul (a : ℂ) (ψ : Qubit) :
    pauliX (a • ψ) = a • pauliX ψ := by
  ext i
  fin_cases i <;> simp [pauliX, qubitOfAmplitudes]

theorem pauliZ_add (ψ φ : Qubit) :
    pauliZ (ψ + φ) = pauliZ ψ + pauliZ φ := by
  ext i
  fin_cases i
  · simp [pauliZ, qubitOfAmplitudes]
  · simp [pauliZ, qubitOfAmplitudes]
    ring

theorem pauliZ_smul (a : ℂ) (ψ : Qubit) :
    pauliZ (a • ψ) = a • pauliZ ψ := by
  ext i
  fin_cases i <;> simp [pauliZ, qubitOfAmplitudes]

/-- Pauli `X` as a concrete linear operator on qubits. -/
def pauliXLinear : Qubit →ₗ[ℂ] Qubit where
  toFun := pauliX
  map_add' := pauliX_add
  map_smul' := pauliX_smul

/-- Pauli `Z` as a concrete linear operator on qubits. -/
def pauliZLinear : Qubit →ₗ[ℂ] Qubit where
  toFun := pauliZ
  map_add' := pauliZ_add
  map_smul' := pauliZ_smul

theorem pauliX_ket0 :
    pauliX standardBasis.ket0 = standardBasis.ket1 := by
  ext i
  fin_cases i <;> simp [pauliX, qubitOfAmplitudes, standardBasis]

theorem pauliX_ket1 :
    pauliX standardBasis.ket1 = standardBasis.ket0 := by
  ext i
  fin_cases i <;> simp [pauliX, qubitOfAmplitudes, standardBasis]

theorem pauliZ_ket0 :
    pauliZ standardBasis.ket0 = standardBasis.ket0 := by
  ext i
  fin_cases i <;> simp [pauliZ, qubitOfAmplitudes, standardBasis]

theorem pauliZ_ket1 :
    pauliZ standardBasis.ket1 = -standardBasis.ket1 := by
  ext i
  fin_cases i <;> simp [pauliZ, qubitOfAmplitudes, standardBasis]

theorem pauliX_involutive (ψ : Qubit) :
    pauliX (pauliX ψ) = ψ := by
  ext i
  fin_cases i <;> simp [pauliX, qubitOfAmplitudes]

theorem pauliZ_involutive (ψ : Qubit) :
    pauliZ (pauliZ ψ) = ψ := by
  ext i
  fin_cases i <;> simp [pauliZ, qubitOfAmplitudes]

/-- Pauli `X` and `Z` anticommute on every qubit state. -/
theorem pauliX_pauliZ_anticommute (ψ : Qubit) :
    pauliX (pauliZ ψ) = -pauliZ (pauliX ψ) := by
  ext i
  fin_cases i <;> simp [pauliX, pauliZ, qubitOfAmplitudes]

/-- The computational-basis index flip induced by Pauli `X`. -/
def qubitPauliXIndexFlip (i : Fin 2) : Fin 2 :=
  if i = 0 then 1 else 0

/-- Pauli `X` conjugation on finite qubit matrix kernels. -/
noncomputable def qubitKernelPauliXConjugation
    (ρ : QubitMatrixKernel) : QubitMatrixKernel :=
  fun a a' => ρ (qubitPauliXIndexFlip a) (qubitPauliXIndexFlip a')

/-- Pauli `X` conjugation sends the `|0⟩⟨0|` kernel to the `|1⟩⟨1|`
kernel. -/
theorem qubitKernelPauliXConjugation_projector_zero :
    qubitKernelPauliXConjugation (computationalProjectorKernel 0) =
      computationalProjectorKernel 1 := by
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [qubitKernelPauliXConjugation, qubitPauliXIndexFlip,
      computationalProjectorKernel]

/-- Pauli `X` conjugation sends the `|1⟩⟨1|` kernel to the `|0⟩⟨0|`
kernel. -/
theorem qubitKernelPauliXConjugation_projector_one :
    qubitKernelPauliXConjugation (computationalProjectorKernel 1) =
      computationalProjectorKernel 0 := by
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [qubitKernelPauliXConjugation, qubitPauliXIndexFlip,
      computationalProjectorKernel]

/-- Pauli `X` conjugation is involutive on finite qubit matrix kernels. -/
theorem qubitKernelPauliXConjugation_involutive (ρ : QubitMatrixKernel) :
    qubitKernelPauliXConjugation (qubitKernelPauliXConjugation ρ) = ρ := by
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [qubitKernelPauliXConjugation, qubitPauliXIndexFlip]

/-- Computational-basis dephasing on finite qubit matrix kernels.  This keeps
the diagonal density entries and erases the off-diagonal coherences. -/
noncomputable def qubitKernelDephase (ρ : QubitMatrixKernel) : QubitMatrixKernel :=
  fun a a' => if a = a' then ρ a a' else 0

/-- The coherent `|+⟩⟨+|` qubit density kernel in the computational basis. -/
noncomputable def balancedCoherentQubitKernel : QubitMatrixKernel :=
  fun _ _ => (1 / 2 : ℂ)

/-- Computational-basis projectors are fixed by computational-basis dephasing. -/
theorem qubitKernelDephase_computationalProjector (i : Fin 2) :
    qubitKernelDephase (computationalProjectorKernel i) =
      computationalProjectorKernel i := by
  ext a a'
  fin_cases i <;> fin_cases a <;> fin_cases a' <;>
    simp [qubitKernelDephase, computationalProjectorKernel]

/-- Dephasing the coherent `|+⟩⟨+|` kernel gives the maximally mixed qubit
kernel `I / 2`. -/
theorem qubitKernelDephase_balancedCoherent_eq_maximallyMixed :
    qubitKernelDephase balancedCoherentQubitKernel = maximallyMixedQubitKernel := by
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [qubitKernelDephase, balancedCoherentQubitKernel, maximallyMixedQubitKernel]

/-- Finite computational-basis dephasing preserves the qubit matrix trace. -/
theorem qubitKernelDephase_trace_preserving (ρ : QubitMatrixKernel) :
    qubitMatrixTrace (qubitKernelDephase ρ) = qubitMatrixTrace ρ := by
  unfold qubitMatrixTrace
  simp [qubitKernelDephase]

/-- Computational-basis dephasing is an idempotent finite channel. -/
theorem qubitKernelDephase_idempotent (ρ : QubitMatrixKernel) :
    qubitKernelDephase (qubitKernelDephase ρ) = qubitKernelDephase ρ := by
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [qubitKernelDephase]

end PhysicsLogic.QuantumInformation
