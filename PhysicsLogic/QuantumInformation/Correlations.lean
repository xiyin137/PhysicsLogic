import PhysicsLogic.Quantum
import PhysicsLogic.QuantumInformation.Entropy
import Mathlib.Tactic

namespace PhysicsLogic.QuantumInformation

open Quantum

/-- Structure for correlation measures on a single Hilbert space -/
structure CorrelationMeasures (H : Type _) [QuantumStateSpace H] where
  /-- Quantum fidelity F(ρ,σ) -/
  fidelity : DensityOperator H → DensityOperator H → ℝ
  /-- Trace distance D(ρ,σ) -/
  traceDistance : DensityOperator H → DensityOperator H → ℝ
  /-- Fidelity bounds -/
  fidelity_bounds : ∀ (rho sigma : DensityOperator H),
    0 ≤ fidelity rho sigma ∧ fidelity rho sigma ≤ 1
  /-- Fidelity is symmetric -/
  fidelity_symmetric : ∀ (rho sigma : DensityOperator H),
    fidelity rho sigma = fidelity sigma rho
  /-- Pure state fidelity is amplitude squared -/
  pure_fidelity : ∀ (psi phi : PureState H)
    (tracePsi : PureDensityTrace psi) (tracePhi : PureDensityTrace phi),
    fidelity (pureToDensity psi tracePsi) (pureToDensity phi tracePhi) =
      bornRule psi phi
  /-- Trace distance bounds -/
  trace_distance_bounds : ∀ (rho sigma : DensityOperator H),
    0 ≤ traceDistance rho sigma ∧ traceDistance rho sigma ≤ 1
  /-- Trace distance is a metric (triangle inequality) -/
  trace_distance_triangle : ∀ (rho sigma tau : DensityOperator H),
    traceDistance rho tau ≤ traceDistance rho sigma + traceDistance sigma tau
  /-- Fuchs-van de Graaf lower bound -/
  fuchs_van_de_graaf_lower : ∀ (rho sigma : DensityOperator H),
    1 - fidelity rho sigma ≤ traceDistance rho sigma
  /-- Fuchs-van de Graaf upper bound -/
  fuchs_van_de_graaf_upper : ∀ (rho sigma : DensityOperator H),
    traceDistance rho sigma ≤ Real.sqrt (1 - (fidelity rho sigma)^2)

/-- Structure for bipartite correlation theory -/
structure BipartiteCorrelations {H1 H2 : Type _}
    [QuantumStateSpace H1] [QuantumStateSpace H2]
    (T : TensorProductSpace H1 H2)
    (cm : CorrelationMeasures T.carrier) where
  /-- Mutual information for a tensor product state -/
  mutualInformation : DensityOperator T.carrier → ℝ
  /-- Quantum discord for a tensor product state -/
  quantumDiscord : DensityOperator T.carrier → ℝ
  /-- Mutual information is non-negative -/
  mutual_information_nonneg : ∀ (rho : DensityOperator T.carrier),
    mutualInformation rho ≥ 0
  /-- Discord is non-negative -/
  discord_nonneg : ∀ (rho : DensityOperator T.carrier),
    quantumDiscord rho ≥ 0
  /-- Discord bounded by mutual information -/
  discord_bound : ∀ (rho : DensityOperator T.carrier),
    quantumDiscord rho ≤ mutualInformation rho

/-- Rank-one computational-basis kernel `|i⟩⟨i|` for the finite qubit matrix
substrate. -/
noncomputable def computationalProjectorKernel (i : Fin 2) : QubitMatrixKernel :=
  fun a a' => if a = i ∧ a' = i then 1 else 0

/-- Hilbert-Schmidt overlap of two finite qubit kernels.  For pure projector
kernels this is the squared transition amplitude. -/
noncomputable def qubitKernelHilbertSchmidtOverlap
    (ρ σ : QubitMatrixKernel) : ℂ :=
  ∑ a : Fin 2, ∑ a' : Fin 2, star (ρ a a') * σ a a'

/-- Fidelity-like finite pure-kernel overlap, written as the squared complex
modulus of the Hilbert-Schmidt overlap. -/
noncomputable def qubitKernelPureFidelity
    (ρ σ : QubitMatrixKernel) : ℝ :=
  (qubitKernelHilbertSchmidtOverlap ρ σ).re ^ 2 +
    (qubitKernelHilbertSchmidtOverlap ρ σ).im ^ 2

/-- Trace distance specialized to diagonal qubit kernels, i.e. the total
variation distance of the two displayed diagonal probability vectors. -/
noncomputable def diagonalQubitKernelTraceDistance
    (ρ σ : QubitMatrixKernel) : ℝ :=
  (1 / 2) * (|((ρ 0 0 - σ 0 0).re)| + |((ρ 1 1 - σ 1 1).re)|)

/-- Computational-basis projector kernels have Kronecker-delta
Hilbert-Schmidt overlap. -/
theorem computationalProjectorKernel_overlap_eq_ite (i j : Fin 2) :
    qubitKernelHilbertSchmidtOverlap
      (computationalProjectorKernel i) (computationalProjectorKernel j) =
      if i = j then 1 else 0 := by
  fin_cases i
  · fin_cases j
    · simp [qubitKernelHilbertSchmidtOverlap, computationalProjectorKernel]
    · simp [qubitKernelHilbertSchmidtOverlap, computationalProjectorKernel]
  · fin_cases j
    · simp [qubitKernelHilbertSchmidtOverlap, computationalProjectorKernel]
    · simp [qubitKernelHilbertSchmidtOverlap, computationalProjectorKernel]

/-- Orthogonal computational-basis projector kernels have zero pure-kernel
fidelity. -/
theorem computationalProjectorKernel_zero_one_fidelity :
    qubitKernelPureFidelity
      (computationalProjectorKernel 0) (computationalProjectorKernel 1) = 0 := by
  unfold qubitKernelPureFidelity
  rw [computationalProjectorKernel_overlap_eq_ite]
  simp

/-- Orthogonal computational-basis projector kernels have diagonal trace
distance one. -/
theorem computationalProjectorKernel_zero_one_traceDistance :
    diagonalQubitKernelTraceDistance
      (computationalProjectorKernel 0) (computationalProjectorKernel 1) = 1 := by
  unfold diagonalQubitKernelTraceDistance computationalProjectorKernel
  simp
  norm_num

/-- Structure for tripartite correlation theory -/
structure TripartiteCorrelations {HA HB HC : Type _}
    [QuantumStateSpace HA] [QuantumStateSpace HB] [QuantumStateSpace HC]
    (T_BC : TensorProductSpace HB HC)
    (T_A_BC : TensorProductSpace HA T_BC.carrier) where
  /-- Conditional mutual information I(A:B|C) -/
  conditionalMutualInformation : DensityOperator T_A_BC.carrier → ℝ
  /-- Bipartite mutual information I(A:B) extracted from the tripartite state. -/
  mutualInformationAB : DensityOperator T_A_BC.carrier → ℝ
  /-- Bipartite mutual information I(A:C) extracted from the tripartite state. -/
  mutualInformationAC : DensityOperator T_A_BC.carrier → ℝ
  /-- Bipartite mutual information I(B:C) extracted from the tripartite state. -/
  mutualInformationBC : DensityOperator T_A_BC.carrier → ℝ
  /-- Quantum CMI is non-negative (consequence of SSA) -/
  quantum_cmi_nonneg : ∀ (rho : DensityOperator T_A_BC.carrier),
    conditionalMutualInformation rho ≥ 0
  /-- Monogamy inequality evaluated on physical tripartite states. -/
  monogamy_inequality : ∀ (rho : DensityOperator T_A_BC.carrier),
    mutualInformationAB rho + mutualInformationAC rho ≥ mutualInformationBC rho

/-- Uhlmann's theorem structure: fidelity achieved by purifications -/
structure UhlmannTheorem (H : Type _) [QuantumStateSpace H]
    (T : TensorProductSpace H H) (cm : CorrelationMeasures H) where
  /-- Uhlmann's theorem: fidelity achieved by purifications -/
  uhlmann : ∀ (rho sigma : DensityOperator H),
    ∃ (psi phi : PureState T.carrier),
      cm.fidelity rho sigma = bornRule psi phi

end PhysicsLogic.QuantumInformation
