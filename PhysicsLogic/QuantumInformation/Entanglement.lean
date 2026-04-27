import PhysicsLogic.Quantum
import PhysicsLogic.QuantumInformation.Correlations

namespace PhysicsLogic.QuantumInformation

open Quantum QuantumInformation

/-- Finite two-qubit product projector kernel
`(|i⟩⟨i|) ⊗ (|j⟩⟨j|)` in the computational basis. -/
noncomputable def productProjectorKernel (i j : Fin 2) : TwoQubitMatrixKernel :=
  fun a b a' b' =>
    computationalProjectorKernel i a a' * computationalProjectorKernel j b b'

/-- Tracing out the second qubit of a finite product projector recovers the
first factor. -/
theorem partialTraceSecond_productProjectorKernel_eq_left (i j : Fin 2) :
    partialTraceSecondMatrix (productProjectorKernel i j) =
      computationalProjectorKernel i := by
  ext a a'
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases a' <;>
    simp [partialTraceSecondMatrix, productProjectorKernel, computationalProjectorKernel]

/-- Tracing out the first qubit of a finite product projector recovers the
second factor. -/
theorem partialTraceFirst_productProjectorKernel_eq_right (i j : Fin 2) :
    partialTraceFirstMatrix (productProjectorKernel i j) =
      computationalProjectorKernel j := by
  ext b b'
  fin_cases i <;> fin_cases j <;> fin_cases b <;> fin_cases b' <;>
    simp [partialTraceFirstMatrix, productProjectorKernel, computationalProjectorKernel]

/-- Structure for entanglement theory on bipartite systems -/
structure EntanglementTheory {H1 H2 : Type _}
    [QuantumStateSpace H1] [QuantumStateSpace H2]
    (T : TensorProductSpace H1 H2) where
  /-- A state is separable (not entangled) -/
  Separable : DensityOperator T.carrier → Prop
  /-- Entanglement of formation -/
  entanglementOfFormation : DensityOperator T.carrier → ℝ
  /-- Entanglement of distillation -/
  entanglementOfDistillation : DensityOperator T.carrier → ℝ
  /-- Squashed entanglement -/
  squashedEntanglement : DensityOperator T.carrier → ℝ
  /-- Logarithmic negativity -/
  logarithmicNegativity : DensityOperator T.carrier → ℝ
  /-- The set of separable states is nonempty -/
  separable_nonempty : ∃ (rho : DensityOperator T.carrier), Separable rho
  /-- Entanglement measures are nonnegative on density operators. -/
  entanglementOfFormation_nonnegative :
    ∀ rho : DensityOperator T.carrier, 0 ≤ entanglementOfFormation rho
  entanglementOfDistillation_nonnegative :
    ∀ rho : DensityOperator T.carrier, 0 ≤ entanglementOfDistillation rho
  squashedEntanglement_nonnegative :
    ∀ rho : DensityOperator T.carrier, 0 ≤ squashedEntanglement rho
  logarithmicNegativity_nonnegative :
    ∀ rho : DensityOperator T.carrier, 0 ≤ logarithmicNegativity rho
  /-- Separable states have zero EoF -/
  separable_zero_entanglement : ∀ (rho : DensityOperator T.carrier),
    Separable rho → entanglementOfFormation rho = 0
  /-- Separable states have zero distillable entanglement. -/
  separable_zero_distillable : ∀ (rho : DensityOperator T.carrier),
    Separable rho → entanglementOfDistillation rho = 0
  /-- Separable states have zero squashed entanglement. -/
  separable_zero_squashed : ∀ (rho : DensityOperator T.carrier),
    Separable rho → squashedEntanglement rho = 0
  /-- Separable states have zero logarithmic negativity. -/
  separable_zero_logarithmicNegativity : ∀ (rho : DensityOperator T.carrier),
    Separable rho → logarithmicNegativity rho = 0
  /-- Distillable entanglement is bounded by entanglement of formation. -/
  distillation_le_formation : ∀ (rho : DensityOperator T.carrier),
    entanglementOfDistillation rho ≤ entanglementOfFormation rho

/-- Structure for LOCC operations on bipartite systems -/
structure LOCCTheory {H1 H2 : Type _}
    [QuantumStateSpace H1] [QuantumStateSpace H2]
    (T : TensorProductSpace H1 H2)
    (et : EntanglementTheory T) where
  /-- Type of LOCC operations -/
  LOCC : Type _
  /-- Apply LOCC operation -/
  applyLOCC : LOCC → DensityOperator T.carrier → DensityOperator T.carrier
  /-- LOCC operations cannot create entanglement from separable input states. -/
  separable_preserving :
    ∀ (op : LOCC) (rho : DensityOperator T.carrier),
      et.Separable rho -> et.Separable (applyLOCC op rho)
  /-- Entanglement of formation is monotone under LOCC. -/
  entanglementOfFormation_monotone :
    ∀ (op : LOCC) (rho : DensityOperator T.carrier),
      et.entanglementOfFormation (applyLOCC op rho) ≤ et.entanglementOfFormation rho

/-- Existence statement for separable states with nonzero quantum discord.
Werner-state and related examples should instantiate this with an explicit
density operator, not by a global assumption discharge. -/
def SeparableDiscordNonzero
    (et : EntanglementTheory qubitTensorProduct)
    (bc : BipartiteCorrelations qubitTensorProduct (cm : CorrelationMeasures QubitPair)) :
    Prop :=
  ∃ (rho : DensityOperator QubitPair), et.Separable rho ∧ bc.quantumDiscord rho > 0

/-- Concrete witness package for a separable state with nonzero discord. -/
structure SeparableDiscordWitness
    (et : EntanglementTheory qubitTensorProduct)
    (bc : BipartiteCorrelations qubitTensorProduct (cm : CorrelationMeasures QubitPair)) where
  rho : DensityOperator QubitPair
  separable : et.Separable rho
  discord_pos : bc.quantumDiscord rho > 0

/-- A concrete witness gives the corresponding existence statement. -/
def SeparableDiscordWitness.exists_nonzero
    {et : EntanglementTheory qubitTensorProduct}
    {bc : BipartiteCorrelations qubitTensorProduct (cm : CorrelationMeasures QubitPair)}
    (w : SeparableDiscordWitness et bc) :
    ∃ (rho : DensityOperator QubitPair),
      et.Separable rho ∧ bc.quantumDiscord rho > 0 :=
  ⟨w.rho, w.separable, w.discord_pos⟩

-- Note: Bound entanglement does NOT exist for 2×2 systems (qubit pairs).
-- The PPT criterion is necessary and sufficient for 2×2 and 2×3 systems
-- (Horodecki 1996), so all PPT states are separable and all entangled states
-- are distillable. Bound entanglement requires higher-dimensional systems
-- (e.g., 3×3, see Horodecki 1998).

variable {H1 H2 : Type _} [QuantumStateSpace H1] [QuantumStateSpace H2]

/-- Distillable entanglement is less than EoF.

    This is a THEOREM (provable from entanglement theory), not an axiom itself. -/
theorem distillation_less_than_formation
  (T : TensorProductSpace H1 H2)
  (et : EntanglementTheory T)
  (rho : DensityOperator T.carrier) :
  et.entanglementOfDistillation rho ≤ et.entanglementOfFormation rho := by
  exact et.distillation_le_formation rho

/-- LOCC cannot increase entanglement (monotonicity).

    This is a THEOREM (provable from LOCC theory), not an axiom itself. -/
theorem locc_monotone
  (T : TensorProductSpace H1 H2)
  (et : EntanglementTheory T)
  (lt : LOCCTheory T et)
  (rho : DensityOperator T.carrier)
  (locc_op : lt.LOCC) :
  et.entanglementOfFormation (lt.applyLOCC locc_op rho) ≤ et.entanglementOfFormation rho := by
  exact lt.entanglementOfFormation_monotone locc_op rho

/-- LOCC cannot create entanglement from separable states.

    This is a THEOREM (provable from LOCC theory), not an axiom itself. -/
theorem locc_preserves_separability
  (T : TensorProductSpace H1 H2)
  (et : EntanglementTheory T)
  (lt : LOCCTheory T et)
  (rho : DensityOperator T.carrier)
  (h : et.Separable rho)
  (locc_op : lt.LOCC) :
  et.Separable (lt.applyLOCC locc_op rho) := by
  exact lt.separable_preserving locc_op rho h

end PhysicsLogic.QuantumInformation
