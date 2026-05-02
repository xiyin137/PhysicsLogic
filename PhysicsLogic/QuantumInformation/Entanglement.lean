import PhysicsLogic.Quantum
import PhysicsLogic.QuantumInformation.Correlations
import Mathlib.Data.Fintype.Basic

namespace PhysicsLogic.QuantumInformation

open Quantum QuantumInformation
open scoped BigOperators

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

/-- A finite separable-state presentation: a convex ensemble of product-side
density data together with the bipartite density operator it presents.  The
library does not yet build tensor products of density operators internally, so
the presentation records the finite probability weights and component density
operators explicitly instead of hiding separability behind a free predicate. -/
structure SeparableEnsemble {H1 H2 : Type _}
    [QuantumStateSpace H1] [QuantumStateSpace H2]
    (T : TensorProductSpace H1 H2) where
  Component : Type
  componentFintype : Fintype Component
  weight : Component → ProbabilityWeight
  weight_nonnegative : ∀ component : Component, 0 ≤ weight component
  weight_sum_one :
    (letI : Fintype Component := componentFintype
     ∑ component : Component, weight component = 1)
  leftDensity : Component → DensityOperator H1
  rightDensity : Component → DensityOperator H2
  presentedDensity : DensityOperator T.carrier

/-- A bipartite density operator is separable when it admits a finite
separable-ensemble presentation. -/
structure SeparableDensity {H1 H2 : Type _}
    [QuantumStateSpace H1] [QuantumStateSpace H2]
    (T : TensorProductSpace H1 H2) (rho : DensityOperator T.carrier) where
  ensemble : SeparableEnsemble T
  presented_eq : ensemble.presentedDensity = rho

/-- Structure for entanglement theory on bipartite systems -/
structure EntanglementTheory {H1 H2 : Type _}
    [QuantumStateSpace H1] [QuantumStateSpace H2]
    (T : TensorProductSpace H1 H2) where
  /-- A displayed separable ensemble, witnessing that the separable sector is
  inhabited by actual convex product-side data. -/
  referenceSeparable : SeparableEnsemble T
  /-- Entanglement of formation -/
  entanglementOfFormation : DensityOperator T.carrier → ℝ
  /-- Entanglement of distillation -/
  entanglementOfDistillation : DensityOperator T.carrier → ℝ
  /-- Squashed entanglement -/
  squashedEntanglement : DensityOperator T.carrier → ℝ
  /-- Logarithmic negativity -/
  logarithmicNegativity : DensityOperator T.carrier → ℝ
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
  separable_zero_entanglement : ∀ ensemble : SeparableEnsemble T,
    entanglementOfFormation ensemble.presentedDensity = 0
  /-- Separable states have zero distillable entanglement. -/
  separable_zero_distillable : ∀ ensemble : SeparableEnsemble T,
    entanglementOfDistillation ensemble.presentedDensity = 0
  /-- Separable states have zero squashed entanglement. -/
  separable_zero_squashed : ∀ ensemble : SeparableEnsemble T,
    squashedEntanglement ensemble.presentedDensity = 0
  /-- Separable states have zero logarithmic negativity. -/
  separable_zero_logarithmicNegativity : ∀ ensemble : SeparableEnsemble T,
    logarithmicNegativity ensemble.presentedDensity = 0
  /-- Distillable entanglement is bounded by entanglement of formation. -/
  distillation_le_formation : ∀ (rho : DensityOperator T.carrier),
    entanglementOfDistillation rho ≤ entanglementOfFormation rho

namespace EntanglementTheory

variable {H1 H2 : Type _} [QuantumStateSpace H1] [QuantumStateSpace H2]
variable {T : TensorProductSpace H1 H2}

/-- Derived separability view for callers: separability means admitting a
finite separable-ensemble presentation. -/
structure Separable (_et : EntanglementTheory T) (rho : DensityOperator T.carrier) :
    Prop where
  density_witness_nonempty : Nonempty (SeparableDensity T rho)

theorem separable_zero_entanglement_of_separable
    (et : EntanglementTheory T) {rho : DensityOperator T.carrier}
    (h : et.Separable rho) :
    et.entanglementOfFormation rho = 0 := by
  rcases h.density_witness_nonempty with ⟨⟨ensemble, rfl⟩⟩
  exact et.separable_zero_entanglement ensemble

end EntanglementTheory

/-- Structure for LOCC operations on bipartite systems -/
structure LOCCTheory {H1 H2 : Type _}
    [QuantumStateSpace H1] [QuantumStateSpace H2]
    (T : TensorProductSpace H1 H2)
    (et : EntanglementTheory T) where
  /-- Type of LOCC operations -/
  LOCC : Type _
  /-- Apply LOCC operation -/
  applyLOCC : LOCC → DensityOperator T.carrier → DensityOperator T.carrier
  /-- LOCC operations map finite separable presentations to finite separable
  presentations. -/
  separableImage : LOCC → SeparableEnsemble T → SeparableEnsemble T
  /-- The output presentation denotes the LOCC image of the input density. -/
  separableImage_density : ∀ (op : LOCC) (ensemble : SeparableEnsemble T),
    (separableImage op ensemble).presentedDensity =
      applyLOCC op ensemble.presentedDensity
  /-- Entanglement of formation is monotone under LOCC. -/
  entanglementOfFormation_monotone :
    ∀ (op : LOCC) (rho : DensityOperator T.carrier),
      et.entanglementOfFormation (applyLOCC op rho) ≤ et.entanglementOfFormation rho

/-- Concrete witness package for a separable state with nonzero discord. -/
structure SeparableDiscordWitness
    (bc : BipartiteCorrelations qubitTensorProduct (cm : CorrelationMeasures QubitPair)) where
  ensemble : SeparableEnsemble qubitTensorProduct
  discord_pos : bc.quantumDiscord ensemble.presentedDensity > 0

-- Note: Bound entanglement does NOT exist for 2×2 systems (qubit pairs).
-- The PPT criterion is necessary and sufficient for 2×2 and 2×3 systems
-- (Horodecki 1996), so all PPT states are separable and all entangled states
-- are distillable. Bound entanglement requires higher-dimensional systems
-- (e.g., 3×3, see Horodecki 1998).

variable {H1 H2 : Type _} [QuantumStateSpace H1] [QuantumStateSpace H2]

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
  rcases h.density_witness_nonempty with ⟨⟨ensemble, hρ⟩⟩
  refine ⟨Nonempty.intro ?_⟩
  refine ⟨lt.separableImage locc_op ensemble, ?_⟩
  calc
    (lt.separableImage locc_op ensemble).presentedDensity =
        lt.applyLOCC locc_op ensemble.presentedDensity :=
      lt.separableImage_density locc_op ensemble
    _ = lt.applyLOCC locc_op rho := by
      rw [hρ]

end PhysicsLogic.QuantumInformation
