import PhysicsLogic.Quantum
import PhysicsLogic.QuantumInformation.PartialTrace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace PhysicsLogic.QuantumInformation

open Quantum

/-- Structure for von Neumann entropy theory on a Hilbert space -/
structure EntropyTheory (H : Type _) [QuantumStateSpace H] where
  /-- Von Neumann entropy S(ρ) = -Tr(ρ log ρ) -/
  vonNeumannEntropy : DensityOperator H → EntropyMeasure
  /-- Effective Hilbert-space dimension for this entropy model. -/
  stateDimension : ℕ
  /-- The entropy dimension parameter is positive. -/
  stateDimension_pos : 0 < stateDimension
  /-- Convex combination of density operators -/
  convexCombination : ProbabilityWeight → DensityOperator H → DensityOperator H → DensityOperator H
  /-- Relative entropy D(ρ||σ) -/
  relativeEntropy : DensityOperator H → DensityOperator H → EntropyMeasure
  /-- Purity (Tr[ρ²]) -/
  purity : DensityOperator H → ProbabilityWeight
  /-- Von Neumann entropy is non-negative -/
  vonNeumann_nonneg : ∀ (rho : DensityOperator H), vonNeumannEntropy rho ≥ 0
  /-- Pure states have zero entropy -/
  pure_zero_entropy : ∀ (psi : PureState H)
    (trace : PureDensityTrace psi),
    vonNeumannEntropy (pureToDensity psi trace) = 0
  /-- Entropy upper bound set by the model's Hilbert-space dimension. -/
  maxmixed_max_entropy : ∀ (rho : DensityOperator H),
    vonNeumannEntropy rho ≤ Real.log stateDimension
  /-- Concavity of von Neumann entropy -/
  entropy_concave : ∀ (rho sigma : DensityOperator H) (lambda : ProbabilityWeight),
    0 ≤ lambda → lambda ≤ 1 →
    vonNeumannEntropy (convexCombination lambda rho sigma) ≥
    lambda * vonNeumannEntropy rho + (1 - lambda) * vonNeumannEntropy sigma
  /-- Relative entropy is non-negative -/
  relative_entropy_nonneg : ∀ (rho sigma : DensityOperator H),
    relativeEntropy rho sigma ≥ 0
  /-- Purity bounds -/
  purity_bounds : ∀ (rho : DensityOperator H),
    1 / (stateDimension : ℝ) ≤ purity rho ∧ purity rho ≤ 1
  /-- Pure states have purity 1 -/
  pure_has_purity_one : ∀ (psi : PureState H)
    (trace : PureDensityTrace psi),
    purity (pureToDensity psi trace) = 1

/-- Structure for entropy theory on composite systems -/
structure CompositeEntropyTheory {H1 H2 : Type _}
    [QuantumStateSpace H1] [QuantumStateSpace H2]
    (T : TensorProductSpace H1 H2)
    (et1 : EntropyTheory H1) (et2 : EntropyTheory H2)
    (etC : EntropyTheory T.carrier) where
  /-- Partial trace over first subsystem (returns H2) -/
  pt1 : PartialTrace1 T
  /-- Partial trace over second subsystem (returns H1) -/
  pt2 : PartialTrace2 T
  /-- Conditional entropy for tensor product states -/
  conditionalEntropy : DensityOperator T.carrier → EntropyMeasure
  /-- Subadditivity of entropy -/
  entropy_subadditive : ∀ (rho : DensityOperator T.carrier),
    etC.vonNeumannEntropy rho ≤
    et1.vonNeumannEntropy (pt2.trace rho) + et2.vonNeumannEntropy (pt1.trace rho)

/-- Von Neumann entropy specialized to a diagonal qubit density matrix in the
computational basis: `-Σ_i p_i log p_i`, with probabilities read from the real
parts of the diagonal entries. -/
noncomputable def diagonalQubitVonNeumannEntropy
    (ρ : QubitMatrixKernel) : EntropyMeasure :=
  -((ρ 0 0).re * Real.log (ρ 0 0).re +
      (ρ 1 1).re * Real.log (ρ 1 1).re)

/-- The diagonal entropy of the maximally mixed qubit matrix is `log 2`. -/
theorem maximallyMixedQubit_entropy_eq_log_two :
    diagonalQubitVonNeumannEntropy maximallyMixedQubitKernel = Real.log 2 := by
  have h_diag :
      ∀ i : Fin 2, (maximallyMixedQubitKernel i i).re = (1 / 2 : ℝ) := by
    intro i
    fin_cases i <;> simp [maximallyMixedQubitKernel]
  change -((maximallyMixedQubitKernel 0 0).re * Real.log (maximallyMixedQubitKernel 0 0).re +
      (maximallyMixedQubitKernel 1 1).re * Real.log (maximallyMixedQubitKernel 1 1).re) =
    Real.log 2
  rw [h_diag 0, h_diag 1]
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

/-- Tracing out the second qubit of Bell `Φ+` gives entropy `log 2` by a finite
partial-trace sum followed by the two-level entropy calculation. -/
theorem bellPhiPlus_partialTraceSecond_entropy_eq_log_two :
    diagonalQubitVonNeumannEntropy
      (partialTraceSecondMatrix bellPhiPlusKernel) = Real.log 2 := by
  rw [partialTraceSecond_bellPhiPlus_eq_maximallyMixed]
  exact maximallyMixedQubit_entropy_eq_log_two

/-- Tracing out the first qubit of Bell `Φ+` gives entropy `log 2` by the same
finite reduced-density computation. -/
theorem bellPhiPlus_partialTraceFirst_entropy_eq_log_two :
    diagonalQubitVonNeumannEntropy
      (partialTraceFirstMatrix bellPhiPlusKernel) = Real.log 2 := by
  rw [partialTraceFirst_bellPhiPlus_eq_maximallyMixed]
  exact maximallyMixedQubit_entropy_eq_log_two

variable {H : Type _} [QuantumStateSpace H]

/-- Araki-Lieb triangle inequality for a fixed bipartite entropy model. -/
def ArakiLiebInequality {H1 H2 : Type _} [QuantumStateSpace H1] [QuantumStateSpace H2]
    (T : TensorProductSpace H1 H2)
    (et1 : EntropyTheory H1) (et2 : EntropyTheory H2) (etC : EntropyTheory T.carrier)
    (cet : CompositeEntropyTheory T et1 et2 etC)
    (rho : DensityOperator T.carrier) : Prop :=
  |et1.vonNeumannEntropy (cet.pt2.trace rho) -
      et2.vonNeumannEntropy (cet.pt1.trace rho)| ≤
    etC.vonNeumannEntropy rho

/-- Explicit imported-mathematics boundary for Araki-Lieb.  A concrete entropy
model should populate this from operator-theoretic proof data, not by passing
around a global support token. -/
structure ArakiLiebTheoremData {H1 H2 : Type _}
    [QuantumStateSpace H1] [QuantumStateSpace H2]
    (T : TensorProductSpace H1 H2)
    (et1 : EntropyTheory H1) (et2 : EntropyTheory H2)
    (etC : EntropyTheory T.carrier)
    (cet : CompositeEntropyTheory T et1 et2 etC) where
  inequality : ∀ rho : DensityOperator T.carrier,
    ArakiLiebInequality T et1 et2 etC cet rho

/-- Klein equality condition for relative entropy. -/
def KleinEqualityCondition (et : EntropyTheory H)
    (rho sigma : DensityOperator H) : Prop :=
  et.relativeEntropy rho sigma = 0 ↔ rho = sigma

/-- Explicit imported-mathematics boundary for Klein's inequality/equality
condition. -/
structure KleinInequalityTheoremData (et : EntropyTheory H) where
  equality_condition : ∀ rho sigma : DensityOperator H,
    KleinEqualityCondition et rho sigma

end PhysicsLogic.QuantumInformation
