import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Framework.FiniteVelocityCommutatorCone
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Core

/-!
# Spectral-Gap Correlation Clustering

Nachtergaele-Sims 2006 and Hastings-Koma 2006 independently use the same
narrow inference. A valid local quantum-system description has controlled
interactions and dynamics, localized observables with separated supports, a
ground-state representation, and a nonzero gap above the selected ground
sector. A paper-local finite-propagation estimate and a separate
frequency-filter calculation control the correlation after the paper's
ground-sector contribution has been subtracted.

When a paper has already established a finite-velocity commutator cone, its
calculated bound can supply the clustering route's propagation input only
through an explicit paper-local admissibility proposition. This records the
repeated dependency without asserting that locality, a cone, or finite
velocity supplies a spectral gap or clustering.

The shared route does not choose a lattice, ground-state degeneracy, contour
integral, Gaussian kernel, or decay formula. Its operator realization supplies
actual Hilbert-space states, possibly unbounded Hamiltonians, kernel
projections, corrected correlations, and weak-star limits of projected matrix
elements. The two papers retain their different spectral and limiting
hypotheses. Corrected clustering is not identified with decay of the
unsubtracted correlation.
The reduced finite countermodel readout below retains gap, interaction and
propagation bounds, filter residuals, symmetric ground-sector correction,
and an all-distance decay profile only to test the shared logical boundary.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

noncomputable section GroundSectorOperatorSemantics

set_option backward.isDefEq.respectTransparency false

/-!
Nachtergaele-Sims v3 pp. 4-5 and Hastings-Koma v3 pp. 5-6, 11-13 require
actual ground-sector matrix elements. Spectral estimates remain explicit
mathematical inputs; the common operator and limit operations are defined here.
-/

namespace QuantumGroundSector

open scoped InnerProductSpace ComplexOrder Matrix

variable {Hilbert : Type*} [NormedAddCommGroup Hilbert]
  [InnerProductSpace Complex Hilbert] [CompleteSpace Hilbert]

abbrev Operator (Hilbert : Type*) [NormedAddCommGroup Hilbert]
    [NormedSpace Complex Hilbert] := Hilbert →L[Complex] Hilbert

def vectorState (vector : Hilbert) : Operator Hilbert →L[Complex] Complex :=
  (innerSL Complex vector).comp (ContinuousLinearMap.apply Complex Hilbert vector)

omit [CompleteSpace Hilbert] in
@[simp] theorem vector_state_apply (vector : Hilbert) (observable : Operator Hilbert) :
    vectorState vector observable = inner Complex vector (observable vector) := rfl

def groundMatrixElement (vector : Hilbert) (projection first second : Operator Hilbert) : Complex :=
  vectorState vector (first * projection * second)

def bosonicCorrectedCorrelation (vector : Hilbert) (projection first second : Operator Hilbert) : Complex :=
  vectorState vector (first * second) -
    (1 / 2 : Complex) *
      (groundMatrixElement vector projection first second +
        groundMatrixElement vector projection second first)

def fermionicCorrectedCorrelation (vector : Hilbert) (projection first second : Operator Hilbert) : Complex :=
  vectorState vector (first * second) -
    (1 / 2 : Complex) *
      (groundMatrixElement vector projection first second -
        groundMatrixElement vector projection second first)

def connectedCorrelation (vector : Hilbert) (first second : Operator Hilbert) : Complex :=
  vectorState vector (first * second) - vectorState vector first * vectorState vector second

def TargetGroundComponentsVanish (vector : Hilbert) (projection target : Operator Hilbert) : Prop :=
  projection (target vector) = 0 ∧ projection (star target vector) = 0

theorem vector_state_star (vector : Hilbert) (observable : Operator Hilbert) :
    vectorState vector (star observable) = star (vectorState vector observable) := by
  simp only [vector_state_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm (𝕜 := Complex) (observable vector) vector).symm

omit [CompleteSpace Hilbert] in
theorem normalized_vector_state_one (vector : Hilbert) (normalized : ‖vector‖ = 1) :
    vectorState vector 1 = 1 := by
  simp [vector_state_apply, inner_self_eq_norm_sq_to_K, normalized]

theorem vector_state_nonnegative (vector : Hilbert) (observable : Operator Hilbert) :
    0 ≤ vectorState vector (star observable * observable) :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self observable).inner_nonneg_right vector

omit [CompleteSpace Hilbert] in
theorem normalized_vector_state_norm_bound (vector : Hilbert) (normalized : ‖vector‖ = 1)
    (observable : Operator Hilbert) : ‖vectorState vector observable‖ ≤ ‖observable‖ := by
  calc
    ‖vectorState vector observable‖ ≤ ‖vector‖ * ‖observable vector‖ := norm_inner_le_norm _ _
    _ ≤ ‖vector‖ * (‖observable‖ * ‖vector‖) :=
      mul_le_mul_of_nonneg_left (observable.le_opNorm vector) (norm_nonneg _)
    _ = ‖observable‖ := by rw [normalized]; ring

theorem vector_state_after_unitary (vector : Hilbert) (operation : unitary (Operator Hilbert))
    (observable : Operator Hilbert) :
    vectorState ((operation : Operator Hilbert) vector) observable =
      vectorState vector (star (operation : Operator Hilbert) * observable * operation) := by
  simp only [vector_state_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem normalized_vector_intervention_bound (vector : Hilbert) (normalized : ‖vector‖ = 1)
    (dynamics : QuantumCommutator.TimeEvolution (Operator := Operator Hilbert))
    (observable : Operator Hilbert) (operation : unitary (Operator Hilbert)) (time bound : Real)
    (estimate : QuantumCommutator.commutatorNorm dynamics observable operation time ≤ bound) :
    ‖vectorState ((operation : Operator Hilbert) vector) (QuantumCommutator.evolve dynamics time observable) -
      vectorState vector (QuantumCommutator.evolve dynamics time observable)‖ ≤ bound := by
  rw [vector_state_after_unitary]
  apply QuantumCommutator.commutator_bound_controls_unitary_readout dynamics observable operation
    time bound estimate (vectorState vector)
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro operator
  simpa only [one_mul] using normalized_vector_state_norm_bound vector normalized operator

theorem a_unitary_preserves_vector_state_normalization (vector : Hilbert)
    (normalized : ‖vector‖ = 1) (operation : unitary (Operator Hilbert)) :
    ‖(operation : Operator Hilbert) vector‖ = 1 ∧
      vectorState ((operation : Operator Hilbert) vector) 1 = 1 ∧
      ∀ observable : Operator Hilbert,
        0 ≤ vectorState ((operation : Operator Hilbert) vector) (star observable * observable) := by
  have norm := (operation : Operator Hilbert).norm_map_of_mem_unitary operation.prop vector
  rw [normalized] at norm
  exact ⟨norm, normalized_vector_state_one _ norm, fun observable => vector_state_nonnegative _ observable⟩

omit [CompleteSpace Hilbert] in
theorem rank_one_ground_matrix_element (vector : Hilbert) (first second : Operator Hilbert) :
    groundMatrixElement vector (InnerProductSpace.rankOne Complex vector vector) first second =
      vectorState vector first * vectorState vector second := by
  simp [groundMatrixElement, vector_state_apply, ContinuousLinearMap.mul_apply, mul_comm]

omit [CompleteSpace Hilbert] in
theorem rank_one_bosonic_correction_is_connected (vector : Hilbert) (first second : Operator Hilbert) :
    bosonicCorrectedCorrelation vector (InnerProductSpace.rankOne Complex vector vector) first second =
      connectedCorrelation vector first second := by
  rw [bosonicCorrectedCorrelation, rank_one_ground_matrix_element, rank_one_ground_matrix_element]
  unfold connectedCorrelation
  ring

theorem rank_one_target_condition_iff_zero_expectation (vector : Hilbert)
    (normalized : ‖vector‖ = 1) (target : Operator Hilbert) :
    TargetGroundComponentsVanish vector
      (InnerProductSpace.rankOne Complex vector vector) target ↔ vectorState vector target = 0 := by
  have nonzero : vector ≠ 0 := by intro zero; simp [zero] at normalized
  simp only [TargetGroundComponentsVanish, InnerProductSpace.rankOne_apply,
    ← vector_state_apply, smul_eq_zero, nonzero, or_false, vector_state_star, star_eq_zero, and_self]

theorem target_projection_condition_kills_both_ground_terms
    (vector : Hilbert) (projection first target : Operator Hilbert)
    (selfadjoint : IsSelfAdjoint projection)
    (vanishes : TargetGroundComponentsVanish vector projection target) :
    groundMatrixElement vector projection first target = 0 ∧
      groundMatrixElement vector projection target first = 0 := by
  constructor
  · simp [groundMatrixElement, vector_state_apply, ContinuousLinearMap.mul_apply, vanishes.1]
  · change inner Complex vector (target (projection (first vector))) = 0
    rw [← ContinuousLinearMap.adjoint_inner_left target (projection (first vector)) vector]
    change inner Complex (star target vector) (projection (first vector)) = 0
    rw [← ContinuousLinearMap.adjoint_inner_left projection (first vector) (star target vector)]
    change inner Complex (star projection (star target vector)) (first vector) = 0
    rw [selfadjoint.star_eq, vanishes.2, inner_zero_left]

theorem projection_condition_identifies_bosonic_correction
    (vector : Hilbert) (projection first target : Operator Hilbert)
    (selfadjoint : IsSelfAdjoint projection)
    (vanishes : TargetGroundComponentsVanish vector projection target) :
    bosonicCorrectedCorrelation vector projection first target = vectorState vector (first * target) := by
  obtain ⟨forward, backward⟩ :=
    target_projection_condition_kills_both_ground_terms vector projection first target selfadjoint vanishes
  simp [bosonicCorrectedCorrelation, forward, backward]

def centeredObservable (vector : Hilbert) (observable : Operator Hilbert) : Operator Hilbert :=
  observable - vectorState vector observable • 1

omit [CompleteSpace Hilbert] in
theorem normalized_centered_observable_has_zero_expectation
    (vector : Hilbert) (normalized : ‖vector‖ = 1) (observable : Operator Hilbert) :
    vectorState vector (centeredObservable vector observable) = 0 := by
  simp [centeredObservable, normalized]

omit [CompleteSpace Hilbert] in
theorem connected_correlation_is_centered_matrix_element
    (vector : Hilbert) (first second : Operator Hilbert) :
    connectedCorrelation vector first second =
      vectorState vector (first * centeredObservable vector second) := by
  simp [connectedCorrelation, centeredObservable, mul_sub, mul_comm]

theorem rank_one_ground_projection_annihilates_centered_target
    (vector : Hilbert) (normalized : ‖vector‖ = 1) (target : Operator Hilbert) :
    TargetGroundComponentsVanish vector (InnerProductSpace.rankOne Complex vector vector)
      (centeredObservable vector target) :=
  (rank_one_target_condition_iff_zero_expectation vector normalized _).mpr
    (normalized_centered_observable_has_zero_expectation vector normalized target)

def KernelVectorAt (hamiltonian : Hilbert →ₗ.[Complex] Hilbert) (vector : Hilbert) : Prop :=
  ∃ inDomain : vector ∈ hamiltonian.domain, hamiltonian ⟨vector, inDomain⟩ = 0

def NonnegativeHamiltonianAt (hamiltonian : Hilbert →ₗ.[Complex] Hilbert) : Prop :=
  IsSelfAdjoint hamiltonian ∧
    ∀ vector : hamiltonian.domain,
      0 ≤ (inner Complex (vector : Hilbert) (hamiltonian vector)).re

def KernelProjectionAt (hamiltonian : Hilbert →ₗ.[Complex] Hilbert) (projection : Operator Hilbert) : Prop :=
  IsStarProjection projection ∧
    ∀ vector : Hilbert, projection vector = vector ↔ KernelVectorAt hamiltonian vector

def NormalizedZeroEnergyVectorAt (hamiltonian : Hilbert →ₗ.[Complex] Hilbert)
    (vector : Hilbert) : Prop :=
  ‖vector‖ = 1 ∧ KernelVectorAt hamiltonian vector

def HasBoundedResolventAt (hamiltonian : Hilbert →ₗ.[Complex] Hilbert) (energy : Complex) : Prop :=
  ∃ (inverse : Operator Hilbert) (inDomain : ∀ vector : Hilbert, inverse vector ∈ hamiltonian.domain),
    (∀ vector : Hilbert, hamiltonian ⟨inverse vector, inDomain vector⟩ - energy • inverse vector = vector) ∧
      ∀ vector : hamiltonian.domain,
        inverse (hamiltonian vector - energy • (vector : Hilbert)) = (vector : Hilbert)

def realSpectrum (hamiltonian : Hilbert →ₗ.[Complex] Hilbert) : Set Real :=
  {energy | ¬ HasBoundedResolventAt hamiltonian (energy : Complex)}

def GapLowerBoundAt (hamiltonian : Hilbert →ₗ.[Complex] Hilbert) (gap : Real) : Prop :=
  0 < gap ∧ Disjoint (realSpectrum hamiltonian) (Set.Ioo 0 gap)

def ExactSpectralGapAt (hamiltonian : Hilbert →ₗ.[Complex] Hilbert) (gap : Real) : Prop :=
  GapLowerBoundAt hamiltonian gap ∧ IsLUB {candidate | GapLowerBoundAt hamiltonian candidate} gap

omit [CompleteSpace Hilbert] in
theorem bounded_resolvent_iff (hamiltonian : Operator Hilbert) (energy : Complex) :
    HasBoundedResolventAt (hamiltonian.toPMap ⊤) energy ↔
      IsUnit (hamiltonian - energy • (1 : Operator Hilbert)) := by
  constructor
  · rintro ⟨inverse, inDomain, rightInverse, leftInverse⟩
    have right : (hamiltonian - energy • (1 : Operator Hilbert)) * inverse = 1 := by
      ext vector
      simpa using rightInverse vector
    have left : inverse * (hamiltonian - energy • (1 : Operator Hilbert)) = 1 := by
      ext vector
      simpa using leftInverse ⟨vector, Submodule.mem_top⟩
    exact ⟨⟨_, inverse, right, left⟩, rfl⟩
  · rintro ⟨unit, equal⟩
    refine ⟨↑unit⁻¹, fun _ => Submodule.mem_top, ?_, ?_⟩
    · intro vector
      have inverse := congrArg (fun operator : Operator Hilbert => operator vector) unit.val_inv
      simpa [equal] using inverse
    · intro vector
      have inverse := congrArg (fun operator : Operator Hilbert => operator (vector : Hilbert)) unit.inv_val
      simpa [equal] using inverse

omit [CompleteSpace Hilbert] in
theorem bounded_real_spectrum_agrees_with_mathlib (hamiltonian : Operator Hilbert) :
    realSpectrum (hamiltonian.toPMap ⊤) =
      {energy : Real | (energy : Complex) ∈ spectrum Complex hamiltonian} := by
  ext energy
  simp only [realSpectrum, Set.mem_setOf_eq, bounded_resolvent_iff, spectrum.mem_iff,
    Algebra.algebraMap_eq_smul_one]
  exact not_congr IsUnit.sub_iff

theorem kernel_projection_fixes_ground_vector
    (hamiltonian : Hilbert →ₗ.[Complex] Hilbert) (projection : Operator Hilbert) (vector : Hilbert)
    (kernel : KernelProjectionAt hamiltonian projection)
    (ground : NormalizedZeroEnergyVectorAt hamiltonian vector) : projection vector = vector :=
  (kernel.2 vector).mpr ground.2

structure HamiltonianDynamics (Hilbert : Type*) [NormedAddCommGroup Hilbert]
    [InnerProductSpace Complex Hilbert] [CompleteSpace Hilbert] where
  hamiltonian : Hilbert →ₗ.[Complex] Hilbert
  realTime : Multiplicative Real →* unitary (Hilbert →L[Complex] Hilbert)
  imaginaryTime : Multiplicative NNReal →* (Hilbert →L[Complex] Hilbert)

namespace HamiltonianDynamics

variable (dynamics : HamiltonianDynamics Hilbert)

def unitaryAt (time : Real) : unitary (Operator Hilbert) :=
  dynamics.realTime (Multiplicative.ofAdd time)

def heatAt (time : NNReal) : Operator Hilbert :=
  dynamics.imaginaryTime (Multiplicative.ofAdd time)

def RealTimeGeneratorAt : Prop :=
  (∀ vector : Hilbert, Continuous (fun time : Real => (dynamics.unitaryAt time : Operator Hilbert) vector)) ∧
    ∀ vector : dynamics.hamiltonian.domain,
      HasDerivAt (fun time : Real => (dynamics.unitaryAt time : Operator Hilbert) (vector : Hilbert))
        (Complex.I • dynamics.hamiltonian vector) 0

def ImaginaryTimeGeneratorAt : Prop :=
  (∀ vector : Hilbert, Continuous (fun time : NNReal => dynamics.heatAt time vector)) ∧
    (∀ time : NNReal, IsSelfAdjoint (dynamics.heatAt time) ∧ ‖dynamics.heatAt time‖ ≤ 1) ∧
      ∀ vector : dynamics.hamiltonian.domain,
        HasDerivWithinAt (fun time : Real => dynamics.heatAt time.toNNReal (vector : Hilbert))
          (-dynamics.hamiltonian vector) (Set.Ici 0) 0

def SpectralDampingAt (projection : Operator Hilbert) (gap : Real) : Prop :=
  ∀ (time : NNReal) (vector : Hilbert), projection vector = 0 →
    ‖dynamics.heatAt time vector‖ ≤ Real.exp (-gap * (time : Real)) * ‖vector‖

def correlation (vector : Hilbert) (first second : Operator Hilbert) (time : NNReal) : Complex :=
  inner Complex vector (first (dynamics.heatAt time (second vector)))

@[simp] theorem heat_zero : dynamics.heatAt 0 = 1 := by
  simp [heatAt]

theorem correlation_at_zero (vector : Hilbert) (first second : Operator Hilbert) :
    dynamics.correlation vector first second 0 = vectorState vector (first * second) := by
  simp [correlation, vector_state_apply, ContinuousLinearMap.mul_apply]

theorem spectral_damping_bounds_ground_correlation
    (vector : Hilbert) (projection first second : Operator Hilbert) (gap : Real)
    (normalized : ‖vector‖ = 1)
    (target : projection (second vector) = 0)
    (damping : dynamics.SpectralDampingAt projection gap) (time : NNReal) :
    ‖dynamics.correlation vector first second time‖ ≤
      ‖first‖ * ‖second‖ * Real.exp (-gap * (time : Real)) := by
  calc
    ‖dynamics.correlation vector first second time‖ ≤
        ‖vector‖ * ‖first (dynamics.heatAt time (second vector))‖ := norm_inner_le_norm _ _
    _ ≤ ‖vector‖ * (‖first‖ * ‖dynamics.heatAt time (second vector)‖) :=
      mul_le_mul_of_nonneg_left (first.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖vector‖ * (‖first‖ * (Real.exp (-gap * (time : Real)) * ‖second vector‖)) := by
      gcongr
      exact damping time (second vector) target
    _ ≤ ‖vector‖ * (‖first‖ * (Real.exp (-gap * (time : Real)) * (‖second‖ * ‖vector‖))) := by
      gcongr
      exact second.le_opNorm vector
    _ = ‖first‖ * ‖second‖ * Real.exp (-gap * (time : Real)) := by rw [normalized]; ring

end HamiltonianDynamics

def boundedHeatSemigroup (hamiltonian : Operator Hilbert) :
    Multiplicative NNReal →* Operator Hilbert where
  toFun time := NormedSpace.exp (-((Multiplicative.toAdd time : NNReal) : Real) • hamiltonian)
  map_one' := by simp
  map_mul' first second := by
    letI : NormedAlgebra Rat (Operator Hilbert) := .restrictScalars Rat Complex _
    change NormedSpace.exp (-(((Multiplicative.toAdd first : NNReal) : Real) +
      ((Multiplicative.toAdd second : NNReal) : Real)) • hamiltonian) = _
    rw [neg_add, add_smul]
    apply NormedSpace.exp_add_of_commute
    exact (Commute.refl hamiltonian).smul_left _ |>.smul_right _

def HamiltonianDynamics.ofBounded (hamiltonian : selfAdjoint (Operator Hilbert)) :
    HamiltonianDynamics Hilbert where
  hamiltonian := (hamiltonian : Operator Hilbert).toPMap ⊤
  realTime := QuantumCommutator.hamiltonianUnitary hamiltonian
  imaginaryTime := boundedHeatSemigroup hamiltonian

theorem bounded_positive_hamiltonian_is_nonnegative
    (hamiltonian : Operator Hilbert) (positive : hamiltonian.IsPositive) :
    NonnegativeHamiltonianAt (hamiltonian.toPMap ⊤) := by
  refine ⟨?_, fun vector => positive.re_inner_nonneg_right (vector : Hilbert)⟩
  change (hamiltonian.toPMap ⊤).adjoint = hamiltonian.toPMap ⊤
  rw [ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense _ (by simp)]
  exact congrArg (fun operator : Operator Hilbert => operator.toPMap ⊤)
    positive.isSelfAdjoint

theorem bounded_real_time_conjugation
    (hamiltonian : selfAdjoint (Operator Hilbert)) (time : Real) (observable : Operator Hilbert) :
    QuantumCommutator.finiteVolumeHeisenberg (hamiltonian : Operator Hilbert) time observable =
      ((HamiltonianDynamics.ofBounded hamiltonian).unitaryAt time : Operator Hilbert) * observable *
        star ((HamiltonianDynamics.ofBounded hamiltonian).unitaryAt time : Operator Hilbert) := by
  rw [← QuantumCommutator.selfadjoint_hamiltonian_gives_actual_heisenberg_evolution]
  simp [QuantumCommutator.evolve, QuantumCommutator.hamiltonianTimeEvolution,
    HamiltonianDynamics.ofBounded, HamiltonianDynamics.unitaryAt,
    Unitary.conjStarAlgAut_apply]

theorem bounded_real_time_generator
    (hamiltonian : selfAdjoint (Operator Hilbert)) :
    (HamiltonianDynamics.ofBounded hamiltonian).RealTimeGeneratorAt := by
  letI : NormedAlgebra Rat (Operator Hilbert) := .restrictScalars Rat Complex _
  have formula (time : Real) :
      ((HamiltonianDynamics.ofBounded hamiltonian).unitaryAt time : Operator Hilbert) =
        NormedSpace.exp (time • (Complex.I • (hamiltonian : Operator Hilbert))) := by
    change NormedSpace.exp (Complex.I • (time • (hamiltonian : Operator Hilbert))) = _
    rw [smul_comm]
  constructor
  · intro vector
    simp_rw [formula]
    exact (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  · intro vector
    simp_rw [formula]
    have derivative :=
      ((ContinuousLinearMap.apply Complex Hilbert (vector : Hilbert)).restrictScalars Real).hasFDerivAt.comp_hasDerivAt (0 : Real)
        (hasDerivAt_exp_smul_const (Complex.I • (hamiltonian : Operator Hilbert)) (0 : Real))
    simpa [HamiltonianDynamics.ofBounded] using derivative

theorem bounded_heat_norm_le_one
    (hamiltonian : Operator Hilbert) (positive : hamiltonian.IsPositive) (time : NNReal) :
    ‖NormedSpace.exp (-(time : Real) • hamiltonian)‖ ≤ 1 := by
  have selfadjoint : IsSelfAdjoint (-(time : Real) • hamiltonian) :=
    (IsSelfAdjoint.all (-(time : Real))).smul positive.isSelfAdjoint
  rw [← CFC.real_exp_eq_normedSpace_exp selfadjoint]
  apply norm_cfc_le (by norm_num : (0 : Real) ≤ 1)
  intro energy member
  have nonpositive : -(time : Real) • hamiltonian ≤ 0 := by
    rw [neg_smul, neg_nonpos]
    exact smul_nonneg time.property ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr positive)
  have bound : energy ≤ (0 : Real) :=
    (le_algebraMap_iff_spectrum_le selfadjoint).mp (by simpa using nonpositive) energy member
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff] using bound

theorem bounded_imaginary_time_generator
    (hamiltonian : selfAdjoint (Operator Hilbert))
    (positive : (hamiltonian : Operator Hilbert).IsPositive) :
    (HamiltonianDynamics.ofBounded hamiltonian).ImaginaryTimeGeneratorAt := by
  letI : NormedAlgebra Rat (Operator Hilbert) := .restrictScalars Rat Complex _
  have formula (time : NNReal) :
      (HamiltonianDynamics.ofBounded hamiltonian).heatAt time =
        NormedSpace.exp ((time : Real) • -(hamiltonian : Operator Hilbert)) := by
    simp [HamiltonianDynamics.heatAt, HamiltonianDynamics.ofBounded,
      boundedHeatSemigroup, smul_neg, neg_smul]
  refine ⟨?_, ?_, ?_⟩
  · intro vector
    simp_rw [formula]
    exact (NormedSpace.exp_continuous.comp
      (NNReal.continuous_coe.smul continuous_const)).clm_apply continuous_const
  · intro time
    rw [formula]
    constructor
    · exact ((IsSelfAdjoint.all (time : Real)).smul hamiltonian.prop.neg).exp
    · simpa only [smul_neg, neg_smul] using bounded_heat_norm_le_one
        (hamiltonian : Operator Hilbert) positive time
  · intro vector
    simp_rw [formula]
    have derivative :=
      ((ContinuousLinearMap.apply Complex Hilbert (vector : Hilbert)).restrictScalars Real).hasFDerivAt.comp_hasDerivAt (0 : Real)
        (hasDerivAt_exp_smul_const (-(hamiltonian : Operator Hilbert)) (0 : Real))
    have within := derivative.hasDerivWithinAt (s := Set.Ici (0 : Real))
    apply HasDerivWithinAt.congr (by simpa [HamiltonianDynamics.ofBounded] using within)
    · intro time nonnegative
      rw [Real.coe_toNNReal time nonnegative]
      simp [smul_neg]
    · simp

structure HilbertRepresentation (Algebra : Type*) [CStarAlgebra Algebra] where
  Hilbert : Type
  [normed : NormedAddCommGroup Hilbert]
  [inner : InnerProductSpace Complex Hilbert]
  [complete : CompleteSpace Hilbert]
  represent : Algebra →⋆ₐ[Complex] (Hilbert →L[Complex] Hilbert)

attribute [instance] HilbertRepresentation.normed HilbertRepresentation.inner HilbertRepresentation.complete

namespace HilbertRepresentation

variable {Algebra : Type*} [CStarAlgebra Algebra]
variable (representation : HilbertRepresentation Algebra)

def ImplementsDynamicsAt
    (dynamics : HamiltonianDynamics representation.Hilbert)
    (evolution : QuantumCommutator.TimeEvolution (Operator := Algebra)) : Prop :=
  dynamics.RealTimeGeneratorAt ∧ dynamics.ImaginaryTimeGeneratorAt ∧
    ∀ (time : Real) (observable : Algebra),
      representation.represent (QuantumCommutator.evolve evolution time observable) =
        (dynamics.unitaryAt time : representation.Hilbert →L[Complex] representation.Hilbert) *
          representation.represent observable *
          star (dynamics.unitaryAt time : representation.Hilbert →L[Complex] representation.Hilbert)

end HilbertRepresentation


namespace HilbertRepresentation

def identity (Hilbert : Type) [NormedAddCommGroup Hilbert]
    [InnerProductSpace Complex Hilbert] [CompleteSpace Hilbert] :
    HilbertRepresentation (Operator Hilbert) where
  Hilbert := Hilbert
  represent := StarAlgHom.id Complex (Operator Hilbert)

theorem identity_implements_bounded_hamiltonian
    {Hilbert : Type} [NormedAddCommGroup Hilbert]
    [InnerProductSpace Complex Hilbert] [CompleteSpace Hilbert]
    (hamiltonian : selfAdjoint (Operator Hilbert))
    (positive : (hamiltonian : Operator Hilbert).IsPositive) :
    (identity Hilbert).ImplementsDynamicsAt (HamiltonianDynamics.ofBounded hamiltonian)
      (QuantumCommutator.hamiltonianTimeEvolution hamiltonian) := by
  refine ⟨bounded_real_time_generator hamiltonian,
    bounded_imaginary_time_generator hamiltonian positive, ?_⟩
  intro time observable
  simp [identity, QuantumCommutator.evolve, QuantumCommutator.hamiltonianTimeEvolution,
    HamiltonianDynamics.ofBounded, HamiltonianDynamics.unitaryAt,
    Unitary.conjStarAlgAut_apply]

end HilbertRepresentation

section CorrelationFunctionals

variable {Algebra : Type*} [CStarAlgebra Algebra]

def projectedBilinear (expectation : Algebra →L[Complex] Complex) (projection : Algebra) :
    Algebra →L[Complex] Algebra →L[Complex] Complex :=
  ((ContinuousLinearMap.compL Complex Algebra Algebra Complex) expectation).comp
    ((ContinuousLinearMap.mul Complex Algebra).comp
      ((ContinuousLinearMap.mul Complex Algebra).flip projection))

@[simp] theorem projected_bilinear_apply (expectation : Algebra →L[Complex] Complex)
    (projection first second : Algebra) :
    projectedBilinear expectation projection first second = expectation (first * projection * second) := rfl

structure ProjectedCorrelationFunctional (Algebra : Type*) [CStarAlgebra Algebra] where
  expectation : Algebra →L[Complex] Complex
  groundTerm : Algebra →L[Complex] Algebra →L[Complex] Complex

namespace ProjectedCorrelationFunctional

variable (state : ProjectedCorrelationFunctional Algebra)

def NormalizedPositiveAt : Prop :=
  state.expectation 1 = 1 ∧ ∀ observable : Algebra,
    0 ≤ state.expectation (star observable * observable)

/-- Positivity includes reality, not just a nonnegative real part. -/
theorem normalized_positive_iff_real_nonnegative :
    state.NormalizedPositiveAt ↔
      state.expectation 1 = 1 ∧ ∀ observable : Algebra,
        (state.expectation (star observable * observable)).im = 0 ∧
        0 ≤ (state.expectation (star observable * observable)).re := by
  simp only [NormalizedPositiveAt, Complex.nonneg_iff, eq_comm (a := (0 : Real)), and_comm]

/-- A yes/no projection has a real probability in [0,1]. No ground-sector
interpretation of the additional bilinear functional is asserted here. -/
theorem projection_expectation_is_real_probability
    (normalized : state.NormalizedPositiveAt) (projection : Algebra)
    (isProjection : IsStarProjection projection) :
    (state.expectation projection).im = 0 ∧
      0 ≤ (state.expectation projection).re ∧ (state.expectation projection).re ≤ 1 := by
  have positive := normalized.2 projection
  rw [isProjection.isSelfAdjoint.star_eq, isProjection.isIdempotentElem.eq] at positive
  have complement := normalized.2 (1 - projection)
  have square : star (1 - projection) * (1 - projection) = 1 - projection := by
    rw [star_sub, star_one, isProjection.isSelfAdjoint.star_eq]
    noncomm_ring [isProjection.isIdempotentElem.eq]
  rw [square, map_sub, normalized.1] at complement
  refine ⟨(Complex.nonneg_iff.mp positive).2.symm, (Complex.nonneg_iff.mp positive).1, ?_⟩
  have upper := (Complex.nonneg_iff.mp complement).1
  simpa using upper

def bosonic (first second : Algebra) : Complex :=
  state.expectation (first * second) -
    (1 / 2 : Complex) * (state.groundTerm first second + state.groundTerm second first)

def fermionic (first second : Algebra) : Complex :=
  state.expectation (first * second) -
    (1 / 2 : Complex) * (state.groundTerm first second - state.groundTerm second first)

def GroundAverageIdentityAt : Prop :=
  ∀ first second : Algebra, state.groundTerm first second = state.groundTerm second first

def WeakStarLimitAt {Index : Type*} (finite : Index → ProjectedCorrelationFunctional Algebra)
    (limit : Filter Index) : Prop :=
  Filter.Tendsto (fun index => StrongDual.toWeakDual (finite index).expectation) limit
      (nhds (StrongDual.toWeakDual state.expectation)) ∧
    ∀ first : Algebra,
      Filter.Tendsto (fun index => StrongDual.toWeakDual ((finite index).groundTerm first)) limit
        (nhds (StrongDual.toWeakDual (state.groundTerm first)))

theorem weak_star_limit_iff_pointwise {Index : Type*}
    (finite : Index → ProjectedCorrelationFunctional Algebra) (limit : Filter Index) :
    state.WeakStarLimitAt finite limit ↔
      (∀ observable : Algebra, Filter.Tendsto (fun index => (finite index).expectation observable)
        limit (nhds (state.expectation observable))) ∧
      ∀ first second : Algebra, Filter.Tendsto (fun index => (finite index).groundTerm first second)
        limit (nhds (state.groundTerm first second)) := by
  simp only [WeakStarLimitAt, tendsto_iff_forall_eval_tendsto_topDualPairing]
  rfl

theorem weak_star_limit_preserves_ground_average_identity {Index : Type*}
    (finite : Index → ProjectedCorrelationFunctional Algebra) (limit : Filter Index) [limit.NeBot]
    (converges : state.WeakStarLimitAt finite limit)
    (symmetric : ∀ index, (finite index).GroundAverageIdentityAt) : state.GroundAverageIdentityAt := by
  have pointwise := (state.weak_star_limit_iff_pointwise finite limit).mp converges
  intro first second
  have same : (fun index => (finite index).groundTerm first second) =
      (fun index => (finite index).groundTerm second first) := funext fun index => symmetric index first second
  exact tendsto_nhds_unique (same ▸ pointwise.2 first second) (pointwise.2 second first)

theorem symmetric_ground_average_removes_fermionic_correction
    (symmetric : state.GroundAverageIdentityAt) (first second : Algebra) :
    state.fermionic first second = state.expectation (first * second) := by
  simp [fermionic, symmetric first second]

theorem weak_star_limit_preserves_corrected_correlations {Index : Type*}
    (finite : Index → ProjectedCorrelationFunctional Algebra) (limit : Filter Index)
    (converges : state.WeakStarLimitAt finite limit) (first second : Algebra) :
    Filter.Tendsto (fun index => (finite index).bosonic first second) limit
        (nhds (state.bosonic first second)) ∧
      Filter.Tendsto (fun index => (finite index).fermionic first second) limit
        (nhds (state.fermionic first second)) := by
  have pointwise := (state.weak_star_limit_iff_pointwise finite limit).mp converges
  constructor
  · exact (pointwise.1 (first * second)).sub
      (Filter.Tendsto.const_mul (1 / 2 : Complex)
        ((pointwise.2 first second).add (pointwise.2 second first)))
  · exact (pointwise.1 (first * second)).sub
      (Filter.Tendsto.const_mul (1 / 2 : Complex)
        ((pointwise.2 first second).sub (pointwise.2 second first)))

def pullback {Target : Type*} [CStarAlgebra Target]
    (targetState : ProjectedCorrelationFunctional Target)
    (restriction : Algebra →L[Complex] Target) : ProjectedCorrelationFunctional Algebra where
  expectation := targetState.expectation.comp restriction
  groundTerm := targetState.groundTerm.bilinearComp restriction restriction

theorem pullback_preserves_ground_average_identity {Target : Type*} [CStarAlgebra Target]
    (targetState : ProjectedCorrelationFunctional Target)
    (restriction : Algebra →L[Complex] Target)
    (symmetric : targetState.GroundAverageIdentityAt) :
    (targetState.pullback restriction).GroundAverageIdentityAt := by
  intro first second
  exact symmetric (restriction first) (restriction second)

theorem weak_star_limit_preserves_normalized_positivity {Index : Type*}
    (finite : Index → ProjectedCorrelationFunctional Algebra)
    (limit : Filter Index) [limit.NeBot]
    (converges : state.WeakStarLimitAt finite limit)
    (positive : ∀ index, (finite index).NormalizedPositiveAt) :
    state.NormalizedPositiveAt := by
  have pointwise := (state.weak_star_limit_iff_pointwise finite limit).mp converges
  constructor
  · exact tendsto_nhds_unique (pointwise.1 1)
      (Filter.Tendsto.congr (fun index => (positive index).1.symm) tendsto_const_nhds)
  · intro observable
    exact ge_of_tendsto (pointwise.1 (star observable * observable))
      (Filter.Eventually.of_forall fun index => (positive index).2 observable)

theorem weak_star_limit_preserves_bosonic_bound {Index : Type*}
    (finite : Index → ProjectedCorrelationFunctional Algebra)
    (limit : Filter Index) [limit.NeBot]
    (converges : state.WeakStarLimitAt finite limit)
    (first second : Algebra) (bound : Real)
    (estimate : ∀ᶠ index in limit, ‖(finite index).bosonic first second‖ ≤ bound) :
    ‖state.bosonic first second‖ ≤ bound :=
  le_of_tendsto
    ((state.weak_star_limit_preserves_corrected_correlations finite limit converges first second).1.norm)
    estimate

theorem weak_star_limit_preserves_fermionic_bound {Index : Type*}
    (finite : Index → ProjectedCorrelationFunctional Algebra)
    (limit : Filter Index) [limit.NeBot]
    (converges : state.WeakStarLimitAt finite limit)
    (first second : Algebra) (bound : Real)
    (estimate : ∀ᶠ index in limit, ‖(finite index).fermionic first second‖ ≤ bound) :
    ‖state.fermionic first second‖ ≤ bound :=
  le_of_tendsto
    ((state.weak_star_limit_preserves_corrected_correlations finite limit converges first second).2.norm)
    estimate

end ProjectedCorrelationFunctional

namespace HilbertRepresentation

open scoped CStarAlgebra

variable (representation : HilbertRepresentation Algebra)

def representedLinearMap : Algebra →L[Complex] Operator representation.Hilbert :=
  ⟨representation.represent.toLinearMap, map_continuous representation.represent⟩

def projectedFunctional (vector : representation.Hilbert)
    (projection : Operator representation.Hilbert) : ProjectedCorrelationFunctional Algebra where
  expectation := (vectorState vector).comp representation.representedLinearMap
  groundTerm := (projectedBilinear (vectorState vector) projection).bilinearComp
    representation.representedLinearMap representation.representedLinearMap

theorem projected_functional_is_normalized_positive (vector : representation.Hilbert)
    (projection : Operator representation.Hilbert) (normalized : ‖vector‖ = 1) :
    (representation.projectedFunctional vector projection).NormalizedPositiveAt := by
  constructor
  · simpa [projectedFunctional, representedLinearMap] using normalized_vector_state_one vector normalized
  · intro observable
    simpa [projectedFunctional, representedLinearMap, map_mul, map_star] using
      vector_state_nonnegative vector (representation.represent observable)

end HilbertRepresentation

end CorrelationFunctionals

section FiniteTrace

variable {Basis : Type*} [Fintype Basis] [DecidableEq Basis]

def normalizedGroundAverage (rank : Nat) (projection observable : Matrix Basis Basis Complex) : Complex :=
  (rank : Complex)⁻¹ * Matrix.trace (observable * projection)

omit [DecidableEq Basis] in
theorem normalized_ground_average_projection_identity (rank : Nat)
    (projection first second : Matrix Basis Basis Complex) :
    normalizedGroundAverage rank projection (first * projection * second) =
      normalizedGroundAverage rank projection (second * projection * first) := by
  unfold normalizedGroundAverage
  congr 1
  calc
    Matrix.trace (first * projection * second * projection) =
        Matrix.trace (projection * first * projection * second) := by
      rw [Matrix.trace_mul_comm (first * projection * second) projection]
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace (second * projection * first * projection) := by
      rw [Matrix.trace_mul_comm (projection * first * projection) second]
      simp only [Matrix.mul_assoc]

theorem idempotent_matrix_trace_eq_rank
    (projection : Matrix Basis Basis Complex) (idempotent : IsIdempotentElem projection) :
    Matrix.trace projection = (projection.rank : Complex) := by
  have idempotentMap : IsIdempotentElem (Matrix.toLin' projection) := by
    change Matrix.toLin' projection ∘ₗ Matrix.toLin' projection = Matrix.toLin' projection
    rw [← Matrix.toLin'_mul, idempotent.eq]
  have trace := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr idempotentMap).trace
  rw [Matrix.trace_toLin'_eq] at trace
  simpa only [Matrix.rank_eq_finrank_range_toLin projection
    (Pi.basisFun Complex Basis) (Pi.basisFun Complex Basis)] using trace

omit [DecidableEq Basis] in
theorem normalized_ground_average_nonnegative (rank : Nat)
    (projection observable : Matrix Basis Basis Complex)
    (isProjection : IsStarProjection projection) (positive : observable.PosSemidef) :
    0 ≤ normalizedGroundAverage rank projection observable := by
  have traceEq : Matrix.trace (projectionᴴ * observable * projection) =
      Matrix.trace (observable * projection) := by
    rw [show projectionᴴ = projection from isProjection.isSelfAdjoint.star_eq]
    rw [Matrix.trace_mul_cycle, isProjection.isIdempotentElem.eq, Matrix.trace_mul_comm]
  have traceNonnegative : 0 ≤ Matrix.trace (observable * projection) := by
    have nonnegative := (positive.conjTranspose_mul_mul_same projection).trace_nonneg
    rw [traceEq] at nonnegative
    exact nonnegative
  change 0 ≤ (rank : Complex)⁻¹ * Matrix.trace (observable * projection)
  rw [show (rank : Complex)⁻¹ = (((rank : Real)⁻¹ : Real) : Complex) by simp]
  exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg rank)))
    traceNonnegative

end FiniteTrace

/-- Finite-volume spectral data; the selected band need not be exactly degenerate. -/
structure FiniteSpectralSector where
  Basis : Type
  [basisFintype : Fintype Basis]
  [basisDecidableEq : DecidableEq Basis]
  hamiltonian : Matrix Basis Basis Complex
  projection : Matrix Basis Basis Complex

attribute [instance] FiniteSpectralSector.basisFintype FiniteSpectralSector.basisDecidableEq

namespace FiniteSpectralSector

open scoped Matrix

variable (sector : FiniteSpectralSector)

abbrev StateSpace := EuclideanSpace Complex sector.Basis

def hamiltonianOperator : Operator sector.StateSpace :=
  Matrix.toEuclideanCLM (n := sector.Basis) (𝕜 := Complex) sector.hamiltonian

def projectionOperator : Operator sector.StateSpace :=
  Matrix.toEuclideanCLM (n := sector.Basis) (𝕜 := Complex) sector.projection

def boundedHamiltonian (selfadjoint : IsSelfAdjoint sector.hamiltonian) :
    selfAdjoint (Operator sector.StateSpace) :=
  ⟨sector.hamiltonianOperator, by
    change star (Matrix.toEuclideanCLM (n := sector.Basis) (𝕜 := Complex) sector.hamiltonian) = _
    rw [← map_star, selfadjoint.star_eq]
    rfl⟩

def hamiltonianDynamics (selfadjoint : IsSelfAdjoint sector.hamiltonian) :
    HamiltonianDynamics sector.StateSpace :=
  .ofBounded (sector.boundedHamiltonian selfadjoint)

theorem hamiltonian_dynamics_real_generator
    (selfadjoint : IsSelfAdjoint sector.hamiltonian) :
    (sector.hamiltonianDynamics selfadjoint).RealTimeGeneratorAt :=
  bounded_real_time_generator _

theorem hamiltonian_dynamics_imaginary_generator
    (positive : sector.hamiltonian.PosSemidef) :
    (sector.hamiltonianDynamics positive.isHermitian).ImaginaryTimeGeneratorAt := by
  apply bounded_imaginary_time_generator
  exact (Matrix.isPositive_toEuclideanLin_iff.mpr positive)

theorem operator_real_spectrum :
    realSpectrum (sector.hamiltonianOperator.toPMap ⊤) =
      {energy : Real | (energy : Complex) ∈ spectrum Complex sector.hamiltonian} := by
  rw [bounded_real_spectrum_agrees_with_mathlib]
  simp only [hamiltonianOperator, AlgEquiv.spectrum_eq]


def rank : Nat := sector.projection.rank

def groundSpectrum : Set Real :=
  {energy | ∃ vector : sector.Basis → Complex,
    Module.End.HasEigenvector (Matrix.toLin' sector.hamiltonian) (energy : Complex) vector ∧
      sector.projection *ᵥ vector = vector}

def excitedSpectrum : Set Real :=
  {energy | ∃ vector : sector.Basis → Complex,
    Module.End.HasEigenvector (Matrix.toLin' sector.hamiltonian) (energy : Complex) vector ∧
      sector.projection *ᵥ vector = 0}

def GroundBandAt : Prop :=
  IsSelfAdjoint sector.hamiltonian ∧ IsStarProjection sector.projection ∧
    Commute sector.hamiltonian sector.projection ∧ 0 < sector.rank ∧
      sector.groundSpectrum.Nonempty ∧
        ∀ groundEnergy ∈ sector.groundSpectrum, ∀ excitedEnergy ∈ sector.excitedSpectrum,
          groundEnergy ≤ excitedEnergy

def GapAboveAt (gap : Real) : Prop :=
  0 < gap ∧ ∀ groundEnergy ∈ sector.groundSpectrum, ∀ excitedEnergy ∈ sector.excitedSpectrum,
    gap ≤ excitedEnergy - groundEnergy

def splitting : Real := Metric.diam sector.groundSpectrum

def NormalizedVectorAt (vector : sector.StateSpace) : Prop :=
  ‖vector‖ = 1 ∧ sector.projectionOperator vector = vector

def average (observable : Matrix sector.Basis sector.Basis Complex) : Complex :=
  normalizedGroundAverage sector.rank sector.projection observable

theorem ground_average_projection_identity (first second : Matrix sector.Basis sector.Basis Complex) :
    sector.average (first * sector.projection * second) =
      sector.average (second * sector.projection * first) :=
  normalized_ground_average_projection_identity sector.rank sector.projection first second

def matrixOfOperator : Operator sector.StateSpace ≃⋆ₐ[Complex]
    Matrix sector.Basis sector.Basis Complex :=
  (Matrix.toEuclideanCLM (n := sector.Basis) (𝕜 := Complex)).symm

def operatorTrace : Operator sector.StateSpace →L[Complex] Complex :=
  ((Matrix.traceLinearMap sector.Basis Complex Complex).comp
    sector.matrixOfOperator.toAlgEquiv.toLinearMap).toContinuousLinearMap

def operatorAverage : Operator sector.StateSpace →L[Complex] Complex :=
  (sector.rank : Complex)⁻¹ • sector.operatorTrace.comp
    ((ContinuousLinearMap.mul Complex (Operator sector.StateSpace)).flip sector.projectionOperator)

@[simp] theorem operator_average_apply (observable : Operator sector.StateSpace) :
    sector.operatorAverage observable = sector.average (sector.matrixOfOperator observable) := by
  simp [operatorAverage, operatorTrace, average, normalizedGroundAverage,
    matrixOfOperator, projectionOperator, map_mul]

def vectorFunctional (vector : sector.StateSpace) :
    ProjectedCorrelationFunctional (Operator sector.StateSpace) where
  expectation := vectorState vector
  groundTerm := projectedBilinear (vectorState vector) sector.projectionOperator

def averageFunctional : ProjectedCorrelationFunctional (Operator sector.StateSpace) where
  expectation := sector.operatorAverage
  groundTerm := projectedBilinear sector.operatorAverage sector.projectionOperator

theorem average_functional_ground_average_identity :
    sector.averageFunctional.GroundAverageIdentityAt := by
  intro first second
  change sector.operatorAverage (first * sector.projectionOperator * second) =
    sector.operatorAverage (second * sector.projectionOperator * first)
  simp only [operator_average_apply, map_mul]
  have projection : sector.matrixOfOperator sector.projectionOperator = sector.projection := by
    simp [matrixOfOperator, projectionOperator]
  rw [projection]
  exact sector.ground_average_projection_identity _ _

theorem operator_average_one (projection : IsStarProjection sector.projection)
    (positiveRank : 0 < sector.rank) : sector.operatorAverage 1 = 1 := by
  rw [operator_average_apply]
  simp only [map_one, average, normalizedGroundAverage, one_mul]
  rw [idempotent_matrix_trace_eq_rank sector.projection projection.isIdempotentElem]
  exact inv_mul_cancel₀ (by exact_mod_cast Nat.ne_of_gt positiveRank)

theorem vector_functional_normalized_positive (vector : sector.StateSpace)
    (normalized : ‖vector‖ = 1) : (sector.vectorFunctional vector).NormalizedPositiveAt :=
  ⟨normalized_vector_state_one vector normalized,
    fun observable => vector_state_nonnegative vector observable⟩

theorem operator_average_nonnegative (projection : IsStarProjection sector.projection)
    (observable : Operator sector.StateSpace) (positive : observable.IsPositive) :
    0 ≤ sector.operatorAverage observable := by
  have matrixPositive : (sector.matrixOfOperator observable).PosSemidef := by
    apply Matrix.isPositive_toEuclideanLin_iff.mp
    have same : (Matrix.toEuclideanCLM (n := sector.Basis) (𝕜 := Complex)
        (sector.matrixOfOperator observable)) = observable := by
      simp [matrixOfOperator]
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    rw [same]
    exact positive.toLinearMap
  rw [operator_average_apply]
  exact normalized_ground_average_nonnegative sector.rank sector.projection _ projection matrixPositive

theorem average_functional_normalized_positive (ground : sector.GroundBandAt) :
    sector.averageFunctional.NormalizedPositiveAt := by
  refine ⟨sector.operator_average_one ground.2.1 ground.2.2.2.1, ?_⟩
  intro observable
  exact sector.operator_average_nonnegative ground.2.1 (star observable * observable)
    (ContinuousLinearMap.isPositive_adjoint_comp_self observable)

variable {Algebra : Type*} [CStarAlgebra Algebra]

def PositiveUnitalRestrictionAt
    (restriction : Algebra →L[Complex] Operator sector.StateSpace) : Prop :=
  restriction 1 = 1 ∧
    ∀ observable : Algebra, (restriction (star observable * observable)).IsPositive

theorem restricted_vector_functional_normalized_positive
    (restriction : Algebra →L[Complex] Operator sector.StateSpace)
    (admissible : sector.PositiveUnitalRestrictionAt restriction)
    (vector : sector.StateSpace) (normalized : ‖vector‖ = 1) :
    ((sector.vectorFunctional vector).pullback restriction).NormalizedPositiveAt := by
  constructor
  · change vectorState vector (restriction 1) = 1
    rw [admissible.1]
    exact normalized_vector_state_one vector normalized
  · intro observable
    exact (admissible.2 observable).inner_nonneg_right vector

theorem restricted_average_functional_normalized_positive
    (restriction : Algebra →L[Complex] Operator sector.StateSpace)
    (admissible : sector.PositiveUnitalRestrictionAt restriction)
    (ground : sector.GroundBandAt) :
    (sector.averageFunctional.pullback restriction).NormalizedPositiveAt := by
  constructor
  · change sector.operatorAverage (restriction 1) = 1
    rw [admissible.1]
    exact sector.operator_average_one ground.2.1 ground.2.2.2.1
  · intro observable
    exact sector.operator_average_nonnegative ground.2.1 _ (admissible.2 observable)

abbrev diagonal {Basis : Type} [Fintype Basis] [DecidableEq Basis]
    (energy : Basis → Real) (ground : Finset Basis) : FiniteSpectralSector where
  Basis := Basis
  hamiltonian := Matrix.diagonal (fun index => (energy index : Complex))
  projection := Matrix.diagonal (fun index => if index ∈ ground then 1 else 0)

variable {Basis : Type} [Fintype Basis] [DecidableEq Basis]
variable (energy : Basis → Real) (ground : Finset Basis)

theorem diagonal_hamiltonian_is_selfadjoint : IsSelfAdjoint (diagonal energy ground).hamiltonian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  ext index
  simp

theorem diagonal_projection_is_star_projection : IsStarProjection (diagonal energy ground).projection := by
  constructor
  · change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext index
    split_ifs <;> simp
  · apply Matrix.isHermitian_diagonal_of_self_adjoint
    ext index
    split_ifs <;> simp_all

theorem diagonal_hamiltonian_commutes_with_projection :
    Commute (diagonal energy ground).hamiltonian (diagonal energy ground).projection := by
  change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  simp only [Matrix.diagonal_mul_diagonal]
  congr 1
  ext index
  exact mul_comm _ _

theorem diagonal_rank : (diagonal energy ground).rank = ground.card := by
  classical
  simp [rank, diagonal, Matrix.rank_diagonal]

theorem diagonal_ground_spectrum : (diagonal energy ground).groundSpectrum = energy '' (ground : Set Basis) := by
  classical
  ext value
  constructor
  · rintro ⟨vector, eigenvector, fixed⟩
    obtain ⟨index, nonzero⟩ := Function.ne_iff.mp eigenvector.2
    have eigenAt := congrFun eigenvector.apply_eq_smul index
    change (Matrix.diagonal (fun index => (energy index : Complex)) *ᵥ vector) index =
      (value : Complex) * vector index at eigenAt
    simp only [Matrix.mulVec_diagonal] at eigenAt
    have valueEq : energy index = value := by
      exact_mod_cast (mul_right_cancel₀ nonzero eigenAt)
    have fixedAt := congrFun fixed index
    change (Matrix.diagonal (fun index => if index ∈ ground then (1 : Complex) else 0) *ᵥ vector) index =
      vector index at fixedAt
    simp only [Matrix.mulVec_diagonal] at fixedAt
    have member : index ∈ ground := by
      by_contra outside
      simp [outside] at fixedAt
      exact nonzero fixedAt.symm
    exact ⟨index, member, valueEq⟩
  · rintro ⟨index, member, rfl⟩
    change index ∈ ground at member
    refine ⟨Pi.basisFun Complex Basis index, hasEigenvector_toLin'_diagonal _ index, ?_⟩
    ext other
    by_cases same : other = index
    · subst other
      simp [diagonal, Matrix.mulVec_diagonal, Pi.basisFun_apply, member]
    · simp [diagonal, Matrix.mulVec_diagonal, Pi.basisFun_apply, same]

theorem diagonal_excited_spectrum :
    (diagonal energy ground).excitedSpectrum = energy '' ((ground : Set Basis)ᶜ) := by
  classical
  ext value
  constructor
  · rintro ⟨vector, eigenvector, killed⟩
    obtain ⟨index, nonzero⟩ := Function.ne_iff.mp eigenvector.2
    have eigenAt := congrFun eigenvector.apply_eq_smul index
    change (Matrix.diagonal (fun index => (energy index : Complex)) *ᵥ vector) index =
      (value : Complex) * vector index at eigenAt
    simp only [Matrix.mulVec_diagonal] at eigenAt
    have valueEq : energy index = value := by
      exact_mod_cast (mul_right_cancel₀ nonzero eigenAt)
    have killedAt := congrFun killed index
    change (Matrix.diagonal (fun index => if index ∈ ground then (1 : Complex) else 0) *ᵥ vector) index = 0 at killedAt
    simp only [Matrix.mulVec_diagonal] at killedAt
    have outside : index ∉ ground := by
      intro member
      simp [member] at killedAt
      exact nonzero killedAt
    exact ⟨index, outside, valueEq⟩
  · rintro ⟨index, outside, rfl⟩
    change index ∉ ground at outside
    refine ⟨Pi.basisFun Complex Basis index, hasEigenvector_toLin'_diagonal _ index, ?_⟩
    ext other
    by_cases same : other = index
    · subst other
      simp [diagonal, Matrix.mulVec_diagonal, Pi.basisFun_apply, outside]
    · simp [diagonal, Matrix.mulVec_diagonal, Pi.basisFun_apply, same]

theorem diagonal_ground_band (inhabited : ground.Nonempty)
    (ordered : ∀ first ∈ ground, ∀ second ∉ ground, energy first ≤ energy second) :
    (diagonal energy ground).GroundBandAt := by
  refine ⟨diagonal_hamiltonian_is_selfadjoint energy ground,
    diagonal_projection_is_star_projection energy ground,
    diagonal_hamiltonian_commutes_with_projection energy ground, ?_, ?_, ?_⟩
  · rw [diagonal_rank]
    exact Finset.card_pos.mpr inhabited
  · rw [diagonal_ground_spectrum]
    obtain ⟨index, member⟩ := inhabited
    exact ⟨energy index, index, member, rfl⟩
  · rw [diagonal_ground_spectrum, diagonal_excited_spectrum]
    rintro _ ⟨first, firstMem, rfl⟩ _ ⟨second, secondOut, rfl⟩
    exact ordered first firstMem second secondOut

theorem diagonal_gap (gap : Real) (positive : 0 < gap)
    (separated : ∀ first ∈ ground, ∀ second ∉ ground, gap ≤ energy second - energy first) :
    (diagonal energy ground).GapAboveAt gap := by
  refine ⟨positive, ?_⟩
  rw [diagonal_ground_spectrum, diagonal_excited_spectrum]
  rintro _ ⟨first, firstMem, rfl⟩ _ ⟨second, secondOut, rfl⟩
  exact separated first firstMem second secondOut


theorem diagonal_average {Basis : Type} [Fintype Basis] [DecidableEq Basis]
    (energy : Basis → Real) (ground : Finset Basis) (observable : Basis → Complex) :
    (diagonal energy ground).average (Matrix.diagonal observable) =
      (ground.card : Complex)⁻¹ * ∑ index ∈ ground, observable index := by
  classical
  rw [average, normalizedGroundAverage, diagonal_rank]
  simp [diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Finset.sum_ite_mem]



theorem diagonal_operator_real_spectrum :
    realSpectrum ((diagonal energy ground).hamiltonianOperator.toPMap ⊤) = Set.range energy := by
  rw [operator_real_spectrum]
  ext value
  simp [diagonal, spectrum_diagonal]

theorem diagonal_hamiltonian_is_positive (nonnegative : ∀ index, 0 ≤ energy index) :
    (diagonal energy ground).hamiltonian.PosSemidef := by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro index
  exact_mod_cast nonnegative index

theorem diagonal_hamiltonian_operator_apply
    (vector : (diagonal energy ground).StateSpace) (index : Basis) :
    (diagonal energy ground).hamiltonianOperator vector index =
      (energy index : Complex) * vector index := by
  change (Matrix.diagonal (fun i => (energy i : Complex)) *ᵥ WithLp.ofLp vector) index = _
  simp only [Matrix.mulVec_diagonal]

theorem diagonal_projection_operator_apply
    (vector : (diagonal energy ground).StateSpace) (index : Basis) :
    (diagonal energy ground).projectionOperator vector index =
      if index ∈ ground then vector index else 0 := by
  change (Matrix.diagonal (fun i => if i ∈ ground then (1 : Complex) else 0) *ᵥ
    WithLp.ofLp vector) index = _
  simp [Matrix.mulVec_diagonal]

theorem diagonal_kernel_projection
    (zeroEnergy : ∀ index, index ∈ ground ↔ energy index = 0) :
    KernelProjectionAt ((diagonal energy ground).hamiltonianOperator.toPMap ⊤)
      (diagonal energy ground).projectionOperator := by
  refine ⟨?_, ?_⟩
  · have projection := diagonal_projection_is_star_projection energy ground
    constructor
    · change Matrix.toEuclideanCLM (n := Basis) (𝕜 := Complex) _ *
        Matrix.toEuclideanCLM (n := Basis) (𝕜 := Complex) _ = _
      rw [← map_mul, projection.isIdempotentElem.eq]
      rfl
    · change star (Matrix.toEuclideanCLM (n := Basis) (𝕜 := Complex) _) = _
      rw [← map_star, projection.isSelfAdjoint.star_eq]
      rfl
  · intro vector
    have kernel : KernelVectorAt ((diagonal energy ground).hamiltonianOperator.toPMap ⊤) vector ↔
        (diagonal energy ground).hamiltonianOperator vector = 0 := by
      simp [KernelVectorAt]
    rw [kernel]
    constructor
    · intro fixed
      ext index
      rw [diagonal_hamiltonian_operator_apply]
      by_cases member : index ∈ ground
      · simp [(zeroEnergy index).mp member]
      · have atIndex := congrArg (fun v : (diagonal energy ground).StateSpace => v index) fixed
        change (diagonal energy ground).projectionOperator vector index = vector index at atIndex
        rw [diagonal_projection_operator_apply, if_neg member] at atIndex
        simp [← atIndex]
    · intro killed
      ext index
      rw [diagonal_projection_operator_apply]
      by_cases member : index ∈ ground
      · simp [member]
      · have atIndex := congrArg (fun v : (diagonal energy ground).StateSpace => v index) killed
        change (diagonal energy ground).hamiltonianOperator vector index = 0 at atIndex
        rw [diagonal_hamiltonian_operator_apply] at atIndex
        have energyNonzero : (energy index : Complex) ≠ 0 := by
          exact_mod_cast mt (zeroEnergy index).mpr member
        have zero : vector index = 0 := (mul_eq_zero.mp atIndex).resolve_left energyNonzero
        simp [member, zero]

theorem diagonal_exact_spectral_gap (gap : Real) (positive : 0 < gap)
    (lower : ∀ index, energy index = 0 ∨ gap ≤ energy index)
    (attained : ∃ index, energy index = gap) :
    ExactSpectralGapAt ((diagonal energy ground).hamiltonianOperator.toPMap ⊤) gap := by
  have lowerBound : GapLowerBoundAt ((diagonal energy ground).hamiltonianOperator.toPMap ⊤) gap := by
    refine ⟨positive, ?_⟩
    rw [diagonal_operator_real_spectrum]
    apply Set.disjoint_left.mpr
    rintro value ⟨index, rfl⟩ interval
    rcases lower index with zero | bound
    · exact (ne_of_gt interval.1) zero
    · exact (not_lt_of_ge bound) interval.2
  refine ⟨lowerBound, ?_⟩
  apply IsGreatest.isLUB
  refine ⟨lowerBound, ?_⟩
  intro candidate candidateBound
  by_contra larger
  have candidateAbove : gap < candidate := lt_of_not_ge larger
  have member : gap ∈ realSpectrum ((diagonal energy ground).hamiltonianOperator.toPMap ⊤) := by
    rw [diagonal_operator_real_spectrum]
    exact attained
  exact Set.disjoint_left.mp candidateBound.2 member ⟨positive, candidateAbove⟩

open scoped Matrix.Norms.L2Operator in
theorem diagonal_heat_operator
    (time : NNReal) :
    ((diagonal energy ground).hamiltonianDynamics
      (diagonal_hamiltonian_is_selfadjoint energy ground)).heatAt time =
      Matrix.toEuclideanCLM (n := Basis) (𝕜 := Complex) (Matrix.diagonal
        (fun index => (Real.exp (-(time : Real) * energy index) : Complex))) := by
  letI : NormedAlgebra Rat (Operator (diagonal energy ground).StateSpace) :=
    .restrictScalars Rat Complex _
  letI : NormedAlgebra Rat (Matrix Basis Basis Complex) := .restrictScalars Rat Complex _
  change NormedSpace.exp (((-(time : Real) : Real) : Complex) • Matrix.toEuclideanCLM (n := Basis) (𝕜 := Complex)
    (Matrix.diagonal (fun index => (energy index : Complex)))) = _
  rw [← map_smul]
  rw [← NormedSpace.map_exp (Matrix.toEuclideanCLM (n := Basis) (𝕜 := Complex))
    (Matrix.toEuclideanCLM (n := Basis) (𝕜 := Complex)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional]
  congr 1
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  ext index
  simp only [Pi.coe_exp, Pi.smul_apply, smul_eq_mul]
  rw [← Complex.exp_eq_exp_ℂ]
  norm_cast

theorem diagonal_heat_operator_apply
    (time : NNReal) (vector : (diagonal energy ground).StateSpace) (index : Basis) :
    ((diagonal energy ground).hamiltonianDynamics
      (diagonal_hamiltonian_is_selfadjoint energy ground)).heatAt time vector index =
      (Real.exp (-(time : Real) * energy index) : Complex) * vector index := by
  rw [diagonal_heat_operator]
  change (Matrix.diagonal _ *ᵥ WithLp.ofLp vector) index = _
  simp only [Matrix.mulVec_diagonal]

open scoped Matrix.Norms.L2Operator in
theorem diagonal_spectral_damping (gap : Real)
    (lower : ∀ index ∉ ground, gap ≤ energy index) :
    ((diagonal energy ground).hamiltonianDynamics
      (diagonal_hamiltonian_is_selfadjoint energy ground)).SpectralDampingAt
        (diagonal energy ground).projectionOperator gap := by
  intro time vector killed
  let damping : Basis → Complex := fun index =>
    if index ∈ ground then 0 else (Real.exp (-(time : Real) * energy index) : Complex)
  let damped : Operator (diagonal energy ground).StateSpace :=
    Matrix.toEuclideanCLM (n := Basis) (𝕜 := Complex) (Matrix.diagonal damping)
  have action :
      ((diagonal energy ground).hamiltonianDynamics
        (diagonal_hamiltonian_is_selfadjoint energy ground)).heatAt time vector = damped vector := by
    ext index
    rw [diagonal_heat_operator_apply]
    change _ = (Matrix.diagonal damping *ᵥ WithLp.ofLp vector) index
    simp only [Matrix.mulVec_diagonal]
    by_cases member : index ∈ ground
    · have zero := congrArg (fun v : (diagonal energy ground).StateSpace => v index) killed
      change (diagonal energy ground).projectionOperator vector index = 0 at zero
      rw [diagonal_projection_operator_apply, if_pos member] at zero
      simp [damping, member, zero]
    · simp [damping, member]
  have bound : ‖damped‖ ≤ Real.exp (-gap * (time : Real)) := by
    dsimp only [damped]
    rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr
    intro index
    by_cases member : index ∈ ground
    · simp only [damping, if_pos member, norm_zero]
      positivity
    · simp only [damping, if_neg member, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc
        -(time : Real) * energy index ≤ -(time : Real) * gap :=
          mul_le_mul_of_nonpos_left (lower index member) (neg_nonpos.mpr time.property)
        _ = -gap * (time : Real) := by ring
  rw [action]
  exact (damped.le_opNorm vector).trans
    (mul_le_mul_of_nonneg_right bound (norm_nonneg vector))


end FiniteSpectralSector

/-! Inhabited operator controls for degeneracy, trace averaging, and long-range order. -/

open Filter Topology

namespace TwoLevelGroundSectorControls

open scoped InnerProductSpace ComplexOrder Matrix

abbrev Level := Fin 2
abbrev StateSpace := EuclideanSpace Complex Level

def energy (index : Level) : Real := if index = 0 then 0 else 1

abbrev sector : FiniteSpectralSector := .diagonal energy {0}

def basisVector (index : Level) : StateSpace := EuclideanSpace.single index 1

def matrixUnit (row column : Level) : Operator StateSpace :=
  InnerProductSpace.rankOne Complex (basisVector row) (basisVector column)

theorem matrix_unit_on_basis (row column index : Level) :
    matrixUnit row column (basisVector index) = if index = column then basisVector row else 0 := by
  simp [matrixUnit, basisVector, InnerProductSpace.rankOne_apply,
    EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, eq_comm]

theorem star_matrix_unit (row column : Level) : star (matrixUnit row column) = matrixUnit column row := by
  simp [matrixUnit, ContinuousLinearMap.star_eq_adjoint]

theorem hamiltonian_positive : sector.hamiltonian.PosSemidef := by
  apply FiniteSpectralSector.diagonal_hamiltonian_is_positive
  intro index
  simp only [energy]
  split_ifs <;> norm_num

def hamiltonian : selfAdjoint (Operator StateSpace) :=
  sector.boundedHamiltonian hamiltonian_positive.isHermitian

def dynamics : HamiltonianDynamics StateSpace :=
  HamiltonianDynamics.ofBounded hamiltonian

def representation : HilbertRepresentation (Operator StateSpace) :=
  .identity StateSpace

def evolution : QuantumCommutator.TimeEvolution (Operator := Operator StateSpace) :=
  QuantumCommutator.hamiltonianTimeEvolution hamiltonian

theorem projection_on_basis (index : Level) :
    sector.projectionOperator (basisVector index) = if index = 0 then basisVector index else 0 := by
  ext other
  rw [FiniteSpectralSector.diagonal_projection_operator_apply]
  fin_cases index <;> fin_cases other <;>
    norm_num [basisVector, EuclideanSpace.single_apply, Fin.ext_iff]

theorem hamiltonian_on_basis (index : Level) :
    sector.hamiltonianOperator (basisVector index) = (energy index : Complex) • basisVector index := by
  ext other
  rw [FiniteSpectralSector.diagonal_hamiltonian_operator_apply]
  fin_cases index <;> fin_cases other <;>
    norm_num [energy, basisVector, EuclideanSpace.single_apply, Fin.ext_iff]

theorem ground_projection_is_rank_one :
    sector.projectionOperator = InnerProductSpace.rankOne Complex (basisVector 0) (basisVector 0) := by
  ext vector index
  rw [FiniteSpectralSector.diagonal_projection_operator_apply]
  simp only [basisVector, InnerProductSpace.rankOne_apply,
    EuclideanSpace.inner_single_left, PiLp.smul_apply, smul_eq_mul]
  fin_cases index <;> simp [EuclideanSpace.single_apply]

theorem actual_nonnegative_hamiltonian : NonnegativeHamiltonianAt dynamics.hamiltonian := by
  apply bounded_positive_hamiltonian_is_nonnegative
  exact Matrix.isPositive_toEuclideanLin_iff.mpr hamiltonian_positive

theorem actual_zero_energy_vector : NormalizedZeroEnergyVectorAt dynamics.hamiltonian (basisVector 0) := by
  refine ⟨by simp [basisVector], ⟨Submodule.mem_top, ?_⟩⟩
  change sector.hamiltonianOperator (basisVector 0) = 0
  simp [hamiltonian_on_basis, energy]

theorem actual_kernel_projection : KernelProjectionAt dynamics.hamiltonian sector.projectionOperator := by
  apply FiniteSpectralSector.diagonal_kernel_projection
  intro index
  fin_cases index <;> norm_num [energy, Fin.ext_iff]

theorem actual_exact_gap : ExactSpectralGapAt dynamics.hamiltonian 1 := by
  apply FiniteSpectralSector.diagonal_exact_spectral_gap _ _ 1 (by norm_num)
  · intro index
    fin_cases index <;> norm_num [energy, Fin.ext_iff]
  · exact ⟨1, by norm_num [energy, Fin.ext_iff]⟩

theorem actual_spectral_damping : dynamics.SpectralDampingAt sector.projectionOperator 1 := by
  apply FiniteSpectralSector.diagonal_spectral_damping
  intro index outside
  fin_cases index <;> norm_num [energy, Fin.ext_iff] at *

def ActualGappedTwoLevelSystem : Prop :=
  representation.ImplementsDynamicsAt dynamics evolution ∧
    NonnegativeHamiltonianAt dynamics.hamiltonian ∧
    NormalizedZeroEnergyVectorAt dynamics.hamiltonian (basisVector 0) ∧
    KernelProjectionAt dynamics.hamiltonian sector.projectionOperator ∧
    ExactSpectralGapAt dynamics.hamiltonian 1 ∧
    dynamics.SpectralDampingAt sector.projectionOperator 1

theorem actual_gapped_two_level_system : ActualGappedTwoLevelSystem := by
  refine ⟨?_, actual_nonnegative_hamiltonian, actual_zero_energy_vector,
    actual_kernel_projection, actual_exact_gap, actual_spectral_damping⟩
  apply HilbertRepresentation.identity_implements_bounded_hamiltonian
  exact Matrix.isPositive_toEuclideanLin_iff.mpr hamiltonian_positive

theorem raising_operator_has_no_ground_components :
    TargetGroundComponentsVanish (basisVector 0) sector.projectionOperator (matrixUnit 1 0) := by
  constructor
  · have raised : matrixUnit 1 0 (basisVector 0) = basisVector 1 := by
      simpa using matrix_unit_on_basis 1 0 0
    rw [raised]
    simpa using projection_on_basis 1
  · simp [star_matrix_unit, matrix_unit_on_basis]

theorem heat_on_basis (time : NNReal) (index : Level) :
    dynamics.heatAt time (basisVector index) =
      (Real.exp (-(time : Real) * energy index) : Complex) • basisVector index := by
  ext other
  change (((sector.hamiltonianDynamics
    (FiniteSpectralSector.diagonal_hamiltonian_is_selfadjoint energy {0})).heatAt time
      (basisVector index)) other) = _
  rw [FiniteSpectralSector.diagonal_heat_operator_apply]
  fin_cases index <;> fin_cases other <;>
    simp [energy, basisVector, EuclideanSpace.single_apply]

theorem actual_nonzero_imaginary_time_correlation (time : NNReal) :
    dynamics.correlation (basisVector 0) (matrixUnit 0 1) (matrixUnit 1 0) time =
      (Real.exp (-(time : Real)) : Complex) := by
  have raised : matrixUnit 1 0 (basisVector 0) = basisVector 1 := by
    simpa using matrix_unit_on_basis 1 0 0
  have lowered : matrixUnit 0 1 (basisVector 1) = basisVector 0 := by
    simpa using matrix_unit_on_basis 0 1 1
  simp only [HamiltonianDynamics.correlation, raised, heat_on_basis, map_smul, lowered]
  simp [energy, basisVector]

theorem exact_gap_is_not_an_arbitrary_lower_bound :
    ActualGappedTwoLevelSystem ∧ GapLowerBoundAt dynamics.hamiltonian (1 / 2) ∧
      ¬ ExactSpectralGapAt dynamics.hamiltonian (1 / 2) := by
  refine ⟨actual_gapped_two_level_system, ?_, ?_⟩
  · refine ⟨by norm_num, ?_⟩
    apply actual_exact_gap.1.2.mono_right
    intro value member
    exact ⟨member.1, lt_of_lt_of_le member.2 (by norm_num)⟩
  · intro exactHalf
    have impossible : (1 : Real) ≤ 1 / 2 := exactHalf.2.1 actual_exact_gap.1
    norm_num at impossible

end TwoLevelGroundSectorControls

namespace GroundSectorControls

abbrev Level := Fin 3
abbrev StateSpace := EuclideanSpace Complex Level

def basisVector (index : Level) : StateSpace := EuclideanSpace.single index 1

def matrixUnit (row column : Level) : Operator StateSpace :=
  InnerProductSpace.rankOne Complex (basisVector row) (basisVector column)

theorem matrix_unit_on_basis (row column index : Level) :
    matrixUnit row column (basisVector index) = if index = column then basisVector row else 0 := by
  simp [matrixUnit, basisVector, InnerProductSpace.rankOne_apply,
    EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, eq_comm]

theorem star_matrix_unit (row column : Level) : star (matrixUnit row column) = matrixUnit column row := by
  simp [matrixUnit, ContinuousLinearMap.star_eq_adjoint]

abbrev degenerateSector : FiniteSpectralSector :=
  .diagonal (fun index : Level => if index = 2 then 1 else 0) {0, 1}

theorem degenerate_sector_ground_band : degenerateSector.GroundBandAt := by
  apply FiniteSpectralSector.diagonal_ground_band
  · simp
  · intro first firstMem second secondOut
    fin_cases first <;> fin_cases second <;> norm_num [Fin.ext_iff] at *

theorem degenerate_sector_gap : degenerateSector.GapAboveAt 1 := by
  apply FiniteSpectralSector.diagonal_gap _ _ 1 (by norm_num)
  intro first firstMem second secondOut
  fin_cases first <;> fin_cases second <;> norm_num [Fin.ext_iff] at *

theorem degenerate_projection_on_basis (index : Level) :
    degenerateSector.projectionOperator (basisVector index) =
      if index = 2 then 0 else basisVector index := by
  simp only [FiniteSpectralSector.projectionOperator, degenerateSector, FiniteSpectralSector.diagonal,
    basisVector, EuclideanSpace.single, Matrix.toEuclideanCLM_toLp, Matrix.diagonal_mulVec_single, mul_one]
  fin_cases index <;> norm_num [Fin.ext_iff]

def ActualDegenerateGroundSector : Prop :=
  degenerateSector.GroundBandAt ∧ degenerateSector.GapAboveAt 1 ∧
    degenerateSector.rank = 2 ∧ degenerateSector.NormalizedVectorAt (basisVector 0)

theorem actual_degenerate_ground_sector : ActualDegenerateGroundSector := by
  refine ⟨degenerate_sector_ground_band, degenerate_sector_gap, ?_, ?_⟩
  · simpa [degenerateSector] using FiniteSpectralSector.diagonal_rank
      (fun index : Level => if index = 2 then (1 : Real) else 0) ({0, 1} : Finset Level)
  · exact ⟨by simp [basisVector], by simp [degenerate_projection_on_basis]⟩

theorem target_projection_without_adjoint_is_insufficient :
    ActualDegenerateGroundSector ∧
    degenerateSector.projectionOperator (matrixUnit 0 1 (basisVector 0)) = 0 ∧
    ¬ TargetGroundComponentsVanish (basisVector 0) degenerateSector.projectionOperator (matrixUnit 0 1) := by
  refine ⟨actual_degenerate_ground_sector, ?_, ?_⟩
  · simp [matrix_unit_on_basis]
  · intro both
    have := both.2
    rw [star_matrix_unit, matrix_unit_on_basis] at this
    have nonzero : basisVector 1 ≠ 0 := by simp [basisVector]
    have projection : degenerateSector.projectionOperator (basisVector 1) = basisVector 1 := by
      simpa using degenerate_projection_on_basis 1
    have killed : degenerateSector.projectionOperator (basisVector 1) = 0 := by simpa using this
    exact nonzero (projection.symm.trans killed)

theorem zero_expectation_in_degenerate_sector_is_insufficient :
    ActualDegenerateGroundSector ∧ vectorState (basisVector 0) (matrixUnit 0 1) = 0 ∧
      ¬ TargetGroundComponentsVanish (basisVector 0) degenerateSector.projectionOperator (matrixUnit 0 1) := by
  refine ⟨actual_degenerate_ground_sector, ?_, target_projection_without_adjoint_is_insufficient.2.2⟩
  simp [vector_state_apply, matrix_unit_on_basis]

theorem degenerate_vector_projected_terms :
    groundMatrixElement (basisVector 0) degenerateSector.projectionOperator
        (matrixUnit 0 1) (matrixUnit 1 0) = 1 ∧
      groundMatrixElement (basisVector 0) degenerateSector.projectionOperator
        (matrixUnit 1 0) (matrixUnit 0 1) = 0 := by
  constructor
  · have first : matrixUnit 1 0 (basisVector 0) = basisVector 1 := by
      simpa using matrix_unit_on_basis 1 0 0
    have projection : degenerateSector.projectionOperator (basisVector 1) = basisVector 1 := by
      simpa using degenerate_projection_on_basis 1
    have second : matrixUnit 0 1 (basisVector 1) = basisVector 0 := by
      simpa using matrix_unit_on_basis 0 1 1
    simp only [groundMatrixElement, vector_state_apply, ContinuousLinearMap.mul_apply, first, projection, second]
    simp [basisVector]
  · simp only [groundMatrixElement, vector_state_apply, ContinuousLinearMap.mul_apply,
      matrix_unit_on_basis]
    norm_num [basisVector]

theorem arbitrary_ground_vector_does_not_have_ground_average_identity :
    ActualDegenerateGroundSector ∧ degenerateSector.averageFunctional.GroundAverageIdentityAt ∧
      ¬ (degenerateSector.vectorFunctional (basisVector 0)).GroundAverageIdentityAt := by
  refine ⟨actual_degenerate_ground_sector, degenerateSector.average_functional_ground_average_identity, ?_⟩
  intro symmetric
  have equality := symmetric (matrixUnit 0 1) (matrixUnit 1 0)
  change groundMatrixElement (basisVector 0) degenerateSector.projectionOperator
      (matrixUnit 0 1) (matrixUnit 1 0) =
    groundMatrixElement (basisVector 0) degenerateSector.projectionOperator
      (matrixUnit 1 0) (matrixUnit 0 1) at equality
  rw [degenerate_vector_projected_terms.1, degenerate_vector_projected_terms.2] at equality
  exact one_ne_zero equality

def splitSize (volume : Nat) : Real := 1 / ((volume : Real) + 1)

abbrev quasiDegenerateSector (volume : Nat) : FiniteSpectralSector :=
  .diagonal (fun index : Level => if index = 0 then 0 else if index = 1 then splitSize volume else 2) {0, 1}

theorem split_size_positive (volume : Nat) : 0 < splitSize volume := by
  unfold splitSize
  positivity

theorem split_size_le_one (volume : Nat) : splitSize volume ≤ 1 := by
  unfold splitSize
  apply (div_le_one (by positivity)).mpr
  linarith [Nat.cast_nonneg (α := Real) volume]

theorem quasi_degenerate_sector_ground_band (volume : Nat) : (quasiDegenerateSector volume).GroundBandAt := by
  apply FiniteSpectralSector.diagonal_ground_band
  · simp
  · intro first firstMem second secondOut
    have bound := split_size_le_one volume
    fin_cases first <;> fin_cases second <;> norm_num [Fin.ext_iff] at *
    all_goals linarith

theorem quasi_degenerate_sector_uniform_gap (volume : Nat) : (quasiDegenerateSector volume).GapAboveAt 1 := by
  apply FiniteSpectralSector.diagonal_gap _ _ 1 (by norm_num)
  intro first firstMem second secondOut
  have bound := split_size_le_one volume
  fin_cases first <;> fin_cases second <;> norm_num [Fin.ext_iff] at *
  all_goals linarith

theorem quasi_degenerate_sector_splitting (volume : Nat) :
    (quasiDegenerateSector volume).splitting = splitSize volume := by
  unfold FiniteSpectralSector.splitting quasiDegenerateSector
  rw [FiniteSpectralSector.diagonal_ground_spectrum]
  have image : (fun index : Level => if index = 0 then (0 : Real)
      else if index = 1 then splitSize volume else 2) '' (({0, 1} : Finset Level) : Set Level) =
        {0, splitSize volume} := by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    norm_num [Fin.ext_iff]
  rw [image, Metric.diam_pair]
  simpa [Real.dist_eq, abs_neg] using abs_of_pos (split_size_positive volume)

theorem uniform_gap_and_vanishing_splitting_do_not_require_exact_finite_degeneracy :
    (∀ volume, (quasiDegenerateSector volume).GroundBandAt ∧
      (quasiDegenerateSector volume).GapAboveAt 1) ∧
    Tendsto (fun volume => (quasiDegenerateSector volume).splitting) atTop (nhds 0) ∧
      ¬ ∃ volume, (quasiDegenerateSector volume).splitting = 0 := by
  refine ⟨fun volume => ⟨quasi_degenerate_sector_ground_band volume,
      quasi_degenerate_sector_uniform_gap volume⟩, ?_, ?_⟩
  · simpa only [quasi_degenerate_sector_splitting, splitSize] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := Real))
  · rintro ⟨volume, zero⟩
    rw [quasi_degenerate_sector_splitting] at zero
    exact (ne_of_gt (split_size_positive volume)) zero


theorem quasi_degenerate_hamiltonian_is_positive (volume : Nat) :
    (quasiDegenerateSector volume).hamiltonian.PosSemidef := by
  apply FiniteSpectralSector.diagonal_hamiltonian_is_positive
  intro index
  fin_cases index <;> norm_num [Fin.ext_iff]
  exact (split_size_positive volume).le

def quasiDegenerateDynamics (volume : Nat) : HamiltonianDynamics StateSpace :=
  (quasiDegenerateSector volume).hamiltonianDynamics
    (quasi_degenerate_hamiltonian_is_positive volume).isHermitian

theorem quasi_degenerate_dynamics_are_generated (volume : Nat) :
    (quasiDegenerateDynamics volume).RealTimeGeneratorAt ∧
      (quasiDegenerateDynamics volume).ImaginaryTimeGeneratorAt ∧
      NonnegativeHamiltonianAt (quasiDegenerateDynamics volume).hamiltonian := by
  refine ⟨FiniteSpectralSector.hamiltonian_dynamics_real_generator _ _,
    FiniteSpectralSector.hamiltonian_dynamics_imaginary_generator _
      (quasi_degenerate_hamiltonian_is_positive volume), ?_⟩
  apply bounded_positive_hamiltonian_is_nonnegative
  exact Matrix.isPositive_toEuclideanLin_iff.mpr (quasi_degenerate_hamiltonian_is_positive volume)

theorem quasi_degenerate_band_projection_is_not_kernel (volume : Nat) :
    ¬ KernelProjectionAt (quasiDegenerateDynamics volume).hamiltonian
      (quasiDegenerateSector volume).projectionOperator := by
  intro kernel
  have fixed : (quasiDegenerateSector volume).projectionOperator (basisVector 1) = basisVector 1 := by
    ext index
    rw [FiniteSpectralSector.diagonal_projection_operator_apply]
    simp only [basisVector, EuclideanSpace.single_apply]
    fin_cases index <;> norm_num [Fin.ext_iff]
  obtain ⟨inDomain, zero⟩ := (kernel.2 (basisVector 1)).mp fixed
  change (quasiDegenerateSector volume).hamiltonianOperator (basisVector 1) = 0 at zero
  have component := congrArg (fun vector : StateSpace => vector (1 : Level)) zero
  change (quasiDegenerateSector volume).hamiltonianOperator (basisVector 1) 1 = 0 at component
  rw [FiniteSpectralSector.diagonal_hamiltonian_operator_apply] at component
  have splittingZero : splitSize volume = 0 := by
    exact_mod_cast (by simpa only [basisVector, EuclideanSpace.single_apply,
      show (1 : Level) ≠ 0 by decide, if_neg, if_pos rfl, ite_false, ite_true, mul_one] using component :
      (splitSize volume : Complex) = 0)
  exact (ne_of_gt (split_size_positive volume)) splittingZero

def ActualQuasiDegenerateHamiltonianFamily : Prop :=
  (∀ volume, (quasiDegenerateSector volume).GroundBandAt ∧
    (quasiDegenerateSector volume).GapAboveAt 1 ∧
    (quasiDegenerateDynamics volume).RealTimeGeneratorAt ∧
    (quasiDegenerateDynamics volume).ImaginaryTimeGeneratorAt ∧
    NonnegativeHamiltonianAt (quasiDegenerateDynamics volume).hamiltonian) ∧
      Filter.Tendsto (fun volume => (quasiDegenerateSector volume).splitting)
        Filter.atTop (nhds 0)

theorem actual_quasi_degenerate_band_is_not_exact_kernel :
    ActualQuasiDegenerateHamiltonianFamily ∧
      ∀ volume, ¬ KernelProjectionAt (quasiDegenerateDynamics volume).hamiltonian
        (quasiDegenerateSector volume).projectionOperator := by
  refine ⟨⟨?_, uniform_gap_and_vanishing_splitting_do_not_require_exact_finite_degeneracy.2.1⟩,
    quasi_degenerate_band_projection_is_not_kernel⟩
  intro volume
  exact ⟨quasi_degenerate_sector_ground_band volume, quasi_degenerate_sector_uniform_gap volume,
    (quasi_degenerate_dynamics_are_generated volume).1,
    (quasi_degenerate_dynamics_are_generated volume).2.1,
    (quasi_degenerate_dynamics_are_generated volume).2.2⟩

end GroundSectorControls

namespace IsingGroundSectorControls

abbrev Site (length : Nat) := Fin (length + 2)
abbrev Configuration (length : Nat) := Site length → Bool

def uniform (length : Nat) (spin : Bool) : Configuration length := fun _ => spin

def groundConfigurations (length : Nat) : Finset (Configuration length) :=
  {uniform length false, uniform length true}

def bondEnergy (length : Nat) (bond : Fin (length + 1)) (configuration : Configuration length) : Nat :=
  if configuration bond.castSucc = configuration bond.succ then 0 else 1

def domainWalls (length : Nat) (configuration : Configuration length) : Nat :=
  ∑ bond : Fin (length + 1), bondEnergy length bond configuration

def energy (length : Nat) (configuration : Configuration length) : Real := domainWalls length configuration

abbrev sector (length : Nat) : FiniteSpectralSector :=
  .diagonal (energy length) (groundConfigurations length)

theorem distinct_uniform_configurations (length : Nat) : uniform length false ≠ uniform length true := by
  intro equal
  have atFirst := congrFun equal (0 : Site length)
  exact Bool.false_ne_true atFirst

theorem domain_walls_zero_iff_uniform (length : Nat) (configuration : Configuration length) :
    domainWalls length configuration = 0 ↔ ∃ spin, configuration = uniform length spin := by
  constructor
  · intro zero
    have adjacent : ∀ bond : Fin (length + 1), configuration bond.castSucc = configuration bond.succ := by
      intro bond
      have term := (Finset.sum_eq_zero_iff.mp zero) bond (Finset.mem_univ _)
      by_contra different
      simp [bondEnergy, different] at term
    refine ⟨configuration 0, ?_⟩
    funext index
    change configuration index = configuration 0
    refine Fin.induction rfl (fun bond previous => (adjacent bond).symm.trans previous) index
  · rintro ⟨spin, rfl⟩
    simp [domainWalls, bondEnergy, uniform]

theorem mem_ground_iff_zero_domain_walls (length : Nat) (configuration : Configuration length) :
    configuration ∈ groundConfigurations length ↔ domainWalls length configuration = 0 := by
  rw [domain_walls_zero_iff_uniform]
  simp only [groundConfigurations, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (equal | equal)
    · exact ⟨false, equal⟩
    · exact ⟨true, equal⟩
  · rintro ⟨spin, equal⟩
    cases spin
    · exact Or.inl equal
    · exact Or.inr equal

theorem actual_ground_band (length : Nat) : (sector length).GroundBandAt := by
  apply FiniteSpectralSector.diagonal_ground_band
  · simp [groundConfigurations]
  · intro first firstGround second _secondExcited
    have zero := (mem_ground_iff_zero_domain_walls length first).mp firstGround
    simp only [energy, zero, Nat.cast_zero]
    exact Nat.cast_nonneg _

theorem uniform_spectral_gap (length : Nat) : (sector length).GapAboveAt 1 := by
  apply FiniteSpectralSector.diagonal_gap _ _ 1 (by norm_num)
  intro first firstGround second secondExcited
  have zero := (mem_ground_iff_zero_domain_walls length first).mp firstGround
  have nonzero : domainWalls length second ≠ 0 := by
    intro zero
    exact secondExcited ((mem_ground_iff_zero_domain_walls length second).mpr zero)
  have lower := Nat.one_le_iff_ne_zero.mpr nonzero
  simp only [energy, zero, Nat.cast_zero, sub_zero]
  exact_mod_cast lower

theorem ground_rank_two (length : Nat) : (sector length).rank = 2 := by
  rw [sector, FiniteSpectralSector.diagonal_rank]
  simp [groundConfigurations, distinct_uniform_configurations]

def spinValue (spin : Bool) : Complex := if spin then -1 else 1

def spinObservable (length : Nat) (site : Site length) :
    Matrix (Configuration length) (Configuration length) Complex :=
  Matrix.diagonal (fun configuration => spinValue (configuration site))

def firstObservable (length : Nat) := spinObservable length 0
def lastObservable (length : Nat) := spinObservable length (Fin.last (length + 1))

def bondHamiltonian (length : Nat) (bond : Fin (length + 1)) :
    Matrix (Configuration length) (Configuration length) Complex :=
  Matrix.diagonal (fun configuration => (bondEnergy length bond configuration : Complex))

def siteDistance (length : Nat) (first second : Site length) : Real :=
  |(first.val : Real) - second.val|

def endpointDistance (length : Nat) : Real := siteDistance length 0 (Fin.last (length + 1))

theorem bond_depends_only_on_adjacent_spins (length : Nat) (bond : Fin (length + 1))
    (first second : Configuration length)
    (left : first bond.castSucc = second bond.castSucc)
    (right : first bond.succ = second bond.succ) :
    bondEnergy length bond first = bondEnergy length bond second := by
  simp only [bondEnergy, left, right]

theorem bond_support_has_distance_one (length : Nat) (bond : Fin (length + 1)) :
    siteDistance length bond.castSucc bond.succ = 1 := by
  simp [siteDistance, Nat.cast_add, Nat.cast_one]

theorem endpoint_distance (length : Nat) : endpointDistance length = (length : Real) + 1 := by
  simp only [endpointDistance, siteDistance, Fin.val_zero, Fin.val_last, Nat.cast_zero,
    zero_sub, abs_neg, Nat.cast_add, Nat.cast_one]
  exact abs_of_nonneg (by positivity)

theorem hamiltonian_is_nearest_neighbor_sum (length : Nat) :
    (sector length).hamiltonian = ∑ bond, bondHamiltonian length bond := by
  ext first second
  rw [Matrix.sum_apply]
  by_cases same : first = second
  · subst second
    simp [energy, domainWalls, bondHamiltonian, Matrix.diagonal, Nat.cast_sum]
  · simp [energy, domainWalls, bondHamiltonian, Matrix.diagonal, same]

theorem average_single_spin_zero (length : Nat) (site : Site length) :
    (sector length).average (spinObservable length site) = 0 := by
  rw [spinObservable, FiniteSpectralSector.diagonal_average]
  simp [groundConfigurations, distinct_uniform_configurations, uniform, spinValue]

theorem average_endpoint_product_one (length : Nat) :
    (sector length).average (firstObservable length * lastObservable length) = 1 := by
  rw [firstObservable, lastObservable, spinObservable, spinObservable, Matrix.diagonal_mul_diagonal]
  rw [FiniteSpectralSector.diagonal_average]
  norm_num [groundConfigurations, distinct_uniform_configurations, uniform, spinValue]

theorem average_endpoint_ground_term_one (length : Nat) :
    (sector length).average (firstObservable length * (sector length).projection * lastObservable length) = 1 := by
  change (FiniteSpectralSector.diagonal (energy length) (groundConfigurations length)).average
    (Matrix.diagonal _ * Matrix.diagonal _ * Matrix.diagonal _) = 1
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, FiniteSpectralSector.diagonal_average]
  norm_num [groundConfigurations, distinct_uniform_configurations, uniform, spinValue]

def correctedCorrelation (length : Nat) : Complex :=
  (sector length).average (firstObservable length * lastObservable length) - (1 / 2 : Complex) *
    ((sector length).average (firstObservable length * (sector length).projection * lastObservable length) +
      (sector length).average (lastObservable length * (sector length).projection * firstObservable length))

theorem corrected_endpoint_correlation_zero (length : Nat) : correctedCorrelation length = 0 := by
  rw [correctedCorrelation,
    ← (sector length).ground_average_projection_identity (firstObservable length) (lastObservable length),
    average_endpoint_product_one, average_endpoint_ground_term_one]
  ring

def UniformRawExponentialBound (prefactor rate : Real) : Prop :=
  ∀ length : Nat, ‖(sector length).average (firstObservable length * lastObservable length)‖ ≤
    prefactor * Real.exp (-rate * endpointDistance length)

def ActualUniformlyGappedIsingFamily : Prop :=
  ∀ length, (sector length).hamiltonian = ∑ bond, bondHamiltonian length bond ∧
    (∀ bond : Fin (length + 1), siteDistance length bond.castSucc bond.succ = 1) ∧
    (sector length).GroundBandAt ∧ (sector length).GapAboveAt 1 ∧
      (sector length).rank = 2 ∧ correctedCorrelation length = 0 ∧
      (sector length).average (firstObservable length * lastObservable length) = 1

def UnsubtractedExponentialDecay : Prop :=
  ∃ prefactor rate : Real, 0 < rate ∧ UniformRawExponentialBound prefactor rate

theorem uniformly_gapped_ising_chains_have_persistent_raw_correlations :
    ActualUniformlyGappedIsingFamily ∧
    ∀ (prefactor rate : Real), 0 < rate → ¬ UniformRawExponentialBound prefactor rate := by
  refine ⟨fun length => ⟨hamiltonian_is_nearest_neighbor_sum length, bond_support_has_distance_one length,
    actual_ground_band length, uniform_spectral_gap length, ground_rank_two length,
    corrected_endpoint_correlation_zero length, average_endpoint_product_one length⟩, ?_⟩
  intro prefactor rate positive bound
  have tends : Tendsto (fun length : Nat => prefactor * Real.exp (-rate * ((length : Real) + 1)))
      atTop (nhds 0) := by
    have grows : Tendsto (fun length : Nat => (length : Real) + 1) atTop atTop := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (tendsto_add_atTop_iff_nat 1).2 (tendsto_natCast_atTop_atTop (R := Real))
    have exponent : Tendsto (fun length : Nat => -rate * ((length : Real) + 1)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos positive) grows
    simpa using (Real.tendsto_exp_atBot.comp exponent).const_mul prefactor
  have impossible : (1 : Real) ≤ 0 := ge_of_tendsto tends
    (Filter.Eventually.of_forall fun length => by
      simpa [average_endpoint_product_one, endpoint_distance] using bound length)
  norm_num at impossible

theorem actual_corrected_ising_clustering_does_not_imply_raw_decay :
    ActualUniformlyGappedIsingFamily ∧ ¬ UnsubtractedExponentialDecay := by
  refine ⟨uniformly_gapped_ising_chains_have_persistent_raw_correlations.1, ?_⟩
  rintro ⟨prefactor, rate, positive, bound⟩
  exact uniformly_gapped_ising_chains_have_persistent_raw_correlations.2 prefactor rate positive bound

end IsingGroundSectorControls

end QuantumGroundSector

end GroundSectorOperatorSemantics

universe
  uDescription uSystem uInteraction uRepresentation uState uGroundSector
  uProjection uObservable uRegion uGap uPropagationBound uCorrelationBound
  uRegime uTheory uWorld uDerivation

/--
Proof-free data selected by one spectral-gap clustering argument.

The model retains its fifteen physical indices and exactly the sixteen
relation families used by the shared inference. It stores no proof that the
route is applicable or physically representative.
-/
structure SpectralGapClusteringModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (Interaction : Type uInteraction)
    (Representation : Type uRepresentation)
    (State : Type uState)
    (GroundSector : Type uGroundSector)
    (Projection : Type uProjection)
    (Observable : Type uObservable)
    (Region : Type uRegion)
    (Gap : Type uGap)
    (PropagationBound : Type uPropagationBound)
    (CorrelationBound : Type uCorrelationBound)
    (Regime : Type uRegime) where
  description : Description
  system : System
  interaction : Interaction
  representation : Representation
  state : State
  groundSector : GroundSector
  projection : Projection
  sourceObservable : Observable
  targetObservable : Observable
  sourceRegion : Region
  targetRegion : Region
  gap : Gap
  propagationBound : PropagationBound
  correlationBound : CorrelationBound
  regime : Regime
  validAt : Description → Regime → Prop
  descriptionModelsSystem :
    Description → System → Regime → Prop
  interactionGovernsSystem :
    Interaction → System → Regime → Prop
  dynamicsDefinedFor :
    Description → Interaction → Regime → Prop
  representationImplementsDynamics :
    Representation → Interaction → Regime → Prop
  stateBelongsToGroundSector :
    State → GroundSector → Representation → Prop
  projectionRepresentsGroundSector :
    Projection → GroundSector → Representation → Prop
  nonzeroGapAboveGroundSector :
    Gap → GroundSector → Representation → Prop
  observableLocalizedIn :
    Observable → Region → Prop
  regionsMetricSeparatedAt :
    Region → Region → Regime → Prop
  interactionDecayControlledAt :
    Interaction → Regime → Prop
  finitePropagationBoundAvailableFor :
    Interaction → Observable → Observable → Region → Region →
      PropagationBound → Regime → Prop
  frequencyFilterSeparatesGroundAndExcitedSectors :
    State → GroundSector → Projection → Observable → Observable →
      Gap → Representation → Regime → Prop
  groundSectorCorrectionSpecifiedFor :
    State → GroundSector → Projection → Observable → Observable → Prop
  correctedCorrelationBoundCalculatedFor :
    State → Projection → Observable → Observable → Region → Region →
      Gap → PropagationBound → CorrelationBound → Regime → Prop
  correctedCorrelationDecaysWithSeparation :
    CorrelationBound → Region → Region → Regime → Prop

/--
Typed gapped-local structure used by one complete clustering calculation.
The calculated correlation bound is excluded because it belongs to the
explained phenomenon rather than the constraining setup.
-/
structure GappedLocalClusteringConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Interaction : Type uInteraction)
    (Representation : Type uRepresentation)
    (State : Type uState)
    (GroundSector : Type uGroundSector)
    (Projection : Type uProjection)
    (Observable : Type uObservable)
    (Region : Type uRegion)
    (Gap : Type uGap)
    (PropagationBound : Type uPropagationBound)
    (Regime : Type uRegime) where
  description : Description
  system : System
  interaction : Interaction
  representation : Representation
  state : State
  groundSector : GroundSector
  projection : Projection
  sourceObservable : Observable
  targetObservable : Observable
  sourceRegion : Region
  targetRegion : Region
  gap : Gap
  propagationBound : PropagationBound
  regime : Regime

/-!
The source-sensitive constraint pairs the common gapped-local clustering
problem with one independently realized paper-local derivation. It stores no
clustering result and no proof of route applicability.
-/
structure GappedLocalClusteringDerivationConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Interaction : Type uInteraction)
    (Representation : Type uRepresentation)
    (State : Type uState)
    (GroundSector : Type uGroundSector)
    (Projection : Type uProjection)
    (Observable : Type uObservable)
    (Region : Type uRegion)
    (Gap : Type uGap)
    (PropagationBound : Type uPropagationBound)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  clusteringConstraint :
    GappedLocalClusteringConstraint Description System Interaction
      Representation State GroundSector Projection Observable Region Gap
        PropagationBound Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The selected corrected-correlation phenomenon. It retains the ground-sector
correction, observable pair, separated supports, and calculated bound without
claiming decay for the unsubtracted correlation.
-/
structure CorrectedCorrelationDecayPhenomenon
    (State : Type uState)
    (GroundSector : Type uGroundSector)
    (Projection : Type uProjection)
    (Observable : Type uObservable)
    (Region : Type uRegion)
    (Gap : Type uGap)
    (PropagationBound : Type uPropagationBound)
    (CorrelationBound : Type uCorrelationBound)
    (Regime : Type uRegime) where
  state : State
  groundSector : GroundSector
  projection : Projection
  sourceObservable : Observable
  targetObservable : Observable
  sourceRegion : Region
  targetRegion : Region
  gap : Gap
  propagationBound : PropagationBound
  correlationBound : CorrelationBound
  regime : Regime

structure SpectralGapClusteringTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Interaction : Type uInteraction)
    (Representation : Type uRepresentation)
    (State : Type uState)
    (GroundSector : Type uGroundSector)
    (Projection : Type uProjection)
    (Observable : Type uObservable)
    (Region : Type uRegion)
    (Gap : Type uGap)
    (PropagationBound : Type uPropagationBound)
    (CorrelationBound : Type uCorrelationBound)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    SpectralGapClusteringModel
      Description System Interaction Representation State GroundSector
        Projection Observable Region Gap PropagationBound CorrelationBound
          Regime

structure SpectralGapClusteringWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Interaction : Type uInteraction)
    (Representation : Type uRepresentation)
    (State : Type uState)
    (GroundSector : Type uGroundSector)
    (Projection : Type uProjection)
    (Observable : Type uObservable)
    (Region : Type uRegion)
    (Gap : Type uGap)
    (PropagationBound : Type uPropagationBound)
    (CorrelationBound : Type uCorrelationBound)
    (Regime : Type uRegime) where
  world : World
  model :
    SpectralGapClusteringModel
      Description System Interaction Representation State GroundSector
        Projection Observable Region Gap PropagationBound CorrelationBound
          Regime

/-- The complete model-local claim family of the shared route. -/
inductive SpectralGapClusteringClaim where
  | selectedSpectralGapClusteringSemantics
  | selectedGappedLocalSetup
  | finitePropagationCalculation
  | finitePropagationInput
  | frequencyGapFilteringCalculation
  | frequencyGapFiltering
  | correctedCorrelationCalculation
  | groundSectorCorrection
  | calculatedCorrectedCorrelationBound
  | correctedCorrelationDecay
  | routeApplicable
  | establishedClustering
  | nonvacuousClustering
deriving DecidableEq, Repr

structure SpectralGapClusteringInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Interaction : Type uInteraction)
    (Representation : Type uRepresentation)
    (State : Type uState)
    (GroundSector : Type uGroundSector)
    (Projection : Type uProjection)
    (Observable : Type uObservable)
    (Region : Type uRegion)
    (Gap : Type uGap)
    (PropagationBound : Type uPropagationBound)
    (CorrelationBound : Type uCorrelationBound)
    (Regime : Type uRegime) where
  theoryUsesClusteringModel :
    Theory →
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime →
      Prop
  clusteringModelRepresentsWorld :
    SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime →
      World → Prop
  theoryClaim :
    Theory →
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime →
      SpectralGapClusteringClaim → Prop
  physicalClaim :
    World →
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime →
      SpectralGapClusteringClaim → Prop

/--
Relational semantics shared by the two independent clustering arguments.

The paper-local adapter decides what the ground sector, subtraction, gap,
propagation estimate, filtering calculation, and correlation bound mean.
-/
structure SpectralGapClusteringContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (Interaction : Type uInteraction)
    (Representation : Type uRepresentation)
    (State : Type uState)
    (GroundSector : Type uGroundSector)
    (Projection : Type uProjection)
    (Observable : Type uObservable)
    (Region : Type uRegion)
    (Gap : Type uGap)
    (PropagationBound : Type uPropagationBound)
    (CorrelationBound : Type uCorrelationBound)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedInteraction : Interaction
  selectedRepresentation : Representation
  selectedState : State
  selectedGroundSector : GroundSector
  selectedProjection : Projection
  selectedSourceObservable : Observable
  selectedTargetObservable : Observable
  selectedSourceRegion : Region
  selectedTargetRegion : Region
  selectedGap : Gap
  selectedPropagationBound : PropagationBound
  selectedCorrelationBound : CorrelationBound
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  descriptionModelsSystem :
    Description → System → Regime → Prop
  interactionGovernsSystem :
    Interaction → System → Regime → Prop
  dynamicsDefinedFor :
    Description → Interaction → Regime → Prop
  representationImplementsDynamics :
    Representation → Interaction → Regime → Prop
  stateBelongsToGroundSector :
    State → GroundSector → Representation → Prop
  projectionRepresentsGroundSector :
    Projection → GroundSector → Representation → Prop
  nonzeroGapAboveGroundSector :
    Gap → GroundSector → Representation → Prop
  observableLocalizedIn :
    Observable → Region → Prop
  regionsMetricSeparatedAt :
    Region → Region → Regime → Prop
  interactionDecayControlledAt :
    Interaction → Regime → Prop
  finitePropagationBoundAvailableFor :
    Interaction → Observable → Observable → Region → Region →
      PropagationBound → Regime → Prop
  frequencyFilterSeparatesGroundAndExcitedSectors :
    State → GroundSector → Projection → Observable → Observable →
      Gap → Representation → Regime → Prop
  groundSectorCorrectionSpecifiedFor :
    State → GroundSector → Projection → Observable → Observable → Prop
  correctedCorrelationBoundCalculatedFor :
    State → Projection → Observable → Observable → Region → Region →
      Gap → PropagationBound → CorrelationBound → Regime → Prop
  correctedCorrelationDecaysWithSeparation :
    CorrelationBound → Region → Region → Regime → Prop

namespace SpectralGapClusteringModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Interaction : Type uInteraction}
  {Representation : Type uRepresentation}
  {State : Type uState}
  {GroundSector : Type uGroundSector}
  {Projection : Type uProjection}
  {Observable : Type uObservable}
  {Region : Type uRegion}
  {Gap : Type uGap}
  {PropagationBound : Type uPropagationBound}
  {CorrelationBound : Type uCorrelationBound}
  {Regime : Type uRegime}

def GappedLocalSystemSetup
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  model.validAt model.description model.regime ∧
    model.descriptionModelsSystem
        model.description model.system model.regime ∧
      model.interactionGovernsSystem
          model.interaction model.system model.regime ∧
        model.dynamicsDefinedFor
            model.description model.interaction model.regime ∧
          model.representationImplementsDynamics
              model.representation model.interaction model.regime ∧
            model.stateBelongsToGroundSector
                model.state model.groundSector model.representation ∧
              model.projectionRepresentsGroundSector
                  model.projection model.groundSector model.representation ∧
                model.nonzeroGapAboveGroundSector
                    model.gap model.groundSector model.representation ∧
                  model.observableLocalizedIn
                      model.sourceObservable model.sourceRegion ∧
                    model.observableLocalizedIn
                        model.targetObservable model.targetRegion ∧
                      model.regionsMetricSeparatedAt
                          model.sourceRegion model.targetRegion model.regime ∧
                        model.interactionDecayControlledAt
                          model.interaction model.regime

def FinitePropagationCalculation
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  model.GappedLocalSystemSetup →
    model.finitePropagationBoundAvailableFor
      model.interaction model.sourceObservable model.targetObservable
        model.sourceRegion model.targetRegion model.propagationBound
          model.regime

def FrequencyGapFilteringCalculation
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  model.GappedLocalSystemSetup →
    model.frequencyFilterSeparatesGroundAndExcitedSectors
      model.state model.groundSector model.projection model.sourceObservable
        model.targetObservable model.gap model.representation model.regime

def CorrectedCorrelationCalculation
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  model.GappedLocalSystemSetup →
    model.finitePropagationBoundAvailableFor
        model.interaction model.sourceObservable model.targetObservable
          model.sourceRegion model.targetRegion model.propagationBound
            model.regime →
      model.frequencyFilterSeparatesGroundAndExcitedSectors
          model.state model.groundSector model.projection
            model.sourceObservable model.targetObservable model.gap
              model.representation model.regime →
        model.groundSectorCorrectionSpecifiedFor
            model.state model.groundSector model.projection
              model.sourceObservable model.targetObservable ∧
          model.correctedCorrelationBoundCalculatedFor
              model.state model.projection model.sourceObservable
                model.targetObservable model.sourceRegion model.targetRegion
                  model.gap model.propagationBound model.correlationBound
                    model.regime ∧
            model.correctedCorrelationDecaysWithSeparation
              model.correlationBound model.sourceRegion model.targetRegion
                model.regime

def TechnicalRouteApplicable
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  model.GappedLocalSystemSetup ∧
    model.FinitePropagationCalculation ∧
      model.FrequencyGapFilteringCalculation ∧
        model.CorrectedCorrelationCalculation

def ClusteringResult
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  model.finitePropagationBoundAvailableFor
      model.interaction model.sourceObservable model.targetObservable
        model.sourceRegion model.targetRegion model.propagationBound
          model.regime ∧
    model.frequencyFilterSeparatesGroundAndExcitedSectors
        model.state model.groundSector model.projection model.sourceObservable
          model.targetObservable model.gap model.representation model.regime ∧
      model.groundSectorCorrectionSpecifiedFor
          model.state model.groundSector model.projection
            model.sourceObservable model.targetObservable ∧
        model.correctedCorrelationBoundCalculatedFor
            model.state model.projection model.sourceObservable
              model.targetObservable model.sourceRegion model.targetRegion
                model.gap model.propagationBound model.correlationBound
                  model.regime ∧
          model.correctedCorrelationDecaysWithSeparation
            model.correlationBound model.sourceRegion model.targetRegion
              model.regime

/--
Direct physical content of one completed spectral-gap clustering argument.
Unlike exact selected-record semantics, this proposition drops model equality
while retaining the actual gapped-local setup and all five consumed clustering
outputs at one model. The implication-valued paper calculations are derivation
contracts, not terminal physical content.
-/
def NonvacuousSpectralGapClusteringAt
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  model.GappedLocalSystemSetup ∧
    model.finitePropagationBoundAvailableFor
        model.interaction model.sourceObservable model.targetObservable
          model.sourceRegion model.targetRegion model.propagationBound
            model.regime ∧
      model.frequencyFilterSeparatesGroundAndExcitedSectors
          model.state model.groundSector model.projection
            model.sourceObservable model.targetObservable model.gap
              model.representation model.regime ∧
        model.groundSectorCorrectionSpecifiedFor
            model.state model.groundSector model.projection
              model.sourceObservable model.targetObservable ∧
          model.correctedCorrelationBoundCalculatedFor
              model.state model.projection model.sourceObservable
                model.targetObservable model.sourceRegion
                  model.targetRegion model.gap model.propagationBound
                    model.correlationBound model.regime ∧
            model.correctedCorrelationDecaysWithSeparation
              model.correlationBound model.sourceRegion
                model.targetRegion model.regime

/-- The complete selected gapped-local constraint as typed data. -/
def selectedGappedLocalClusteringConstraint
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    GappedLocalClusteringConstraint
      Description System Interaction Representation State GroundSector
        Projection Observable Region Gap PropagationBound Regime where
  description := model.description
  system := model.system
  interaction := model.interaction
  representation := model.representation
  state := model.state
  groundSector := model.groundSector
  projection := model.projection
  sourceObservable := model.sourceObservable
  targetObservable := model.targetObservable
  sourceRegion := model.sourceRegion
  targetRegion := model.targetRegion
  gap := model.gap
  propagationBound := model.propagationBound
  regime := model.regime

/-- The selected gapped-local constraint with one source derivation. -/
def selectedGappedLocalClusteringDerivationConstraint
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    GappedLocalClusteringDerivationConstraint Description System Interaction
      Representation State GroundSector Projection Observable Region Gap
        PropagationBound Regime Derivation where
  clusteringConstraint := model.selectedGappedLocalClusteringConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The selected corrected-correlation decay whose structure is explained. -/
def selectedCorrectedCorrelationDecayPhenomenon
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    CorrectedCorrelationDecayPhenomenon
      State GroundSector Projection Observable Region Gap PropagationBound
        CorrelationBound Regime where
  state := model.state
  groundSector := model.groundSector
  projection := model.projection
  sourceObservable := model.sourceObservable
  targetObservable := model.targetObservable
  sourceRegion := model.sourceRegion
  targetRegion := model.targetRegion
  gap := model.gap
  propagationBound := model.propagationBound
  correlationBound := model.correlationBound
  regime := model.regime

end SpectralGapClusteringModel

namespace SpectralGapClusteringContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Interaction : Type uInteraction}
  {Representation : Type uRepresentation}
  {State : Type uState}
  {GroundSector : Type uGroundSector}
  {Projection : Type uProjection}
  {Observable : Type uObservable}
  {Region : Type uRegion}
  {Gap : Type uGap}
  {PropagationBound : Type uPropagationBound}
  {CorrelationBound : Type uCorrelationBound}
  {Regime : Type uRegime}

def modelAt
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (description : Description)
    (system : System)
    (interaction : Interaction)
    (representation : Representation)
    (state : State)
    (groundSector : GroundSector)
    (projection : Projection)
    (sourceObservable targetObservable : Observable)
    (sourceRegion targetRegion : Region)
    (gap : Gap)
    (propagationBound : PropagationBound)
    (correlationBound : CorrelationBound)
    (regime : Regime) :
    SpectralGapClusteringModel
      Description System Interaction Representation State GroundSector
        Projection Observable Region Gap PropagationBound CorrelationBound
          Regime where
  description := description
  system := system
  interaction := interaction
  representation := representation
  state := state
  groundSector := groundSector
  projection := projection
  sourceObservable := sourceObservable
  targetObservable := targetObservable
  sourceRegion := sourceRegion
  targetRegion := targetRegion
  gap := gap
  propagationBound := propagationBound
  correlationBound := correlationBound
  regime := regime
  validAt := context.validity.validAt
  descriptionModelsSystem := context.descriptionModelsSystem
  interactionGovernsSystem := context.interactionGovernsSystem
  dynamicsDefinedFor := context.dynamicsDefinedFor
  representationImplementsDynamics :=
    context.representationImplementsDynamics
  stateBelongsToGroundSector := context.stateBelongsToGroundSector
  projectionRepresentsGroundSector :=
    context.projectionRepresentsGroundSector
  nonzeroGapAboveGroundSector := context.nonzeroGapAboveGroundSector
  observableLocalizedIn := context.observableLocalizedIn
  regionsMetricSeparatedAt := context.regionsMetricSeparatedAt
  interactionDecayControlledAt := context.interactionDecayControlledAt
  finitePropagationBoundAvailableFor :=
    context.finitePropagationBoundAvailableFor
  frequencyFilterSeparatesGroundAndExcitedSectors :=
    context.frequencyFilterSeparatesGroundAndExcitedSectors
  groundSectorCorrectionSpecifiedFor :=
    context.groundSectorCorrectionSpecifiedFor
  correctedCorrelationBoundCalculatedFor :=
    context.correctedCorrelationBoundCalculatedFor
  correctedCorrelationDecaysWithSeparation :=
    context.correctedCorrelationDecaysWithSeparation

/--
The unique model fixed by the context's fifteen selected physical indices.
-/
def selectedModel
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    SpectralGapClusteringModel
      Description System Interaction Representation State GroundSector
        Projection Observable Region Gap PropagationBound CorrelationBound
          Regime :=
  context.modelAt context.selectedDescription context.selectedSystem
    context.selectedInteraction context.selectedRepresentation
      context.selectedState context.selectedGroundSector
        context.selectedProjection context.selectedSourceObservable
          context.selectedTargetObservable context.selectedSourceRegion
            context.selectedTargetRegion context.selectedGap
              context.selectedPropagationBound context.selectedCorrelationBound
                context.selectedRegime

/-
The selected model retains the context-owned indices and exactly the relation
families used by the shared route.
-/
def SelectedSpectralGapClusteringSemanticsAt
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  model = context.selectedModel

def GappedLocalSystemSetupAt
    (_context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  model.GappedLocalSystemSetup

def FinitePropagationCalculationAt
    (_context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  model.FinitePropagationCalculation

def FrequencyGapFilteringCalculationAt
    (_context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  model.FrequencyGapFilteringCalculation

def CorrectedCorrelationCalculationAt
    (_context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  model.CorrectedCorrelationCalculation

/--
The exact output of a finite-velocity commutator calculation is admissible as
the selected real-time propagation input to this exact clustering model.
-/
def ConeBoundAdmissibleAsClusteringPropagationAt
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (coneContext :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region PropagationBound
          Regime)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  context.SelectedSpectralGapClusteringSemanticsAt model →
    coneContext.commutatorConeCalculatedFor
          model.description model.interaction model.sourceObservable
            model.targetObservable model.sourceRegion model.targetRegion
              model.propagationBound model.regime →
      coneContext.commutatorBoundStateIndependent
          model.propagationBound model.regime →
        coneContext.commutatorSuppressedOutsideCone
            model.propagationBound model.sourceRegion model.targetRegion
              model.regime →
          model.finitePropagationBoundAvailableFor
            model.interaction model.sourceObservable model.targetObservable
              model.sourceRegion model.targetRegion model.propagationBound
                model.regime

/--
Direct physical content of a finite-velocity-supported clustering route.

The generic clustering endpoint remains propagation-source agnostic, because
a paper may establish its finite-propagation input without first packaging a
finite-velocity commutator cone. Nachtergaele-Sims and the exponential
Hastings-Koma branch use a stronger source order: the direct nonvacuous cone
child, exact established cone route, paper-local bound-admissibility bridge,
selected gapped setup, and direct clustering endpoint must all hold together.
This prevents the cone from surviving only in theorem ancestry after its bound
has been consumed downstream.
-/
def NonvacuousFiniteVelocitySupportedSpectralGapClusteringAt
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (coneContext :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region PropagationBound
          Regime)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  ((coneContext.modelAt
      model.description model.system model.interaction
        model.sourceObservable model.targetObservable model.sourceRegion
          model.targetRegion model.propagationBound model.regime)
      |>.NonvacuousFiniteVelocityCommutatorConeAt) ∧
    coneContext.EstablishedFiniteVelocityCommutatorConeAt
      (coneContext.modelAt
        model.description model.system model.interaction
          model.sourceObservable model.targetObservable model.sourceRegion
            model.targetRegion model.propagationBound model.regime) ∧
      context.ConeBoundAdmissibleAsClusteringPropagationAt
        coneContext model ∧
        model.GappedLocalSystemSetup ∧
          model.NonvacuousSpectralGapClusteringAt

def SpectralGapClusteringRouteApplicableAt
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  context.SelectedSpectralGapClusteringSemanticsAt model ∧
    model.TechnicalRouteApplicable

def EstablishedSpectralGapClusteringAt
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  context.SelectedSpectralGapClusteringSemanticsAt model ∧
    model.GappedLocalSystemSetup ∧
      model.finitePropagationBoundAvailableFor
          model.interaction model.sourceObservable model.targetObservable
            model.sourceRegion model.targetRegion model.propagationBound
              model.regime ∧
        model.frequencyFilterSeparatesGroundAndExcitedSectors
            model.state model.groundSector model.projection
              model.sourceObservable model.targetObservable model.gap
                model.representation model.regime ∧
          model.groundSectorCorrectionSpecifiedFor
              model.state model.groundSector model.projection
                model.sourceObservable model.targetObservable ∧
            model.correctedCorrelationBoundCalculatedFor
                model.state model.projection model.sourceObservable
                  model.targetObservable model.sourceRegion model.targetRegion
                    model.gap model.propagationBound model.correlationBound
                      model.regime ∧
              model.correctedCorrelationDecaysWithSeparation
                model.correlationBound model.sourceRegion model.targetRegion
                  model.regime

/--
Structural-explanation semantics for the complete corrected-clustering route.
A candidate satisfies the typed constraint only when the exact selected
gapped-local setup and all three paper-local calculations are applicable. The
phenomenon retains the specified ground-sector correction, calculated bound,
and its decay; a spectral-gap label or decay label alone is insufficient.
-/
def toStructuralExplanationContext
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    StructuralExplanationContext
      (SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
      (GappedLocalClusteringConstraint
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound Regime)
      (CorrectedCorrelationDecayPhenomenon
        State GroundSector Projection Observable Region Gap PropagationBound
          CorrelationBound Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedGappedLocalClusteringConstraint ∧
        regime = model.regime ∧
          context.SpectralGapClusteringRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedCorrectedCorrelationDecayPhenomenon ∧
        regime = model.regime ∧
          candidate.groundSectorCorrectionSpecifiedFor
              phenomenon.state phenomenon.groundSector phenomenon.projection
                phenomenon.sourceObservable phenomenon.targetObservable ∧
            candidate.correctedCorrelationBoundCalculatedFor
                phenomenon.state phenomenon.projection
                  phenomenon.sourceObservable phenomenon.targetObservable
                    phenomenon.sourceRegion phenomenon.targetRegion
                      phenomenon.gap phenomenon.propagationBound
                        phenomenon.correlationBound regime ∧
              candidate.correctedCorrelationDecaysWithSeparation
                phenomenon.correlationBound phenomenon.sourceRegion
                  phenomenon.targetRegion regime

/-- The complete selected clustering route structurally explains its decay. -/
def DirectStructuralCorrectedClusteringExplanationAt
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedCorrectedCorrelationDecayPhenomenon model.regime

/-!
Source-sensitive structural semantics retain the same selected clustering
problem, route, and corrected-decay phenomenon while separately requiring a
typed paper-local derivation to obtain.
-/
def toSourceSensitiveStructuralExplanationContext
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
      (GappedLocalClusteringDerivationConstraint Description System Interaction
        Representation State GroundSector Projection Observable Region Gap
          PropagationBound Regime Derivation)
      (CorrectedCorrelationDecayPhenomenon
        State GroundSector Projection Observable Region Gap PropagationBound
          CorrelationBound Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedGappedLocalClusteringDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.SpectralGapClusteringRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedCorrectedCorrelationDecayPhenomenon ∧
        regime = model.regime ∧
          candidate.groundSectorCorrectionSpecifiedFor
              phenomenon.state phenomenon.groundSector phenomenon.projection
                phenomenon.sourceObservable phenomenon.targetObservable ∧
            candidate.correctedCorrelationBoundCalculatedFor
                phenomenon.state phenomenon.projection
                  phenomenon.sourceObservable phenomenon.targetObservable
                    phenomenon.sourceRegion phenomenon.targetRegion
                      phenomenon.gap phenomenon.propagationBound
                        phenomenon.correlationBound regime ∧
              candidate.correctedCorrelationDecaysWithSeparation
                phenomenon.correlationBound phenomenon.sourceRegion
                  phenomenon.targetRegion regime

/-- Source-sensitive explanation of the selected corrected clustering. -/
def DirectSourceStructuralCorrectedClusteringExplanationAt
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedCorrectedCorrelationDecayPhenomenon model.regime

theorem established_clustering_iff_selected_semantics_and_nonvacuous
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime} :
    context.EstablishedSpectralGapClusteringAt model ↔
      context.SelectedSpectralGapClusteringSemanticsAt model ∧
        model.NonvacuousSpectralGapClusteringAt := by
  rfl

def claimHoldsAt
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    SpectralGapClusteringClaim → Prop
  | .selectedSpectralGapClusteringSemantics =>
      context.SelectedSpectralGapClusteringSemanticsAt model
  | .selectedGappedLocalSetup =>
      model.GappedLocalSystemSetup
  | .finitePropagationCalculation =>
      model.FinitePropagationCalculation
  | .finitePropagationInput =>
      model.finitePropagationBoundAvailableFor
        model.interaction model.sourceObservable model.targetObservable
          model.sourceRegion model.targetRegion model.propagationBound
            model.regime
  | .frequencyGapFilteringCalculation =>
      model.FrequencyGapFilteringCalculation
  | .frequencyGapFiltering =>
      model.frequencyFilterSeparatesGroundAndExcitedSectors
        model.state model.groundSector model.projection model.sourceObservable
          model.targetObservable model.gap model.representation model.regime
  | .correctedCorrelationCalculation =>
      model.CorrectedCorrelationCalculation
  | .groundSectorCorrection =>
      model.groundSectorCorrectionSpecifiedFor
        model.state model.groundSector model.projection model.sourceObservable
          model.targetObservable
  | .calculatedCorrectedCorrelationBound =>
      model.correctedCorrelationBoundCalculatedFor
        model.state model.projection model.sourceObservable
          model.targetObservable model.sourceRegion model.targetRegion
            model.gap model.propagationBound model.correlationBound
              model.regime
  | .correctedCorrelationDecay =>
      model.correctedCorrelationDecaysWithSeparation
        model.correlationBound model.sourceRegion model.targetRegion
          model.regime
  | .routeApplicable =>
      context.SpectralGapClusteringRouteApplicableAt model
  | .establishedClustering =>
      context.EstablishedSpectralGapClusteringAt model
  | .nonvacuousClustering =>
      model.NonvacuousSpectralGapClusteringAt

def theoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    SpectralGapClusteringTheory
      Theory Description System Interaction Representation State GroundSector
        Projection Observable Region Gap PropagationBound CorrelationBound
          Regime :=
  ⟨theory, model⟩

def worldAt
    {World : Type uWorld}
    (world : World)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    SpectralGapClusteringWorld
      World Description System Interaction Representation State GroundSector
        Projection Observable Region Gap PropagationBound CorrelationBound
          Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpectralGapClusteringInterpretation
        Theory World Description System Interaction Representation State
          GroundSector Projection Observable Region Gap PropagationBound
            CorrelationBound Regime) :
    TheoryModelContext
      (SpectralGapClusteringWorld
        World Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
      (SpectralGapClusteringTheory
        Theory Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
      (SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
      SpectralGapClusteringClaim Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedSpectralGapClusteringSemanticsAt model ∧
        model.GappedLocalSystemSetup ∧
          interpretation.theoryUsesClusteringModel theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedSpectralGapClusteringSemanticsAt model ∧
        model.GappedLocalSystemSetup ∧
          interpretation.clusteringModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedSpectralGapClusteringSemanticsAt model ∧
      context.claimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesClusteringModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.clusteringModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpectralGapClusteringInterpretation
        Theory World Description System Interaction Representation State
          GroundSector Projection Observable Region Gap PropagationBound
            CorrelationBound Regime)
    (theory : Theory)
    (world : World)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (theoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (worldAt world model) ())

def TheoryModelGroundedSpectralGapClusteringAt
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpectralGapClusteringInterpretation
        Theory World Description System Interaction Representation State
          GroundSector Projection Observable Region Gap PropagationBound
            CorrelationBound Regime)
    (theory : Theory)
    (world : World)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime) :
    Prop :=
  context.EstablishedSpectralGapClusteringAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem established_cone_and_admissibility_supply_finite_propagation
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (coneContext :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region PropagationBound
          Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (selected :
      context.SelectedSpectralGapClusteringSemanticsAt model)
    (establishedCone :
      coneContext.EstablishedFiniteVelocityCommutatorConeAt
        (coneContext.modelAt
          model.description model.system model.interaction
            model.sourceObservable model.targetObservable model.sourceRegion
              model.targetRegion model.propagationBound model.regime))
    (admissibility :
      context.ConeBoundAdmissibleAsClusteringPropagationAt
        coneContext model) :
    model.FinitePropagationCalculation := by
  intro _setup
  have calculated :=
    coneContext.established_cone_exposes_calculated_commutator establishedCone
  have stateIndependentAndSuppressed :=
    coneContext
      |>.established_cone_exposes_state_independent_suppression establishedCone
  exact
    admissibility selected calculated stateIndependentAndSuppressed.1
      stateIndependentAndSuppressed.2

theorem setup_and_calculations_make_route_applicable
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (selected :
      context.SelectedSpectralGapClusteringSemanticsAt model)
    (setup : model.GappedLocalSystemSetup)
    (propagation : model.FinitePropagationCalculation)
    (filtering : model.FrequencyGapFilteringCalculation)
    (correlation : model.CorrectedCorrelationCalculation) :
    context.SpectralGapClusteringRouteApplicableAt model :=
  ⟨selected, setup, propagation, filtering, correlation⟩

theorem applicable_route_establishes_spectral_gap_clustering
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (applicable :
      context.SpectralGapClusteringRouteApplicableAt model) :
    context.EstablishedSpectralGapClusteringAt model := by
  rcases applicable with
    ⟨selected, setup, propagationCalculation, filteringCalculation,
      correlationCalculation⟩
  have propagation := propagationCalculation setup
  have filtering := filteringCalculation setup
  rcases correlationCalculation setup propagation filtering with
    ⟨correction, calculated, decay⟩
  exact
    ⟨selected, setup, propagation, filtering, correction, calculated, decay⟩

/--
The complete gapped-local route is a satisfied structural constraint that
necessitates the selected corrected-correlation decay. The explanation uses
all three calculation contracts, rather than the nonzero gap in isolation.
-/
theorem applicable_route_realizes_structural_corrected_clustering_explanation
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (applicable :
      context.SpectralGapClusteringRouteApplicableAt model) :
    context.DirectStructuralCorrectedClusteringExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedGappedLocalClusteringConstraint
        model.selectedCorrectedCorrelationDecayPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _regime, candidateRoute⟩
    have established :=
      context.applicable_route_establishes_spectral_gap_clustering
        candidateRoute
    exact
      ⟨rfl, rfl, rfl,
        established.2.2.2.2.1,
        established.2.2.2.2.2.1,
        established.2.2.2.2.2.2⟩

/-!
A realized paper-local derivation and the complete applicable clustering route
yield the source-sensitive explanation directly. Neither the established
clustering endpoint nor the ordinary explanation is consumed.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_corrected_clustering_explanation
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.SpectralGapClusteringRouteApplicableAt model) :
    context.DirectSourceStructuralCorrectedClusteringExplanationAt model
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedGappedLocalClusteringDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedCorrectedCorrelationDecayPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _source, candidateRoute⟩
    rcases candidateRoute with
      ⟨_selected, setup, propagationCalculation, filteringCalculation,
        correlationCalculation⟩
    have propagation := propagationCalculation setup
    have filtering := filteringCalculation setup
    rcases correlationCalculation setup propagation filtering with
      ⟨correction, calculated, decay⟩
    exact
      ⟨rfl, rfl, rfl, correction, calculated, decay⟩

/-- A source-sensitive clustering explanation exposes its derivation. -/
theorem source_structural_clustering_explanation_exposes_derivation
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralCorrectedClusteringExplanationAt model
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/-- Source-sensitive clustering explanation entails the ordinary one. -/
theorem source_structural_clustering_explanation_entails_ordinary_explanation
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralCorrectedClusteringExplanationAt model
        sourceDerivation derivationObtains) :
    context.DirectStructuralCorrectedClusteringExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_corrected_clustering_explanation
        satisfied.2.2.2.2

/--
After the implication-valued calculations have been consumed, established
clustering exposes the complete direct model-native physical route.
-/
theorem
    established_clustering_exhibits_nonvacuous_spectral_gap_clustering
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (established :
      context.EstablishedSpectralGapClusteringAt model) :
    model.NonvacuousSpectralGapClusteringAt := by
  rcases established with
    ⟨_selected, setup, propagation, filtering, correction, calculated, decay⟩
  exact
    ⟨setup, propagation, filtering, correction, calculated, decay⟩

theorem compatible_cone_and_clustering_calculations_establish_clustering
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (coneContext :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region PropagationBound
          Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (selected :
      context.SelectedSpectralGapClusteringSemanticsAt model)
    (establishedCone :
      coneContext.EstablishedFiniteVelocityCommutatorConeAt
        (coneContext.modelAt
          model.description model.system model.interaction
            model.sourceObservable model.targetObservable model.sourceRegion
              model.targetRegion model.propagationBound model.regime))
    (admissibility :
      context.ConeBoundAdmissibleAsClusteringPropagationAt
        coneContext model)
    (setup : model.GappedLocalSystemSetup)
    (filtering : model.FrequencyGapFilteringCalculation)
    (correlation : model.CorrectedCorrelationCalculation) :
    context.EstablishedSpectralGapClusteringAt model :=
  context.applicable_route_establishes_spectral_gap_clustering
    (context.setup_and_calculations_make_route_applicable
      selected setup
      (context.established_cone_and_admissibility_supply_finite_propagation
        coneContext selected establishedCone admissibility)
      filtering correlation)

/--
The source-order composition used by the cone-supported paper routes exposes
both the upstream finite-velocity mechanism and the downstream corrected
clustering result as direct content. The generic clustering endpoint alone is
deliberately weaker.
-/
theorem
    compatible_cone_and_clustering_calculations_exhibit_nonvacuous_finite_velocity_supported_clustering
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (coneContext :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region PropagationBound
          Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (selected :
      context.SelectedSpectralGapClusteringSemanticsAt model)
    (establishedCone :
      coneContext.EstablishedFiniteVelocityCommutatorConeAt
        (coneContext.modelAt
          model.description model.system model.interaction
            model.sourceObservable model.targetObservable model.sourceRegion
              model.targetRegion model.propagationBound model.regime))
    (admissibility :
      context.ConeBoundAdmissibleAsClusteringPropagationAt
        coneContext model)
    (setup : model.GappedLocalSystemSetup)
    (filtering : model.FrequencyGapFilteringCalculation)
    (correlation : model.CorrectedCorrelationCalculation) :
    context.NonvacuousFiniteVelocitySupportedSpectralGapClusteringAt
      coneContext model := by
  have establishedClustering :=
    context.compatible_cone_and_clustering_calculations_establish_clustering
      coneContext selected establishedCone admissibility setup filtering
        correlation
  exact
    ⟨coneContext
        |>.established_cone_exhibits_nonvacuous_finite_velocity_route
          establishedCone,
      establishedCone, admissibility, setup,
      context
        |>.established_clustering_exhibits_nonvacuous_spectral_gap_clustering
          establishedClustering⟩

/--
Source-sensitive finite-velocity-supported clustering retains exact selected
cone and clustering models, their shared propagation indices, the inhabited
composed physical result, independently sourced propagation and clustering
histories, and a third paper-local joining derivation.
-/
def SourceSensitiveFiniteVelocitySupportedSpectralGapClusteringAt
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (coneContext :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region PropagationBound
          Regime)
    (coneModel :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region PropagationBound
          Regime)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {ConeDerivation ClusteringDerivation HandoffDerivation : Type uDerivation}
    (coneSource : ConeDerivation)
    (coneObtains : ConeDerivation -> Prop)
    (clusteringSource : ClusteringDerivation)
    (clusteringObtains : ClusteringDerivation -> Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation -> Prop) : Prop :=
  coneContext.SelectedFiniteVelocityCommutatorSemanticsAt coneModel ∧
    context.SelectedSpectralGapClusteringSemanticsAt model ∧
      coneModel =
          coneContext.modelAt model.description model.system model.interaction
            model.sourceObservable model.targetObservable model.sourceRegion
              model.targetRegion model.propagationBound model.regime ∧
        context.NonvacuousFiniteVelocitySupportedSpectralGapClusteringAt
            coneContext model ∧
          coneContext.SourceStructuralFiniteInformationPropagationExplanationAt
              coneModel coneSource coneObtains ∧
            context.DirectSourceStructuralCorrectedClusteringExplanationAt
                model clusteringSource clusteringObtains ∧
              handoffObtains handoffSource

/-- Two independently sourced child results still require their joining proof. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_finite_velocity_clustering
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (coneContext :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region PropagationBound
          Regime)
    {coneModel :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region PropagationBound
          Regime}
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    {ConeDerivation ClusteringDerivation HandoffDerivation : Type uDerivation}
    (coneSource : ConeDerivation)
    (coneObtains : ConeDerivation -> Prop)
    (clusteringSource : ClusteringDerivation)
    (clusteringObtains : ClusteringDerivation -> Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation -> Prop)
    (selectedCone :
      coneContext.SelectedFiniteVelocityCommutatorSemanticsAt coneModel)
    (selectedClustering :
      context.SelectedSpectralGapClusteringSemanticsAt model)
    (sameCone :
      coneModel =
        coneContext.modelAt model.description model.system model.interaction
          model.sourceObservable model.targetObservable model.sourceRegion
            model.targetRegion model.propagationBound model.regime)
    (supported :
      context.NonvacuousFiniteVelocitySupportedSpectralGapClusteringAt
        coneContext model)
    (coneExplanation :
      coneContext.SourceStructuralFiniteInformationPropagationExplanationAt
        coneModel coneSource coneObtains)
    (clusteringExplanation :
      context.DirectSourceStructuralCorrectedClusteringExplanationAt
        model clusteringSource clusteringObtains)
    (handoff : handoffObtains handoffSource) :
    context.SourceSensitiveFiniteVelocitySupportedSpectralGapClusteringAt
      coneContext coneModel model coneSource coneObtains
        clusteringSource clusteringObtains handoffSource handoffObtains :=
  ⟨selectedCone, selectedClustering, sameCone, supported,
    coneExplanation, clusteringExplanation, handoff⟩

/-- The finite-propagation derivation remains independently recoverable. -/
theorem source_sensitive_finite_velocity_clustering_exposes_cone_derivation
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (coneContext :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region PropagationBound
          Regime)
    {coneModel :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region PropagationBound
          Regime}
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    {ConeDerivation ClusteringDerivation HandoffDerivation : Type uDerivation}
    {coneSource : ConeDerivation}
    {coneObtains : ConeDerivation -> Prop}
    {clusteringSource : ClusteringDerivation}
    {clusteringObtains : ClusteringDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveFiniteVelocitySupportedSpectralGapClusteringAt
        coneContext coneModel model coneSource coneObtains
          clusteringSource clusteringObtains handoffSource handoffObtains) :
    coneObtains coneSource :=
  coneContext.source_structural_finite_information_explanation_exposes_derivation
    composition.2.2.2.2.1

/-- The corrected-clustering derivation is not supplied by the cone alone. -/
theorem source_sensitive_finite_velocity_clustering_exposes_clustering_derivation
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (coneContext :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region PropagationBound
          Regime)
    {coneModel :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region PropagationBound
          Regime}
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    {ConeDerivation ClusteringDerivation HandoffDerivation : Type uDerivation}
    {coneSource : ConeDerivation}
    {coneObtains : ConeDerivation -> Prop}
    {clusteringSource : ClusteringDerivation}
    {clusteringObtains : ClusteringDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveFiniteVelocitySupportedSpectralGapClusteringAt
        coneContext coneModel model coneSource coneObtains
          clusteringSource clusteringObtains handoffSource handoffObtains) :
    clusteringObtains clusteringSource :=
  context.source_structural_clustering_explanation_exposes_derivation
    composition.2.2.2.2.2.1

/-- No completed child source reconstructs the missing paper-local handoff. -/
theorem source_sensitive_finite_velocity_clustering_exposes_handoff_derivation
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (coneContext :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region PropagationBound
          Regime)
    {coneModel :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region PropagationBound
          Regime}
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    {ConeDerivation ClusteringDerivation HandoffDerivation : Type uDerivation}
    {coneSource : ConeDerivation}
    {coneObtains : ConeDerivation -> Prop}
    {clusteringSource : ClusteringDerivation}
    {clusteringObtains : ClusteringDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveFiniteVelocitySupportedSpectralGapClusteringAt
        coneContext coneModel model coneSource coneObtains
          clusteringSource clusteringObtains handoffSource handoffObtains) :
    handoffObtains handoffSource :=
  composition.2.2.2.2.2.2

/-- Historical provenance strengthens the actual composed physical result. -/
theorem
    source_sensitive_finite_velocity_clustering_entails_nonvacuous_composition
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (coneContext :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region PropagationBound
          Regime)
    {coneModel :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region PropagationBound
          Regime}
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    {ConeDerivation ClusteringDerivation HandoffDerivation : Type uDerivation}
    {coneSource : ConeDerivation}
    {coneObtains : ConeDerivation -> Prop}
    {clusteringSource : ClusteringDerivation}
    {clusteringObtains : ClusteringDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveFiniteVelocitySupportedSpectralGapClusteringAt
        coneContext coneModel model coneSource coneObtains
          clusteringSource clusteringObtains handoffSource handoffObtains) :
    context.NonvacuousFiniteVelocitySupportedSpectralGapClusteringAt
      coneContext model :=
  composition.2.2.2.1

/--
The source-sensitive result retains the selected nonzero ground-sector gap,
real finite propagation, frequency filtering, the explicit ground-sector
correction, the corrected correlation bound, and its spatial decay.
-/
theorem
    source_sensitive_finite_velocity_clustering_retains_gap_filter_correction_and_decay
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (coneContext :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region PropagationBound
          Regime)
    {coneModel :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region PropagationBound
          Regime}
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    {ConeDerivation ClusteringDerivation HandoffDerivation : Type uDerivation}
    {coneSource : ConeDerivation}
    {coneObtains : ConeDerivation -> Prop}
    {clusteringSource : ClusteringDerivation}
    {clusteringObtains : ClusteringDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveFiniteVelocitySupportedSpectralGapClusteringAt
        coneContext coneModel model coneSource coneObtains
          clusteringSource clusteringObtains handoffSource handoffObtains) :
    model.nonzeroGapAboveGroundSector
        model.gap model.groundSector model.representation ∧
      model.finitePropagationBoundAvailableFor
          model.interaction model.sourceObservable model.targetObservable
            model.sourceRegion model.targetRegion model.propagationBound
              model.regime ∧
        model.frequencyFilterSeparatesGroundAndExcitedSectors
            model.state model.groundSector model.projection
              model.sourceObservable model.targetObservable model.gap
                model.representation model.regime ∧
          model.groundSectorCorrectionSpecifiedFor
              model.state model.groundSector model.projection
                model.sourceObservable model.targetObservable ∧
            model.correctedCorrelationBoundCalculatedFor
                model.state model.projection model.sourceObservable
                  model.targetObservable model.sourceRegion model.targetRegion
                    model.gap model.propagationBound model.correlationBound
                      model.regime ∧
              model.correctedCorrelationDecaysWithSeparation
                model.correlationBound model.sourceRegion model.targetRegion
                  model.regime := by
  rcases composition.2.2.2.1.2.2.2.2 with
    ⟨setup, propagation, filtering, correction, calculated, decay⟩
  exact ⟨setup.2.2.2.2.2.2.2.1,
    propagation, filtering, correction, calculated, decay⟩

theorem established_clustering_exposes_selected_semantics
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (established :
      context.EstablishedSpectralGapClusteringAt model) :
    context.SelectedSpectralGapClusteringSemanticsAt model :=
  established.1

theorem established_clustering_exposes_complete_route
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (established :
      context.EstablishedSpectralGapClusteringAt model) :
    context.SpectralGapClusteringRouteApplicableAt model := by
  rcases established with
    ⟨selected, setup, propagation, filtering, correction, calculated, decay⟩
  exact
    ⟨selected, setup,
      fun _setup => propagation,
      fun _setup => filtering,
      fun _setup _propagation _filtering =>
        ⟨correction, calculated, decay⟩⟩

/-- An established corrected-clustering result reconstructs its explanation. -/
theorem established_clustering_realizes_structural_corrected_clustering_explanation
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (established :
      context.EstablishedSpectralGapClusteringAt model) :
    context.DirectStructuralCorrectedClusteringExplanationAt model :=
  context
    |>.applicable_route_realizes_structural_corrected_clustering_explanation
      (context.established_clustering_exposes_complete_route established)

theorem established_clustering_exposes_setup_and_calculations
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (established :
      context.EstablishedSpectralGapClusteringAt model) :
    model.GappedLocalSystemSetup ∧
      model.FinitePropagationCalculation ∧
        model.FrequencyGapFilteringCalculation ∧
          model.CorrectedCorrelationCalculation :=
  (context.established_clustering_exposes_complete_route established).2

theorem established_clustering_exposes_propagation_and_filtering
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (established :
      context.EstablishedSpectralGapClusteringAt model) :
    model.finitePropagationBoundAvailableFor
        model.interaction model.sourceObservable model.targetObservable
          model.sourceRegion model.targetRegion model.propagationBound
            model.regime ∧
      model.frequencyFilterSeparatesGroundAndExcitedSectors
        model.state model.groundSector model.projection model.sourceObservable
          model.targetObservable model.gap model.representation model.regime := by
  rcases established with
    ⟨_selected, _setup, propagation, filtering, _correction, _calculated,
      _decay⟩
  exact ⟨propagation, filtering⟩

theorem established_clustering_exposes_calculated_decay
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (established :
      context.EstablishedSpectralGapClusteringAt model) :
    model.groundSectorCorrectionSpecifiedFor
        model.state model.groundSector model.projection model.sourceObservable
          model.targetObservable ∧
      model.correctedCorrelationBoundCalculatedFor
          model.state model.projection model.sourceObservable
            model.targetObservable model.sourceRegion model.targetRegion
              model.gap model.propagationBound model.correlationBound
                model.regime ∧
        model.correctedCorrelationDecaysWithSeparation
          model.correlationBound model.sourceRegion model.targetRegion
            model.regime := by
  rcases established with
    ⟨_selected, _setup, _propagation, _filtering, correction, calculated,
      decay⟩
  exact ⟨correction, calculated, decay⟩

theorem established_clustering_realizes_every_shared_claim
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (established :
      context.EstablishedSpectralGapClusteringAt model) :
    ∀ claim, context.claimHoldsAt model claim := by
  intro claim
  have route := context.established_clustering_exposes_complete_route established
  rcases established with
    ⟨selected, setup, propagation, filtering, correction, calculated, decay⟩
  rcases route with
    ⟨_selected, _setup, propagationCalculation, filteringCalculation,
      correlationCalculation⟩
  cases claim with
  | selectedSpectralGapClusteringSemantics =>
      exact selected
  | selectedGappedLocalSetup =>
      exact setup
  | finitePropagationCalculation =>
      exact propagationCalculation
  | finitePropagationInput =>
      exact propagation
  | frequencyGapFilteringCalculation =>
      exact filteringCalculation
  | frequencyGapFiltering =>
      exact filtering
  | correctedCorrelationCalculation =>
      exact correlationCalculation
  | groundSectorCorrection =>
      exact correction
  | calculatedCorrectedCorrelationBound =>
      exact calculated
  | correctedCorrelationDecay =>
      exact decay
  | routeApplicable =>
      exact
        ⟨selected, setup, propagationCalculation, filteringCalculation,
          correlationCalculation⟩
  | establishedClustering =>
      exact
        ⟨selected, setup, propagation, filtering, correction, calculated,
          decay⟩
  | nonvacuousClustering =>
      exact
        ⟨setup, propagation, filtering, correction, calculated, decay⟩

/--
Ground the selected gapped-local-system model from paper-local theory use,
world representation, and explicit claim-transfer bridges. Propagation,
frequency filtering, and corrected-correlation decay remain technical inputs.
-/
theorem theory_model_inputs_establish_grounding
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpectralGapClusteringInterpretation
        Theory World Description System Interaction Representation State
          GroundSector Projection Observable Region Gap PropagationBound
            CorrelationBound Regime)
    (theory : Theory)
    (world : World)
    (model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    (selected : context.SelectedSpectralGapClusteringSemanticsAt model)
    (setup : model.GappedLocalSystemSetup)
    (theoryUses :
      interpretation.theoryUsesClusteringModel theory model)
    (represents :
      interpretation.clusteringModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUses⟩
    · intro claim modelClaim
      exact ⟨theoryUses, theoryTransfer claim modelClaim.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, represents⟩
    · intro claim modelClaim
      exact ⟨represents, physicalTransfer claim modelClaim.2⟩

theorem established_clustering_and_grounding_establish_grounded_clustering
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpectralGapClusteringInterpretation
        Theory World Description System Interaction Representation State
          GroundSector Projection Observable Region Gap PropagationBound
            CorrelationBound Regime)
    {theory : Theory}
    {world : World}
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (established :
      context.EstablishedSpectralGapClusteringAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedSpectralGapClusteringAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_clustering_exposes_complete_technical_route
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpectralGapClusteringInterpretation
        Theory World Description System Interaction Representation State
          GroundSector Projection Observable Region Gap PropagationBound
            CorrelationBound Regime)
    {theory : Theory}
    {world : World}
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (grounded :
      context.TheoryModelGroundedSpectralGapClusteringAt
        interpretation theory world model) :
    context.SpectralGapClusteringRouteApplicableAt model :=
  context.established_clustering_exposes_complete_route grounded.1

theorem grounded_clustering_exposes_theory_and_world_bridges
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SpectralGapClusteringInterpretation
        Theory World Description System Interaction Representation State
          GroundSector Projection Observable Region Gap PropagationBound
            CorrelationBound Regime}
    {theory : Theory}
    {world : World}
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (grounded :
      context.TheoryModelGroundedSpectralGapClusteringAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_clustering_transfers_all_claims_to_theory_and_world
    (context :
      SpectralGapClusteringContext
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpectralGapClusteringInterpretation
        Theory World Description System Interaction Representation State
          GroundSector Projection Observable Region Gap PropagationBound
            CorrelationBound Regime)
    {theory : Theory}
    {world : World}
    {model :
      SpectralGapClusteringModel
        Description System Interaction Representation State GroundSector
          Projection Observable Region Gap PropagationBound CorrelationBound
            Regime}
    (grounded :
      context.TheoryModelGroundedSpectralGapClusteringAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (theoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (worldAt world model) claim ()) := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_clustering_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (theoryAt theory model) claim () modelClaim grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (worldAt world model) claim () modelClaim grounded.2.2⟩

namespace Countermodels

structure ReducedSpectralGapClusteringReadout where
  spectralGapValue : Real
  supportDistanceValue : Real
  interactionNormValue : Real
  allowedInteractionNormValue : Real
  propagationNormValue : Real
  propagationBoundValue : Real
  frequencyFilterResidualValue : Real
  groundSectorSeparationResidualValue : Real
  decayRatioValue : Real
  rawCorrelationAt : Nat → Real
  forwardGroundContributionAt : Nat → Real
  reverseGroundContributionAt : Nat → Real

def ReducedSpectralGapClusteringReadout.HasGappedLocalSetupAt
    (readout : ReducedSpectralGapClusteringReadout) : Prop :=
  0 < readout.spectralGapValue ∧
    0 < readout.supportDistanceValue

def ReducedSpectralGapClusteringReadout.HasFinitePropagationAt
    (readout : ReducedSpectralGapClusteringReadout) : Prop :=
  0 ≤ readout.allowedInteractionNormValue ∧
    readout.interactionNormValue ≤ readout.allowedInteractionNormValue ∧
      0 ≤ readout.propagationNormValue ∧
        readout.propagationNormValue ≤ readout.propagationBoundValue

def ReducedSpectralGapClusteringReadout.HasFrequencyFilteringAt
    (readout : ReducedSpectralGapClusteringReadout) : Prop :=
  readout.frequencyFilterResidualValue = 0 ∧
    readout.groundSectorSeparationResidualValue = 0

def ReducedSpectralGapClusteringReadout.HasCorrectedExponentialDecayAt
    (readout : ReducedSpectralGapClusteringReadout) : Prop :=
  0 < readout.decayRatioValue ∧
    readout.decayRatioValue < 1 ∧
      ∀ distance : Nat,
        abs
            (readout.rawCorrelationAt distance -
              (readout.forwardGroundContributionAt distance +
                readout.reverseGroundContributionAt distance) / 2) ≤
          readout.decayRatioValue ^ distance

def ReducedSpectralGapClusteringReadout.HasUnsubtractedExponentialDecayAt
    (readout : ReducedSpectralGapClusteringReadout) : Prop :=
  ∀ distance : Nat,
    abs (readout.rawCorrelationAt distance) ≤
      readout.decayRatioValue ^ distance

noncomputable def gappedWithoutFinitePropagation :
    ReducedSpectralGapClusteringReadout where
  spectralGapValue := 1
  supportDistanceValue := 2
  interactionNormValue := 1
  allowedInteractionNormValue := 0
  propagationNormValue := 1
  propagationBoundValue := 0
  frequencyFilterResidualValue := 1
  groundSectorSeparationResidualValue := 1
  decayRatioValue := 1 / 2
  rawCorrelationAt := fun _ => 1
  forwardGroundContributionAt := fun _ => 1
  reverseGroundContributionAt := fun _ => 1

noncomputable def finitePropagationWithoutFrequencyFiltering :
    ReducedSpectralGapClusteringReadout :=
  { gappedWithoutFinitePropagation with
    interactionNormValue := 0
    propagationNormValue := 0
    propagationBoundValue := 1 }

noncomputable def correctedDecayWithNondecayingGroundSector :
    ReducedSpectralGapClusteringReadout :=
  { finitePropagationWithoutFrequencyFiltering with
    frequencyFilterResidualValue := 0
    groundSectorSeparationResidualValue := 0 }

noncomputable def exponentiallyClusteredGaplessReadout :
    ReducedSpectralGapClusteringReadout :=
  { correctedDecayWithNondecayingGroundSector with
    spectralGapValue := 0
    rawCorrelationAt := fun distance => (1 / 2 : Real) ^ distance
    forwardGroundContributionAt := fun _ => 0
    reverseGroundContributionAt := fun _ => 0 }

theorem spectral_gap_does_not_supply_finite_propagation :
    gappedWithoutFinitePropagation.HasGappedLocalSetupAt ∧
      ¬gappedWithoutFinitePropagation.HasFinitePropagationAt := by
  norm_num [ReducedSpectralGapClusteringReadout.HasGappedLocalSetupAt,
    ReducedSpectralGapClusteringReadout.HasFinitePropagationAt,
    gappedWithoutFinitePropagation]

theorem finite_propagation_does_not_supply_frequency_filtering :
    finitePropagationWithoutFrequencyFiltering.HasGappedLocalSetupAt ∧
      finitePropagationWithoutFrequencyFiltering.HasFinitePropagationAt ∧
        ¬finitePropagationWithoutFrequencyFiltering.HasFrequencyFilteringAt := by
  norm_num [ReducedSpectralGapClusteringReadout.HasGappedLocalSetupAt,
    ReducedSpectralGapClusteringReadout.HasFinitePropagationAt,
    ReducedSpectralGapClusteringReadout.HasFrequencyFilteringAt,
    finitePropagationWithoutFrequencyFiltering,
    gappedWithoutFinitePropagation]

theorem corrected_decay_does_not_imply_unsubtracted_decay :
    correctedDecayWithNondecayingGroundSector.HasGappedLocalSetupAt ∧
      correctedDecayWithNondecayingGroundSector.HasFinitePropagationAt ∧
        correctedDecayWithNondecayingGroundSector.HasFrequencyFilteringAt ∧
          correctedDecayWithNondecayingGroundSector.HasCorrectedExponentialDecayAt ∧
            ¬correctedDecayWithNondecayingGroundSector.HasUnsubtractedExponentialDecayAt := by
  constructor
  · norm_num [ReducedSpectralGapClusteringReadout.HasGappedLocalSetupAt,
      correctedDecayWithNondecayingGroundSector,
      finitePropagationWithoutFrequencyFiltering,
      gappedWithoutFinitePropagation]
  constructor
  · norm_num [ReducedSpectralGapClusteringReadout.HasFinitePropagationAt,
      correctedDecayWithNondecayingGroundSector,
      finitePropagationWithoutFrequencyFiltering,
      gappedWithoutFinitePropagation]
  constructor
  · norm_num [ReducedSpectralGapClusteringReadout.HasFrequencyFilteringAt,
      correctedDecayWithNondecayingGroundSector]
  constructor
  · constructor
    · norm_num [correctedDecayWithNondecayingGroundSector,
        finitePropagationWithoutFrequencyFiltering,
        gappedWithoutFinitePropagation]
    constructor
    · norm_num [correctedDecayWithNondecayingGroundSector,
        finitePropagationWithoutFrequencyFiltering,
        gappedWithoutFinitePropagation]
    · intro distance
      norm_num [correctedDecayWithNondecayingGroundSector,
        finitePropagationWithoutFrequencyFiltering,
        gappedWithoutFinitePropagation]
  · intro decay
    have atOne := decay 1
    norm_num [ReducedSpectralGapClusteringReadout.HasUnsubtractedExponentialDecayAt,
      correctedDecayWithNondecayingGroundSector,
      finitePropagationWithoutFrequencyFiltering,
      gappedWithoutFinitePropagation] at atOne

theorem exponential_clustering_does_not_imply_a_spectral_gap :
    exponentiallyClusteredGaplessReadout.HasCorrectedExponentialDecayAt ∧
      ¬exponentiallyClusteredGaplessReadout.HasGappedLocalSetupAt := by
  constructor
  · constructor
    · norm_num [exponentiallyClusteredGaplessReadout,
        correctedDecayWithNondecayingGroundSector,
        finitePropagationWithoutFrequencyFiltering,
        gappedWithoutFinitePropagation]
    constructor
    · norm_num [exponentiallyClusteredGaplessReadout,
        correctedDecayWithNondecayingGroundSector,
        finitePropagationWithoutFrequencyFiltering,
        gappedWithoutFinitePropagation]
    · intro distance
      have nonnegative : 0 ≤ (1 / 2 : Real) ^ distance := by positivity
      norm_num [exponentiallyClusteredGaplessReadout,
        correctedDecayWithNondecayingGroundSector,
        finitePropagationWithoutFrequencyFiltering,
        gappedWithoutFinitePropagation, abs_of_nonneg nonnegative]
  · norm_num [ReducedSpectralGapClusteringReadout.HasGappedLocalSetupAt,
      exponentiallyClusteredGaplessReadout]

def completeConeContext :
    FiniteVelocityCommutatorConeContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedInteraction := ()
  selectedSourceObservable := ()
  selectedTargetObservable := ()
  selectedSourceRegion := ()
  selectedTargetRegion := ()
  selectedBound := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  localizedIn := fun _ _ => True
  descriptionModelsSystem := fun _ _ _ => True
  interactionGovernsSystem := fun _ _ _ => True
  dynamicsDefinedFor := fun _ _ _ => True
  regionsMetricSeparatedAt := fun _ _ _ => True
  interactionDecayControlledAt := fun _ _ => True
  commutatorConeCalculatedFor := fun _ _ _ _ _ _ _ _ => True
  commutatorBoundStateIndependent := fun _ _ => True
  commutatorSuppressedOutsideCone := fun _ _ _ _ => True
  finiteInformationVelocityFor := fun _ _ _ _ => True

def completeConeModel :=
  completeConeContext.selectedModel

def coneWithoutSetupContext :
    FiniteVelocityCommutatorConeContext
      Unit Unit Unit Unit Unit Unit Unit :=
  { completeConeContext with
    validity := { validAt := fun _ _ => False } }

theorem complete_cone_is_established :
    completeConeContext.EstablishedFiniteVelocityCommutatorConeAt
      completeConeModel := by
  apply
    completeConeContext
      |>.applicable_route_establishes_finite_velocity_commutator_cone
  exact
    ⟨rfl,
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
      (by
        intro _
        exact ⟨trivial, trivial, trivial⟩),
      (by
        intro _ _ _ _
        trivial)⟩

def propagationRejectingContext :
    SpectralGapClusteringContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedInteraction := ()
  selectedRepresentation := ()
  selectedState := ()
  selectedGroundSector := ()
  selectedProjection := ()
  selectedSourceObservable := ()
  selectedTargetObservable := ()
  selectedSourceRegion := ()
  selectedTargetRegion := ()
  selectedGap := ()
  selectedPropagationBound := ()
  selectedCorrelationBound := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  descriptionModelsSystem := fun _ _ _ => True
  interactionGovernsSystem := fun _ _ _ => True
  dynamicsDefinedFor := fun _ _ _ => True
  representationImplementsDynamics := fun _ _ _ => True
  stateBelongsToGroundSector := fun _ _ _ => True
  projectionRepresentsGroundSector := fun _ _ _ => True
  nonzeroGapAboveGroundSector := fun _ _ _ => True
  observableLocalizedIn := fun _ _ => True
  regionsMetricSeparatedAt := fun _ _ _ => True
  interactionDecayControlledAt := fun _ _ => True
  finitePropagationBoundAvailableFor := fun _ _ _ _ _ _ _ => False
  frequencyFilterSeparatesGroundAndExcitedSectors :=
    fun _ _ _ _ _ _ _ _ => True
  groundSectorCorrectionSpecifiedFor := fun _ _ _ _ _ => True
  correctedCorrelationBoundCalculatedFor :=
    fun _ _ _ _ _ _ _ _ _ _ => True
  correctedCorrelationDecaysWithSeparation := fun _ _ _ _ => True

def propagationRejectingModel :=
  propagationRejectingContext.selectedModel

theorem propagation_rejecting_setup_holds :
    propagationRejectingModel.GappedLocalSystemSetup := by
  exact
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial⟩

theorem established_cone_without_admissibility_does_not_supply_clustering_propagation :
    completeConeContext.EstablishedFiniteVelocityCommutatorConeAt
        completeConeModel ∧
      propagationRejectingModel.GappedLocalSystemSetup ∧
        ¬(propagationRejectingContext
          |>.ConeBoundAdmissibleAsClusteringPropagationAt
            completeConeContext propagationRejectingModel) ∧
          ¬propagationRejectingContext.FinitePropagationCalculationAt
            propagationRejectingModel := by
  refine
    ⟨complete_cone_is_established, propagation_rejecting_setup_holds, ?_, ?_⟩
  · intro admissibility
    exact admissibility rfl trivial trivial trivial
  · intro calculation
    exact calculation propagation_rejecting_setup_holds

/--
A genuine gapped-local setup and a declared corrected-decay output do not
constitute a structural explanation when the finite-propagation calculation
is unavailable. This keeps the full calculation chain active in the
constraint rather than treating either the gap or the output label as enough.
-/
theorem
    gapped_setup_and_declared_decay_without_propagation_do_not_structurally_explain_clustering :
    propagationRejectingModel.GappedLocalSystemSetup ∧
      propagationRejectingModel.groundSectorCorrectionSpecifiedFor
          propagationRejectingModel.state
            propagationRejectingModel.groundSector
              propagationRejectingModel.projection
                propagationRejectingModel.sourceObservable
                  propagationRejectingModel.targetObservable ∧
        propagationRejectingModel.correctedCorrelationBoundCalculatedFor
            propagationRejectingModel.state
              propagationRejectingModel.projection
                propagationRejectingModel.sourceObservable
                  propagationRejectingModel.targetObservable
                    propagationRejectingModel.sourceRegion
                      propagationRejectingModel.targetRegion
                        propagationRejectingModel.gap
                          propagationRejectingModel.propagationBound
                            propagationRejectingModel.correlationBound
                              propagationRejectingModel.regime ∧
          propagationRejectingModel.correctedCorrelationDecaysWithSeparation
              propagationRejectingModel.correlationBound
                propagationRejectingModel.sourceRegion
                  propagationRejectingModel.targetRegion
                    propagationRejectingModel.regime ∧
            ¬(propagationRejectingContext
              |>.DirectStructuralCorrectedClusteringExplanationAt
                propagationRejectingModel) := by
  refine
    ⟨propagation_rejecting_setup_holds, trivial, trivial, trivial, ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have route := satisfies.2.2.2
  exact route.2.2.1 propagation_rejecting_setup_holds

def testContext :
    SpectralGapClusteringContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedInteraction := ()
  selectedRepresentation := ()
  selectedState := ()
  selectedGroundSector := ()
  selectedProjection := ()
  selectedSourceObservable := ()
  selectedTargetObservable := ()
  selectedSourceRegion := ()
  selectedTargetRegion := ()
  selectedGap := ()
  selectedPropagationBound := ()
  selectedCorrelationBound := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  descriptionModelsSystem := fun _ _ _ => True
  interactionGovernsSystem := fun _ _ _ => True
  dynamicsDefinedFor := fun _ _ _ => True
  representationImplementsDynamics := fun _ _ _ => True
  stateBelongsToGroundSector := fun _ _ _ => True
  projectionRepresentsGroundSector := fun _ _ _ => True
  nonzeroGapAboveGroundSector := fun _ _ _ => True
  observableLocalizedIn := fun _ _ => True
  regionsMetricSeparatedAt := fun _ _ _ => True
  interactionDecayControlledAt := fun _ _ => True
  finitePropagationBoundAvailableFor := fun _ _ _ _ _ _ _ => True
  frequencyFilterSeparatesGroundAndExcitedSectors :=
    fun _ _ _ _ _ _ _ _ => True
  groundSectorCorrectionSpecifiedFor := fun _ _ _ _ _ => True
  correctedCorrelationBoundCalculatedFor :=
    fun _ _ _ _ _ _ _ _ _ _ => True
  correctedCorrelationDecaysWithSeparation := fun _ _ _ _ => True

def testModel :=
  testContext.selectedModel

theorem test_route_is_established :
    testContext.EstablishedSpectralGapClusteringAt testModel := by
  have setup : testModel.GappedLocalSystemSetup := by
    exact
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial⟩
  have propagation : testModel.FinitePropagationCalculation := by
    intro _
    trivial
  have filtering : testModel.FrequencyGapFilteringCalculation := by
    intro _
    trivial
  have correlation : testModel.CorrectedCorrelationCalculation := by
    intro _ _ _
    exact ⟨trivial, trivial, trivial⟩
  exact
    testContext.applicable_route_establishes_spectral_gap_clustering
      (testContext.setup_and_calculations_make_route_applicable
        rfl setup propagation filtering correlation)

theorem test_route_exhibits_nonvacuous_spectral_gap_clustering :
    testModel.NonvacuousSpectralGapClusteringAt :=
  testContext
    |>.established_clustering_exhibits_nonvacuous_spectral_gap_clustering
      test_route_is_established

/-!
The common clustering endpoint, its reconstructed route, and its ordinary
structural explanation do not determine which paper-local derivation
obtained.
-/
theorem
    completed_clustering_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    testContext.SpectralGapClusteringRouteApplicableAt testModel ∧
      testContext.EstablishedSpectralGapClusteringAt testModel ∧
        testContext.DirectStructuralCorrectedClusteringExplanationAt
            testModel ∧
          ¬testContext.DirectSourceStructuralCorrectedClusteringExplanationAt
            testModel () (fun _ : Unit => False) := by
  have route :=
    testContext.established_clustering_exposes_complete_route
      test_route_is_established
  have ordinary :=
    testContext
      |>.applicable_route_realizes_structural_corrected_clustering_explanation
        route
  refine ⟨route, test_route_is_established, ordinary, ?_⟩
  intro sourced
  exact
    testContext
      |>.source_structural_clustering_explanation_exposes_derivation sourced

theorem
    complete_cone_and_clustering_route_realizes_nonvacuous_finite_velocity_supported_clustering :
    testContext.NonvacuousFiniteVelocitySupportedSpectralGapClusteringAt
      completeConeContext testModel := by
  have setup : testModel.GappedLocalSystemSetup := by
    exact
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial⟩
  have filtering : testModel.FrequencyGapFilteringCalculation := by
    intro _
    trivial
  have correlation : testModel.CorrectedCorrelationCalculation := by
    intro _ _ _
    exact ⟨trivial, trivial, trivial⟩
  apply
    testContext
      |>.compatible_cone_and_clustering_calculations_exhibit_nonvacuous_finite_velocity_supported_clustering
        completeConeContext
  · rfl
  · exact complete_cone_is_established
  · intro _selected _calculated _stateIndependent _suppressed
    trivial
  · exact setup
  · exact filtering
  · exact correlation

/--
Generic clustering does not retroactively manufacture a nonvacuous
finite-velocity cone. The stronger endpoint must retain its direct cone
child.
-/
theorem
    nonvacuous_clustering_without_nonvacuous_finite_velocity_cone_is_not_finite_velocity_supported :
    testModel.NonvacuousSpectralGapClusteringAt ∧
      ¬testContext.NonvacuousFiniteVelocitySupportedSpectralGapClusteringAt
        coneWithoutSetupContext testModel := by
  constructor
  · exact test_route_exhibits_nonvacuous_spectral_gap_clustering
  · intro supported
    exact supported.1.1

def ungroundedInterpretation :
    SpectralGapClusteringInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit
        Unit where
  theoryUsesClusteringModel := fun _ _ => False
  clusteringModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_clustering_does_not_supply_theory_model_grounding :
    testContext.EstablishedSpectralGapClusteringAt testModel ∧
      ¬testContext.TheoryModelGroundingAt
        ungroundedInterpretation () () testModel := by
  constructor
  · exact test_route_is_established
  · intro grounding
    exact grounding.1.1.2.2.2

def noSetupContext :
    SpectralGapClusteringContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedInteraction := ()
  selectedRepresentation := ()
  selectedState := ()
  selectedGroundSector := ()
  selectedProjection := ()
  selectedSourceObservable := ()
  selectedTargetObservable := ()
  selectedSourceRegion := ()
  selectedTargetRegion := ()
  selectedGap := ()
  selectedPropagationBound := ()
  selectedCorrelationBound := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  descriptionModelsSystem := fun _ _ _ => False
  interactionGovernsSystem := fun _ _ _ => False
  dynamicsDefinedFor := fun _ _ _ => False
  representationImplementsDynamics := fun _ _ _ => False
  stateBelongsToGroundSector := fun _ _ _ => False
  projectionRepresentsGroundSector := fun _ _ _ => False
  nonzeroGapAboveGroundSector := fun _ _ _ => False
  observableLocalizedIn := fun _ _ => False
  regionsMetricSeparatedAt := fun _ _ _ => False
  interactionDecayControlledAt := fun _ _ => False
  finitePropagationBoundAvailableFor := fun _ _ _ _ _ _ _ => False
  frequencyFilterSeparatesGroundAndExcitedSectors :=
    fun _ _ _ _ _ _ _ _ => False
  groundSectorCorrectionSpecifiedFor := fun _ _ _ _ _ => False
  correctedCorrelationBoundCalculatedFor :=
    fun _ _ _ _ _ _ _ _ _ _ => False
  correctedCorrelationDecaysWithSeparation := fun _ _ _ _ => False

def noSetupModel :=
  noSetupContext.selectedModel

def allClaimsDeclaredTrue :
    SpectralGapClusteringInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit
        Unit where
  theoryUsesClusteringModel := fun _ _ => True
  clusteringModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def setupWithoutClusteringContext :
    SpectralGapClusteringContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { noSetupContext with
    validity := { validAt := fun _ _ => True }
    descriptionModelsSystem := fun _ _ _ => True
    interactionGovernsSystem := fun _ _ _ => True
    dynamicsDefinedFor := fun _ _ _ => True
    representationImplementsDynamics := fun _ _ _ => True
    stateBelongsToGroundSector := fun _ _ _ => True
    projectionRepresentsGroundSector := fun _ _ _ => True
    nonzeroGapAboveGroundSector := fun _ _ _ => True
    observableLocalizedIn := fun _ _ => True
    regionsMetricSeparatedAt := fun _ _ _ => True
    interactionDecayControlledAt := fun _ _ => True }

def setupWithoutClusteringModel :=
  setupWithoutClusteringContext.selectedModel

def declaredGroundingWithoutClusteringRoute :
    setupWithoutClusteringContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () setupWithoutClusteringModel := by
  apply
    setupWithoutClusteringContext
      |>.theory_model_inputs_establish_grounding
        allClaimsDeclaredTrue () () setupWithoutClusteringModel
  · rfl
  · exact
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_requires_gapped_local_setup :
    ¬noSetupContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () noSetupModel := by
  intro grounding
  exact grounding.1.1.2.2.1.1

theorem theory_model_grounding_does_not_supply_clustering_route :
    setupWithoutClusteringContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () setupWithoutClusteringModel ∧
      ¬setupWithoutClusteringContext.SpectralGapClusteringRouteApplicableAt
        setupWithoutClusteringModel := by
  refine ⟨declaredGroundingWithoutClusteringRoute, ?_⟩
  intro route
  exact route.2.2.1 route.2.1

theorem theory_and_world_claims_do_not_reconstruct_clustering_route :
    (∀ claim,
      (noSetupContext.toTheoryModelContext allClaimsDeclaredTrue
        |>.theoryEntails
          (theoryAt () noSetupModel) claim ()) ∧
        (noSetupContext.toTheoryModelContext allClaimsDeclaredTrue
          |>.trueIn
            (worldAt () noSetupModel) claim ())) ∧
      ¬noSetupContext.SpectralGapClusteringRouteApplicableAt
        noSetupModel := by
  constructor
  · intro claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro route
    exact route.2.1.1

/--
The three paper calculations are implication-valued contracts. They may all
hold while the gapped-local setup is false, but the direct model-native
clustering result still fails because it separately requires that setup.
-/
theorem
    implication_valued_calculations_without_setup_are_not_directly_nonvacuous :
    noSetupModel.FinitePropagationCalculation ∧
      noSetupModel.FrequencyGapFilteringCalculation ∧
        noSetupModel.CorrectedCorrelationCalculation ∧
          ¬noSetupModel.NonvacuousSpectralGapClusteringAt := by
  constructor
  · intro setup
    exact False.elim setup.1
  constructor
  · intro setup
    exact False.elim setup.1
  constructor
  · intro setup _propagation _filtering
    exact False.elim setup.1
  · intro direct
    exact direct.1.1

def selectedSemanticsContext :
    SpectralGapClusteringContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedInteraction := false
  selectedRepresentation := false
  selectedState := false
  selectedGroundSector := false
  selectedProjection := false
  selectedSourceObservable := false
  selectedTargetObservable := true
  selectedSourceRegion := false
  selectedTargetRegion := true
  selectedGap := false
  selectedPropagationBound := false
  selectedCorrelationBound := false
  selectedRegime := false
  validity :=
    { validAt := fun description regime =>
        description = false ∧ regime = false }
  descriptionModelsSystem := fun description system regime =>
    description = false ∧ system = false ∧ regime = false
  interactionGovernsSystem := fun interaction system regime =>
    interaction = false ∧ system = false ∧ regime = false
  dynamicsDefinedFor := fun description interaction regime =>
    description = false ∧ interaction = false ∧ regime = false
  representationImplementsDynamics :=
    fun representation interaction regime =>
      representation = false ∧ interaction = false ∧ regime = false
  stateBelongsToGroundSector := fun state groundSector representation =>
    state = false ∧ groundSector = false ∧ representation = false
  projectionRepresentsGroundSector :=
    fun projection groundSector representation =>
      projection = false ∧ groundSector = false ∧ representation = false
  nonzeroGapAboveGroundSector := fun gap groundSector representation =>
    gap = false ∧ groundSector = false ∧ representation = false
  observableLocalizedIn := fun observable region =>
    (observable = false ∧ region = false) ∨
      (observable = true ∧ region = true)
  regionsMetricSeparatedAt := fun source target regime =>
    source = false ∧ target = true ∧ regime = false
  interactionDecayControlledAt := fun interaction regime =>
    interaction = false ∧ regime = false
  finitePropagationBoundAvailableFor :=
    fun interaction source target sourceRegion targetRegion bound regime =>
      interaction = false ∧ source = false ∧ target = true ∧
        sourceRegion = false ∧ targetRegion = true ∧ bound = false ∧
          regime = false
  frequencyFilterSeparatesGroundAndExcitedSectors :=
    fun state groundSector projection source target gap representation regime =>
      state = false ∧ groundSector = false ∧ projection = false ∧
        source = false ∧ target = true ∧ gap = false ∧
          representation = false ∧ regime = false
  groundSectorCorrectionSpecifiedFor :=
    fun state groundSector projection source target =>
      state = false ∧ groundSector = false ∧ projection = false ∧
        source = false ∧ target = true
  correctedCorrelationBoundCalculatedFor :=
    fun state projection source target sourceRegion targetRegion gap
        propagationBound correlationBound regime =>
      state = false ∧ projection = false ∧ source = false ∧ target = true ∧
        sourceRegion = false ∧ targetRegion = true ∧ gap = false ∧
          propagationBound = false ∧ correlationBound = false ∧
            regime = false
  correctedCorrelationDecaysWithSeparation :=
    fun correlationBound source target regime =>
      correlationBound = false ∧ source = false ∧ target = true ∧
        regime = false

def selectedSemanticsModel :
    SpectralGapClusteringModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedDescriptionIndexModel :=
  { selectedSemanticsModel with description := true }

def changedSystemIndexModel :=
  { selectedSemanticsModel with system := true }

def changedInteractionIndexModel :=
  { selectedSemanticsModel with interaction := true }

def changedRepresentationIndexModel :=
  { selectedSemanticsModel with representation := true }

def changedStateIndexModel :=
  { selectedSemanticsModel with state := true }

def changedGroundSectorIndexModel :=
  { selectedSemanticsModel with groundSector := true }

def changedProjectionIndexModel :=
  { selectedSemanticsModel with projection := true }

def changedSourceObservableIndexModel :=
  { selectedSemanticsModel with sourceObservable := true }

def changedTargetObservableIndexModel :=
  { selectedSemanticsModel with targetObservable := false }

def changedSourceRegionIndexModel :=
  { selectedSemanticsModel with sourceRegion := true }

def changedTargetRegionIndexModel :=
  { selectedSemanticsModel with targetRegion := false }

def changedGapIndexModel :=
  { selectedSemanticsModel with gap := true }

def changedPropagationBoundIndexModel :=
  { selectedSemanticsModel with propagationBound := true }

def changedCorrelationBoundIndexModel :=
  { selectedSemanticsModel with correlationBound := true }

def changedRegimeIndexModel :=
  { selectedSemanticsModel with regime := true }

def changedValidityModel :=
  { selectedSemanticsModel with validAt := fun _ _ => False }

def changedDescriptionModelsSystemModel :=
  { selectedSemanticsModel with
      descriptionModelsSystem := fun _ _ _ => False }

def changedInteractionGovernsSystemModel :=
  { selectedSemanticsModel with
      interactionGovernsSystem := fun _ _ _ => False }

def changedDynamicsDefinedModel :=
  { selectedSemanticsModel with
      dynamicsDefinedFor := fun _ _ _ => False }

def changedRepresentationDynamicsModel :=
  { selectedSemanticsModel with
      representationImplementsDynamics := fun _ _ _ => False }

def changedGroundSectorMembershipModel :=
  { selectedSemanticsModel with
      stateBelongsToGroundSector := fun _ _ _ => False }

def changedProjectionGroundSectorModel :=
  { selectedSemanticsModel with
      projectionRepresentsGroundSector := fun _ _ _ => False }

def changedNonzeroGapRelationModel :=
  { selectedSemanticsModel with
      nonzeroGapAboveGroundSector := fun _ _ _ => False }

def changedLocalizationModel :=
  { selectedSemanticsModel with
      observableLocalizedIn := fun _ _ => False }

def changedMetricSeparationModel :=
  { selectedSemanticsModel with
      regionsMetricSeparatedAt := fun _ _ _ => False }

def changedDecayControlModel :=
  { selectedSemanticsModel with
      interactionDecayControlledAt := fun _ _ => False }

def changedPropagationAvailabilityModel :=
  { selectedSemanticsModel with
      finitePropagationBoundAvailableFor := fun _ _ _ _ _ _ _ => False }

def changedFrequencyFilteringModel :=
  { selectedSemanticsModel with
      frequencyFilterSeparatesGroundAndExcitedSectors :=
        fun _ _ _ _ _ _ _ _ => False }

def changedGroundCorrectionModel :=
  { selectedSemanticsModel with
      groundSectorCorrectionSpecifiedFor := fun _ _ _ _ _ => False }

def changedCorrelationCalculationModel :=
  { selectedSemanticsModel with
      correctedCorrelationBoundCalculatedFor :=
        fun _ _ _ _ _ _ _ _ _ _ => False }

def changedCorrelationDecayModel :=
  { selectedSemanticsModel with
      correctedCorrelationDecaysWithSeparation := fun _ _ _ _ => False }

theorem all_fifteen_selected_spectral_gap_indices_are_observable :
    selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedDescriptionIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedSystemIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedInteractionIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedRepresentationIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedStateIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedGroundSectorIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedProjectionIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedSourceObservableIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedTargetObservableIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedSourceRegionIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedTargetRegionIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedGapIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedPropagationBoundIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedCorrelationBoundIndexModel) ∧
      ¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedRegimeIndexModel := by
  refine
    ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.description) equal
    simp [changedDescriptionIndexModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.system) equal
    simp [changedSystemIndexModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.interaction) equal
    simp [changedInteractionIndexModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.representation) equal
    simp [changedRepresentationIndexModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.state) equal
    simp [changedStateIndexModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.groundSector) equal
    simp [changedGroundSectorIndexModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.projection) equal
    simp [changedProjectionIndexModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.sourceObservable) equal
    simp [changedSourceObservableIndexModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.targetObservable) equal
    simp [changedTargetObservableIndexModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.sourceRegion) equal
    simp [changedSourceRegionIndexModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.targetRegion) equal
    simp [changedTargetRegionIndexModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.gap) equal
    simp [changedGapIndexModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.propagationBound) equal
    simp [changedPropagationBoundIndexModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.correlationBound) equal
    simp [changedCorrelationBoundIndexModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.regime) equal
    simp [changedRegimeIndexModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_spectral_gap_clustering_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedValidityModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedDescriptionModelsSystemModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedInteractionGovernsSystemModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedDynamicsDefinedModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedRepresentationDynamicsModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedGroundSectorMembershipModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedProjectionGroundSectorModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedNonzeroGapRelationModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedLocalizationModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedMetricSeparationModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedDecayControlModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedPropagationAvailabilityModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedFrequencyFilteringModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedGroundCorrectionModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedCorrelationCalculationModel) ∧
      ¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedCorrelationDecayModel := by
  refine
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.validAt false false) selected
    simp [changedValidityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.descriptionModelsSystem false false false)
        selected
    simp [changedDescriptionModelsSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.interactionGovernsSystem false false false)
        selected
    simp [changedInteractionGovernsSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.dynamicsDefinedFor false false false)
        selected
    simp [changedDynamicsDefinedModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.representationImplementsDynamics false false false)
        selected
    simp [changedRepresentationDynamicsModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.stateBelongsToGroundSector false false false)
        selected
    simp [changedGroundSectorMembershipModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.projectionRepresentsGroundSector false false false)
        selected
    simp [changedProjectionGroundSectorModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.nonzeroGapAboveGroundSector false false false)
        selected
    simp [changedNonzeroGapRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.observableLocalizedIn false false)
        selected
    simp [changedLocalizationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.regionsMetricSeparatedAt false true false)
        selected
    simp [changedMetricSeparationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.interactionDecayControlledAt false false)
        selected
    simp [changedDecayControlModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.finitePropagationBoundAvailableFor
            false false true false true false false)
        selected
    simp [changedPropagationAvailabilityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.frequencyFilterSeparatesGroundAndExcitedSectors
            false false false false true false false false)
        selected
    simp [changedFrequencyFilteringModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.groundSectorCorrectionSpecifiedFor
            false false false false true)
        selected
    simp [changedGroundCorrectionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.correctedCorrelationBoundCalculatedFor
            false false false true false true false false false false)
        selected
    simp [changedCorrelationCalculationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.correctedCorrelationDecaysWithSeparation
            false false true false)
        selected
    simp [changedCorrelationDecayModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_spectral_gap_clustering_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedDescriptionIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedSystemIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedInteractionIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedRepresentationIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedStateIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedGroundSectorIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedProjectionIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedSourceObservableIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedTargetObservableIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedSourceRegionIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedTargetRegionIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedGapIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedPropagationBoundIndexModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedCorrelationBoundIndexModel) ∧
      ¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedRegimeIndexModel) ∧
    ((¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedValidityModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedDescriptionModelsSystemModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedInteractionGovernsSystemModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedDynamicsDefinedModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedRepresentationDynamicsModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedGroundSectorMembershipModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedProjectionGroundSectorModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedNonzeroGapRelationModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedLocalizationModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedMetricSeparationModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedDecayControlModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedPropagationAvailabilityModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedFrequencyFilteringModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedGroundCorrectionModel) ∧
      (¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedCorrelationCalculationModel) ∧
      ¬selectedSemanticsContext.SelectedSpectralGapClusteringSemanticsAt
        changedCorrelationDecayModel) :=
  ⟨all_fifteen_selected_spectral_gap_indices_are_observable,
    selected_spectral_gap_clustering_relations_are_not_semantically_inert⟩

/--
The retained finite model is a completed gapped-local clustering route, not an
all-false record used only for exact-equality mutation checks.
-/
theorem
    selected_semantics_model_exhibits_nonvacuous_spectral_gap_clustering :
    selectedSemanticsModel.NonvacuousSpectralGapClusteringAt := by
  simp [SpectralGapClusteringModel.NonvacuousSpectralGapClusteringAt,
    SpectralGapClusteringModel.GappedLocalSystemSetup,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

/--
Every selected physical datum is consumed by the completed clustering route,
not merely retained through equality with the context-owned record.
-/
theorem
    all_fifteen_selected_indices_directly_change_nonvacuous_spectral_gap_clustering :
    selectedSemanticsModel.NonvacuousSpectralGapClusteringAt ∧
      ¬changedDescriptionIndexModel.NonvacuousSpectralGapClusteringAt ∧
        ¬changedSystemIndexModel.NonvacuousSpectralGapClusteringAt ∧
          ¬changedInteractionIndexModel.NonvacuousSpectralGapClusteringAt ∧
            ¬changedRepresentationIndexModel.NonvacuousSpectralGapClusteringAt ∧
              ¬changedStateIndexModel.NonvacuousSpectralGapClusteringAt ∧
                ¬changedGroundSectorIndexModel.NonvacuousSpectralGapClusteringAt ∧
                  ¬changedProjectionIndexModel.NonvacuousSpectralGapClusteringAt ∧
                    ¬changedSourceObservableIndexModel.NonvacuousSpectralGapClusteringAt ∧
                      ¬changedTargetObservableIndexModel.NonvacuousSpectralGapClusteringAt ∧
                        ¬changedSourceRegionIndexModel.NonvacuousSpectralGapClusteringAt ∧
                          ¬changedTargetRegionIndexModel.NonvacuousSpectralGapClusteringAt ∧
                            ¬changedGapIndexModel.NonvacuousSpectralGapClusteringAt ∧
                              ¬changedPropagationBoundIndexModel.NonvacuousSpectralGapClusteringAt ∧
                                ¬changedCorrelationBoundIndexModel.NonvacuousSpectralGapClusteringAt ∧
                                  ¬changedRegimeIndexModel.NonvacuousSpectralGapClusteringAt := by
  refine
    ⟨selected_semantics_model_exhibits_nonvacuous_spectral_gap_clustering,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [SpectralGapClusteringModel.NonvacuousSpectralGapClusteringAt,
      SpectralGapClusteringModel.GappedLocalSystemSetup,
      changedDescriptionIndexModel, changedSystemIndexModel,
      changedInteractionIndexModel, changedRepresentationIndexModel,
      changedStateIndexModel, changedGroundSectorIndexModel,
      changedProjectionIndexModel, changedSourceObservableIndexModel,
      changedTargetObservableIndexModel, changedSourceRegionIndexModel,
      changedTargetRegionIndexModel, changedGapIndexModel,
      changedPropagationBoundIndexModel, changedCorrelationBoundIndexModel,
      changedRegimeIndexModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt]

/--
Every route-used relation family is consumed by the completed clustering
route. Replacing any one family by a false relation destroys the direct
model-native clustering result.
-/
theorem
    all_sixteen_relation_families_directly_change_nonvacuous_spectral_gap_clustering :
    selectedSemanticsModel.NonvacuousSpectralGapClusteringAt ∧
      ¬changedValidityModel.NonvacuousSpectralGapClusteringAt ∧
        ¬changedDescriptionModelsSystemModel.NonvacuousSpectralGapClusteringAt ∧
          ¬changedInteractionGovernsSystemModel.NonvacuousSpectralGapClusteringAt ∧
            ¬changedDynamicsDefinedModel.NonvacuousSpectralGapClusteringAt ∧
              ¬changedRepresentationDynamicsModel.NonvacuousSpectralGapClusteringAt ∧
                ¬changedGroundSectorMembershipModel.NonvacuousSpectralGapClusteringAt ∧
                  ¬changedProjectionGroundSectorModel.NonvacuousSpectralGapClusteringAt ∧
                    ¬changedNonzeroGapRelationModel.NonvacuousSpectralGapClusteringAt ∧
                      ¬changedLocalizationModel.NonvacuousSpectralGapClusteringAt ∧
                        ¬changedMetricSeparationModel.NonvacuousSpectralGapClusteringAt ∧
                          ¬changedDecayControlModel.NonvacuousSpectralGapClusteringAt ∧
                            ¬changedPropagationAvailabilityModel.NonvacuousSpectralGapClusteringAt ∧
                              ¬changedFrequencyFilteringModel.NonvacuousSpectralGapClusteringAt ∧
                                ¬changedGroundCorrectionModel.NonvacuousSpectralGapClusteringAt ∧
                                  ¬changedCorrelationCalculationModel.NonvacuousSpectralGapClusteringAt ∧
                                    ¬changedCorrelationDecayModel.NonvacuousSpectralGapClusteringAt := by
  refine
    ⟨selected_semantics_model_exhibits_nonvacuous_spectral_gap_clustering,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [SpectralGapClusteringModel.NonvacuousSpectralGapClusteringAt,
      SpectralGapClusteringModel.GappedLocalSystemSetup,
      changedValidityModel, changedDescriptionModelsSystemModel,
      changedInteractionGovernsSystemModel, changedDynamicsDefinedModel,
      changedRepresentationDynamicsModel, changedGroundSectorMembershipModel,
      changedProjectionGroundSectorModel, changedNonzeroGapRelationModel,
      changedLocalizationModel, changedMetricSeparationModel,
      changedDecayControlModel, changedPropagationAvailabilityModel,
      changedFrequencyFilteringModel, changedGroundCorrectionModel,
      changedCorrelationCalculationModel, changedCorrelationDecayModel,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalClusteringSource where
  | hastingsKoma2006GradedLatticeClustering
  | nachtergaeleSims2006MetricExponentialClustering
deriving DecidableEq, Repr

inductive PhysicalClusteringGeometry where
  | latticeGraph
  | arbitraryMetricVertices
deriving DecidableEq, Repr

inductive PhysicalClusteringObservableGrade where
  | bosonicCommutator
  | fermionicAnticommutator
deriving DecidableEq, Repr

inductive PhysicalClusteringInteractionClass where
  | powerLaw
  | exponential
deriving DecidableEq, Repr

inductive PhysicalClusteringBranch where
  | bosonicCorrectedExponential
  | bosonicCorrectedPowerLaw
  | fermionicNormalizedProjectionCancellation
  | selfSimilarUnsubtractedBosonic
  | controlledGrowingGroundDegeneracy
  | metricProjectedImaginaryTime
  | nondegenerateConnectedEqualTime
deriving DecidableEq, Repr

inductive PhysicalClusteringDerivation where
  | symmetricProjectionAndGaussianFiltering
  | algebraicSupportChainAndGaussianFiltering
  | antisymmetricProjectionAndNormalizedGroundTrace
  | distantCopiesAndPriorWeakBosonicClustering
  | finiteVolumeDegeneracyToVolumeControl
  | weightedMetricCommutatorAndImaginaryTimeWindow
  | uniqueGroundProjectionAndCenteredObservable
deriving DecidableEq, Repr

inductive PhysicalClusteringInterpretiveClaim where
  | selectedSourceCorrectedClusteringIsEstablished
  | correctedBosonicDecayImpliesUnsubtractedDecay
  | fermionicProjectionCancellationRequiresNoGroundTraceIdentity
  | powerLawInteractionsGuaranteeExponentialClustering
  | aSpectralGapAloneSuppliesPropagationAndFiltering
  | clusteringImpliesASpectralGap
  | selfSimilarityAloneRemovesGroundSectorMatrixElements
  | finiteVolumeGroundSectorIsExactlyDegenerate
  | finiteVelocityBoundHasAnExactlySharpLightCone
  | aSingleGroundProjectionConditionSuffices
  | imaginaryTimeClusteringHoldsAtEveryImaginaryTime
  | generalComplexTimeCommutatorBoundWasEstablished
  | largeTimeCommutatorDecayWasEstablished
  | arbitraryMetricClusteringRequiresTranslationInvariance
deriving DecidableEq, Repr

structure PhysicalSpectralGapClusteringReadout where
  source : PhysicalClusteringSource
  geometry : PhysicalClusteringGeometry
  observableGrade : PhysicalClusteringObservableGrade
  interactionClass : PhysicalClusteringInteractionClass
  branch : PhysicalClusteringBranch
  derivation : PhysicalClusteringDerivation
  groundSectorDegeneracy : Nat
  finiteVolumeGroundDegeneracy : Nat
  finiteVolumeSiteCount : Nat
  distantSelfSimilarCopyCount : Nat
  onsiteHilbertSpaceDimension : Nat
  interactionSupportCardinality : Nat
  targetSupportCardinality : Nat
  groundSectorGap : ℚ
  finiteVolumeGroundSplittingAtSmallVolume : ℚ
  finiteVolumeGroundSplittingAtLargeVolume : ℚ
  limitingGroundSectorSplitting : ℚ
  selectedDistance : ℚ
  selectedRealTime : ℚ
  selectedImaginaryTime : ℚ
  interactionPowerExponent : ℚ
  interactionExponentialExponent : ℚ
  informationVelocityBound : ℚ
  effectivePowerExponent : ℚ
  effectiveExponentialExponent : ℚ
  selectedDecayExponent : ℚ
  selectedDistanceScale : ℚ
  metricInteractionExponent : ℚ
  bareInteractionNorm : ℚ
  onsiteDimensionWeightFactor : ℚ
  weightedInteractionContribution : ℚ
  weightedInteractionNorm : ℚ
  metricClusteringExponent : ℚ
  coneTimeGrowthExponent : ℚ
  coneSpatialDecayExponent : ℚ
  coneNetExponent : ℚ
  sourceObservableNorm : ℚ
  targetObservableNorm : ℚ
  separatedCommutatorPrefactor : ℚ
  initialSeparatedCommutatorNorm : ℚ
  imaginaryTimeDecayExponent : ℚ
  equalTimeDecayExponent : ℚ
  groundProjectionLeftValue : ℚ
  groundProjectionRightValue : ℚ
  groundSectorCorrectionValue : ℚ
  rawCorrelationValue : ℚ
  correctedCorrelationValue : ℚ
  sourceOnePointValue : ℚ
  targetOnePointValue : ℚ
  finiteVolumeDegeneracyDensity : ℚ
  sourceSpecificDerivationObtains : Bool
  uniformlyGappedAboveGroundSector : Bool
  groundSectorQuasiDegenerate : Bool
  finiteVolumeGroundSplittingTendsToZero : Bool
  finiteVolumeGroundSectorExactlyDegenerate : Bool
  groundProjectionRetained : Bool
  weakStarGroundStateLimitExists : Bool
  localSupportsDisjoint : Bool
  separatedObservablesCommute : Bool
  separatedObservablesAnticommute : Bool
  powerLawInteractionSelected : Bool
  exponentialInteractionSelected : Bool
  weightedInteractionNormFinite : Bool
  onsiteDimensionUniformlyBounded : Bool
  weightedNormIncludesOnsiteDimensionFactor : Bool
  supportChainPropagationCalculated : Bool
  frequencyFilterSeparatesGroundAndExcitedSectors : Bool
  finiteVelocityExponentialTailEstablished : Bool
  finiteVelocityAlgebraicTailEstablished : Bool
  exactCommutatorVanishingOutsideCone : Bool
  symmetricBosonicGroundCorrectionSpecified : Bool
  antisymmetricFermionicGroundCorrectionSpecified : Bool
  normalizedGroundAverageProjectionIdentity : Bool
  correctedCorrelationDecayEstablished : Bool
  unsubtractedCorrelationDecayEstablished : Bool
  uniqueGroundStateEstablished : Bool
  connectedCorrelationSpecified : Bool
  selfSimilarityTransformationsExist : Bool
  priorWeakBosonicCorrelationDecayEstablished : Bool
  groundSectorMatrixElementsVanish : Bool
  growingGroundDegeneracyControlled : Bool
  groundDegeneracyInfiniteInThermodynamicLimit : Bool
  finiteVolumeClusteringBoundsUniform : Bool
  thermodynamicTransferEstablished : Bool
  arbitraryMetricVertexSetAllowed : Bool
  underlyingGraphRequired : Bool
  translationInvarianceRequired : Bool
  projectionOfTargetOnGroundSectorVanishes : Bool
  projectionOfAdjointTargetOnGroundSectorVanishes : Bool
  projectionConditionsApplyToCenteredTarget : Bool
  imaginaryTimeCorrelationBoundEstablished : Bool
  allImaginaryTimesAllowed : Bool
  generalComplexTimeCommutatorBoundEstablished : Bool
  largeTimeCommutatorDecayEstablished : Bool
  clusteringImpliesSpectralGap : Bool
  gapAloneEstablishesClustering : Bool
  bosonicSpinSystemsIncluded : Bool
  fermionicFockSystemsIncluded : Bool

def physicalHastingsKoma2006BosonicExponentialReadout :
    PhysicalSpectralGapClusteringReadout where
  source := .hastingsKoma2006GradedLatticeClustering
  geometry := .latticeGraph
  observableGrade := .bosonicCommutator
  interactionClass := .exponential
  branch := .bosonicCorrectedExponential
  derivation := .symmetricProjectionAndGaussianFiltering
  groundSectorDegeneracy := 2
  finiteVolumeGroundDegeneracy := 2
  finiteVolumeSiteCount := 16
  distantSelfSimilarCopyCount := 4
  onsiteHilbertSpaceDimension := 2
  interactionSupportCardinality := 2
  targetSupportCardinality := 2
  groundSectorGap := 2
  finiteVolumeGroundSplittingAtSmallVolume := 1 / 4
  finiteVolumeGroundSplittingAtLargeVolume := 1 / 8
  limitingGroundSectorSplitting := 0
  selectedDistance := 4
  selectedRealTime := 1
  selectedImaginaryTime := 0
  interactionPowerExponent := 4
  interactionExponentialExponent := 2
  informationVelocityBound := 3
  effectivePowerExponent := 1
  effectiveExponentialExponent := 1 / 2
  selectedDecayExponent := 1 / 2
  selectedDistanceScale := 4
  metricInteractionExponent := 3
  bareInteractionNorm := 1 / 2
  onsiteDimensionWeightFactor := 1
  weightedInteractionContribution := 1
  weightedInteractionNorm := 1
  metricClusteringExponent := 1
  coneTimeGrowthExponent := 2
  coneSpatialDecayExponent := 12
  coneNetExponent := -10
  sourceObservableNorm := 2
  targetObservableNorm := 3
  separatedCommutatorPrefactor := 24
  initialSeparatedCommutatorNorm := 0
  imaginaryTimeDecayExponent := 0
  equalTimeDecayExponent := 2
  groundProjectionLeftValue := 6
  groundProjectionRightValue := 2
  groundSectorCorrectionValue := 4
  rawCorrelationValue := 5
  correctedCorrelationValue := 1
  sourceOnePointValue := 2
  targetOnePointValue := 3
  finiteVolumeDegeneracyDensity := 1 / 8
  sourceSpecificDerivationObtains := true
  uniformlyGappedAboveGroundSector := true
  groundSectorQuasiDegenerate := true
  finiteVolumeGroundSplittingTendsToZero := true
  finiteVolumeGroundSectorExactlyDegenerate := false
  groundProjectionRetained := true
  weakStarGroundStateLimitExists := true
  localSupportsDisjoint := true
  separatedObservablesCommute := true
  separatedObservablesAnticommute := false
  powerLawInteractionSelected := false
  exponentialInteractionSelected := true
  weightedInteractionNormFinite := true
  onsiteDimensionUniformlyBounded := true
  weightedNormIncludesOnsiteDimensionFactor := false
  supportChainPropagationCalculated := true
  frequencyFilterSeparatesGroundAndExcitedSectors := true
  finiteVelocityExponentialTailEstablished := true
  finiteVelocityAlgebraicTailEstablished := false
  exactCommutatorVanishingOutsideCone := false
  symmetricBosonicGroundCorrectionSpecified := true
  antisymmetricFermionicGroundCorrectionSpecified := false
  normalizedGroundAverageProjectionIdentity := false
  correctedCorrelationDecayEstablished := true
  unsubtractedCorrelationDecayEstablished := false
  uniqueGroundStateEstablished := false
  connectedCorrelationSpecified := false
  selfSimilarityTransformationsExist := false
  priorWeakBosonicCorrelationDecayEstablished := false
  groundSectorMatrixElementsVanish := false
  growingGroundDegeneracyControlled := false
  groundDegeneracyInfiniteInThermodynamicLimit := false
  finiteVolumeClusteringBoundsUniform := true
  thermodynamicTransferEstablished := true
  arbitraryMetricVertexSetAllowed := false
  underlyingGraphRequired := true
  translationInvarianceRequired := false
  projectionOfTargetOnGroundSectorVanishes := false
  projectionOfAdjointTargetOnGroundSectorVanishes := false
  projectionConditionsApplyToCenteredTarget := false
  imaginaryTimeCorrelationBoundEstablished := false
  allImaginaryTimesAllowed := false
  generalComplexTimeCommutatorBoundEstablished := false
  largeTimeCommutatorDecayEstablished := false
  clusteringImpliesSpectralGap := false
  gapAloneEstablishesClustering := false
  bosonicSpinSystemsIncluded := true
  fermionicFockSystemsIncluded := true

def physicalHastingsKoma2006BosonicPowerLawReadout :
    PhysicalSpectralGapClusteringReadout :=
  { physicalHastingsKoma2006BosonicExponentialReadout with
      interactionClass := .powerLaw
      branch := .bosonicCorrectedPowerLaw
      derivation := .algebraicSupportChainAndGaussianFiltering
      selectedDecayExponent := 1
      selectedDistanceScale := 5
      powerLawInteractionSelected := true
      exponentialInteractionSelected := false
      finiteVelocityExponentialTailEstablished := false
      finiteVelocityAlgebraicTailEstablished := true }

def physicalHastingsKoma2006FermionicProjectionCancellationReadout :
    PhysicalSpectralGapClusteringReadout :=
  { physicalHastingsKoma2006BosonicExponentialReadout with
      observableGrade := .fermionicAnticommutator
      branch := .fermionicNormalizedProjectionCancellation
      derivation := .antisymmetricProjectionAndNormalizedGroundTrace
      groundProjectionLeftValue := 3
      groundProjectionRightValue := 3
      groundSectorCorrectionValue := 0
      rawCorrelationValue := 1
      correctedCorrelationValue := 1
      separatedObservablesCommute := false
      separatedObservablesAnticommute := true
      symmetricBosonicGroundCorrectionSpecified := false
      antisymmetricFermionicGroundCorrectionSpecified := true
      normalizedGroundAverageProjectionIdentity := true
      unsubtractedCorrelationDecayEstablished := true }

def physicalHastingsKoma2006SelfSimilarBosonicReadout :
    PhysicalSpectralGapClusteringReadout :=
  { physicalHastingsKoma2006BosonicExponentialReadout with
      branch := .selfSimilarUnsubtractedBosonic
      derivation := .distantCopiesAndPriorWeakBosonicClustering
      groundProjectionLeftValue := 0
      groundProjectionRightValue := 0
      groundSectorCorrectionValue := 0
      rawCorrelationValue := 1
      correctedCorrelationValue := 1
      selfSimilarityTransformationsExist := true
      priorWeakBosonicCorrelationDecayEstablished := true
      groundSectorMatrixElementsVanish := true
      unsubtractedCorrelationDecayEstablished := true }

def physicalHastingsKoma2006GrowingDegeneracyReadout :
    PhysicalSpectralGapClusteringReadout :=
  { physicalHastingsKoma2006SelfSimilarBosonicReadout with
      branch := .controlledGrowingGroundDegeneracy
      derivation := .finiteVolumeDegeneracyToVolumeControl
      groundSectorDegeneracy := 4
      finiteVolumeGroundDegeneracy := 4
      distantSelfSimilarCopyCount := 16
      finiteVolumeDegeneracyDensity := 1 / 4
      selfSimilarityTransformationsExist := false
      growingGroundDegeneracyControlled := true
      groundDegeneracyInfiniteInThermodynamicLimit := true }

def physicalNachtergaeleSims2006MetricImaginaryTimeReadout :
    PhysicalSpectralGapClusteringReadout :=
  { physicalHastingsKoma2006BosonicExponentialReadout with
      source := .nachtergaeleSims2006MetricExponentialClustering
      geometry := .arbitraryMetricVertices
      branch := .metricProjectedImaginaryTime
      derivation := .weightedMetricCommutatorAndImaginaryTimeWindow
      groundSectorDegeneracy := 1
      finiteVolumeGroundDegeneracy := 1
      distantSelfSimilarCopyCount := 1
      finiteVolumeGroundSplittingAtSmallVolume := 0
      finiteVolumeGroundSplittingAtLargeVolume := 0
      finiteVolumeDegeneracyDensity := 1 / 16
      selectedImaginaryTime := 1
      interactionExponentialExponent := 3
      effectiveExponentialExponent := 1
      selectedDecayExponent := 1
      bareInteractionNorm := 1 / 32
      onsiteDimensionWeightFactor := 16
      imaginaryTimeDecayExponent := 17 / 4
      equalTimeDecayExponent := 4
      groundProjectionLeftValue := 0
      groundProjectionRightValue := 0
      groundSectorCorrectionValue := 0
      rawCorrelationValue := 1
      correctedCorrelationValue := 1
      sourceOnePointValue := 0
      targetOnePointValue := 0
      groundSectorQuasiDegenerate := false
      finiteVolumeGroundSectorExactlyDegenerate := true
      weightedNormIncludesOnsiteDimensionFactor := true
      unsubtractedCorrelationDecayEstablished := true
      uniqueGroundStateEstablished := true
      arbitraryMetricVertexSetAllowed := true
      underlyingGraphRequired := false
      projectionOfTargetOnGroundSectorVanishes := true
      projectionOfAdjointTargetOnGroundSectorVanishes := true
      imaginaryTimeCorrelationBoundEstablished := true
      fermionicFockSystemsIncluded := false }

def physicalNachtergaeleSims2006ConnectedEqualTimeReadout :
    PhysicalSpectralGapClusteringReadout :=
  { physicalNachtergaeleSims2006MetricImaginaryTimeReadout with
      branch := .nondegenerateConnectedEqualTime
      derivation := .uniqueGroundProjectionAndCenteredObservable
      selectedImaginaryTime := 0
      imaginaryTimeDecayExponent := 4
      groundProjectionLeftValue := 6
      groundProjectionRightValue := 6
      groundSectorCorrectionValue := 6
      rawCorrelationValue := 7
      correctedCorrelationValue := 1
      sourceOnePointValue := 2
      targetOnePointValue := 3
      connectedCorrelationSpecified := true
      projectionConditionsApplyToCenteredTarget := true
      unsubtractedCorrelationDecayEstablished := false }

def PhysicalCommonSpectralGapClusteringAt
    (readout : PhysicalSpectralGapClusteringReadout) : Prop :=
  selectedSemanticsModel.NonvacuousSpectralGapClusteringAt ∧
    readout.sourceSpecificDerivationObtains = true ∧
      0 < readout.groundSectorGap ∧
        readout.uniformlyGappedAboveGroundSector = true ∧
          0 < readout.selectedDistance ∧
            readout.localSupportsDisjoint = true ∧
              readout.weightedInteractionNormFinite = true ∧
                readout.supportChainPropagationCalculated = true ∧
                  readout.frequencyFilterSeparatesGroundAndExcitedSectors =
                      true ∧
                    readout.correctedCorrelationDecayEstablished = true ∧
                      readout.exactCommutatorVanishingOutsideCone = false ∧
                        readout.clusteringImpliesSpectralGap = false ∧
                          readout.gapAloneEstablishesClustering = false

def PhysicalHastingsUniformGroundSectorAt
    (readout : PhysicalSpectralGapClusteringReadout) : Prop :=
  readout.source = .hastingsKoma2006GradedLatticeClustering ∧
    readout.geometry = .latticeGraph ∧
      PhysicalCommonSpectralGapClusteringAt readout ∧
        1 < readout.groundSectorDegeneracy ∧
          readout.finiteVolumeGroundDegeneracy =
              readout.groundSectorDegeneracy ∧
            0 < readout.finiteVolumeGroundSplittingAtLargeVolume ∧
              readout.finiteVolumeGroundSplittingAtLargeVolume <
                  readout.finiteVolumeGroundSplittingAtSmallVolume ∧
                readout.limitingGroundSectorSplitting = 0 ∧
                  readout.groundSectorQuasiDegenerate = true ∧
                    readout.finiteVolumeGroundSplittingTendsToZero = true ∧
                      readout.finiteVolumeGroundSectorExactlyDegenerate =
                          false ∧
                        readout.groundProjectionRetained = true ∧
                          readout.weakStarGroundStateLimitExists = true ∧
                            readout.bosonicSpinSystemsIncluded = true ∧
                              readout.fermionicFockSystemsIncluded = true ∧
                                readout.weightedNormIncludesOnsiteDimensionFactor =
                                    false ∧
                                  readout.finiteVolumeClusteringBoundsUniform =
                                      true ∧
                                    readout.thermodynamicTransferEstablished =
                                      true

def PhysicalHastingsInteractionRateAt
    (readout : PhysicalSpectralGapClusteringReadout) : Prop :=
  PhysicalHastingsUniformGroundSectorAt readout ∧
    0 < readout.interactionPowerExponent ∧
      0 < readout.interactionExponentialExponent ∧
        0 < readout.informationVelocityBound ∧
          readout.effectivePowerExponent =
              readout.interactionPowerExponent /
                (1 + 2 * readout.informationVelocityBound /
                  readout.groundSectorGap) ∧
            readout.effectiveExponentialExponent =
                readout.interactionExponentialExponent /
                  (1 + 2 * readout.informationVelocityBound /
                    readout.groundSectorGap) ∧
              match readout.interactionClass with
              | .powerLaw =>
                  readout.powerLawInteractionSelected = true ∧
                    readout.exponentialInteractionSelected = false ∧
                      readout.finiteVelocityAlgebraicTailEstablished = true ∧
                        readout.finiteVelocityExponentialTailEstablished =
                            false ∧
                          readout.selectedDecayExponent =
                              readout.effectivePowerExponent ∧
                            readout.selectedDistanceScale =
                              1 + readout.selectedDistance
              | .exponential =>
                  readout.powerLawInteractionSelected = false ∧
                    readout.exponentialInteractionSelected = true ∧
                      readout.finiteVelocityAlgebraicTailEstablished = false ∧
                        readout.finiteVelocityExponentialTailEstablished =
                            true ∧
                          readout.selectedDecayExponent =
                              readout.effectiveExponentialExponent ∧
                            readout.selectedDistanceScale =
                              readout.selectedDistance

def PhysicalHastingsBosonicCorrectedAt
    (readout : PhysicalSpectralGapClusteringReadout) : Prop :=
  PhysicalHastingsInteractionRateAt readout ∧
    readout.observableGrade = .bosonicCommutator ∧
      readout.separatedObservablesCommute = true ∧
        readout.separatedObservablesAnticommute = false ∧
          readout.symmetricBosonicGroundCorrectionSpecified = true ∧
            readout.antisymmetricFermionicGroundCorrectionSpecified = false ∧
              readout.groundSectorCorrectionValue =
                  (readout.groundProjectionLeftValue +
                    readout.groundProjectionRightValue) / 2 ∧
                readout.correctedCorrelationValue =
                  readout.rawCorrelationValue -
                    readout.groundSectorCorrectionValue

def PhysicalHastingsFermionicProjectionCancellationAt
    (readout : PhysicalSpectralGapClusteringReadout) : Prop :=
  PhysicalHastingsInteractionRateAt readout ∧
    readout.branch = .fermionicNormalizedProjectionCancellation ∧
      readout.derivation =
          .antisymmetricProjectionAndNormalizedGroundTrace ∧
        readout.observableGrade = .fermionicAnticommutator ∧
          readout.separatedObservablesCommute = false ∧
            readout.separatedObservablesAnticommute = true ∧
              readout.symmetricBosonicGroundCorrectionSpecified = false ∧
                readout.antisymmetricFermionicGroundCorrectionSpecified =
                    true ∧
                  readout.groundSectorCorrectionValue =
                      (readout.groundProjectionLeftValue -
                        readout.groundProjectionRightValue) / 2 ∧
                    readout.normalizedGroundAverageProjectionIdentity =
                        true ∧
                      readout.groundProjectionLeftValue =
                          readout.groundProjectionRightValue ∧
                        readout.groundSectorCorrectionValue = 0 ∧
                          readout.rawCorrelationValue =
                              readout.correctedCorrelationValue ∧
                            readout.unsubtractedCorrelationDecayEstablished =
                              true

def PhysicalHastingsSelfSimilarBosonicAt
    (readout : PhysicalSpectralGapClusteringReadout) : Prop :=
  PhysicalHastingsBosonicCorrectedAt readout ∧
    readout.branch = .selfSimilarUnsubtractedBosonic ∧
      readout.derivation =
          .distantCopiesAndPriorWeakBosonicClustering ∧
        readout.selfSimilarityTransformationsExist = true ∧
          readout.priorWeakBosonicCorrelationDecayEstablished = true ∧
            readout.distantSelfSimilarCopyCount =
                readout.groundSectorDegeneracy ^ 2 ∧
              readout.groundSectorMatrixElementsVanish = true ∧
                readout.groundProjectionLeftValue = 0 ∧
                  readout.groundProjectionRightValue = 0 ∧
                    readout.groundSectorCorrectionValue = 0 ∧
                      readout.rawCorrelationValue =
                          readout.correctedCorrelationValue ∧
                        readout.unsubtractedCorrelationDecayEstablished =
                          true

def PhysicalHastingsGrowingGroundDegeneracyAt
    (readout : PhysicalSpectralGapClusteringReadout) : Prop :=
  PhysicalHastingsBosonicCorrectedAt readout ∧
    readout.branch = .controlledGrowingGroundDegeneracy ∧
      readout.derivation = .finiteVolumeDegeneracyToVolumeControl ∧
        0 < readout.finiteVolumeSiteCount ∧
          readout.finiteVolumeGroundDegeneracy <
              readout.finiteVolumeSiteCount ∧
            readout.finiteVolumeDegeneracyDensity =
                (readout.finiteVolumeGroundDegeneracy : ℚ) /
                  readout.finiteVolumeSiteCount ∧
              readout.finiteVolumeDegeneracyDensity < 1 ∧
                readout.growingGroundDegeneracyControlled = true ∧
                  readout.groundDegeneracyInfiniteInThermodynamicLimit =
                      true ∧
                    readout.priorWeakBosonicCorrelationDecayEstablished =
                        true ∧
                      readout.groundSectorMatrixElementsVanish = true ∧
                        readout.groundSectorCorrectionValue = 0 ∧
                          readout.unsubtractedCorrelationDecayEstablished =
                            true

def PhysicalNachtergaeleMetricPropagationAt
    (readout : PhysicalSpectralGapClusteringReadout) : Prop :=
  readout.source = .nachtergaeleSims2006MetricExponentialClustering ∧
    readout.geometry = .arbitraryMetricVertices ∧
      PhysicalCommonSpectralGapClusteringAt readout ∧
        readout.observableGrade = .bosonicCommutator ∧
          readout.interactionClass = .exponential ∧
            readout.arbitraryMetricVertexSetAllowed = true ∧
              readout.underlyingGraphRequired = false ∧
                readout.translationInvarianceRequired = false ∧
                  0 < readout.onsiteHilbertSpaceDimension ∧
                    readout.onsiteDimensionUniformlyBounded = true ∧
                      readout.weightedNormIncludesOnsiteDimensionFactor =
                          true ∧
                        readout.onsiteDimensionWeightFactor =
                            (readout.onsiteHilbertSpaceDimension : ℚ) ^
                              (2 * readout.interactionSupportCardinality) ∧
                          readout.weightedInteractionContribution =
                              (readout.interactionSupportCardinality : ℚ) *
                                readout.bareInteractionNorm *
                                  readout.onsiteDimensionWeightFactor ∧
                            readout.weightedInteractionNorm =
                                readout.weightedInteractionContribution ∧
                              0 < readout.metricInteractionExponent ∧
                                readout.metricClusteringExponent =
                                    readout.groundSectorGap *
                                      readout.metricInteractionExponent /
                                        (4 * readout.weightedInteractionNorm +
                                          readout.groundSectorGap) ∧
                                  readout.coneTimeGrowthExponent =
                                      2 * readout.selectedRealTime *
                                        readout.weightedInteractionNorm ∧
                                    readout.coneSpatialDecayExponent =
                                        readout.metricInteractionExponent *
                                          readout.selectedDistance ∧
                                      readout.coneNetExponent =
                                          readout.coneTimeGrowthExponent -
                                            readout.coneSpatialDecayExponent ∧
                                        readout.separatedCommutatorPrefactor =
                                            2 *
                                              (readout.targetSupportCardinality :
                                                ℚ) *
                                                readout.sourceObservableNorm *
                                                  readout.targetObservableNorm ∧
                                          readout.initialSeparatedCommutatorNorm =
                                              0 ∧
                                            readout.finiteVelocityExponentialTailEstablished =
                                                true ∧
                                              readout.generalComplexTimeCommutatorBoundEstablished =
                                                  false ∧
                                                readout.largeTimeCommutatorDecayEstablished =
                                                  false

def PhysicalNachtergaeleProjectedImaginaryClusteringAt
    (readout : PhysicalSpectralGapClusteringReadout) : Prop :=
  PhysicalNachtergaeleMetricPropagationAt readout ∧
    readout.branch = .metricProjectedImaginaryTime ∧
      readout.derivation =
          .weightedMetricCommutatorAndImaginaryTimeWindow ∧
        readout.projectionOfTargetOnGroundSectorVanishes = true ∧
          readout.projectionOfAdjointTargetOnGroundSectorVanishes = true ∧
            0 ≤ readout.selectedImaginaryTime ∧
              readout.groundSectorGap * readout.selectedImaginaryTime ≤
                  2 * readout.metricClusteringExponent *
                    readout.selectedDistance ∧
                readout.equalTimeDecayExponent =
                    readout.metricClusteringExponent *
                      readout.selectedDistance ∧
                  readout.imaginaryTimeDecayExponent =
                      readout.metricClusteringExponent *
                        readout.selectedDistance *
                          (1 +
                            readout.groundSectorGap ^ 2 *
                              readout.selectedImaginaryTime ^ 2 /
                                (4 * readout.metricClusteringExponent ^ 2 *
                                  readout.selectedDistance ^ 2)) ∧
                    readout.imaginaryTimeCorrelationBoundEstablished = true ∧
                      readout.allImaginaryTimesAllowed = false

def PhysicalNachtergaeleNondegenerateConnectedAt
    (readout : PhysicalSpectralGapClusteringReadout) : Prop :=
  PhysicalNachtergaeleMetricPropagationAt readout ∧
    readout.branch = .nondegenerateConnectedEqualTime ∧
      readout.derivation =
          .uniqueGroundProjectionAndCenteredObservable ∧
        readout.groundSectorDegeneracy = 1 ∧
          readout.uniqueGroundStateEstablished = true ∧
            readout.selectedImaginaryTime = 0 ∧
              readout.projectionOfTargetOnGroundSectorVanishes = true ∧
                readout.projectionOfAdjointTargetOnGroundSectorVanishes =
                    true ∧
                  readout.projectionConditionsApplyToCenteredTarget = true ∧
                    readout.connectedCorrelationSpecified = true ∧
                      readout.groundSectorCorrectionValue =
                          readout.sourceOnePointValue *
                            readout.targetOnePointValue ∧
                        readout.correctedCorrelationValue =
                            readout.rawCorrelationValue -
                              readout.groundSectorCorrectionValue ∧
                          readout.unsubtractedCorrelationDecayEstablished =
                            false

def PhysicalSourceSpectralGapClusteringAt
    (source : PhysicalClusteringSource)
    (readout : PhysicalSpectralGapClusteringReadout) : Prop :=
  readout.source = source ∧
    ((source = .hastingsKoma2006GradedLatticeClustering ∧
        (PhysicalHastingsBosonicCorrectedAt readout ∨
          PhysicalHastingsFermionicProjectionCancellationAt readout ∨
          PhysicalHastingsSelfSimilarBosonicAt readout ∨
          PhysicalHastingsGrowingGroundDegeneracyAt readout)) ∨
      (source = .nachtergaeleSims2006MetricExponentialClustering ∧
        (PhysicalNachtergaeleProjectedImaginaryClusteringAt readout ∨
          PhysicalNachtergaeleNondegenerateConnectedAt readout)))

def physicalSpectralGapClusteringInterpretationPossibility :
    PossibilityStatusContext
      PhysicalClusteringInterpretiveClaim PhysicalClusteringSource where
  consideredPossibleAt := fun _ _ => True

def physicalSpectralGapClusteringInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalClusteringInterpretiveClaim PhysicalClusteringSource where
  establishedAt := fun claim _ =>
    claim = .selectedSourceCorrectedClusteringIsEstablished

def physicalHastingsMissingGapControl :=
  { physicalHastingsKoma2006BosonicExponentialReadout with
      groundSectorGap := 0 }

def physicalHastingsNonuniformGapControl :=
  { physicalHastingsKoma2006BosonicExponentialReadout with
      uniformlyGappedAboveGroundSector := false }

def physicalHastingsFiniteVolumeExactDegeneracyControl :=
  { physicalHastingsKoma2006BosonicExponentialReadout with
      finiteVolumeGroundSectorExactlyDegenerate := true }

def physicalHastingsNonvanishingGroundSplittingLimitControl :=
  { physicalHastingsKoma2006BosonicExponentialReadout with
      limitingGroundSectorSplitting := 1 / 8 }

def physicalHastingsMissingGroundProjectionControl :=
  { physicalHastingsKoma2006BosonicExponentialReadout with
      groundProjectionRetained := false }

def physicalHastingsWrongBosonicProjectionSignControl :=
  { physicalHastingsKoma2006BosonicExponentialReadout with
      groundSectorCorrectionValue := 2 }

def physicalHastingsWrongCorrectedBosonicCorrelationControl :=
  { physicalHastingsKoma2006BosonicExponentialReadout with
      correctedCorrelationValue := 5 }

def physicalHastingsGapAloneClaimedClusteringControl :=
  { physicalHastingsKoma2006BosonicExponentialReadout with
      gapAloneEstablishesClustering := true }

def physicalHastingsClusteringClaimedGapConverseControl :=
  { physicalHastingsKoma2006BosonicExponentialReadout with
      clusteringImpliesSpectralGap := true }

def physicalHastingsWrongPowerLawEffectiveExponentControl :=
  { physicalHastingsKoma2006BosonicPowerLawReadout with
      effectivePowerExponent := 4 }

def physicalHastingsWrongExponentialEffectiveExponentControl :=
  { physicalHastingsKoma2006BosonicExponentialReadout with
      effectiveExponentialExponent := 2 }

def physicalHastingsPowerLawClaimedExponentialControl :=
  { physicalHastingsKoma2006BosonicPowerLawReadout with
      finiteVelocityExponentialTailEstablished := true }

def physicalHastingsMissingSupportChainControl :=
  { physicalHastingsKoma2006BosonicExponentialReadout with
      supportChainPropagationCalculated := false }

def physicalHastingsFermionicPlusCorrectionControl :=
  { physicalHastingsKoma2006FermionicProjectionCancellationReadout with
      groundSectorCorrectionValue := 3 }

def physicalHastingsMissingGroundTraceIdentityControl :=
  { physicalHastingsKoma2006FermionicProjectionCancellationReadout with
      normalizedGroundAverageProjectionIdentity := false }

def physicalHastingsUnequalFermionicProjectionControl :=
  { physicalHastingsKoma2006FermionicProjectionCancellationReadout with
      groundProjectionRightValue := 2 }

def physicalHastingsMissingSelfSimilarityControl :=
  { physicalHastingsKoma2006SelfSimilarBosonicReadout with
      selfSimilarityTransformationsExist := false }

def physicalHastingsMissingPriorWeakBosonicDecayControl :=
  { physicalHastingsKoma2006SelfSimilarBosonicReadout with
      priorWeakBosonicCorrelationDecayEstablished := false }

def physicalHastingsWrongSelfSimilarCopyCountControl :=
  { physicalHastingsKoma2006SelfSimilarBosonicReadout with
      distantSelfSimilarCopyCount := 2 }

def physicalHastingsSurvivingBosonicGroundCorrectionControl :=
  { physicalHastingsKoma2006SelfSimilarBosonicReadout with
      groundProjectionLeftValue := 2 }

def physicalHastingsUncontrolledGrowingDegeneracyControl :=
  { physicalHastingsKoma2006GrowingDegeneracyReadout with
      finiteVolumeGroundDegeneracy := 16 }

def physicalHastingsMissingUniformFiniteVolumeBoundsControl :=
  { physicalHastingsKoma2006GrowingDegeneracyReadout with
      finiteVolumeClusteringBoundsUniform := false }

def physicalNachtergaeleMissingOnsiteWeightControl :=
  { physicalNachtergaeleSims2006MetricImaginaryTimeReadout with
      onsiteDimensionWeightFactor := 1 }

def physicalNachtergaeleWrongWeightedInteractionNormControl :=
  { physicalNachtergaeleSims2006MetricImaginaryTimeReadout with
      weightedInteractionNorm := 1 / 16 }

def physicalNachtergaeleWrongClusteringExponentControl :=
  { physicalNachtergaeleSims2006MetricImaginaryTimeReadout with
      metricClusteringExponent := 3 / 2 }

def physicalNachtergaeleWrongConeGrowthControl :=
  { physicalNachtergaeleSims2006MetricImaginaryTimeReadout with
      coneTimeGrowthExponent := 1 }

def physicalNachtergaeleSharpLightConeControl :=
  { physicalNachtergaeleSims2006MetricImaginaryTimeReadout with
      exactCommutatorVanishingOutsideCone := true }

def physicalNachtergaeleGraphRequiredControl :=
  { physicalNachtergaeleSims2006MetricImaginaryTimeReadout with
      underlyingGraphRequired := true }

def physicalNachtergaeleTranslationInvarianceRequiredControl :=
  { physicalNachtergaeleSims2006MetricImaginaryTimeReadout with
      translationInvarianceRequired := true }

def physicalNachtergaeleMissingTargetProjectionControl :=
  { physicalNachtergaeleSims2006MetricImaginaryTimeReadout with
      projectionOfTargetOnGroundSectorVanishes := false }

def physicalNachtergaeleMissingAdjointProjectionControl :=
  { physicalNachtergaeleSims2006MetricImaginaryTimeReadout with
      projectionOfAdjointTargetOnGroundSectorVanishes := false }

def physicalNachtergaeleOutsideImaginaryTimeWindowControl :=
  { physicalNachtergaeleSims2006MetricImaginaryTimeReadout with
      selectedImaginaryTime := 5 }

def physicalNachtergaeleWrongImaginaryTimeExponentControl :=
  { physicalNachtergaeleSims2006MetricImaginaryTimeReadout with
      imaginaryTimeDecayExponent := 4 }

def physicalNachtergaeleUnrestrictedImaginaryTimeControl :=
  { physicalNachtergaeleSims2006MetricImaginaryTimeReadout with
      allImaginaryTimesAllowed := true }

def physicalNachtergaeleComplexTimeCommutatorClaimedControl :=
  { physicalNachtergaeleSims2006MetricImaginaryTimeReadout with
      generalComplexTimeCommutatorBoundEstablished := true }

def physicalNachtergaeleLargeTimeDecayClaimedControl :=
  { physicalNachtergaeleSims2006MetricImaginaryTimeReadout with
      largeTimeCommutatorDecayEstablished := true }

def physicalNachtergaeleWrongConnectedCorrectionControl :=
  { physicalNachtergaeleSims2006ConnectedEqualTimeReadout with
      groundSectorCorrectionValue := 0 }

def physicalNachtergaeleConnectedClaimedUnsubtractedControl :=
  { physicalNachtergaeleSims2006ConnectedEqualTimeReadout with
      unsubtractedCorrelationDecayEstablished := true }

def physicalNachtergaeleMissingCenteredObservableControl :=
  { physicalNachtergaeleSims2006ConnectedEqualTimeReadout with
      projectionConditionsApplyToCenteredTarget := false }

theorem physical_hastings_bosonic_exponential_clustering_is_nonvacuous :
    PhysicalHastingsBosonicCorrectedAt
      physicalHastingsKoma2006BosonicExponentialReadout := by
  norm_num [PhysicalHastingsBosonicCorrectedAt,
    PhysicalHastingsInteractionRateAt, PhysicalHastingsUniformGroundSectorAt,
    PhysicalCommonSpectralGapClusteringAt,
    physicalHastingsKoma2006BosonicExponentialReadout,
    selected_semantics_model_exhibits_nonvacuous_spectral_gap_clustering]

theorem physical_hastings_bosonic_power_law_clustering_is_nonvacuous :
    PhysicalHastingsBosonicCorrectedAt
      physicalHastingsKoma2006BosonicPowerLawReadout := by
  norm_num [PhysicalHastingsBosonicCorrectedAt,
    PhysicalHastingsInteractionRateAt, PhysicalHastingsUniformGroundSectorAt,
    PhysicalCommonSpectralGapClusteringAt,
    physicalHastingsKoma2006BosonicPowerLawReadout,
    physicalHastingsKoma2006BosonicExponentialReadout,
    selected_semantics_model_exhibits_nonvacuous_spectral_gap_clustering]

theorem physical_hastings_fermionic_projection_cancellation_is_nonvacuous :
    PhysicalHastingsFermionicProjectionCancellationAt
      physicalHastingsKoma2006FermionicProjectionCancellationReadout := by
  norm_num [PhysicalHastingsFermionicProjectionCancellationAt,
    PhysicalHastingsInteractionRateAt, PhysicalHastingsUniformGroundSectorAt,
    PhysicalCommonSpectralGapClusteringAt,
    physicalHastingsKoma2006FermionicProjectionCancellationReadout,
    physicalHastingsKoma2006BosonicExponentialReadout,
    selected_semantics_model_exhibits_nonvacuous_spectral_gap_clustering]

theorem
    physical_hastings_self_similar_unsubtracted_bosonic_clustering_is_nonvacuous :
    PhysicalHastingsSelfSimilarBosonicAt
      physicalHastingsKoma2006SelfSimilarBosonicReadout := by
  norm_num [PhysicalHastingsSelfSimilarBosonicAt,
    PhysicalHastingsBosonicCorrectedAt, PhysicalHastingsInteractionRateAt,
    PhysicalHastingsUniformGroundSectorAt,
    PhysicalCommonSpectralGapClusteringAt,
    physicalHastingsKoma2006SelfSimilarBosonicReadout,
    physicalHastingsKoma2006BosonicExponentialReadout,
    selected_semantics_model_exhibits_nonvacuous_spectral_gap_clustering]

theorem physical_hastings_controlled_growing_degeneracy_clustering_is_nonvacuous :
    PhysicalHastingsGrowingGroundDegeneracyAt
      physicalHastingsKoma2006GrowingDegeneracyReadout := by
  norm_num [PhysicalHastingsGrowingGroundDegeneracyAt,
    PhysicalHastingsBosonicCorrectedAt, PhysicalHastingsInteractionRateAt,
    PhysicalHastingsUniformGroundSectorAt,
    PhysicalCommonSpectralGapClusteringAt,
    physicalHastingsKoma2006GrowingDegeneracyReadout,
    physicalHastingsKoma2006SelfSimilarBosonicReadout,
    physicalHastingsKoma2006BosonicExponentialReadout,
    selected_semantics_model_exhibits_nonvacuous_spectral_gap_clustering]

theorem physical_nachtergaele_metric_imaginary_time_clustering_is_nonvacuous :
    PhysicalNachtergaeleProjectedImaginaryClusteringAt
      physicalNachtergaeleSims2006MetricImaginaryTimeReadout := by
  norm_num [PhysicalNachtergaeleProjectedImaginaryClusteringAt,
    PhysicalNachtergaeleMetricPropagationAt,
    PhysicalCommonSpectralGapClusteringAt,
    physicalNachtergaeleSims2006MetricImaginaryTimeReadout,
    physicalHastingsKoma2006BosonicExponentialReadout,
    selected_semantics_model_exhibits_nonvacuous_spectral_gap_clustering]

theorem physical_nachtergaele_nondegenerate_connected_clustering_is_nonvacuous :
    PhysicalNachtergaeleNondegenerateConnectedAt
      physicalNachtergaeleSims2006ConnectedEqualTimeReadout := by
  norm_num [PhysicalNachtergaeleNondegenerateConnectedAt,
    PhysicalNachtergaeleMetricPropagationAt,
    PhysicalCommonSpectralGapClusteringAt,
    physicalNachtergaeleSims2006ConnectedEqualTimeReadout,
    physicalNachtergaeleSims2006MetricImaginaryTimeReadout,
    physicalHastingsKoma2006BosonicExponentialReadout,
    selected_semantics_model_exhibits_nonvacuous_spectral_gap_clustering]

theorem
    hastings_quasi_degenerate_ground_sector_requires_uniform_gap_vanishing_splitting_and_propagation :
    PhysicalHastingsUniformGroundSectorAt
        physicalHastingsKoma2006BosonicExponentialReadout ∧
      physicalHastingsKoma2006BosonicExponentialReadout.groundSectorGap = 2 ∧
        physicalHastingsKoma2006BosonicExponentialReadout.finiteVolumeGroundSplittingAtSmallVolume =
            1 / 4 ∧
          physicalHastingsKoma2006BosonicExponentialReadout.finiteVolumeGroundSplittingAtLargeVolume =
              1 / 8 ∧
            physicalHastingsKoma2006BosonicExponentialReadout.limitingGroundSectorSplitting =
                0 ∧
              physicalHastingsKoma2006BosonicExponentialReadout.finiteVolumeGroundSectorExactlyDegenerate =
                  false ∧
                ¬PhysicalHastingsUniformGroundSectorAt
                    physicalHastingsMissingGapControl ∧
                  ¬PhysicalHastingsUniformGroundSectorAt
                      physicalHastingsNonuniformGapControl ∧
                    ¬PhysicalHastingsUniformGroundSectorAt
                        physicalHastingsFiniteVolumeExactDegeneracyControl ∧
                      ¬PhysicalHastingsUniformGroundSectorAt
                          physicalHastingsNonvanishingGroundSplittingLimitControl ∧
                        ¬PhysicalHastingsUniformGroundSectorAt
                            physicalHastingsMissingGroundProjectionControl ∧
                          ¬PhysicalHastingsUniformGroundSectorAt
                            physicalHastingsMissingSupportChainControl := by
  refine
    ⟨physical_hastings_bosonic_exponential_clustering_is_nonvacuous.1.1,
      rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalHastingsUniformGroundSectorAt,
      PhysicalCommonSpectralGapClusteringAt,
      physicalHastingsMissingGapControl,
      physicalHastingsNonuniformGapControl,
      physicalHastingsFiniteVolumeExactDegeneracyControl,
      physicalHastingsNonvanishingGroundSplittingLimitControl,
      physicalHastingsMissingGroundProjectionControl,
      physicalHastingsMissingSupportChainControl,
      physicalHastingsKoma2006BosonicExponentialReadout]

theorem
    hastings_interaction_tail_class_fixes_renormalized_algebraic_or_exponential_rate :
    PhysicalHastingsInteractionRateAt
        physicalHastingsKoma2006BosonicPowerLawReadout ∧
      PhysicalHastingsInteractionRateAt
          physicalHastingsKoma2006BosonicExponentialReadout ∧
        physicalHastingsKoma2006BosonicPowerLawReadout.effectivePowerExponent =
            1 ∧
          physicalHastingsKoma2006BosonicExponentialReadout.effectiveExponentialExponent =
              1 / 2 ∧
            physicalHastingsKoma2006BosonicPowerLawReadout.selectedDistanceScale =
                5 ∧
              physicalHastingsKoma2006BosonicExponentialReadout.selectedDistanceScale =
                  4 ∧
                ¬PhysicalHastingsInteractionRateAt
                    physicalHastingsWrongPowerLawEffectiveExponentControl ∧
                  ¬PhysicalHastingsInteractionRateAt
                      physicalHastingsWrongExponentialEffectiveExponentControl ∧
                    ¬PhysicalHastingsInteractionRateAt
                      physicalHastingsPowerLawClaimedExponentialControl := by
  refine
    ⟨physical_hastings_bosonic_power_law_clustering_is_nonvacuous.1,
      physical_hastings_bosonic_exponential_clustering_is_nonvacuous.1,
      rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalHastingsInteractionRateAt,
      PhysicalHastingsUniformGroundSectorAt,
      PhysicalCommonSpectralGapClusteringAt,
      physicalHastingsWrongPowerLawEffectiveExponentControl,
      physicalHastingsWrongExponentialEffectiveExponentControl,
      physicalHastingsPowerLawClaimedExponentialControl,
      physicalHastingsKoma2006BosonicPowerLawReadout,
      physicalHastingsKoma2006BosonicExponentialReadout]

theorem
    hastings_bosonic_ground_projection_subtraction_does_not_prove_unsubtracted_decay :
    PhysicalHastingsBosonicCorrectedAt
        physicalHastingsKoma2006BosonicExponentialReadout ∧
      physicalHastingsKoma2006BosonicExponentialReadout.groundProjectionLeftValue =
          6 ∧
        physicalHastingsKoma2006BosonicExponentialReadout.groundProjectionRightValue =
            2 ∧
          physicalHastingsKoma2006BosonicExponentialReadout.groundSectorCorrectionValue =
              4 ∧
            physicalHastingsKoma2006BosonicExponentialReadout.rawCorrelationValue =
                5 ∧
              physicalHastingsKoma2006BosonicExponentialReadout.correctedCorrelationValue =
                  1 ∧
                physicalHastingsKoma2006BosonicExponentialReadout.unsubtractedCorrelationDecayEstablished =
                    false ∧
                  ¬PhysicalHastingsBosonicCorrectedAt
                      physicalHastingsWrongBosonicProjectionSignControl ∧
                    ¬PhysicalHastingsBosonicCorrectedAt
                        physicalHastingsWrongCorrectedBosonicCorrelationControl ∧
                      ¬PhysicalHastingsBosonicCorrectedAt
                          physicalHastingsGapAloneClaimedClusteringControl ∧
                        ¬PhysicalHastingsBosonicCorrectedAt
                          physicalHastingsClusteringClaimedGapConverseControl := by
  refine
    ⟨physical_hastings_bosonic_exponential_clustering_is_nonvacuous,
      rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalHastingsBosonicCorrectedAt,
      PhysicalHastingsInteractionRateAt,
      PhysicalHastingsUniformGroundSectorAt,
      PhysicalCommonSpectralGapClusteringAt,
      physicalHastingsWrongBosonicProjectionSignControl,
      physicalHastingsWrongCorrectedBosonicCorrelationControl,
      physicalHastingsGapAloneClaimedClusteringControl,
      physicalHastingsClusteringClaimedGapConverseControl,
      physicalHastingsKoma2006BosonicExponentialReadout]

theorem
    hastings_fermionic_projection_subtraction_cancels_only_with_ground_trace_identity :
    PhysicalHastingsFermionicProjectionCancellationAt
        physicalHastingsKoma2006FermionicProjectionCancellationReadout ∧
      physicalHastingsKoma2006FermionicProjectionCancellationReadout.groundProjectionLeftValue =
          3 ∧
        physicalHastingsKoma2006FermionicProjectionCancellationReadout.groundProjectionRightValue =
            3 ∧
          physicalHastingsKoma2006FermionicProjectionCancellationReadout.groundSectorCorrectionValue =
              0 ∧
            physicalHastingsKoma2006FermionicProjectionCancellationReadout.unsubtractedCorrelationDecayEstablished =
                true ∧
              ¬PhysicalHastingsFermionicProjectionCancellationAt
                  physicalHastingsFermionicPlusCorrectionControl ∧
                ¬PhysicalHastingsFermionicProjectionCancellationAt
                    physicalHastingsMissingGroundTraceIdentityControl ∧
                  ¬PhysicalHastingsFermionicProjectionCancellationAt
                    physicalHastingsUnequalFermionicProjectionControl := by
  refine
    ⟨physical_hastings_fermionic_projection_cancellation_is_nonvacuous,
      rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalHastingsFermionicProjectionCancellationAt,
      PhysicalHastingsInteractionRateAt,
      PhysicalHastingsUniformGroundSectorAt,
      PhysicalCommonSpectralGapClusteringAt,
      physicalHastingsFermionicPlusCorrectionControl,
      physicalHastingsMissingGroundTraceIdentityControl,
      physicalHastingsUnequalFermionicProjectionControl,
      physicalHastingsKoma2006FermionicProjectionCancellationReadout,
      physicalHastingsKoma2006BosonicExponentialReadout]

theorem
    hastings_self_similarity_requires_prior_weak_decay_and_q_squared_distant_copies :
    PhysicalHastingsSelfSimilarBosonicAt
        physicalHastingsKoma2006SelfSimilarBosonicReadout ∧
      physicalHastingsKoma2006SelfSimilarBosonicReadout.groundSectorDegeneracy =
          2 ∧
        physicalHastingsKoma2006SelfSimilarBosonicReadout.distantSelfSimilarCopyCount =
            4 ∧
          physicalHastingsKoma2006SelfSimilarBosonicReadout.groundSectorCorrectionValue =
              0 ∧
            physicalHastingsKoma2006SelfSimilarBosonicReadout.unsubtractedCorrelationDecayEstablished =
                true ∧
              ¬PhysicalHastingsSelfSimilarBosonicAt
                  physicalHastingsMissingSelfSimilarityControl ∧
                ¬PhysicalHastingsSelfSimilarBosonicAt
                    physicalHastingsMissingPriorWeakBosonicDecayControl ∧
                  ¬PhysicalHastingsSelfSimilarBosonicAt
                      physicalHastingsWrongSelfSimilarCopyCountControl ∧
                    ¬PhysicalHastingsSelfSimilarBosonicAt
                      physicalHastingsSurvivingBosonicGroundCorrectionControl := by
  refine
    ⟨physical_hastings_self_similar_unsubtracted_bosonic_clustering_is_nonvacuous,
      rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalHastingsSelfSimilarBosonicAt,
      PhysicalHastingsBosonicCorrectedAt, PhysicalHastingsInteractionRateAt,
      PhysicalHastingsUniformGroundSectorAt,
      PhysicalCommonSpectralGapClusteringAt,
      physicalHastingsMissingSelfSimilarityControl,
      physicalHastingsMissingPriorWeakBosonicDecayControl,
      physicalHastingsWrongSelfSimilarCopyCountControl,
      physicalHastingsSurvivingBosonicGroundCorrectionControl,
      physicalHastingsKoma2006SelfSimilarBosonicReadout,
      physicalHastingsKoma2006BosonicExponentialReadout]

theorem
    hastings_growing_ground_degeneracy_requires_controlled_volume_density_and_uniform_bounds :
    PhysicalHastingsGrowingGroundDegeneracyAt
        physicalHastingsKoma2006GrowingDegeneracyReadout ∧
      physicalHastingsKoma2006GrowingDegeneracyReadout.finiteVolumeGroundDegeneracy =
          4 ∧
        physicalHastingsKoma2006GrowingDegeneracyReadout.finiteVolumeSiteCount =
            16 ∧
          physicalHastingsKoma2006GrowingDegeneracyReadout.finiteVolumeDegeneracyDensity =
              1 / 4 ∧
            physicalHastingsKoma2006GrowingDegeneracyReadout.groundDegeneracyInfiniteInThermodynamicLimit =
                true ∧
              ¬PhysicalHastingsGrowingGroundDegeneracyAt
                  physicalHastingsUncontrolledGrowingDegeneracyControl ∧
                ¬PhysicalHastingsGrowingGroundDegeneracyAt
                  physicalHastingsMissingUniformFiniteVolumeBoundsControl := by
  refine
    ⟨physical_hastings_controlled_growing_degeneracy_clustering_is_nonvacuous,
      rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalHastingsGrowingGroundDegeneracyAt,
      PhysicalHastingsBosonicCorrectedAt, PhysicalHastingsInteractionRateAt,
      PhysicalHastingsUniformGroundSectorAt,
      PhysicalCommonSpectralGapClusteringAt,
      physicalHastingsUncontrolledGrowingDegeneracyControl,
      physicalHastingsMissingUniformFiniteVolumeBoundsControl,
      physicalHastingsKoma2006GrowingDegeneracyReadout,
      physicalHastingsKoma2006SelfSimilarBosonicReadout,
      physicalHastingsKoma2006BosonicExponentialReadout]

theorem
    nachtergaele_metric_commutator_bound_retains_onsite_weight_and_exponential_leakage :
    PhysicalNachtergaeleMetricPropagationAt
        physicalNachtergaeleSims2006MetricImaginaryTimeReadout ∧
      physicalNachtergaeleSims2006MetricImaginaryTimeReadout.onsiteDimensionWeightFactor =
          16 ∧
        physicalNachtergaeleSims2006MetricImaginaryTimeReadout.weightedInteractionNorm =
            1 ∧
          physicalNachtergaeleSims2006MetricImaginaryTimeReadout.metricClusteringExponent =
              1 ∧
            physicalNachtergaeleSims2006MetricImaginaryTimeReadout.coneTimeGrowthExponent =
                2 ∧
              physicalNachtergaeleSims2006MetricImaginaryTimeReadout.coneSpatialDecayExponent =
                  12 ∧
                physicalNachtergaeleSims2006MetricImaginaryTimeReadout.coneNetExponent =
                    -10 ∧
                  physicalNachtergaeleSims2006MetricImaginaryTimeReadout.separatedCommutatorPrefactor =
                      24 ∧
                    ¬PhysicalNachtergaeleMetricPropagationAt
                        physicalNachtergaeleMissingOnsiteWeightControl ∧
                      ¬PhysicalNachtergaeleMetricPropagationAt
                          physicalNachtergaeleWrongWeightedInteractionNormControl ∧
                        ¬PhysicalNachtergaeleMetricPropagationAt
                            physicalNachtergaeleWrongClusteringExponentControl ∧
                          ¬PhysicalNachtergaeleMetricPropagationAt
                              physicalNachtergaeleWrongConeGrowthControl ∧
                            ¬PhysicalNachtergaeleMetricPropagationAt
                                physicalNachtergaeleSharpLightConeControl ∧
                              ¬PhysicalNachtergaeleMetricPropagationAt
                                  physicalNachtergaeleGraphRequiredControl ∧
                                ¬PhysicalNachtergaeleMetricPropagationAt
                                  physicalNachtergaeleTranslationInvarianceRequiredControl := by
  have propagation :=
    physical_nachtergaele_metric_imaginary_time_clustering_is_nonvacuous.1
  refine
    ⟨propagation, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalNachtergaeleMetricPropagationAt,
      PhysicalCommonSpectralGapClusteringAt,
      physicalNachtergaeleMissingOnsiteWeightControl,
      physicalNachtergaeleWrongWeightedInteractionNormControl,
      physicalNachtergaeleWrongClusteringExponentControl,
      physicalNachtergaeleWrongConeGrowthControl,
      physicalNachtergaeleSharpLightConeControl,
      physicalNachtergaeleGraphRequiredControl,
      physicalNachtergaeleTranslationInvarianceRequiredControl,
      physicalNachtergaeleSims2006MetricImaginaryTimeReadout,
      physicalHastingsKoma2006BosonicExponentialReadout]

theorem
    nachtergaele_imaginary_time_clustering_requires_both_projections_and_a_bounded_window :
    PhysicalNachtergaeleProjectedImaginaryClusteringAt
        physicalNachtergaeleSims2006MetricImaginaryTimeReadout ∧
      physicalNachtergaeleSims2006MetricImaginaryTimeReadout.groundSectorGap = 2 ∧
        physicalNachtergaeleSims2006MetricImaginaryTimeReadout.selectedImaginaryTime =
            1 ∧
          physicalNachtergaeleSims2006MetricImaginaryTimeReadout.equalTimeDecayExponent =
              4 ∧
            physicalNachtergaeleSims2006MetricImaginaryTimeReadout.imaginaryTimeDecayExponent =
                17 / 4 ∧
              ¬PhysicalNachtergaeleProjectedImaginaryClusteringAt
                  physicalNachtergaeleMissingTargetProjectionControl ∧
                ¬PhysicalNachtergaeleProjectedImaginaryClusteringAt
                    physicalNachtergaeleMissingAdjointProjectionControl ∧
                  ¬PhysicalNachtergaeleProjectedImaginaryClusteringAt
                      physicalNachtergaeleOutsideImaginaryTimeWindowControl ∧
                    ¬PhysicalNachtergaeleProjectedImaginaryClusteringAt
                        physicalNachtergaeleWrongImaginaryTimeExponentControl ∧
                      ¬PhysicalNachtergaeleProjectedImaginaryClusteringAt
                          physicalNachtergaeleUnrestrictedImaginaryTimeControl ∧
                        ¬PhysicalNachtergaeleProjectedImaginaryClusteringAt
                            physicalNachtergaeleComplexTimeCommutatorClaimedControl ∧
                          ¬PhysicalNachtergaeleProjectedImaginaryClusteringAt
                            physicalNachtergaeleLargeTimeDecayClaimedControl := by
  refine
    ⟨physical_nachtergaele_metric_imaginary_time_clustering_is_nonvacuous,
      rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalNachtergaeleProjectedImaginaryClusteringAt,
      PhysicalNachtergaeleMetricPropagationAt,
      PhysicalCommonSpectralGapClusteringAt,
      physicalNachtergaeleMissingTargetProjectionControl,
      physicalNachtergaeleMissingAdjointProjectionControl,
      physicalNachtergaeleOutsideImaginaryTimeWindowControl,
      physicalNachtergaeleWrongImaginaryTimeExponentControl,
      physicalNachtergaeleUnrestrictedImaginaryTimeControl,
      physicalNachtergaeleComplexTimeCommutatorClaimedControl,
      physicalNachtergaeleLargeTimeDecayClaimedControl,
      physicalNachtergaeleSims2006MetricImaginaryTimeReadout,
      physicalHastingsKoma2006BosonicExponentialReadout]

theorem
    nachtergaele_unique_ground_state_controls_connected_not_raw_correlations :
    PhysicalNachtergaeleNondegenerateConnectedAt
        physicalNachtergaeleSims2006ConnectedEqualTimeReadout ∧
      physicalNachtergaeleSims2006ConnectedEqualTimeReadout.rawCorrelationValue =
          7 ∧
        physicalNachtergaeleSims2006ConnectedEqualTimeReadout.groundSectorCorrectionValue =
            6 ∧
          physicalNachtergaeleSims2006ConnectedEqualTimeReadout.correctedCorrelationValue =
              1 ∧
            physicalNachtergaeleSims2006ConnectedEqualTimeReadout.unsubtractedCorrelationDecayEstablished =
                false ∧
              ¬PhysicalNachtergaeleNondegenerateConnectedAt
                  physicalNachtergaeleWrongConnectedCorrectionControl ∧
                ¬PhysicalNachtergaeleNondegenerateConnectedAt
                    physicalNachtergaeleConnectedClaimedUnsubtractedControl ∧
                  ¬PhysicalNachtergaeleNondegenerateConnectedAt
                    physicalNachtergaeleMissingCenteredObservableControl := by
  refine
    ⟨physical_nachtergaele_nondegenerate_connected_clustering_is_nonvacuous,
      rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalNachtergaeleNondegenerateConnectedAt,
      PhysicalNachtergaeleMetricPropagationAt,
      PhysicalCommonSpectralGapClusteringAt,
      physicalNachtergaeleWrongConnectedCorrectionControl,
      physicalNachtergaeleConnectedClaimedUnsubtractedControl,
      physicalNachtergaeleMissingCenteredObservableControl,
      physicalNachtergaeleSims2006ConnectedEqualTimeReadout,
      physicalNachtergaeleSims2006MetricImaginaryTimeReadout,
      physicalHastingsKoma2006BosonicExponentialReadout]

theorem spectral_gap_clustering_source_overclaims_remain_epistemically_open :
    physicalSpectralGapClusteringInterpretationPossibility.TentativeAt
        physicalSpectralGapClusteringInterpretationEstablishment
          .correctedBosonicDecayImpliesUnsubtractedDecay
            .hastingsKoma2006GradedLatticeClustering ∧
      physicalSpectralGapClusteringInterpretationPossibility.TentativeAt
          physicalSpectralGapClusteringInterpretationEstablishment
            .fermionicProjectionCancellationRequiresNoGroundTraceIdentity
              .hastingsKoma2006GradedLatticeClustering ∧
        physicalSpectralGapClusteringInterpretationPossibility.TentativeAt
            physicalSpectralGapClusteringInterpretationEstablishment
              .powerLawInteractionsGuaranteeExponentialClustering
                .hastingsKoma2006GradedLatticeClustering ∧
          physicalSpectralGapClusteringInterpretationPossibility.TentativeAt
              physicalSpectralGapClusteringInterpretationEstablishment
                .aSpectralGapAloneSuppliesPropagationAndFiltering
                  .hastingsKoma2006GradedLatticeClustering ∧
            physicalSpectralGapClusteringInterpretationPossibility.TentativeAt
                physicalSpectralGapClusteringInterpretationEstablishment
                  .clusteringImpliesASpectralGap
                    .hastingsKoma2006GradedLatticeClustering ∧
              physicalSpectralGapClusteringInterpretationPossibility.TentativeAt
                  physicalSpectralGapClusteringInterpretationEstablishment
                    .selfSimilarityAloneRemovesGroundSectorMatrixElements
                      .hastingsKoma2006GradedLatticeClustering ∧
                physicalSpectralGapClusteringInterpretationPossibility.TentativeAt
                    physicalSpectralGapClusteringInterpretationEstablishment
                      .finiteVolumeGroundSectorIsExactlyDegenerate
                        .hastingsKoma2006GradedLatticeClustering ∧
                  physicalSpectralGapClusteringInterpretationPossibility.TentativeAt
                      physicalSpectralGapClusteringInterpretationEstablishment
                        .finiteVelocityBoundHasAnExactlySharpLightCone
                          .nachtergaeleSims2006MetricExponentialClustering ∧
                    physicalSpectralGapClusteringInterpretationPossibility.TentativeAt
                        physicalSpectralGapClusteringInterpretationEstablishment
                          .aSingleGroundProjectionConditionSuffices
                            .nachtergaeleSims2006MetricExponentialClustering ∧
                      physicalSpectralGapClusteringInterpretationPossibility.TentativeAt
                          physicalSpectralGapClusteringInterpretationEstablishment
                            .imaginaryTimeClusteringHoldsAtEveryImaginaryTime
                              .nachtergaeleSims2006MetricExponentialClustering ∧
                        physicalSpectralGapClusteringInterpretationPossibility.TentativeAt
                            physicalSpectralGapClusteringInterpretationEstablishment
                              .generalComplexTimeCommutatorBoundWasEstablished
                                .nachtergaeleSims2006MetricExponentialClustering ∧
                          physicalSpectralGapClusteringInterpretationPossibility.TentativeAt
                              physicalSpectralGapClusteringInterpretationEstablishment
                                .largeTimeCommutatorDecayWasEstablished
                                  .nachtergaeleSims2006MetricExponentialClustering ∧
                            physicalSpectralGapClusteringInterpretationPossibility.TentativeAt
                                physicalSpectralGapClusteringInterpretationEstablishment
                                  .arbitraryMetricClusteringRequiresTranslationInvariance
                                    .nachtergaeleSims2006MetricExponentialClustering := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalSpectralGapClusteringInterpretationPossibility,
    physicalSpectralGapClusteringInterpretationEstablishment]

theorem
    spectral_gap_clustering_distinguishes_graded_projection_signs_interaction_tails_metric_cones_and_imaginary_time_scope :
    PhysicalSourceSpectralGapClusteringAt
        .hastingsKoma2006GradedLatticeClustering
          physicalHastingsKoma2006BosonicExponentialReadout ∧
      PhysicalHastingsBosonicCorrectedAt
          physicalHastingsKoma2006BosonicPowerLawReadout ∧
        PhysicalHastingsFermionicProjectionCancellationAt
            physicalHastingsKoma2006FermionicProjectionCancellationReadout ∧
          PhysicalHastingsSelfSimilarBosonicAt
              physicalHastingsKoma2006SelfSimilarBosonicReadout ∧
            PhysicalHastingsGrowingGroundDegeneracyAt
                physicalHastingsKoma2006GrowingDegeneracyReadout ∧
              PhysicalSourceSpectralGapClusteringAt
                  .nachtergaeleSims2006MetricExponentialClustering
                    physicalNachtergaeleSims2006MetricImaginaryTimeReadout ∧
                PhysicalNachtergaeleNondegenerateConnectedAt
                    physicalNachtergaeleSims2006ConnectedEqualTimeReadout ∧
                  physicalHastingsKoma2006BosonicExponentialReadout.groundSectorCorrectionValue =
                      4 ∧
                    physicalHastingsKoma2006FermionicProjectionCancellationReadout.groundSectorCorrectionValue =
                        0 ∧
                      physicalHastingsKoma2006BosonicPowerLawReadout.effectivePowerExponent =
                          1 ∧
                        physicalNachtergaeleSims2006MetricImaginaryTimeReadout.metricClusteringExponent =
                            1 ∧
                          physicalNachtergaeleSims2006MetricImaginaryTimeReadout.imaginaryTimeDecayExponent =
                            17 / 4 := by
  exact
    ⟨⟨rfl, Or.inl
        ⟨rfl, Or.inl
          physical_hastings_bosonic_exponential_clustering_is_nonvacuous⟩⟩,
      physical_hastings_bosonic_power_law_clustering_is_nonvacuous,
      physical_hastings_fermionic_projection_cancellation_is_nonvacuous,
      physical_hastings_self_similar_unsubtracted_bosonic_clustering_is_nonvacuous,
      physical_hastings_controlled_growing_degeneracy_clustering_is_nonvacuous,
      ⟨rfl, Or.inr
        ⟨rfl, Or.inl
          physical_nachtergaele_metric_imaginary_time_clustering_is_nonvacuous⟩⟩,
      physical_nachtergaele_nondegenerate_connected_clustering_is_nonvacuous,
      rfl, rfl, rfl, rfl, rfl⟩

/--
The Hastings-Koma lattice correction and Nachtergaele-Sims metric/imaginary-
time route remain physically distinct. Completed cone-supported clustering
and independently sourced cone and clustering explanations do not imply a
missing paper-local argument connecting propagation to ground-sector decay.
-/
theorem
    completed_finite_velocity_clustering_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    physicalHastingsKoma2006BosonicExponentialReadout.geometry ≠
        physicalNachtergaeleSims2006MetricImaginaryTimeReadout.geometry ∧
      physicalHastingsKoma2006BosonicExponentialReadout.derivation ≠
          physicalNachtergaeleSims2006MetricImaginaryTimeReadout.derivation ∧
        physicalHastingsKoma2006BosonicExponentialReadout.groundSectorCorrectionValue =
            4 ∧
          physicalNachtergaeleSims2006MetricImaginaryTimeReadout.groundSectorCorrectionValue =
              0 ∧
            physicalNachtergaeleSims2006MetricImaginaryTimeReadout.selectedImaginaryTime =
                1 ∧
              testContext.NonvacuousFiniteVelocitySupportedSpectralGapClusteringAt
                  completeConeContext testModel ∧
                (completeConeContext
                  |>.SourceStructuralFiniteInformationPropagationExplanationAt
                    completeConeModel () (fun _ : Unit => True)) ∧
                  (testContext
                    |>.DirectSourceStructuralCorrectedClusteringExplanationAt
                      testModel () (fun _ : Unit => True)) ∧
                    ¬(testContext
                      |>.SourceSensitiveFiniteVelocitySupportedSpectralGapClusteringAt
                        completeConeContext completeConeModel testModel
                          () (fun _ : Unit => True)
                          () (fun _ : Unit => True)
                          () (fun _ : Unit => False)) := by
  have coneExplanation :=
    completeConeContext
      |>.source_derivation_and_applicable_route_realize_source_structural_finite_information_propagation
        () (fun _ : Unit => True) trivial
          (completeConeContext
            |>.established_cone_exposes_complete_route complete_cone_is_established)
  have clusteringExplanation :=
    testContext
      |>.source_derivation_and_applicable_route_realize_source_structural_corrected_clustering_explanation
        () (fun _ : Unit => True) trivial
          (testContext.established_clustering_exposes_complete_route
            test_route_is_established)
  refine ⟨by decide, by decide, rfl, rfl, rfl,
    complete_cone_and_clustering_route_realizes_nonvacuous_finite_velocity_supported_clustering,
    coneExplanation, clusteringExplanation, ?_⟩
  intro composition
  exact
    testContext.source_sensitive_finite_velocity_clustering_exposes_handoff_derivation
      completeConeContext composition

end Countermodels

end SpectralGapClusteringContext

end PhysicsLogic.Framework
