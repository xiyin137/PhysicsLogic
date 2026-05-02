import PhysicsLogic.Quantum
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Finite Bell/CHSH Library Theorems

This module is the reusable library home for the finite deterministic CHSH
benchmark.  Paper files may cite these theorem names through a
`FaithfulnessLedger`, but the theorem content itself belongs to the
QuantumInformation lane rather than to a benchmark file.
-/

set_option autoImplicit false

namespace PhysicsLogic.QuantumInformation.BellCHSH

open BigOperators
open PhysicsLogic.Quantum

/-- Measurement setting, represented here by a detector angle. -/
abbrev Setting : Type := ℝ

/-- Deterministic two-outcome measurement result. -/
inductive Outcome where
  | plus : Outcome
  | minus : Outcome
  deriving DecidableEq

def Outcome.toReal : Outcome -> ℝ
  | Outcome.plus => 1
  | Outcome.minus => -1

/-- Correlation function for a pair of detector settings. -/
abbrev Correlation := Setting -> Setting -> ℝ

/-- Probability distribution over a finite hidden-variable space. -/
structure HiddenVariableDistribution (Λ : Type*) [Fintype Λ] where
  ρ : Λ -> ℝ
  nonneg : ∀ lam : Λ, ρ lam ≥ 0
  normalized : ∑ lam, ρ lam = 1

/-- Deterministic outcome function for one wing of a Bell experiment. -/
def OutcomeFunction (Λ : Type*) := Setting -> Λ -> Outcome

/-- Local deterministic outcome functions.

Locality is structural: Alice's function sees only Alice's setting and the
hidden variable, and Bob's function sees only Bob's setting and the same hidden
variable. -/
structure LocalOutcomeFunctions (Λ : Type*) where
  A : OutcomeFunction Λ
  B : OutcomeFunction Λ

/-- Finite deterministic local hidden-variable theory. -/
structure LHVT where
  Λ : Type*
  fintype_inst : Fintype Λ
  dist : @HiddenVariableDistribution Λ fintype_inst
  outcomes : LocalOutcomeFunctions Λ

attribute [instance] LHVT.fintype_inst

/-- One-point hidden-variable model witnessing nonemptiness of the finite
framework. -/
def onePointDistribution : HiddenVariableDistribution (Fin 1) :=
  { ρ := fun _ => 1
    nonneg := by
      intro _
      norm_num
    normalized := by
      simp }

def onePointOutcomes : LocalOutcomeFunctions (Fin 1) :=
  { A := fun _ _ => Outcome.plus
    B := fun _ _ => Outcome.plus }

def onePointLHVT : LHVT.{0} :=
  { Λ := Fin 1
    fintype_inst := inferInstance
    dist := onePointDistribution
    outcomes := onePointOutcomes }

/-- Setting-conditioned distribution induced by the finite LHVT.  It ignores
settings by construction. -/
def settingConditionedDistribution (theory : LHVT) :
    Setting -> Setting -> theory.Λ -> ℝ :=
  fun _ _ lam => theory.dist.ρ lam

/-- Measurement independence: the hidden-variable distribution does not depend
on detector settings. -/
structure MeasurementIndependence (theory : LHVT) : Prop where
  setting_distribution_eq : ∀ (a b : Setting) (lam : theory.Λ),
    settingConditionedDistribution theory a b lam = theory.dist.ρ lam

theorem measurement_independence_structural (theory : LHVT) :
    MeasurementIndependence theory := by
  exact ⟨fun _ _ _ => rfl⟩

/-- Correlation predicted by a finite deterministic LHVT:
`E(a,b) = sum_lambda rho(lambda) A(a,lambda) B(b,lambda)`. -/
def lhvt_correlation (theory : LHVT) (a b : Setting) : ℝ :=
  ∑ lam : theory.Λ, theory.dist.ρ lam *
    (theory.outcomes.A a lam).toReal *
    (theory.outcomes.B b lam).toReal

/-- CHSH parameter: `S = E(a,b) + E(a,b') + E(a',b) - E(a',b')`. -/
def chsh_parameter (E : Correlation) (a a' b b' : Setting) : ℝ :=
  E a b + E a b' + E a' b - E a' b'

/-- For any deterministic signs, the pointwise CHSH combination has absolute
value at most `2`. -/
lemma outcome_chsh_bound
    (A_a A_a' B_b B_b' : Outcome) :
    |A_a.toReal * B_b.toReal +
      A_a.toReal * B_b'.toReal +
      A_a'.toReal * B_b.toReal -
      A_a'.toReal * B_b'.toReal| ≤ 2 := by
  cases A_a <;> cases A_a' <;> cases B_b <;> cases B_b'
  all_goals (unfold Outcome.toReal; simp only [abs_le]; constructor <;> linarith)

/-- Finite deterministic CHSH inequality. -/
theorem chsh_inequality (theory : LHVT) (a a' b b' : Setting) :
    |chsh_parameter (lhvt_correlation theory) a a' b b'| ≤ 2 := by
  unfold chsh_parameter lhvt_correlation
  let f := fun (lam : theory.Λ) =>
    (theory.outcomes.A a lam).toReal * (theory.outcomes.B b lam).toReal +
    (theory.outcomes.A a lam).toReal * (theory.outcomes.B b' lam).toReal +
    (theory.outcomes.A a' lam).toReal * (theory.outcomes.B b lam).toReal -
    (theory.outcomes.A a' lam).toReal * (theory.outcomes.B b' lam).toReal
  have h_rewrite :
      (∑ lam, theory.dist.ρ lam * (theory.outcomes.A a lam).toReal *
          (theory.outcomes.B b lam).toReal) +
      (∑ lam, theory.dist.ρ lam * (theory.outcomes.A a lam).toReal *
          (theory.outcomes.B b' lam).toReal) +
      (∑ lam, theory.dist.ρ lam * (theory.outcomes.A a' lam).toReal *
          (theory.outcomes.B b lam).toReal) -
      (∑ lam, theory.dist.ρ lam * (theory.outcomes.A a' lam).toReal *
          (theory.outcomes.B b' lam).toReal) =
      ∑ lam, theory.dist.ρ lam * f lam := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    congr 1
    funext lam
    simp [f]
    ring
  rw [h_rewrite]
  calc
    |∑ lam : theory.Λ, theory.dist.ρ lam * f lam|
        ≤ ∑ lam : theory.Λ, |theory.dist.ρ lam * f lam| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ lam : theory.Λ, theory.dist.ρ lam * |f lam| := by
      congr 1
      funext lam
      rw [abs_mul, abs_of_nonneg (theory.dist.nonneg lam)]
    _ ≤ ∑ lam : theory.Λ, theory.dist.ρ lam * 2 := by
      apply Finset.sum_le_sum
      intro lam _
      apply mul_le_mul_of_nonneg_left _ (theory.dist.nonneg lam)
      exact outcome_chsh_bound _ _ _ _
    _ = 2 * ∑ lam : theory.Λ, theory.dist.ρ lam := by
      rw [← Finset.sum_mul]
      ring
    _ = 2 * 1 := by rw [theory.dist.normalized]
    _ = 2 := by norm_num

/-- Singlet-state coplanar spin correlation used by the finite CHSH benchmark:
`E(a,b) = -cos(a-b)`. -/
noncomputable def quantum_correlation_singlet (a b : ℝ) : ℝ :=
  -Real.cos (a - b)

theorem quantum_correlation_bounded (a b : ℝ) :
    -1 ≤ quantum_correlation_singlet a b ∧
      quantum_correlation_singlet a b ≤ 1 := by
  constructor
  · simp [quantum_correlation_singlet]
    have h := Real.cos_le_one (a - b)
    linarith
  · simp [quantum_correlation_singlet]
    have h := Real.neg_one_le_cos (a - b)
    linarith

/-- Optimal singlet CHSH value for the standard coplanar settings. -/
theorem quantum_chsh_equals :
    chsh_parameter quantum_correlation_singlet
      (0 : ℝ) (-Real.pi / 2) (3 * Real.pi / 4) (-3 * Real.pi / 4) =
        2 * Real.sqrt 2 := by
  have cos_3pi4 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
  have cos_5pi4 : Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_four]
  have E1 :
      quantum_correlation_singlet 0 (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    unfold quantum_correlation_singlet
    rw [show (0 : ℝ) - 3 * Real.pi / 4 = -(3 * Real.pi / 4) by ring,
      Real.cos_neg, cos_3pi4]
    ring
  have E2 :
      quantum_correlation_singlet 0 (-3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    unfold quantum_correlation_singlet
    rw [show (0 : ℝ) - -3 * Real.pi / 4 = 3 * Real.pi / 4 by ring,
      cos_3pi4]
    ring
  have E3 :
      quantum_correlation_singlet (-Real.pi / 2) (3 * Real.pi / 4) =
        Real.sqrt 2 / 2 := by
    unfold quantum_correlation_singlet
    rw [show -Real.pi / 2 - 3 * Real.pi / 4 = -(5 * Real.pi / 4) by ring,
      Real.cos_neg, cos_5pi4]
    ring
  have E4 :
      quantum_correlation_singlet (-Real.pi / 2) (-3 * Real.pi / 4) =
        -(Real.sqrt 2 / 2) := by
    unfold quantum_correlation_singlet
    rw [show -Real.pi / 2 - -3 * Real.pi / 4 = Real.pi / 4 by ring,
      Real.cos_pi_div_four]
  unfold chsh_parameter
  rw [E1, E2, E3, E4]
  ring

/-- The optimal singlet CHSH value exceeds the finite-LHVT bound. -/
theorem quantum_chsh_greater :
    chsh_parameter quantum_correlation_singlet
      (0 : ℝ) (-Real.pi / 2) (3 * Real.pi / 4) (-3 * Real.pi / 4) > 2 := by
  rw [quantum_chsh_equals]
  have : Real.sqrt 2 > 1 := by
    have h1 : (1 : ℝ) < 2 := by norm_num
    have h2 : (0 : ℝ) ≤ 1 := by norm_num
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt h2 h1
  linarith

/-- Finite Bell/CHSH no-go theorem: no finite deterministic LHVT reproduces
the singlet correlation for all detector settings. -/
theorem bell_theorem :
    ¬∃ theory : LHVT,
      ∀ (a b : Setting),
        lhvt_correlation theory a b = quantum_correlation_singlet a b := by
  intro ⟨theory, h_match⟩
  have h_bound :=
    chsh_inequality theory
      (0 : ℝ) (-Real.pi / 2) (3 * Real.pi / 4) (-3 * Real.pi / 4)
  have h_eq : lhvt_correlation theory = quantum_correlation_singlet :=
    funext fun a => funext fun b => h_match a b
  rw [h_eq] at h_bound
  linarith [quantum_chsh_greater,
    le_abs_self (chsh_parameter quantum_correlation_singlet
      (0 : ℝ) (-Real.pi / 2) (3 * Real.pi / 4) (-3 * Real.pi / 4))]

/-- The singlet state as a density operator. -/
noncomputable def singlet_density (basis : QubitBasis)
    (bell : BellState basis qubitTensorProduct)
    (trace : PureDensityTrace (singlet basis bell)) :
    DensityOperator QubitPair :=
  pureToDensity (singlet basis bell) trace

/-- The coplanar singlet correlation `-cos(a-b)` is the quantum expectation
value for the corresponding tensor-product spin observable, once the quantum
measurement source claim is supplied. -/
def quantum_correlation_is_physical (basis : QubitBasis)
    (bell : BellState basis qubitTensorProduct)
    (paulis : PauliOperators) (a b : ℝ)
    (tensorObs : TensorObservable qubitTensorProduct
      (pauli_direction paulis (Real.pi / 2) a)
      (pauli_direction paulis (Real.pi / 2) b))
    (h_phys : PhysicsLogic.SourceClaimFor
      PhysicsLogic.AssumptionId.quantumSingletPauliCorrelation
      (expectation_value (singlet basis bell) tensorObs.obs = -Real.cos (a - b))) :
    quantum_correlation_singlet a b =
      expectation_value (singlet basis bell) tensorObs.obs := by
  unfold quantum_correlation_singlet
  symm
  exact singlet_pauli_correlation_from_source_claim
    basis bell paulis a b tensorObs h_phys

/-- Bell/CHSH no-go lifted from the abstract singlet correlation function to
the quantum expectation values of spin measurements on a singlet state. -/
theorem quantum_mechanics_violates_local_realism (basis : QubitBasis)
    (bell : BellState basis qubitTensorProduct)
    (paulis : PauliOperators)
    (mkTensorObs : ∀ (a b : ℝ), TensorObservable qubitTensorProduct
      (pauli_direction paulis (Real.pi / 2) a)
      (pauli_direction paulis (Real.pi / 2) b))
    (h_corr : ∀ (a b : ℝ),
      PhysicsLogic.SourceClaimFor PhysicsLogic.AssumptionId.quantumSingletPauliCorrelation
      (expectation_value (singlet basis bell) (mkTensorObs a b).obs = -Real.cos (a - b))) :
    ¬∃ theory : LHVT,
      ∀ (a b : Setting),
        lhvt_correlation theory a b =
          expectation_value (singlet basis bell) (mkTensorObs a b).obs := by
  intro ⟨theory, h_match⟩
  apply bell_theorem
  use theory
  intro a b
  rw [quantum_correlation_is_physical basis bell paulis a b
        (mkTensorObs a b) (h_corr a b)]
  exact h_match a b

end PhysicsLogic.QuantumInformation.BellCHSH
