import PhysicsLogic.Units.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-- Minimal asymptotic scattering interface used in the prologue layer. -/
structure AsymptoticScatteringData where
  InState : Type
  OutState : Type
  amplitude : InState → OutState → ComplexAmplitude

/-- Section-01 canonical interface:
separates asymptotically flat S-matrix observables from AdS/CFT-style boundary observables. -/
structure AsymptoticObservableFramework where
  FlatInState : Type
  FlatOutState : Type
  sMatrixAmplitude : FlatInState → FlatOutState → ComplexAmplitude
  BoundarySource : Type
  BoundaryObservable : Type
  boundaryGeneratingFunctional : BoundarySource → BoundaryObservable → ComplexAmplitude

/-- Abstract Weinberg-Witten compatibility statement used by this layer. -/
def WeinbergWittenCompatibility
    (hasLocalStressTensor hasMasslessSpinTwo : Prop) : Prop :=
  ¬ (hasLocalStressTensor ∧ hasMasslessSpinTwo)

/-- Real coefficient for an explicit large-`N` flux-string interaction
amplitude with `1/(N+1)` suppression.  The `+1` keeps the prologue interface
total at `N=0`; physical large-rank applications use positive `N`. -/
noncomputable def largeNFluxCoefficient
    (N : ℕ) (c : ProbabilityWeight) : ℝ :=
  c / (N + 1 : ℝ)

/-- Norm-square target bound for the explicit large-`N` coefficient. -/
noncomputable def largeNFluxBound (N : ℕ) (c : ProbabilityWeight) : ℝ :=
  (largeNFluxCoefficient N c) ^ (2 : ℕ)

/-- Large-N weak-coupling proxy for flux-string splitting/joining amplitudes. -/
def LargeNFluxStringSuppression
    (N : ℕ) (splittingAmplitude : ComplexAmplitude) : Prop :=
  ∃ c : ProbabilityWeight, 0 ≤ c ∧
    Complex.normSq splittingAmplitude ≤ largeNFluxBound N c

/-- Section-01 canonical large-`N` flux-string interaction interface:
both splitting and joining channels are `O(1/N)`-suppressed. -/
def LargeNYangMillsStringLimit
    (N : ℕ) (splittingAmplitude joiningAmplitude : ComplexAmplitude) : Prop :=
  LargeNFluxStringSuppression N splittingAmplitude ∧
    LargeNFluxStringSuppression N joiningAmplitude

/-- Explicit real large-`N` flux-string amplitude with coefficient `c`. -/
noncomputable def largeNRealFluxAmplitude
    (N : ℕ) (c : ProbabilityWeight) : ComplexAmplitude :=
  (largeNFluxCoefficient N c : ℂ)

/-- The explicit real amplitude has exactly the large-`N` norm-square bound. -/
theorem largeNRealFluxAmplitude_normSq
    (N : ℕ) (c : ProbabilityWeight) :
    Complex.normSq (largeNRealFluxAmplitude N c) = largeNFluxBound N c := by
  simp [largeNRealFluxAmplitude, largeNFluxBound, Complex.normSq_ofReal,
    pow_two]

/-- The explicit real amplitude satisfies the `O(1/N)` flux-string
suppression predicate. -/
theorem largeNRealFluxAmplitude_suppressed
    (N : ℕ) {c : ProbabilityWeight} (h_c : 0 ≤ c) :
    LargeNFluxStringSuppression N (largeNRealFluxAmplitude N c) := by
  refine ⟨c, h_c, ?_⟩
  rw [largeNRealFluxAmplitude_normSq]

/-- For nonnegative coefficient, the `1/(N+1)^2` bound decreases as the rank
increases. -/
theorem largeNFluxBound_antitone
    {N M : ℕ} (hNM : N ≤ M) {c : ProbabilityWeight} (h_c : 0 ≤ c) :
    largeNFluxBound M c ≤ largeNFluxBound N c := by
  have h_den : (N + 1 : ℝ) ≤ (M + 1 : ℝ) := by
    exact_mod_cast Nat.succ_le_succ hNM
  have h_pos_N : 0 < (N + 1 : ℝ) := by positivity
  have h_frac : largeNFluxCoefficient M c ≤ largeNFluxCoefficient N c := by
    unfold largeNFluxCoefficient
    exact div_le_div_of_nonneg_left h_c h_pos_N h_den
  have h_nonneg_M : 0 ≤ largeNFluxCoefficient M c := by
    unfold largeNFluxCoefficient
    positivity
  have h_sq := mul_self_le_mul_self h_nonneg_M h_frac
  simpa [largeNFluxBound, pow_two] using h_sq

/-- Suppression at a larger rank implies the weaker suppression bound at any
smaller rank. -/
theorem largeNFluxStringSuppression_weaken_rank
    {N M : ℕ} (hNM : N ≤ M) (amplitude : ComplexAmplitude)
    (h_supp : LargeNFluxStringSuppression M amplitude) :
    LargeNFluxStringSuppression N amplitude := by
  rcases h_supp with ⟨c, h_c, h_bound⟩
  exact ⟨c, h_c, le_trans h_bound (largeNFluxBound_antitone hNM h_c)⟩

/-- A pair of explicit real `1/(N+1)` amplitudes gives a large-`N` string
limit for splitting and joining channels. -/
theorem largeNYangMillsStringLimit_from_real_amplitudes
    (N : ℕ) {splitCoeff joinCoeff : ProbabilityWeight}
    (h_split : 0 ≤ splitCoeff) (h_join : 0 ≤ joinCoeff) :
    LargeNYangMillsStringLimit N
      (largeNRealFluxAmplitude N splitCoeff)
      (largeNRealFluxAmplitude N joinCoeff) :=
  ⟨largeNRealFluxAmplitude_suppressed N h_split,
    largeNRealFluxAmplitude_suppressed N h_join⟩

/-- Large-`N` splitting/joining suppression weakens monotonically when read at
a smaller rank. -/
theorem largeNYangMillsStringLimit_weaken_rank
    {N M : ℕ} (hNM : N ≤ M)
    {splittingAmplitude joiningAmplitude : ComplexAmplitude}
    (h_limit :
      LargeNYangMillsStringLimit M splittingAmplitude joiningAmplitude) :
    LargeNYangMillsStringLimit N splittingAmplitude joiningAmplitude :=
  ⟨largeNFluxStringSuppression_weaken_rank hNM splittingAmplitude h_limit.left,
    largeNFluxStringSuppression_weaken_rank hNM joiningAmplitude h_limit.right⟩

end PhysicsLogic.StringTheory
