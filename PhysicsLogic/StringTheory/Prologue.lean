import PhysicsLogic.Units.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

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

/-- The explicit real amplitude satisfies the `O(1/N)` flux-string
suppression predicate. -/
theorem largeNRealFluxAmplitude_suppressed
    (N : ℕ) {c : ProbabilityWeight} (h_c : 0 ≤ c) :
    LargeNFluxStringSuppression N (largeNRealFluxAmplitude N c) := by
  refine ⟨c, h_c, ?_⟩
  simp [largeNRealFluxAmplitude, largeNFluxBound, Complex.normSq_ofReal,
    pow_two]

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

end PhysicsLogic.StringTheory
