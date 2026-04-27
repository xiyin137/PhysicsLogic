import PhysicsLogic.StringTheory.SourceClaims
import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic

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

/-- Large-N weak-coupling proxy for flux-string splitting/joining amplitudes. -/
def LargeNFluxStringSuppression
    (N : ℕ) (splittingAmplitude : ComplexAmplitude) : Prop :=
  ∃ c : ProbabilityWeight, 0 ≤ c ∧
    Complex.normSq splittingAmplitude ≤ (c / (N + 1 : ℝ)) ^ (2 : ℕ)

/-- Section-01 canonical large-`N` flux-string interaction interface:
both splitting and joining channels are `O(1/N)`-suppressed. -/
def LargeNYangMillsStringLimit
    (N : ℕ) (splittingAmplitude joiningAmplitude : ComplexAmplitude) : Prop :=
  LargeNFluxStringSuppression N splittingAmplitude ∧
    LargeNFluxStringSuppression N joiningAmplitude

/-- Prologue-level Weinberg-Witten incompatibility source-claim discharge. -/
def weinberg_witten_no_local_stress_tensor_via_source_claim
    (hasLocalStressTensor hasMasslessSpinTwo : Prop)
    (h_source : StringSourceClaim
      AssumptionId.stringPrologueWeinbergWittenNoLocalStressTensor
      (WeinbergWittenCompatibility hasLocalStressTensor hasMasslessSpinTwo)) :
    WeinbergWittenCompatibility hasLocalStressTensor hasMasslessSpinTwo :=
  h_source.discharge

/-- Large-N Yang-Mills flux strings are modeled as weakly interacting strings. -/
def largeN_ym_weakly_coupled_flux_strings_via_source_claim
    (N : ℕ)
    (splittingAmplitude : ComplexAmplitude)
    (h_source : StringSourceClaim
      AssumptionId.stringPrologueLargeNYmWeaklyCoupledFluxStrings
      (LargeNFluxStringSuppression N splittingAmplitude)) :
    LargeNFluxStringSuppression N splittingAmplitude :=
  h_source.discharge

/-- Section-01 canonical large-`N` flux-string package from separate
splitting/joining suppression assumptions. -/
theorem largeN_yang_mills_string_limit
    (N : ℕ)
    (splittingAmplitude joiningAmplitude : ComplexAmplitude)
    (h_split : StringSourceClaim
      AssumptionId.stringPrologueLargeNYmWeaklyCoupledFluxStrings
      (LargeNFluxStringSuppression N splittingAmplitude))
    (h_join : StringSourceClaim
      AssumptionId.stringPrologueLargeNYmWeaklyCoupledFluxStrings
      (LargeNFluxStringSuppression N joiningAmplitude)) :
    LargeNYangMillsStringLimit N splittingAmplitude joiningAmplitude := by
  exact ⟨h_split.discharge, h_join.discharge⟩

end PhysicsLogic.StringTheory
