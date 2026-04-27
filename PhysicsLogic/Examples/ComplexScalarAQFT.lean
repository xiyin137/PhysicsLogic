import PhysicsLogic.QFT.AQFT
import Mathlib.Tactic

/-!
# Complex Scalar AQFT Example

This file builds a concrete Haag-Kastler example whose local algebra in every
region is the commutative C*-algebra `ℂ`.  It is deliberately small and honest:
it is not a free Klein-Gordon net, but it does instantiate the AQFT interfaces
with actual Mathlib algebra, derived locality, a normalized positive state, and
a closed zero-momentum spectrum.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.ComplexScalarAQFT

open PhysicsLogic.QFT.AQFT

noncomputable section

/-- Positivity of the canonical state on the complex C*-algebra. -/
theorem complex_star_mul_self_re_nonnegative (z : ℂ) :
    0 ≤ (star z * z).re := by
  rw [Complex.star_def]
  rw [← Complex.normSq_eq_conj_mul_self]
  exact Complex.normSq_nonneg z

/-- Constant local net with algebra `ℂ` in every spacetime region and identity
inclusions for every region containment. -/
def complexScalarAlgebraNet (d : ℕ) : AlgebraNet d where
  Algebra := fun _ => ℂ
  inclusion := fun {_ _} _ => StarAlgHom.id ℂ ℂ
  inclusion_trans := by
    intro O₁ O₂ O₃ h₁₂ h₂₃ A
    rfl

/-- Locality for the constant complex net is commutativity of complex
multiplication after both observables are included into a common region. -/
theorem complexScalarNet_locality
    (d : ℕ) {O₁ O₂ O : Set (SpaceTimePointD d)}
    (A : (complexScalarAlgebraNet d).Algebra O₁)
    (B : (complexScalarAlgebraNet d).Algebra O₂)
    (h₁ : O₁ ⊆ O) (h₂ : O₂ ⊆ O) :
    (complexScalarAlgebraNet d).inclusion h₁ A *
        (complexScalarAlgebraNet d).inclusion h₂ B =
      (complexScalarAlgebraNet d).inclusion h₂ B *
        (complexScalarAlgebraNet d).inclusion h₁ A := by
  dsimp [complexScalarAlgebraNet] at A B ⊢
  exact mul_comm A B

/-- The canonical normalized positive state on each local algebra, evaluation
as the complex number itself. -/
def complexScalarState (d : ℕ) (O : Set (SpaceTimePointD d)) :
    StateOnAlgebra (complexScalarAlgebraNet d) O where
  omega := fun z => z
  normalized := rfl
  positive := by
    intro z
    dsimp [complexScalarAlgebraNet] at z ⊢
    exact complex_star_mul_self_re_nonnegative z
  linear := by
    intro A B c₁ c₂
    rfl

/-- Singleton zero-momentum spectrum. -/
def zeroMomentumSpectrumSet (d : ℕ) : Set (Fin d → ℝ) :=
  {p | p = fun _ => 0}

/-- The singleton zero-momentum spectrum is closed under the sequential
closure condition used by the AQFT interface. -/
theorem zeroMomentumSpectrumSet_closed
    (d : ℕ) [NeZero d]
    (pₙ : ℕ → Fin d → ℝ) (p : Fin d → ℝ)
    (hpₙ : ∀ n, pₙ n ∈ zeroMomentumSpectrumSet d)
    (hconv :
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ μ : Fin d,
        |pₙ n μ - p μ| < ε) :
    p ∈ zeroMomentumSpectrumSet d := by
  funext μ
  by_contra hne
  have habs_pos : 0 < |p μ| := abs_pos.mpr hne
  rcases hconv (|p μ| / 2) (half_pos habs_pos) with ⟨N, hN⟩
  have hpN : pₙ N μ = 0 := by
    have h := hpₙ N
    rw [h]
  have hlt : |pₙ N μ - p μ| < |p μ| / 2 := hN N (le_refl N) μ
  rw [hpN, zero_sub, abs_neg] at hlt
  linarith

/-- AQFT spectrum condition for the concrete zero-momentum spectrum. -/
def zeroMomentumSpectrum (d : ℕ) [NeZero d] : SpectrumConditionD d where
  spectrum := zeroMomentumSpectrumSet d
  vacuum_in_spectrum := rfl
  positive_energy := by
    intro p hp
    rw [hp]
  in_forward_cone := by
    intro p hp
    rw [hp]
    simp
  spectrum_closed := zeroMomentumSpectrumSet_closed d

/-- Vacuum existence and uniqueness for the one-state zero-momentum sector. -/
def complexScalarVacuum (d : ℕ) [NeZero d] : VacuumExistence d where
  spectrumCondition := zeroMomentumSpectrum d
  VacuumState := PUnit
  vacuumMomentum := fun _ _ => 0
  vacuum_exists := by
    exact ⟨PUnit.unit, rfl⟩
  vacuum_in_spectrum := by
    intro Ω
    rfl
  vacuum_unique := by
    intro Ω₁ Ω₂ _h₁ _h₂
    cases Ω₁
    cases Ω₂
    rfl

/-- Poincare covariance for the constant complex net: every transformed region
has the same local algebra `ℂ`, and the covariance map is the identity
*-homomorphism. -/
def complexScalarCovariance (d : ℕ) [NeZero d]
    (O : Set (SpaceTimePointD d)) (_g : PoincareTransformGen d) :
    PoincareCovarianceData (complexScalarAlgebraNet d) O _g where
  alpha := StarAlgHom.id ℂ ℂ
  isometric := by
    intro A
    rfl

/-- Concrete Haag-Kastler AQFT instance for the constant complex scalar net. -/
def complexScalarHaagKastlerQFT (d : ℕ) [NeZero d] : HaagKastlerQFT d where
  net := complexScalarAlgebraNet d
  isotony := by
    refine ⟨?_⟩
    intro O₁ O₂ O₃ h₁₂ h₂₃
    ext A
    rfl
  locality := by
    refine ⟨?_⟩
    intro O₁ O₂ _hsp A B O h₁ h₂
    exact complexScalarNet_locality d A B h₁ h₂
  covariance := complexScalarCovariance d
  vacuum := complexScalarVacuum d

end

end PhysicsLogic.Examples.ComplexScalarAQFT
