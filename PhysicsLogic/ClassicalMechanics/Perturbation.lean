import PhysicsLogic.ClassicalMechanics.Integrable

namespace PhysicsLogic.ClassicalMechanics

variable {n : ℕ}

/-- Perturbed Hamiltonian H = H₀ + εH₁ -/
noncomputable def perturbedHamiltonian
  (H₀ : PhaseSpace n → ℝ)
  (H₁ : PhaseSpace n → ℝ)
  (ε : ℝ) : PhaseSpace n → ℝ :=
  fun x => H₀ x + ε * H₁ x

/-- Structure for perturbation theory -/
structure PerturbationTheory (n : ℕ) where
  /-- The underlying integrable system theory -/
  intTheory : IntegrableSystemTheory n
  /-- Canonical perturbation/normal-form Hamiltonian to a chosen order for
      `H = H₀ + εH₁`. -/
  canonicalPerturbationTheory :
    (PhaseSpace n → ℝ) → (PhaseSpace n → ℝ) → ℝ → ℕ → PhaseSpace n → ℝ
  /-- Zeroth order recovers the unperturbed integrable Hamiltonian. -/
  order_zero_matches_unperturbed :
    ∀ (H₀ H₁ : PhaseSpace n → ℝ) (ε : ℝ) (x : PhaseSpace n),
      canonicalPerturbationTheory H₀ H₁ ε 0 x = H₀ x
  /-- First order records the displayed perturbation rather than an arbitrary
      normal-form function. Higher-order truncations may add source-specific
      corrections, but the first nontrivial term must agree with `H₀ + εH₁`. -/
  first_order_matches_perturbed :
    ∀ (H₀ H₁ : PhaseSpace n → ℝ) (ε : ℝ) (x : PhaseSpace n),
      canonicalPerturbationTheory H₀ H₁ ε 1 x = perturbedHamiltonian H₀ H₁ ε x

end PhysicsLogic.ClassicalMechanics
