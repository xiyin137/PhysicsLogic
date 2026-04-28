import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

namespace PhysicsLogic.QFT.Euclidean

open scoped BigOperators

set_option autoImplicit false

/-- Complex Kronecker delta on finite matrix indices. -/
def deltaFinComplex {N : ℕ} (i j : Fin N) : ℂ :=
  if i = j then 1 else 0

/-- Canonical matrix-coordinate/momentum commutator coefficient. -/
def matrixCanonicalCommutatorCoefficient {N : ℕ}
    (a b c d : Fin N) : ℂ :=
  Complex.I * deltaFinComplex b c * deltaFinComplex a d

/-- The diagonal canonical matrix commutator coefficient is `i`. -/
lemma matrixCanonicalCommutatorCoefficient_same_indices {N : ℕ}
    (a b : Fin N) :
    matrixCanonicalCommutatorCoefficient a b b a = Complex.I := by
  unfold matrixCanonicalCommutatorCoefficient deltaFinComplex
  have hbb : (if b = b then (1 : ℂ) else 0) = 1 := by simp
  have haa : (if a = a then (1 : ℂ) else 0) = 1 := by simp
  rw [hbb, haa]
  ring

/-- A mismatch in either delta factor kills the canonical commutator coefficient. -/
lemma matrixCanonicalCommutatorCoefficient_zero_of_mismatch {N : ℕ}
    {a b c d : Fin N} (hbc : b ≠ c) :
    matrixCanonicalCommutatorCoefficient a b c d = 0 := by
  unfold matrixCanonicalCommutatorCoefficient deltaFinComplex
  have hdelta : (if b = c then (1 : ℂ) else 0) = 0 := by simp [hbc]
  rw [hdelta]
  ring

/-- The inverted harmonic oscillator potential of the `c=1` matrix model. -/
noncomputable def cOneInvertedHarmonicPotential (lambda : ℝ) : ℝ :=
  -((1 / 2 : ℝ) * lambda ^ (2 : ℕ))

/-- The force obtained from the inverted harmonic oscillator potential. -/
noncomputable def cOneInvertedHarmonicForce (lambda : ℝ) : ℝ :=
  lambda

/-- The inverted harmonic potential has derivative `-lambda`. -/
theorem cOneInvertedHarmonicPotential_hasDerivAt (lambda : ℝ) :
    HasDerivAt cOneInvertedHarmonicPotential (-lambda) lambda := by
  unfold cOneInvertedHarmonicPotential
  have hsq : HasDerivAt (fun x : ℝ => x ^ (2 : ℕ)) (2 * lambda) lambda := by
    simpa using (hasDerivAt_pow (2 : ℕ) lambda)
  have hscaled :
      HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ (2 : ℕ))
        ((1 / 2 : ℝ) * (2 * lambda)) lambda :=
    hsq.const_mul (1 / 2 : ℝ)
  have hneg :
      HasDerivAt (fun x : ℝ => -((1 / 2 : ℝ) * x ^ (2 : ℕ)))
        (-((1 / 2 : ℝ) * (2 * lambda))) lambda :=
    hscaled.neg
  convert hneg using 1
  ring

/-- Upper branch of the semiclassical `c=1` Fermi surface. -/
noncomputable def cOneFermiPPlus (mu lambda : ℝ) : ℝ :=
  Real.sqrt (lambda ^ (2 : ℕ) - 2 * mu)

/-- Lower branch of the semiclassical `c=1` Fermi surface. -/
noncomputable def cOneFermiPMinus (mu lambda : ℝ) : ℝ :=
  -Real.sqrt (lambda ^ (2 : ℕ) - 2 * mu)

/-- Density from the distance between the two Fermi-surface branches. -/
noncomputable def cOneFermiDensity (mu lambda : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (cOneFermiPPlus mu lambda - cOneFermiPMinus mu lambda)

/-- Ground-state density written in the usual single-square-root form. -/
noncomputable def cOneGroundDensity (mu lambda : ℝ) : ℝ :=
  (1 / Real.pi) * Real.sqrt (lambda ^ (2 : ℕ) - 2 * mu)

/-- The branch-difference density equals the standard `c=1` ground density. -/
theorem cOneFermiDensity_eq_groundDensity (mu lambda : ℝ) :
    cOneFermiDensity mu lambda = cOneGroundDensity mu lambda := by
  unfold cOneFermiDensity cOneGroundDensity cOneFermiPPlus cOneFermiPMinus
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Collective-field coordinate map `lambda = sqrt(2 mu) cosh tau`. -/
noncomputable def collectiveLambdaOfTau (mu tau : ℝ) : ℝ :=
  Real.sqrt (2 * mu) * Real.cosh tau

/-- Born-level collective-field `1 -> 2` amplitude with energy conservation built in. -/
noncomputable def collectiveBornOneToTwoAmplitude
    (mu omega1 omega2 : ℝ) : ℂ :=
  Complex.I * ((((omega1 + omega2) * omega1 * omega2) / mu) : ℂ)

/-- The tree-level `1 -> 2` collective-field amplitude is symmetric in the two outgoing legs. -/
theorem collectiveBornOneToTwoAmplitude_symm
    (mu omega1 omega2 : ℝ) :
    collectiveBornOneToTwoAmplitude mu omega1 omega2 =
      collectiveBornOneToTwoAmplitude mu omega2 omega1 := by
  unfold collectiveBornOneToTwoAmplitude
  ring

/-- Long-string renormalized energy after subtracting the linear cutoff counterterm. -/
noncomputable def longStringRenormalizedEnergy
    (cutoffL bareEnergy : ℝ) : ℝ :=
  bareEnergy - (cutoffL - 1) / Real.pi

/-- Adding back the long-string counterterm recovers the bare energy. -/
theorem longStringRenormalizedEnergy_add_counterterm
    (cutoffL bareEnergy : ℝ) :
    longStringRenormalizedEnergy cutoffL bareEnergy +
      (cutoffL - 1) / Real.pi = bareEnergy := by
  unfold longStringRenormalizedEnergy
  ring

end PhysicsLogic.QFT.Euclidean
