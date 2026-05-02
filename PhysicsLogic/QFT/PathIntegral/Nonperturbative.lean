import PhysicsLogic.QFT.PathIntegral.PathIntegrals
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic

namespace PhysicsLogic.QFT.PathIntegral

set_option autoImplicit false

open scoped BigOperators

/-- Law-bearing regulator-removal witness: discretized approximants converge
to a continuum amplitude. -/
structure DiscretizedPathIntegralConverges
    (approx : ℕ → ComplexAmplitude) (continuum : ComplexAmplitude) : Prop where
  convergence :
    ∀ ε : ℝ, ε > 0 → ∃ N0 : ℕ, ∀ N : ℕ, N ≥ N0 →
      ‖approx N - continuum‖ < ε

/-- Canonical discretized phase-space path-integral interface for Appendix B:
finite-step approximants, continuum amplitude, and Gaussian momentum
integration to the Lagrangian form. -/
structure DiscretizedPhaseSpacePathIntegral where
  approximant : ℕ → ComplexAmplitude
  lagrangianApproximant : ℕ → ComplexAmplitude
  continuumAmplitude : ComplexAmplitude
  /-- The finite-step amplitudes converge to the continuum amplitude as the
      regulator is removed. -/
  continuumLimit : DiscretizedPathIntegralConverges approximant continuumAmplitude
  /-- Gaussian momentum integration relates each phase-space approximant to its
      Lagrangian-form approximant. -/
  gaussianMomentumIntegration : ∀ N, approximant N = lagrangianApproximant N

/-- Law-bearing leading instanton-sector amplitude: one-loop prefactor times
the semiclassical exponential. -/
structure InstantonSemiclassicalWeight
    (euclideanActionValue hbar : ActionScale)
    (oneLoopPrefactor amplitude : ComplexAmplitude) : Prop where
  hbar_nonzero : hbar ≠ 0
  amplitude_eq_semiclassical_weight :
    amplitude = oneLoopPrefactor * Complex.exp (-(euclideanActionValue / hbar : ℂ))

/-- Euclidean instanton-saddle data with one-loop weight and zero-mode
collective-coordinate bookkeeping. -/
structure InstantonSaddleData where
  FieldConfiguration : Type
  saddleConfiguration : FieldConfiguration
  euclideanActionFunctional : ActionFunctional FieldConfiguration
  hbar : ActionScale
  oneLoopPrefactor : ComplexAmplitude
  amplitude : ComplexAmplitude
  zeroModeCount : ℕ
  /-- Instanton saddle has positive Euclidean action, giving exponential suppression. -/
  euclideanActionPositive : euclideanActionFunctional.eval saddleConfiguration > 0
  /-- The saddle amplitude is the one-loop prefactor times the semiclassical weight. -/
  semiclassicalWeight :
    InstantonSemiclassicalWeight
      (euclideanActionFunctional.eval saddleConfiguration) hbar oneLoopPrefactor amplitude
  /-- Weight assigned to each normalized zero-mode collective coordinate. -/
  collectiveCoordinateWeight : Fin zeroModeCount → ComplexAmplitude
  /-- Total collective-coordinate measure contribution. -/
  collectiveCoordinateMeasure : ComplexAmplitude
  /-- The collective-coordinate contribution is the explicit zero-mode sum. -/
  collectiveCoordinateMeasureIncluded :
    collectiveCoordinateMeasure = ∑ i : Fin zeroModeCount, collectiveCoordinateWeight i

/-- Sign contribution associated with a Morse index. -/
def MorseParityContribution (morseIndex : ℕ) : ℤ :=
  if morseIndex % 2 = 0 then 1 else -1

/-- Witten-index identification with alternating Morse-index data in a finite
critical-set model. -/
structure WittenIndexMorseComplex (wittenIndex : ℤ) (morseIndices : List ℕ) :
    Prop where
  index_eq_alternating_morse_sum :
    wittenIndex =
      morseIndices.foldl (fun acc m => acc + MorseParityContribution m) 0

/-- Q-exact deformation invariance interface for the Witten index, linked to
Morse-complex data. -/
structure WittenIndexTopologicalInvariance
    (wittenIndex : ℤ) (morseIndices : List ℕ)
    (indexAlongQExactDeformation : DimensionlessCoupling → ℤ) : Prop where
  value_at_zero : indexAlongQExactDeformation 0 = wittenIndex
  q_exact_deformation_invariant :
    ∀ t, indexAlongQExactDeformation t = wittenIndex
  morse_complex :
    WittenIndexMorseComplex wittenIndex morseIndices

/-- One Lefschetz-thimble sector contribution label. -/
structure LefschetzSector where
  FieldConfiguration : Type
  saddleConfiguration : FieldConfiguration
  actionFunctional : ComplexActionFunctional FieldConfiguration
  coefficient : ℤ
  fluctuationWeight : ComplexAmplitude

/-- Contribution of a single thimble sector. -/
noncomputable def LefschetzSector.contribution
    (sector : LefschetzSector) : ComplexAmplitude :=
  (sector.coefficient : ℂ) *
    Complex.exp (-(sector.actionFunctional.eval sector.saddleConfiguration)) *
    sector.fluctuationWeight

/-- Sum over finitely many Lefschetz-thimble sectors. -/
noncomputable def LefschetzThimbleSum
    (sectors : List LefschetzSector) : ComplexAmplitude :=
  (sectors.map LefschetzSector.contribution).foldl (· + ·) 0

/-- Law-bearing thimble expansion for a given path-integral amplitude. -/
structure LefschetzThimbleExpansion
    (amplitude : ComplexAmplitude) (sectors : List LefschetzSector) : Prop where
  amplitude_eq_thimble_sum : amplitude = LefschetzThimbleSum sectors

/-- Lefschetz-thimble decomposition interface with explicit integer
intersection-number bookkeeping. -/
structure LefschetzThimbleDecomposition
    (amplitude : ComplexAmplitude) (sectors : List LefschetzSector) : Prop where
  expansion : LefschetzThimbleExpansion amplitude sectors
  nonzero_intersection_coefficients :
    ∀ sector ∈ sectors, sector.coefficient ≠ 0

/-- Law-bearing Sokal-Watson-style factorial remainder control for a perturbative expansion. -/
structure SokalWatsonRemainderControl
    (f : DimensionlessCoupling → ComplexAmplitude)
    (coeff : ℕ → ComplexAmplitude) (A σ : ScalingDimension) where
  remainderBound : ∀ (N : ℕ) (g : DimensionlessCoupling), 0 < g →
    ‖f g - (∑ n ∈ Finset.range (N + 1), coeff n * (g : ℂ) ^ n)‖ ≤
      A * (Nat.factorial N : ℝ) * (σ * g) ^ N

/-- Borel-summability interface: factorial remainder control plus Borel reconstruction. -/
structure BorelSokalWatsonCriterion
    (f borelResummed : DimensionlessCoupling → ComplexAmplitude)
    (coeff : ℕ → ComplexAmplitude) (A σ : ScalingDimension) where
  remainderControl : SokalWatsonRemainderControl f coeff A σ
  borelReconstruction : ∀ g : DimensionlessCoupling, 0 < g → f g = borelResummed g

/-- Borel-resummation data with explicit saddle bookkeeping and reconstruction laws. -/
structure BorelResummationData where
  asymptoticSeries : DimensionlessCoupling → ComplexAmplitude
  borelResummed : DimensionlessCoupling → ComplexAmplitude
  coefficients : ℕ → ComplexAmplitude
  remainderBoundA : ScalingDimension
  remainderScaleSigma : ScalingDimension
  additionalSaddlesAmplitude : ComplexAmplitude
  thimbleSectors : List LefschetzSector
  /-- Positive factorial-bound constant in the Sokal-Watson estimate. -/
  remainderBoundA_pos : remainderBoundA > 0
  /-- Positive scale controlling the factorial growth estimate. -/
  remainderScaleSigma_pos : remainderScaleSigma > 0
  /-- Additional non-perturbative saddles are represented by the thimble expansion. -/
  additionalSaddlesExpansion :
    LefschetzThimbleExpansion additionalSaddlesAmplitude thimbleSectors
  /-- The perturbative series is Borel reconstructed under the Sokal-Watson bound. -/
  sokalWatsonCriterion :
    BorelSokalWatsonCriterion
      asymptoticSeries borelResummed coefficients remainderBoundA remainderScaleSigma

end PhysicsLogic.QFT.PathIntegral
