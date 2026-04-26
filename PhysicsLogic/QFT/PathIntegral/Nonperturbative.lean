import PhysicsLogic.Assumptions
import PhysicsLogic.QFT.PathIntegral.PathIntegrals
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic

namespace PhysicsLogic.QFT.PathIntegral

set_option autoImplicit false

open scoped BigOperators

/-- Regulator-removal statement: discretized approximants converge to a continuum amplitude. -/
def DiscretizedPathIntegralConverges
    (approx : ℕ → ComplexAmplitude) (continuum : ComplexAmplitude) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ N0 : ℕ, ∀ N : ℕ, N ≥ N0 → ‖approx N - continuum‖ < ε

/-- Canonical discretized phase-space path-integral interface for Appendix B:
finite-step approximants, continuum amplitude, and Gaussian momentum
integration to the Lagrangian form. -/
structure DiscretizedPhaseSpacePathIntegral where
  approximant : ℕ → ComplexAmplitude
  lagrangianApproximant : ℕ → ComplexAmplitude
  continuumAmplitude : ComplexAmplitude
  /-- Gaussian momentum integration relates each phase-space approximant to its
      Lagrangian-form approximant. -/
  gaussianMomentumIntegration : ∀ N, approximant N = lagrangianApproximant N

/-- Package for discretized phase-space path integral with continuum limit. -/
def DiscretizedPhaseSpacePathIntegralPackage
    (data : DiscretizedPhaseSpacePathIntegral) : Prop :=
  DiscretizedPathIntegralConverges data.approximant data.continuumAmplitude ∧
  ∀ N, data.approximant N = data.lagrangianApproximant N

/-- Assumption-discharge definition for continuum limit for a discretized path-integral family. -/
def discretized_path_integral_continuum_limit_via_assumption
    (approx : ℕ → ComplexAmplitude) (continuum : ComplexAmplitude)
    (h_phys : PhysicsAssumption
      AssumptionId.pathIntegralDiscretizedContinuumLimit
      (DiscretizedPathIntegralConverges approx continuum)) :
    DiscretizedPathIntegralConverges approx continuum := by
  exact h_phys.proof

/-- Build the discretized phase-space package from the continuum-limit
assumption plus Gaussian momentum-integration bookkeeping. -/
theorem discretized_phase_space_path_integral_package
    (data : DiscretizedPhaseSpacePathIntegral)
    (h_phys : PhysicsAssumption
      AssumptionId.pathIntegralDiscretizedContinuumLimit
      (DiscretizedPathIntegralConverges data.approximant data.continuumAmplitude))
    (h_gauss : ∀ N, data.approximant N = data.lagrangianApproximant N) :
    DiscretizedPhaseSpacePathIntegralPackage data := by
  exact ⟨discretized_path_integral_continuum_limit_via_assumption data.approximant data.continuumAmplitude h_phys,
    h_gauss⟩

/-- Leading instanton-sector amplitude: one-loop prefactor times semiclassical exponential. -/
def InstantonSemiclassicalWeight
    (euclideanActionValue hbar : ActionScale)
    (oneLoopPrefactor amplitude : ComplexAmplitude) : Prop :=
  hbar ≠ 0 ∧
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
  /-- Weight assigned to each normalized zero-mode collective coordinate. -/
  collectiveCoordinateWeight : Fin zeroModeCount → ComplexAmplitude
  /-- Total collective-coordinate measure contribution. -/
  collectiveCoordinateMeasure : ComplexAmplitude
  /-- The collective-coordinate contribution is the explicit zero-mode sum. -/
  collectiveCoordinateMeasureIncluded :
    collectiveCoordinateMeasure = ∑ i : Fin zeroModeCount, collectiveCoordinateWeight i

/-- Instanton-saddle consistency package. -/
def InstantonSaddlePackage (data : InstantonSaddleData) : Prop :=
  data.euclideanActionFunctional.eval data.saddleConfiguration > 0 ∧
  data.collectiveCoordinateMeasure =
    ∑ i : Fin data.zeroModeCount, data.collectiveCoordinateWeight i ∧
  InstantonSemiclassicalWeight
    (data.euclideanActionFunctional.eval data.saddleConfiguration)
    data.hbar data.oneLoopPrefactor data.amplitude

/-- Assumption-discharge definition for leading instanton semiclassical weighting relation. -/
def instanton_semiclassical_weight_via_assumption
    (euclideanActionValue hbar : ActionScale)
    (oneLoopPrefactor amplitude : ComplexAmplitude)
    (h_phys : PhysicsAssumption
      AssumptionId.pathIntegralInstantonSemiclassicalWeight
      (InstantonSemiclassicalWeight euclideanActionValue hbar oneLoopPrefactor amplitude)) :
    InstantonSemiclassicalWeight euclideanActionValue hbar oneLoopPrefactor amplitude := by
  exact h_phys.proof

/-- Build the instanton-saddle package from semiclassical weighting plus
explicit positivity/zero-mode-measure assumptions. -/
theorem instanton_saddle_package
    (data : InstantonSaddleData)
    (h_phys : PhysicsAssumption
      AssumptionId.pathIntegralInstantonSemiclassicalWeight
      (InstantonSemiclassicalWeight
        (data.euclideanActionFunctional.eval data.saddleConfiguration)
        data.hbar data.oneLoopPrefactor data.amplitude))
    (h_action : data.euclideanActionFunctional.eval data.saddleConfiguration > 0)
    (h_zero_modes :
      data.collectiveCoordinateMeasure =
        ∑ i : Fin data.zeroModeCount, data.collectiveCoordinateWeight i) :
    InstantonSaddlePackage data := by
  exact ⟨h_action, h_zero_modes,
    instanton_semiclassical_weight_via_assumption
      (data.euclideanActionFunctional.eval data.saddleConfiguration)
      data.hbar data.oneLoopPrefactor data.amplitude h_phys⟩

/-- Sign contribution associated with a Morse index. -/
def MorseParityContribution (morseIndex : ℕ) : ℤ :=
  if morseIndex % 2 = 0 then 1 else -1

/-- Witten-index identification with alternating Morse-index data (finite critical set model). -/
def WittenIndexMorseComplex (wittenIndex : ℤ) (morseIndices : List ℕ) : Prop :=
  wittenIndex =
    morseIndices.foldl (fun acc m => acc + MorseParityContribution m) 0

/-- Q-exact deformation invariance interface for the Witten index, linked to
Morse-complex data. -/
def WittenIndexTopologicalInvariance
    (wittenIndex : ℤ) (morseIndices : List ℕ)
    (indexAlongQExactDeformation : DimensionlessCoupling → ℤ) : Prop :=
  indexAlongQExactDeformation 0 = wittenIndex ∧
  (∀ t, indexAlongQExactDeformation t = wittenIndex) ∧
  WittenIndexMorseComplex wittenIndex morseIndices

/-- Assumption-discharge definition for Witten-index/Morse-complex identification. -/
def witten_index_morse_complex_via_assumption
    (wittenIndex : ℤ) (morseIndices : List ℕ)
    (h_phys : PhysicsAssumption
      AssumptionId.pathIntegralWittenIndexMorseComplex
      (WittenIndexMorseComplex wittenIndex morseIndices)) :
    WittenIndexMorseComplex wittenIndex morseIndices := by
  exact h_phys.proof

/-- Build the Witten-index topological-invariance interface from
Witten-index/Morse-complex assumptions and Q-exact deformation tagging. -/
theorem witten_index_topological_invariance
    (wittenIndex : ℤ) (morseIndices : List ℕ)
    (indexAlongQExactDeformation : DimensionlessCoupling → ℤ)
    (h_phys : PhysicsAssumption
      AssumptionId.pathIntegralWittenIndexMorseComplex
      (WittenIndexMorseComplex wittenIndex morseIndices))
    (h_initial : indexAlongQExactDeformation 0 = wittenIndex)
    (h_q_exact : ∀ t, indexAlongQExactDeformation t = wittenIndex) :
    WittenIndexTopologicalInvariance
      wittenIndex morseIndices indexAlongQExactDeformation := by
  exact ⟨h_initial, h_q_exact, witten_index_morse_complex_via_assumption wittenIndex morseIndices h_phys⟩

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

/-- Thimble decomposition statement for a given path-integral amplitude. -/
def LefschetzThimbleExpansion
    (amplitude : ComplexAmplitude) (sectors : List LefschetzSector) : Prop :=
  amplitude = LefschetzThimbleSum sectors

/-- Lefschetz-thimble decomposition interface with explicit integer
intersection-number bookkeeping. -/
def LefschetzThimbleDecomposition
    (amplitude : ComplexAmplitude) (sectors : List LefschetzSector) : Prop :=
  LefschetzThimbleExpansion amplitude sectors ∧
  ∀ sector ∈ sectors, sector.coefficient ≠ 0

/-- Sokal-Watson-style factorial remainder bound for a perturbative expansion. -/
def SokalWatsonRemainderBound
    (f : DimensionlessCoupling → ComplexAmplitude)
    (coeff : ℕ → ComplexAmplitude) (A σ : ScalingDimension) : Prop :=
  ∀ (N : ℕ) (g : DimensionlessCoupling), 0 < g →
    ‖f g - (∑ n ∈ Finset.range (N + 1), coeff n * (g : ℂ) ^ n)‖ ≤
      A * (Nat.factorial N : ℝ) * (σ * g) ^ N

/-- Borel-summability interface: factorial remainder control + equality with Borel reconstruction. -/
def BorelSokalWatsonCriterion
    (f borelResummed : DimensionlessCoupling → ComplexAmplitude)
    (coeff : ℕ → ComplexAmplitude) (A σ : ScalingDimension) : Prop :=
  SokalWatsonRemainderBound f coeff A σ ∧
  ∀ g : DimensionlessCoupling, 0 < g → f g = borelResummed g

/-- Borel-resummation data with explicit saddle bookkeeping. -/
structure BorelResummationData where
  asymptoticSeries : DimensionlessCoupling → ComplexAmplitude
  borelResummed : DimensionlessCoupling → ComplexAmplitude
  coefficients : ℕ → ComplexAmplitude
  remainderBoundA : ScalingDimension
  remainderScaleSigma : ScalingDimension
  additionalSaddlesAmplitude : ComplexAmplitude
  thimbleSectors : List LefschetzSector

/-- Package for Borel reconstruction plus remainder control. -/
def BorelResummationPackage (data : BorelResummationData) : Prop :=
  data.remainderBoundA > 0 ∧
  data.remainderScaleSigma > 0 ∧
  LefschetzThimbleExpansion data.additionalSaddlesAmplitude data.thimbleSectors ∧
  BorelSokalWatsonCriterion
    data.asymptoticSeries data.borelResummed
    data.coefficients data.remainderBoundA data.remainderScaleSigma

/-- Assumption-discharge definition for Sokal-Watson/Borel criterion in the current abstraction layer. -/
def borel_sokal_watson_criterion_via_assumption
    (f borelResummed : DimensionlessCoupling → ComplexAmplitude)
    (coeff : ℕ → ComplexAmplitude) (A σ : ScalingDimension)
    (h_phys : PhysicsAssumption
      AssumptionId.pathIntegralBorelSokalWatsonCriterion
      (BorelSokalWatsonCriterion f borelResummed coeff A σ)) :
    BorelSokalWatsonCriterion f borelResummed coeff A σ := by
  exact h_phys.proof

/-- Build the Borel-resummation package from the Sokal-Watson criterion and
explicit positivity/saddle-bookkeeping constraints. -/
theorem borel_resummation_package
    (data : BorelResummationData)
    (h_phys : PhysicsAssumption
      AssumptionId.pathIntegralBorelSokalWatsonCriterion
      (BorelSokalWatsonCriterion
        data.asymptoticSeries data.borelResummed
        data.coefficients data.remainderBoundA data.remainderScaleSigma))
    (h_A : data.remainderBoundA > 0)
    (h_sigma : data.remainderScaleSigma > 0)
    (h_thimble : LefschetzThimbleExpansion data.additionalSaddlesAmplitude data.thimbleSectors) :
    BorelResummationPackage data := by
  exact ⟨h_A, h_sigma, h_thimble,
    borel_sokal_watson_criterion_via_assumption
      data.asymptoticSeries data.borelResummed
      data.coefficients data.remainderBoundA data.remainderScaleSigma h_phys⟩

/-- Assumption-discharge definition for Lefschetz-thimble decomposition relation. -/
def lefschetz_thimble_expansion_via_assumption
    (amplitude : ComplexAmplitude) (sectors : List LefschetzSector)
    (h_phys : PhysicsAssumption
      AssumptionId.pathIntegralLefschetzThimbleExpansion
      (LefschetzThimbleExpansion amplitude sectors)) :
    LefschetzThimbleExpansion amplitude sectors := by
  exact h_phys.proof

/-- Build the Lefschetz-thimble decomposition interface from the assumed
thimble expansion relation. -/
theorem lefschetz_thimble_decomposition
    (amplitude : ComplexAmplitude) (sectors : List LefschetzSector)
    (h_phys : PhysicsAssumption
      AssumptionId.pathIntegralLefschetzThimbleExpansion
      (LefschetzThimbleExpansion amplitude sectors))
    (h_nonzero : ∀ sector ∈ sectors, sector.coefficient ≠ 0) :
    LefschetzThimbleDecomposition amplitude sectors := by
  exact ⟨lefschetz_thimble_expansion_via_assumption amplitude sectors h_phys, h_nonzero⟩

end PhysicsLogic.QFT.PathIntegral
