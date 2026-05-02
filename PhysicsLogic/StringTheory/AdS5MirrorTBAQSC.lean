import PhysicsLogic.Units
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.StringTheory

open scoped BigOperators

set_option autoImplicit false

/-- Double-Wick map data relating physical and mirror magnon kinematics, with
`E = i p_tilde` and `p = i E_tilde` in complexified kinematics. -/
structure MirrorDoubleWickData where
  physicalEnergy : DimensionlessEnergy
  physicalMomentum : DimensionlessMomentum
  mirrorEnergy : DimensionlessEnergy
  mirrorMomentum : DimensionlessMomentum
  energy_wick_rotated : (physicalEnergy : ℂ) = Complex.I * (mirrorMomentum : ℂ)
  momentum_wick_rotated : (physicalMomentum : ℂ) = Complex.I * (mirrorEnergy : ℂ)

/-- Mirror-magnon dispersion data from the all-order magnon relation, with
`sinh(E_tilde/2) = sqrt(1+p_tilde^2)/(4 h)`. -/
structure MirrorMagnonDispersionData where
  mirrorMomentum : DimensionlessMomentum
  interpolatingCoupling : DimensionlessCoupling
  mirrorEnergy : DimensionlessEnergy
  interpolatingCoupling_pos : interpolatingCoupling > 0
  mirror_dispersion_eq :
    Real.sinh (mirrorEnergy / 2) =
      Real.sqrt (1 + mirrorMomentum ^ (2 : ℕ)) / (4 * interpolatingCoupling)

/-- One-species TBA data, with
`zeta = beta epsilon + mu + K * log(1 + exp(-zeta))` compressed into an
explicit convolution term. -/
structure OneSpeciesMirrorTBAData where
  inverseTemperature : InverseTemperatureScale
  singleParticleEnergy : Rapidity → ComplexEnergy
  chemicalPotential : ComplexChemicalPotential
  pseudoEnergy : Rapidity → ComplexDimensionless
  convolutionTerm : Rapidity → ComplexDimensionless
  inverseTemperature_pos : inverseTemperature > 0
  tba_equation :
    ∀ u : Rapidity,
      pseudoEnergy u =
        (inverseTemperature.value : ℂ) * singleParticleEnergy u +
          chemicalPotential + convolutionTerm u

/-- Excited-state TBA data with defect rapidities, including the modified TBA
equation and zero condition `1 + exp(-zeta(u_j)) = 0`. -/
structure MirrorExcitedStateTBAData where
  defectCount : ℕ
  shiftedPseudoEnergy : ComplexSpectralParameter → ComplexEnergy
  sourceTerm : ComplexSpectralParameter → ComplexEnergy
  defectShift : ComplexSpectralParameter → ComplexEnergy
  convolutionTerm : ComplexSpectralParameter → ComplexEnergy
  defectSpectralParameter : Fin defectCount → ComplexSpectralParameter
  quantumNumber : Fin defectCount → ℤ
  shifted_tba_equation :
    ∀ u : ComplexSpectralParameter,
      shiftedPseudoEnergy u = sourceTerm u - defectShift u + convolutionTerm u
  defect_quantization :
    ∀ j : Fin defectCount,
      shiftedPseudoEnergy (defectSpectralParameter j) =
        -2 * Real.pi * Complex.I * ((quantumNumber j : ℂ) + (1 / 2 : ℂ))

/-- Generic mirror Bethe-Yang factorization data, with
`exp(i p_A L) = product_B S^{BA}` represented by a factorized scattering
amplitude. -/
structure MirrorBetheYangFactorizationData (Excitation : Type*) where
  mirrorVolume : ScalingDimension
  momentum : Excitation → ComplexDimensionless
  phaseFactor : Excitation → ComplexAmplitude
  factorizedScattering : Excitation → ComplexAmplitude
  mirrorVolume_pos : mirrorVolume > 0
  bethe_yang_factorization :
    ∀ e : Excitation,
      phaseFactor e = Complex.exp (Complex.I * momentum e * (mirrorVolume : ℂ)) ∧
        phaseFactor e = factorizedScattering e

/-- Mirror Bethe-string families appearing in the thermodynamic mirror model. -/
inductive MirrorBetheStringFamilyLabel where
  /-- Level-I bound-state family `bullet_n`. -/
  | levelIBulletParticle
  /-- Elementary level-II `y`-particle family `oplus/ominus`. -/
  | levelIIYParticle
  /-- Mixed level-II/III `n|yw` string family. -/
  | levelIIIIIYwString
  /-- Level-III `n|w` string family. -/
  | levelIIIWString
  deriving DecidableEq, Repr

/-- Mirror Bethe-string classification data, including the branch-cut Zhukovsky
relation and the typed string-family labels from the mirror Bethe-string table. -/
structure MirrorBetheStringData where
  interpolatingCoupling : DimensionlessCoupling
  zhukovsky : ComplexSpectralParameter → ComplexSpectralParameter
  levelIFamily : MirrorBetheStringFamilyLabel
  levelIIYFamily : MirrorBetheStringFamilyLabel
  levelIIIIIYwFamily : MirrorBetheStringFamilyLabel
  levelIIIFamily : MirrorBetheStringFamilyLabel
  interpolatingCoupling_pos : interpolatingCoupling > 0
  zhukovsky_branch_relation :
    ∀ u : ComplexSpectralParameter,
      zhukovsky u + 1 / zhukovsky u = u / (interpolatingCoupling : ℂ)
  levelI_family_eq : levelIFamily = MirrorBetheStringFamilyLabel.levelIBulletParticle
  levelII_y_particle_family_eq : levelIIYFamily = MirrorBetheStringFamilyLabel.levelIIYParticle
  levelII_III_yw_string_family_eq :
    levelIIIIIYwFamily = MirrorBetheStringFamilyLabel.levelIIIIIYwString
  levelIII_family_eq : levelIIIFamily = MirrorBetheStringFamilyLabel.levelIIIWString

/-- Multi-species mirror-TBA data, with
`zeta_A = beta epsilon_A + mu_A + sum_B K_AB * log(1 + exp(-zeta_B))`
compressed into per-species convolution terms. -/
structure MirrorMultiSpeciesTBAData (Species : Type*) where
  inverseTemperature : InverseTemperatureScale
  pseudoEnergy : Species → ComplexSpectralParameter → ComplexDimensionless
  sourceEnergy : Species → ComplexSpectralParameter → ComplexDimensionless
  chemicalPotential : Species → ComplexChemicalPotential
  convolutionTerm : Species → ComplexSpectralParameter → ComplexDimensionless
  inverseTemperature_pos : inverseTemperature > 0
  tba_equations :
    ∀ A : Species, ∀ u : ComplexSpectralParameter,
      pseudoEnergy A u =
        (inverseTemperature.value : ℂ) * sourceEnergy A u +
          chemicalPotential A + convolutionTerm A u

/-- Canonical T-hook index set for the AdS5 mirror `Y`-system:
`{n >= 2, m = 0, ±1} ∪ {n = 1, m ∈ ℤ}`. -/
structure MirrorYSystemTHookIndex (n m : ℤ) : Prop where
  /-- Displayed Y-system T-hook domain law. -/
  in_t_hook : (2 ≤ n ∧ (m = 0 ∨ m = 1 ∨ m = -1)) ∨ n = 1

/-- Canonical Hirota range for the AdS5 mirror `T`-system:
`{n >= 3, m = 0, ±1, ±2} ∪ {0 <= n <= 2, m ∈ ℤ}`. -/
structure MirrorHirotaTHookIndex (n m : ℤ) : Prop where
  /-- Displayed Hirota T-hook domain law. -/
  in_t_hook :
    (3 ≤ n ∧ (m = 0 ∨ m = 1 ∨ m = -1 ∨ m = 2 ∨ m = -2)) ∨
      (0 ≤ n ∧ n ≤ 2)

/-- Y-system/Hirota data on a T-hook-like index set, with Y-system ratio
equations and Hirota bilinear relations on the selected index set. -/
structure MirrorYSystemData where
  y : ℤ → ℤ → ComplexDimensionless
  yShiftPlus : ℤ → ℤ → ComplexDimensionless
  yShiftMinus : ℤ → ℤ → ComplexDimensionless
  t : ℤ → ℤ → ComplexDimensionless
  tShiftPlus : ℤ → ℤ → ComplexDimensionless
  tShiftMinus : ℤ → ℤ → ComplexDimensionless
  y_system :
    ∀ n m : ℤ, MirrorYSystemTHookIndex n m →
      yShiftPlus n m * yShiftMinus n m /
          (y (n + 1) m * y (n - 1) m) =
        ((1 + y n (m + 1)) * (1 + y n (m - 1))) /
          ((1 + y (n + 1) m) * (1 + y (n - 1) m))
  hirota_system :
    ∀ n m : ℤ, MirrorHirotaTHookIndex n m →
      tShiftPlus n m * tShiftMinus n m =
        t (n + 1) m * t (n - 1) m + t n (m + 1) * t n (m - 1)

/-- Finite-volume mirror-energy data for excited states, combining
physical-defect energy with the thermal mirror-bath correction. -/
structure FiniteVolumeMirrorEnergyData where
  boundStateCount : ℕ
  physicalDefectCount : ℕ
  physicalDefectMomentum : Fin physicalDefectCount → ComplexDimensionless
  mirrorDensityContribution : ComplexAmplitude
  totalEnergy : ComplexEnergy
  totalEnergy_eq :
    totalEnergy =
      (∑ j : Fin physicalDefectCount, Complex.I * physicalDefectMomentum j) -
        mirrorDensityContribution

/-- Konishi wrapping-correction data in the mirror-TBA framework, with
`Delta_K = Delta_ASY + Delta_wrap` and the mirror-TBA circumference assignment. -/
structure KonishiWrappingData where
  asymptoticScalingDimension : ScalingDimension
  wrappingCorrection : ScalingDimension
  fullScalingDimension : ScalingDimension
  circumference : ℕ
  circumference_eq : circumference = 4
  fullScalingDimension_eq : fullScalingDimension = asymptoticScalingDimension + wrappingCorrection

private def idx1 : Fin 4 := ⟨0, by decide⟩
private def idx2 : Fin 4 := ⟨1, by decide⟩
private def idx3 : Fin 4 := ⟨2, by decide⟩
private def idx4 : Fin 4 := ⟨3, by decide⟩

/-- `Pmu`-system data for the AdS5xS5 quantum spectral curve, including
antisymmetric `mu`, the quadratic constraint, monodromy relation for `mu`, and
the linear monodromy map for `P`. -/
structure QuantumSpectralCurvePMuData where
  p : Fin 4 → ComplexSpectralParameter → ComplexAmplitude
  pRaised : Fin 4 → ComplexSpectralParameter → ComplexAmplitude
  mu : Fin 4 → Fin 4 → ComplexSpectralParameter → ComplexAmplitude
  pMonodromy : Fin 4 → ComplexSpectralParameter → ComplexAmplitude
  muMonodromy : Fin 4 → Fin 4 → ComplexSpectralParameter → ComplexAmplitude
  mu_antisymmetric : ∀ a b : Fin 4, ∀ u : ℂ, mu a b u = -mu b a u
  quadratic_constraint :
    ∀ u : ℂ,
      mu idx1 idx2 u * mu idx3 idx4 u -
        mu idx1 idx3 u * mu idx2 idx4 u +
        mu idx1 idx4 u * mu idx2 idx3 u = 1
  mu14_eq_mu23 : ∀ u : ℂ, mu idx1 idx4 u = mu idx2 idx3 u
  mu_monodromy_relation :
    ∀ a b : Fin 4, ∀ u : ℂ,
      muMonodromy a b u - mu a b u =
        p a u * pMonodromy b u - p b u * pMonodromy a u
  p_monodromy_map :
    ∀ a : Fin 4, ∀ u : ℂ,
      pMonodromy a u = ∑ b : Fin 4, mu a b u * pRaised b u

/-- Large-`u` asymptotic data for the `Pmu` system: powers for `P_a`,
`mu_ab`, and coefficient products fixed by `(J,K,Delta)`. -/
structure PMuAsymptoticData where
  chargeJ : ScalingDimension
  scalingDimension : ScalingDimension
  lorentzSpin : ScalingDimension
  a1 : ComplexAmplitude
  a2 : ComplexAmplitude
  a3 : ComplexAmplitude
  a4 : ComplexAmplitude
  pLeadingPower : Fin 4 → ScalingDimension
  mu12LeadingPower : ScalingDimension
  mu13LeadingPower : ScalingDimension
  mu14LeadingPower : ScalingDimension
  mu24LeadingPower : ScalingDimension
  mu34LeadingPower : ScalingDimension
  chargeJ_gt_one : chargeJ > 1
  pLeadingPower_idx1 : pLeadingPower idx1 = -chargeJ / 2
  pLeadingPower_idx2 : pLeadingPower idx2 = -chargeJ / 2 - 1
  pLeadingPower_idx3 : pLeadingPower idx3 = chargeJ / 2
  pLeadingPower_idx4 : pLeadingPower idx4 = chargeJ / 2 - 1
  mu12LeadingPower_eq : mu12LeadingPower = scalingDimension - chargeJ
  mu13LeadingPower_eq : mu13LeadingPower = scalingDimension + 1
  mu14LeadingPower_eq : mu14LeadingPower = scalingDimension
  mu24LeadingPower_eq : mu24LeadingPower = scalingDimension - 1
  mu34LeadingPower_eq : mu34LeadingPower = scalingDimension + chargeJ
  a1a4_eq :
    a1 * a4 =
      Complex.I *
        ((((chargeJ + lorentzSpin - 2) ^ (2 : ℕ) - scalingDimension ^ (2 : ℕ)) : ℂ) *
          (((chargeJ - lorentzSpin) ^ (2 : ℕ) - scalingDimension ^ (2 : ℕ)) : ℂ) /
          (16 * chargeJ * (chargeJ - 1) : ℂ))
  a2a3_eq :
    a2 * a3 =
      Complex.I *
        ((((chargeJ - lorentzSpin + 2) ^ (2 : ℕ) - scalingDimension ^ (2 : ℕ)) : ℂ) *
          (((chargeJ + lorentzSpin) ^ (2 : ℕ) - scalingDimension ^ (2 : ℕ)) : ℂ) /
          (16 * chargeJ * (chargeJ + 1) : ℂ))

/-- Weak-coupling Baxter-reduction data for the `Pmu` system, including the
one-loop `SL(2)` Baxter equation and anomalous-dimension root sum. -/
structure WeakCouplingBaxterData where
  chainLength : ℕ
  spin : ℕ
  baxterQ : ComplexSpectralParameter → ComplexAmplitude
  baxterT : ComplexSpectralParameter → ComplexAmplitude
  oneLoopRoot : Fin spin → Rapidity
  oneLoopAnomalousDimension : ScalingDimension
  chainLength_pos : chainLength > 0
  baxter_equation :
    ∀ u : ℂ,
      baxterT u * baxterQ u =
        baxterQ (u + Complex.I) / (u + Complex.I / 2) ^ chainLength +
          baxterQ (u - Complex.I) / (u - Complex.I / 2) ^ chainLength
  oneLoopAnomalousDimension_eq :
    oneLoopAnomalousDimension =
      2 * ∑ j : Fin spin, 1 / (oneLoopRoot j ^ (2 : ℕ) + (1 / 4 : ℝ))

/-- Small-spin expansion data for solving the `Pmu` system: analytic
continuation around the BPS vacuum with `P_a = O(K^{1/2})`, `Delta-J = O(K)`,
and leading periodic `mu` data. -/
structure SmallSpinExpansionData where
  lorentzSpin : ScalingDimension
  deltaMinusJ : ScalingDimension
  pScale : ScalingDimension
  mu12Leading : ComplexAmplitude
  mu13Leading : ComplexAmplitude
  mu14Leading : ComplexAmplitude
  mu23Leading : ComplexAmplitude
  mu24Leading : ComplexAmplitude
  mu34Leading : ComplexAmplitude
  lorentzSpin_nonneg : lorentzSpin ≥ 0
  deltaMinusJ_eq : deltaMinusJ = pScale * lorentzSpin
  mu12Leading_eq : mu12Leading = -1
  mu13Leading_eq : mu13Leading = 0
  mu14Leading_eq : mu14Leading = 1
  mu23Leading_eq : mu23Leading = 1
  mu24Leading_eq : mu24Leading = -Complex.sinh (2 * Real.pi)
  mu34Leading_eq : mu34Leading = 0

end PhysicsLogic.StringTheory
