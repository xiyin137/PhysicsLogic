import PhysicsLogic.StringTheory.SourceClaims
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.StringTheory

open scoped BigOperators

set_option autoImplicit false


/-- Double-Wick map data relating physical and mirror magnon kinematics. -/
structure MirrorDoubleWickData where
  physicalEnergy : DimensionlessEnergy
  physicalMomentum : DimensionlessMomentum
  mirrorEnergy : DimensionlessEnergy
  mirrorMomentum : DimensionlessMomentum

/-- Double-Wick map package:
`E = i p_tilde`, `p = i E_tilde` in complexified kinematics. -/
def MirrorDoubleWickMapPackage (data : MirrorDoubleWickData) : Prop :=
  (data.physicalEnergy : ℂ) = Complex.I * (data.mirrorMomentum : ℂ) ∧
  (data.physicalMomentum : ℂ) = Complex.I * (data.mirrorEnergy : ℂ)

/-- Source-claim discharge for mirror double-Wick map package. -/
def mirror_double_wick_map_package_via_source_claim
    (data : MirrorDoubleWickData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS5MirrorDoubleWickMap
      (MirrorDoubleWickMapPackage data)) :
    MirrorDoubleWickMapPackage data :=
  h_source.discharge

/-- Mirror-magnon dispersion data. -/
structure MirrorMagnonDispersionData where
  mirrorMomentum : DimensionlessMomentum
  interpolatingCoupling : DimensionlessCoupling
  mirrorEnergy : DimensionlessEnergy

/-- Mirror-magnon dispersion package from the all-order magnon relation:
`sinh(E_tilde/2) = sqrt(1+p_tilde^2)/(4 h)`. -/
def MirrorMagnonDispersionPackage (data : MirrorMagnonDispersionData) : Prop :=
  data.interpolatingCoupling > 0 ∧
  Real.sinh (data.mirrorEnergy / 2) =
    Real.sqrt (1 + data.mirrorMomentum ^ (2 : ℕ)) / (4 * data.interpolatingCoupling)

/-- Source-claim discharge for mirror-magnon dispersion package. -/
def mirror_magnon_dispersion_package_via_source_claim
    (data : MirrorMagnonDispersionData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS5MirrorMagnonDispersion
      (MirrorMagnonDispersionPackage data)) :
    MirrorMagnonDispersionPackage data :=
  h_source.discharge

/-- One-species TBA data. -/
structure OneSpeciesMirrorTBAData where
  inverseTemperature : InverseTemperatureScale
  singleParticleEnergy : Rapidity → ComplexEnergy
  chemicalPotential : ComplexChemicalPotential
  pseudoEnergy : Rapidity → ComplexDimensionless
  convolutionTerm : Rapidity → ComplexDimensionless

/-- One-species TBA package:
`zeta = beta epsilon + mu + K * log(1 + exp(-zeta))`. -/
def OneSpeciesMirrorTBAPackage (data : OneSpeciesMirrorTBAData) : Prop :=
  data.inverseTemperature > 0 ∧
  ∀ u : Rapidity,
    data.pseudoEnergy u =
      (data.inverseTemperature.value : ℂ) * data.singleParticleEnergy u +
        data.chemicalPotential + data.convolutionTerm u

/-- Source-claim discharge for one-species mirror-TBA package. -/
def one_species_mirror_tba_package_via_source_claim
    (data : OneSpeciesMirrorTBAData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS5MirrorSingleSpeciesTba
      (OneSpeciesMirrorTBAPackage data)) :
    OneSpeciesMirrorTBAPackage data :=
  h_source.discharge

/-- Excited-state TBA data with defect rapidities. -/
structure MirrorExcitedStateTBAData where
  defectCount : ℕ
  shiftedPseudoEnergy : ComplexSpectralParameter → ComplexEnergy
  sourceTerm : ComplexSpectralParameter → ComplexEnergy
  defectShift : ComplexSpectralParameter → ComplexEnergy
  convolutionTerm : ComplexSpectralParameter → ComplexEnergy
  defectSpectralParameter : Fin defectCount → ComplexSpectralParameter
  quantumNumber : Fin defectCount → ℤ

/-- Excited-state quantization package:
modified TBA equation plus zero condition `1 + exp(-zeta(u_j)) = 0`. -/
def MirrorExcitedStateQuantizationPackage (data : MirrorExcitedStateTBAData) : Prop :=
  (∀ u : ComplexSpectralParameter,
    data.shiftedPseudoEnergy u =
      data.sourceTerm u - data.defectShift u + data.convolutionTerm u) ∧
  (∀ j : Fin data.defectCount,
    data.shiftedPseudoEnergy (data.defectSpectralParameter j) =
      -2 * Real.pi * Complex.I * ((data.quantumNumber j : ℂ) + (1 / 2 : ℂ)))

/-- Source-claim discharge for excited-state mirror-TBA quantization package. -/
def mirror_excited_state_quantization_package_via_source_claim
    (data : MirrorExcitedStateTBAData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS5MirrorExcitedStateQuantization
      (MirrorExcitedStateQuantizationPackage data)) :
    MirrorExcitedStateQuantizationPackage data :=
  h_source.discharge

/-- Generic mirror Bethe-Yang factorization data. -/
structure MirrorBetheYangFactorizationData (Excitation : Type*) where
  mirrorVolume : ScalingDimension
  momentum : Excitation → ComplexDimensionless
  phaseFactor : Excitation → ComplexAmplitude
  factorizedScattering : Excitation → ComplexAmplitude

/-- Bethe-Yang factorization package:
`exp(i p_A L) = product_B S^{BA}` in compressed form. -/
def MirrorBetheYangFactorizationPackage {Excitation : Type*}
    (data : MirrorBetheYangFactorizationData Excitation) : Prop :=
  data.mirrorVolume > 0 ∧
  ∀ e : Excitation,
    data.phaseFactor e =
        Complex.exp (Complex.I * data.momentum e * (data.mirrorVolume : ℂ)) ∧
      data.phaseFactor e = data.factorizedScattering e

/-- Source-claim discharge for mirror Bethe-Yang factorization package. -/
def mirror_bethe_yang_factorization_package_via_source_claim
    {Excitation : Type*}
    (data : MirrorBetheYangFactorizationData Excitation)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS5MirrorBetheYangSystem
      (MirrorBetheYangFactorizationPackage data)) :
    MirrorBetheYangFactorizationPackage data :=
  h_source.discharge

/-- Mirror Bethe-string classification data. -/
structure MirrorBetheStringData where
  interpolatingCoupling : DimensionlessCoupling
  zhukovsky : ComplexSpectralParameter → ComplexSpectralParameter
  hasLevelIQParticleFamily : SourceClaim
  hasLevelIIYParticleAndYwStringFamilies : SourceClaim
  hasLevelIIIWStringFamily : SourceClaim
/-- Mirror Bethe-string package:
branch-cut Zhukovsky relation and level-I/II/III string-family tags. -/
def MirrorBetheStringPackage (data : MirrorBetheStringData) : Prop :=
  data.interpolatingCoupling > 0 ∧
  (∀ u : ComplexSpectralParameter,
    data.zhukovsky u + 1 / data.zhukovsky u = u / (data.interpolatingCoupling : ℂ)) ∧
  data.hasLevelIQParticleFamily ∧
  data.hasLevelIIYParticleAndYwStringFamilies ∧
  data.hasLevelIIIWStringFamily

/-- Source-claim discharge for mirror Bethe-string classification package. -/
def mirror_bethe_string_package_via_source_claim
    (data : MirrorBetheStringData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS5MirrorBetheStrings
      (MirrorBetheStringPackage data)) :
    MirrorBetheStringPackage data :=
  h_source.discharge

/-- Multi-species mirror-TBA data. -/
structure MirrorMultiSpeciesTBAData (Species : Type*) where
  inverseTemperature : InverseTemperatureScale
  pseudoEnergy : Species → ComplexSpectralParameter → ComplexDimensionless
  sourceEnergy : Species → ComplexSpectralParameter → ComplexDimensionless
  chemicalPotential : Species → ComplexChemicalPotential
  convolutionTerm : Species → ComplexSpectralParameter → ComplexDimensionless

/-- Multi-species mirror-TBA package:
`zeta_A = beta epsilon_A + mu_A + sum_B K_AB * log(1 + exp(-zeta_B))`. -/
def MirrorMultiSpeciesTBAPackage {Species : Type*}
    (data : MirrorMultiSpeciesTBAData Species) : Prop :=
  data.inverseTemperature > 0 ∧
  ∀ A : Species, ∀ u : ComplexSpectralParameter,
    data.pseudoEnergy A u =
      (data.inverseTemperature.value : ℂ) * data.sourceEnergy A u +
        data.chemicalPotential A + data.convolutionTerm A u

/-- Source-claim discharge for multi-species mirror-TBA package. -/
def mirror_multi_species_tba_package_via_source_claim
    {Species : Type*}
    (data : MirrorMultiSpeciesTBAData Species)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS5MirrorTbaEquationSystem
      (MirrorMultiSpeciesTBAPackage data)) :
    MirrorMultiSpeciesTBAPackage data :=
  h_source.discharge

/-- Y-system/Hirota data on a T-hook-like index set. -/
structure MirrorYSystemData where
  y : ℤ → ℤ → ComplexDimensionless
  yShiftPlus : ℤ → ℤ → ComplexDimensionless
  yShiftMinus : ℤ → ℤ → ComplexDimensionless
  t : ℤ → ℤ → ComplexDimensionless
  tShiftPlus : ℤ → ℤ → ComplexDimensionless
  tShiftMinus : ℤ → ℤ → ComplexDimensionless
  tHookIndex : ℤ → ℤ → Prop

/-- Mirror Y-system/Hirota package:
Y-system ratio equation and Hirota bilinear relation on the selected index set. -/
def MirrorYSystemPackage (data : MirrorYSystemData) : Prop :=
  (∀ n m : ℤ, data.tHookIndex n m →
    data.yShiftPlus n m * data.yShiftMinus n m /
        (data.y (n + 1) m * data.y (n - 1) m) =
      ((1 + data.y n (m + 1)) * (1 + data.y n (m - 1))) /
        ((1 + data.y (n + 1) m) * (1 + data.y (n - 1) m)) ) ∧
  (∀ n m : ℤ, data.tHookIndex n m →
    data.tShiftPlus n m * data.tShiftMinus n m =
      data.t (n + 1) m * data.t (n - 1) m +
        data.t n (m + 1) * data.t n (m - 1))

/-- Source-claim discharge for mirror Y-system/Hirota package. -/
def mirror_y_system_package_via_source_claim
    (data : MirrorYSystemData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS5MirrorYSystemHirota
      (MirrorYSystemPackage data)) :
    MirrorYSystemPackage data :=
  h_source.discharge

/-- Finite-volume mirror-energy data for excited states. -/
structure FiniteVolumeMirrorEnergyData where
  boundStateCount : ℕ
  physicalDefectCount : ℕ
  physicalDefectMomentum : Fin physicalDefectCount → ComplexDimensionless
  mirrorDensityContribution : ComplexAmplitude
  totalEnergy : ComplexEnergy

/-- Finite-volume mirror-energy package:
physical-defect energy plus thermal mirror-bath correction. -/
def FiniteVolumeMirrorEnergyPackage (data : FiniteVolumeMirrorEnergyData) : Prop :=
  data.totalEnergy =
    (∑ j : Fin data.physicalDefectCount, Complex.I * data.physicalDefectMomentum j) -
      data.mirrorDensityContribution

/-- Source-claim discharge for finite-volume mirror-energy package. -/
def finite_volume_mirror_energy_package_via_source_claim
    (data : FiniteVolumeMirrorEnergyData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS5MirrorFiniteVolumeEnergy
      (FiniteVolumeMirrorEnergyPackage data)) :
    FiniteVolumeMirrorEnergyPackage data :=
  h_source.discharge

/-- Konishi wrapping-correction data in the mirror-TBA framework. -/
structure KonishiWrappingData where
  asymptoticScalingDimension : ScalingDimension
  wrappingCorrection : ScalingDimension
  fullScalingDimension : ScalingDimension
  circumference : ℕ

/-- Konishi wrapping package:
`Delta_K = Delta_ASY + Delta_wrap` with mirror-TBA circumference assignment. -/
def KonishiWrappingCorrectionPackage (data : KonishiWrappingData) : Prop :=
  data.circumference = 4 ∧
  data.fullScalingDimension = data.asymptoticScalingDimension + data.wrappingCorrection

/-- Source-claim discharge for Konishi wrapping-correction package. -/
def konishi_wrapping_correction_package_via_source_claim
    (data : KonishiWrappingData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS5MirrorKonishiWrapping
      (KonishiWrappingCorrectionPackage data)) :
    KonishiWrappingCorrectionPackage data :=
  h_source.discharge

private def idx1 : Fin 4 := ⟨0, by decide⟩
private def idx2 : Fin 4 := ⟨1, by decide⟩
private def idx3 : Fin 4 := ⟨2, by decide⟩
private def idx4 : Fin 4 := ⟨3, by decide⟩

/-- `Pmu`-system data for the AdS5xS5 quantum spectral curve. -/
structure QuantumSpectralCurvePMuData where
  p : Fin 4 → ComplexSpectralParameter → ComplexAmplitude
  pRaised : Fin 4 → ComplexSpectralParameter → ComplexAmplitude
  mu : Fin 4 → Fin 4 → ComplexSpectralParameter → ComplexAmplitude
  pMonodromy : Fin 4 → ComplexSpectralParameter → ComplexAmplitude
  muMonodromy : Fin 4 → Fin 4 → ComplexSpectralParameter → ComplexAmplitude

/-- `Pmu`-system package:
antisymmetric `mu`, quadratic constraint, monodromy relation for `mu`,
and linear monodromy map for `P`. -/
def QuantumSpectralCurvePMuPackage (data : QuantumSpectralCurvePMuData) : Prop :=
  (∀ a b : Fin 4, ∀ u : ℂ, data.mu a b u = -data.mu b a u) ∧
  (∀ u : ℂ,
    data.mu idx1 idx2 u * data.mu idx3 idx4 u -
      data.mu idx1 idx3 u * data.mu idx2 idx4 u +
      data.mu idx1 idx4 u * data.mu idx2 idx3 u = 1) ∧
  (∀ u : ℂ, data.mu idx1 idx4 u = data.mu idx2 idx3 u) ∧
  (∀ a b : Fin 4, ∀ u : ℂ,
    data.muMonodromy a b u - data.mu a b u =
      data.p a u * data.pMonodromy b u - data.p b u * data.pMonodromy a u) ∧
  (∀ a : Fin 4, ∀ u : ℂ,
    data.pMonodromy a u = ∑ b : Fin 4, data.mu a b u * data.pRaised b u)

/-- Source-claim discharge for `Pmu` quantum-spectral-curve package. -/
def quantum_spectral_curve_pmu_package_via_source_claim
    (data : QuantumSpectralCurvePMuData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS5MirrorQuantumSpectralCurvePMu
      (QuantumSpectralCurvePMuPackage data)) :
    QuantumSpectralCurvePMuPackage data :=
  h_source.discharge

/-- Large-`u` asymptotic data for the `Pmu` system. -/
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

/-- `Pmu` asymptotic package:
large-`u` powers for `P_a`, `mu_ab`, and coefficient products
`A1 A4`, `A2 A3` fixed by `(J,K,Delta)`. -/
def PMuAsymptoticPackage (data : PMuAsymptoticData) : Prop :=
  data.chargeJ > 1 ∧
  data.pLeadingPower idx1 = -data.chargeJ / 2 ∧
  data.pLeadingPower idx2 = -data.chargeJ / 2 - 1 ∧
  data.pLeadingPower idx3 = data.chargeJ / 2 ∧
  data.pLeadingPower idx4 = data.chargeJ / 2 - 1 ∧
  data.mu12LeadingPower = data.scalingDimension - data.chargeJ ∧
  data.mu13LeadingPower = data.scalingDimension + 1 ∧
  data.mu14LeadingPower = data.scalingDimension ∧
  data.mu24LeadingPower = data.scalingDimension - 1 ∧
  data.mu34LeadingPower = data.scalingDimension + data.chargeJ ∧
  data.a1 * data.a4 =
    Complex.I *
      ((((data.chargeJ + data.lorentzSpin - 2) ^ (2 : ℕ) - data.scalingDimension ^ (2 : ℕ)) : ℂ) *
        (((data.chargeJ - data.lorentzSpin) ^ (2 : ℕ) - data.scalingDimension ^ (2 : ℕ)) : ℂ) /
        (16 * data.chargeJ * (data.chargeJ - 1) : ℂ)) ∧
  data.a2 * data.a3 =
    Complex.I *
      ((((data.chargeJ - data.lorentzSpin + 2) ^ (2 : ℕ) - data.scalingDimension ^ (2 : ℕ)) : ℂ) *
        (((data.chargeJ + data.lorentzSpin) ^ (2 : ℕ) - data.scalingDimension ^ (2 : ℕ)) : ℂ) /
        (16 * data.chargeJ * (data.chargeJ + 1) : ℂ))

/-- Source-claim discharge for large-`u` asymptotic package for the `Pmu` system. -/
def p_mu_asymptotic_package_via_source_claim
    (data : PMuAsymptoticData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS5MirrorPMuAsymptotics
      (PMuAsymptoticPackage data)) :
    PMuAsymptoticPackage data :=
  h_source.discharge

/-- Weak-coupling Baxter-reduction data for the `Pmu` system. -/
structure WeakCouplingBaxterData where
  chainLength : ℕ
  spin : ℕ
  baxterQ : ComplexSpectralParameter → ComplexAmplitude
  baxterT : ComplexSpectralParameter → ComplexAmplitude
  oneLoopRoot : Fin spin → Rapidity
  oneLoopAnomalousDimension : ScalingDimension

/-- Weak-coupling package:
`Pmu` reduction to the one-loop `SL(2)` Baxter equation and the
one-loop anomalous-dimension root sum. -/
def WeakCouplingBaxterPackage (data : WeakCouplingBaxterData) : Prop :=
  data.chainLength > 0 ∧
  (∀ u : ℂ,
    data.baxterT u * data.baxterQ u =
      data.baxterQ (u + Complex.I) / (u + Complex.I / 2) ^ data.chainLength +
        data.baxterQ (u - Complex.I) / (u - Complex.I / 2) ^ data.chainLength) ∧
  data.oneLoopAnomalousDimension =
    2 * ∑ j : Fin data.spin, 1 / (data.oneLoopRoot j ^ (2 : ℕ) + (1 / 4 : ℝ))

/-- Source-claim discharge for weak-coupling Baxter-reduction package. -/
def weak_coupling_baxter_package_via_source_claim
    (data : WeakCouplingBaxterData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS5MirrorWeakCouplingBaxter
      (WeakCouplingBaxterPackage data)) :
    WeakCouplingBaxterPackage data :=
  h_source.discharge

/-- Small-spin expansion data for solving the `Pmu` system. -/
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

/-- Small-spin expansion package:
`K -> 0` analytic continuation around the BPS vacuum with
`P_a = O(K^{1/2})`, `Delta-J = O(K)`, and leading periodic `mu` data. -/
def SmallSpinExpansionPackage (data : SmallSpinExpansionData) : Prop :=
  data.lorentzSpin ≥ 0 ∧
  data.deltaMinusJ = data.pScale * data.lorentzSpin ∧
  data.mu12Leading = -1 ∧
  data.mu13Leading = 0 ∧
  data.mu14Leading = 1 ∧
  data.mu23Leading = 1 ∧
  data.mu24Leading = -Complex.sinh (2 * Real.pi) ∧
  data.mu34Leading = 0

/-- Source-claim discharge for small-spin expansion package for the `Pmu` system. -/
def small_spin_expansion_package_via_source_claim
    (data : SmallSpinExpansionData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS5MirrorSmallSpinExpansion
      (SmallSpinExpansionPackage data)) :
    SmallSpinExpansionPackage data :=
  h_source.discharge

end PhysicsLogic.StringTheory
