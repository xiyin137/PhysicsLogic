import PhysicsLogic.Assumptions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.StringTheory

open scoped BigOperators

set_option autoImplicit false

/-- One-loop planar spin-chain data in the `SU(2)` sector. -/
structure OneLoopSpinChainData where
  chainLength : ℕ
  tHooftCoupling : DimensionlessCoupling
  permutationEigenvalue : Fin chainLength → ScalingDimension
  oneLoopHamiltonianEigenvalue : ScalingDimension
  anomalousDimension : ScalingDimension

/-- One-loop Heisenberg spin-chain package:
`H_1 = (1/(8 pi^2)) sum_l (1-P_{l,l+1})` and `gamma^(1) = lambda H_1`. -/
def OneLoopSpinChainPackage (data : OneLoopSpinChainData) : Prop :=
  data.chainLength > 0 ∧
  data.tHooftCoupling ≥ 0 ∧
  data.oneLoopHamiltonianEigenvalue =
    (1 / (8 * Real.pi ^ (2 : ℕ))) *
      (∑ ℓ : Fin data.chainLength, (1 - data.permutationEigenvalue ℓ)) ∧
  data.anomalousDimension = data.tHooftCoupling * data.oneLoopHamiltonianEigenvalue

/-- Assumption-discharge definition for one-loop `SU(2)` Heisenberg spin-chain package in planar `N=4` SYM. -/
def one_loop_spin_chain_package_via_assumption
    (data : OneLoopSpinChainData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringAdS5IntegrabilityOneLoopSpinChain
      (OneLoopSpinChainPackage data)) :
    OneLoopSpinChainPackage data :=
  h_phys.proof

/-- Single-magnon kinematics data on a periodic spin chain. -/
structure SingleMagnonDispersionData where
  chainLength : ℕ
  modeNumber : ℤ
  momentum : DimensionlessMomentum
  oneLoopEnergy : DimensionlessEnergy

/-- One-loop single-magnon dispersion package:
`p = 2 pi n / L` and `epsilon(p) = (1/(2 pi^2)) sin^2(p/2)`. -/
def SingleMagnonDispersionPackage (data : SingleMagnonDispersionData) : Prop :=
  data.chainLength > 0 ∧
  data.momentum =
    (2 * Real.pi * (data.modeNumber : ScalingDimension)) /
      (data.chainLength : ScalingDimension) ∧
  data.oneLoopEnergy =
    (1 / (2 * Real.pi ^ (2 : ℕ))) * Real.sin (data.momentum / 2) ^ (2 : ℕ)

/-- Assumption-discharge definition for one-loop single-magnon quantization/dispersion package. -/
def single_magnon_dispersion_package_via_assumption
    (data : SingleMagnonDispersionData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringAdS5IntegrabilitySingleMagnonDispersion
      (SingleMagnonDispersionPackage data)) :
    SingleMagnonDispersionPackage data :=
  h_phys.proof

/-- Bethe-root data for the one-loop Heisenberg chain. -/
structure HeisenbergBetheRootsData where
  chainLength : ℕ
  magnonCount : ℕ
  betheRoot : Fin magnonCount → ℂ

/-- Heisenberg one-loop asymptotic Bethe-ansatz package:
root equations and cyclicity condition in Bethe-root variables. -/
def HeisenbergBetheRootsPackage (data : HeisenbergBetheRootsData) : Prop :=
  data.chainLength > 0 ∧
  (∀ k : Fin data.magnonCount,
    data.betheRoot k ≠ Complex.I / 2 ∧ data.betheRoot k ≠ -Complex.I / 2) ∧
  (∀ k : Fin data.magnonCount,
    ((data.betheRoot k + Complex.I / 2) / (data.betheRoot k - Complex.I / 2)) ^
        data.chainLength =
      Finset.prod (Finset.univ.erase k) (fun j =>
        (data.betheRoot k - data.betheRoot j + Complex.I) /
          (data.betheRoot k - data.betheRoot j - Complex.I))) ∧
  (∏ k : Fin data.magnonCount,
      (data.betheRoot k + Complex.I / 2) / (data.betheRoot k - Complex.I / 2)) = 1

/-- Assumption-discharge definition for one-loop Heisenberg Bethe-root package. -/
def heisenberg_bethe_roots_package_via_assumption
    (data : HeisenbergBetheRootsData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringAdS5IntegrabilityHeisenbergBetheRoots
      (HeisenbergBetheRootsPackage data)) :
    HeisenbergBetheRootsPackage data :=
  h_phys.proof

/-- BMN/pp-wave kinematics map data from global AdS charges. -/
structure BmnPpWaveMapData where
  mu : ScalingDimension
  adsRadius : LengthScale
  deltaMinusJ : ScalingDimension
  deltaPlusJ : ScalingDimension
  pPlus : DimensionlessMomentum
  pMinus : DimensionlessEnergy

/-- BMN/pp-wave charge map package:
`P_+ = -mu (Delta-J)` and `P_- = -(Delta+J)/(2 mu R^2)`. -/
def BmnPpWaveMapPackage (data : BmnPpWaveMapData) : Prop :=
  data.mu > 0 ∧
  data.adsRadius > 0 ∧
  data.pPlus = -data.mu * data.deltaMinusJ ∧
  data.pMinus = -data.deltaPlusJ / (2 * data.mu * data.adsRadius ^ (2 : ℕ))

/-- Assumption-discharge definition for BMN/pp-wave lightcone-charge map package. -/
def bmn_pp_wave_map_package_via_assumption
    (data : BmnPpWaveMapData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringAdS5IntegrabilityBmnPpWaveMap
      (BmnPpWaveMapPackage data)) :
    BmnPpWaveMapPackage data :=
  h_phys.proof

/-- Lightcone pp-wave oscillator-spectrum data. -/
structure PpWaveSpectrumData where
  modeCount : ℕ
  modeNumber : Fin modeCount → ℤ
  occupationNumber : Fin modeCount → ℕ
  mu : ScalingDimension
  alphaPrimePplus : ScalingDimension
  modeFrequency : Fin modeCount → DimensionlessEnergy
  pMinus : DimensionlessEnergy
  levelMatchingCharge : ℤ

/-- Lightcone pp-wave spectrum package:
`omega_n = sqrt(mu^2 + n^2/(alpha' p^+)^2)`,
`p^- = sum_n N_n omega_n`, and level matching `sum_n n N_n = 0`. -/
def PpWaveSpectrumPackage (data : PpWaveSpectrumData) : Prop :=
  data.mu > 0 ∧
  data.alphaPrimePplus > 0 ∧
  (∀ i : Fin data.modeCount,
    data.modeFrequency i =
      Real.sqrt
        (data.mu ^ (2 : ℕ) +
          ((data.modeNumber i : ℝ) ^ (2 : ℕ)) / data.alphaPrimePplus ^ (2 : ℕ))) ∧
  data.pMinus =
    ∑ i : Fin data.modeCount, (data.occupationNumber i : ℝ) * data.modeFrequency i ∧
  data.levelMatchingCharge =
    ∑ i : Fin data.modeCount, data.modeNumber i * (data.occupationNumber i : ℤ) ∧
  data.levelMatchingCharge = 0

/-- Assumption-discharge definition for pp-wave lightcone oscillator-spectrum package. -/
def pp_wave_spectrum_package_via_assumption
    (data : PpWaveSpectrumData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringAdS5IntegrabilityPpWaveSpectrum
      (PpWaveSpectrumPackage data)) :
    PpWaveSpectrumPackage data :=
  h_phys.proof

/-- Magnon data for centrally extended `su(2|2)` kinematics. -/
structure CentrallyExtendedMagnonData where
  momentum : DimensionlessMomentum
  interpolatingCoupling : DimensionlessCoupling
  excitationEnergy : DimensionlessEnergy

/-- All-order magnon dispersion package:
`E(p) = sqrt(1 + 16 h(lambda)^2 sin^2(p/2))`. -/
def CentrallyExtendedMagnonDispersion (data : CentrallyExtendedMagnonData) : Prop :=
  data.interpolatingCoupling ≥ 0 ∧
  data.excitationEnergy =
    Real.sqrt
      (1 +
        16 * data.interpolatingCoupling ^ (2 : ℕ) *
          Real.sin (data.momentum / 2) ^ (2 : ℕ))

/-- Assumption-discharge definition for centrally-extended all-order magnon dispersion package. -/
def centrally_extended_magnon_dispersion_via_assumption
    (data : CentrallyExtendedMagnonData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringAdS5IntegrabilityMagnonDispersion
      (CentrallyExtendedMagnonDispersion data)) :
    CentrallyExtendedMagnonDispersion data :=
  h_phys.proof

/-- Weak-coupling map data for `h(lambda)`. -/
structure WeakCouplingInterpolatingMapData where
  tHooftCoupling : DimensionlessCoupling
  interpolatingCoupling : DimensionlessCoupling

/-- Weak-coupling matching package:
`h(lambda) = sqrt(lambda)/(4 pi)` in the one-loop normalization. -/
def WeakCouplingInterpolatingMapPackage
    (data : WeakCouplingInterpolatingMapData) : Prop :=
  data.tHooftCoupling ≥ 0 ∧
  data.interpolatingCoupling = Real.sqrt data.tHooftCoupling / (4 * Real.pi)

/-- Assumption-discharge definition for weak-coupling matching of the magnon interpolating coupling. -/
def weak_coupling_interpolating_map_package_via_assumption
    (data : WeakCouplingInterpolatingMapData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringAdS5IntegrabilityWeakCouplingMap
      (WeakCouplingInterpolatingMapPackage data)) :
    WeakCouplingInterpolatingMapPackage data :=
  h_phys.proof

/-- Zhukovsky-variable data for magnon kinematics. -/
structure ZhukovskyVariablesData where
  momentum : DimensionlessMomentum
  interpolatingCoupling : DimensionlessCoupling
  xPlus : ℂ
  xMinus : ℂ

/-- Zhukovsky-kinematics package:
`x^+/x^- = e^{ip}` and
`x^+ + 1/x^+ - x^- - 1/x^- = i/h(lambda)`. -/
def ZhukovskyVariablesPackage (data : ZhukovskyVariablesData) : Prop :=
  data.interpolatingCoupling > 0 ∧
  data.xPlus ≠ 0 ∧
  data.xMinus ≠ 0 ∧
  data.xPlus / data.xMinus = Complex.exp (Complex.I * (data.momentum : ℂ)) ∧
  data.xPlus + 1 / data.xPlus - data.xMinus - 1 / data.xMinus =
    Complex.I / (data.interpolatingCoupling : ℂ)

/-- Assumption-discharge definition for Zhukovsky-variable package for integrable magnon kinematics. -/
def zhukovsky_variables_package_via_assumption
    (data : ZhukovskyVariablesData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringAdS5IntegrabilityZhukovskyVariables
      (ZhukovskyVariablesPackage data)) :
    ZhukovskyVariablesPackage data :=
  h_phys.proof

/-- Scalar-factor consistency data for magnon two-body scattering. -/
structure MagnonSMatrixConsistencyData where
  scalarFactor12 : ℂ
  scalarFactor21 : ℂ
  scalarFactorCrossed12 : ℂ
  crossingKernel : ℂ

/-- Scalar-factor consistency package:
analytic unitarity `S12 S21 = 1` and crossing equation
`S12 S_{bar 1 2} = crossingKernel`. -/
def MagnonSMatrixConsistencyPackage (data : MagnonSMatrixConsistencyData) : Prop :=
  data.scalarFactor12 * data.scalarFactor21 = 1 ∧
  data.scalarFactor12 * data.scalarFactorCrossed12 = data.crossingKernel

/-- Assumption-discharge definition for magnon scalar-factor unitarity/crossing package. -/
def magnon_s_matrix_consistency_package_via_assumption
    (data : MagnonSMatrixConsistencyData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringAdS5IntegrabilitySMatrixConsistency
      (MagnonSMatrixConsistencyPackage data)) :
    MagnonSMatrixConsistencyPackage data :=
  h_phys.proof

/-- Cusp-anomalous-dimension data in the BES/ABA framework. -/
structure CuspAnomalousDimensionData where
  interpolatingCoupling : DimensionlessCoupling
  besIntegralValue : ScalingDimension
  cuspAnomalousDimension : ScalingDimension

/-- BES/ABA cusp package:
`Gamma_cusp = 4 h^2 (1 + 4 h Int_BES)`. -/
def CuspAnomalousDimensionPackage (data : CuspAnomalousDimensionData) : Prop :=
  data.interpolatingCoupling ≥ 0 ∧
  data.cuspAnomalousDimension =
    4 * data.interpolatingCoupling ^ (2 : ℕ) *
      (1 + 4 * data.interpolatingCoupling * data.besIntegralValue)

/-- Assumption-discharge definition for BES/ABA cusp-anomalous-dimension package. -/
def cusp_anomalous_dimension_package_via_assumption
    (data : CuspAnomalousDimensionData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringAdS5IntegrabilityCuspBesEquation
      (CuspAnomalousDimensionPackage data)) :
    CuspAnomalousDimensionPackage data :=
  h_phys.proof

/-- Strong-coupling asymptotic data for the cusp anomalous dimension. -/
structure CuspStrongCouplingData where
  interpolatingCoupling : DimensionlessCoupling
  cuspAnomalousDimension : ScalingDimension
  subleadingRemainder : ScalingDimension

/-- Strong-coupling cusp package:
`Gamma_cusp = 2 h - (3 log 2)/(2 pi) + O(1/h)`,
represented with an explicit remainder term. -/
def CuspStrongCouplingPackage (data : CuspStrongCouplingData) : Prop :=
  data.interpolatingCoupling > 0 ∧
  data.cuspAnomalousDimension =
    2 * data.interpolatingCoupling -
      (3 * Real.log 2) / (2 * Real.pi) + data.subleadingRemainder

/-- Assumption-discharge definition for strong-coupling cusp-anomalous-dimension asymptotic package. -/
def cusp_strong_coupling_package_via_assumption
    (data : CuspStrongCouplingData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringAdS5IntegrabilityCuspStrongCoupling
      (CuspStrongCouplingPackage data)) :
    CuspStrongCouplingPackage data :=
  h_phys.proof

/-- Bethe-Yang data for factorized nested scattering on a periodic chain. -/
structure BetheYangSystemData where
  chainLength : ℕ
  levelICount : ℕ
  momentum : Fin levelICount → DimensionlessMomentum
  levelIScatteringFactor : Fin levelICount → Fin levelICount → ℂ
  levelIILevelIIIFactor : Fin levelICount → ℂ
  transferEigenvalue : Fin levelICount → ℂ

/-- Bethe-Yang package:
`e^{i p_k L}` matches factorized level-I and nested level-II/III scattering factors. -/
def BetheYangSystemPackage (data : BetheYangSystemData) : Prop :=
  data.chainLength > 0 ∧
  ∀ k : Fin data.levelICount,
    data.transferEigenvalue k =
        Complex.exp (Complex.I * (data.momentum k : ℂ) * (data.chainLength : ℂ)) ∧
      data.transferEigenvalue k =
        (Finset.prod (Finset.univ.erase k) (fun j => data.levelIScatteringFactor j k)) *
          data.levelIILevelIIIFactor k

/-- Assumption-discharge definition for nested Bethe-Yang factorization package. -/
def bethe_yang_system_package_via_assumption
    (data : BetheYangSystemData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringAdS5IntegrabilityBetheYangSystem
      (BetheYangSystemPackage data)) :
    BetheYangSystemPackage data :=
  h_phys.proof

/-- Bound-state magnon data. -/
structure BoundStateDispersionData where
  boundCharge : ℕ
  momentum : DimensionlessMomentum
  interpolatingCoupling : DimensionlessCoupling
  boundStateEnergy : DimensionlessEnergy

/-- Bound-state dispersion package:
for a `Q`-particle, `E = sqrt(Q^2 + 16 h(lambda)^2 sin^2(p/2))`. -/
def BoundStateDispersionPackage (data : BoundStateDispersionData) : Prop :=
  data.boundCharge > 0 ∧
  data.interpolatingCoupling ≥ 0 ∧
  data.boundStateEnergy =
    Real.sqrt
      ((data.boundCharge : ℝ) ^ (2 : ℕ) +
        16 * data.interpolatingCoupling ^ (2 : ℕ) *
          Real.sin (data.momentum / 2) ^ (2 : ℕ))

/-- Assumption-discharge definition for bound-state magnon dispersion package. -/
def bound_state_dispersion_package_via_assumption
    (data : BoundStateDispersionData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringAdS5IntegrabilityBoundStateDispersion
      (BoundStateDispersionPackage data)) :
    BoundStateDispersionPackage data :=
  h_phys.proof

end PhysicsLogic.StringTheory
