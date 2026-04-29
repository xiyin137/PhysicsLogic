import PhysicsLogic.StringTheory.SourceClaims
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

/-- One-loop planar spin-chain data in the `SU(2)` sector, including the
Heisenberg Hamiltonian relation
`H_1 = (1/(8 pi^2)) sum_l (1-P_{l,l+1})` and
`gamma^(1) = lambda H_1`. -/
structure OneLoopSpinChainData where
  chainLength : ℕ
  tHooftCoupling : DimensionlessCoupling
  permutationEigenvalue : Fin chainLength → ScalingDimension
  oneLoopHamiltonianEigenvalue : ScalingDimension
  anomalousDimension : ScalingDimension
  chainLength_pos : chainLength > 0
  tHooftCoupling_nonneg : tHooftCoupling ≥ 0
  oneLoopHamiltonianEigenvalue_eq :
    oneLoopHamiltonianEigenvalue =
    (1 / (8 * Real.pi ^ (2 : ℕ))) *
      (∑ ℓ : Fin chainLength, (1 - permutationEigenvalue ℓ))
  anomalousDimension_eq :
    anomalousDimension = tHooftCoupling * oneLoopHamiltonianEigenvalue

/-- Single-magnon kinematics data on a periodic spin chain, with
`p = 2 pi n / L` and `epsilon(p) = (1/(2 pi^2)) sin^2(p/2)`. -/
structure SingleMagnonDispersionData where
  chainLength : ℕ
  modeNumber : ℤ
  momentum : DimensionlessMomentum
  oneLoopEnergy : DimensionlessEnergy
  chainLength_pos : chainLength > 0
  momentum_eq :
    momentum =
      (2 * Real.pi * (modeNumber : ScalingDimension)) /
        (chainLength : ScalingDimension)
  oneLoopEnergy_eq :
    oneLoopEnergy =
      (1 / (2 * Real.pi ^ (2 : ℕ))) * Real.sin (momentum / 2) ^ (2 : ℕ)

/-- Bethe-root data for the one-loop Heisenberg chain, with asymptotic Bethe
equations and the cyclicity condition in Bethe-root variables. -/
structure HeisenbergBetheRootsData where
  chainLength : ℕ
  magnonCount : ℕ
  betheRoot : Fin magnonCount → ℂ
  chainLength_pos : chainLength > 0
  roots_avoid_half_shifts :
    ∀ k : Fin magnonCount, betheRoot k ≠ Complex.I / 2 ∧ betheRoot k ≠ -Complex.I / 2
  bethe_equations :
    ∀ k : Fin magnonCount,
      ((betheRoot k + Complex.I / 2) / (betheRoot k - Complex.I / 2)) ^
          chainLength =
        Finset.prod (Finset.univ.erase k) (fun j =>
          (betheRoot k - betheRoot j + Complex.I) /
            (betheRoot k - betheRoot j - Complex.I))
  cyclicity :
    (∏ k : Fin magnonCount, (betheRoot k + Complex.I / 2) / (betheRoot k - Complex.I / 2)) =
      1

/-- BMN/pp-wave kinematics map data from global AdS charges, with
`P_+ = -mu (Delta-J)` and `P_- = -(Delta+J)/(2 mu R^2)`. -/
structure BmnPpWaveMapData where
  mu : ScalingDimension
  adsRadius : LengthScale
  deltaMinusJ : ScalingDimension
  deltaPlusJ : ScalingDimension
  pPlus : DimensionlessMomentum
  pMinus : DimensionlessEnergy
  mu_pos : mu > 0
  adsRadius_pos : adsRadius > 0
  pPlus_eq : pPlus = -mu * deltaMinusJ
  pMinus_eq : pMinus = -deltaPlusJ / (2 * mu * adsRadius ^ (2 : ℕ))

/-- Lightcone pp-wave oscillator-spectrum data, with oscillator frequencies,
`p^- = sum_n N_n omega_n`, and level matching. -/
structure PpWaveSpectrumData where
  modeCount : ℕ
  modeNumber : Fin modeCount → ℤ
  occupationNumber : Fin modeCount → ℕ
  mu : ScalingDimension
  alphaPrimePplus : ScalingDimension
  modeFrequency : Fin modeCount → DimensionlessEnergy
  pMinus : DimensionlessEnergy
  levelMatchingCharge : ℤ
  mu_pos : mu > 0
  alphaPrimePplus_pos : alphaPrimePplus > 0
  modeFrequency_eq :
    ∀ i : Fin modeCount,
      modeFrequency i =
        Real.sqrt
          (mu ^ (2 : ℕ) +
            ((modeNumber i : ℝ) ^ (2 : ℕ)) / alphaPrimePplus ^ (2 : ℕ))
  pMinus_eq : pMinus = ∑ i : Fin modeCount, (occupationNumber i : ℝ) * modeFrequency i
  levelMatchingCharge_eq :
    levelMatchingCharge = ∑ i : Fin modeCount, modeNumber i * (occupationNumber i : ℤ)
  levelMatching : levelMatchingCharge = 0

/-- Magnon data for centrally extended `su(2|2)` kinematics, with the
all-order dispersion relation
`E(p) = sqrt(1 + 16 h(lambda)^2 sin^2(p/2))`. -/
structure CentrallyExtendedMagnonData where
  momentum : DimensionlessMomentum
  interpolatingCoupling : DimensionlessCoupling
  excitationEnergy : DimensionlessEnergy
  interpolatingCoupling_nonneg : interpolatingCoupling ≥ 0
  excitationEnergy_eq :
    excitationEnergy =
      Real.sqrt
        (1 +
          16 * interpolatingCoupling ^ (2 : ℕ) *
            Real.sin (momentum / 2) ^ (2 : ℕ))

/-- Weak-coupling map data for `h(lambda)`, with
`h(lambda) = sqrt(lambda)/(4 pi)` in the one-loop normalization. -/
structure WeakCouplingInterpolatingMapData where
  tHooftCoupling : DimensionlessCoupling
  interpolatingCoupling : DimensionlessCoupling
  tHooftCoupling_nonneg : tHooftCoupling ≥ 0
  interpolatingCoupling_eq : interpolatingCoupling = Real.sqrt tHooftCoupling / (4 * Real.pi)

/-- Zhukovsky-variable data for magnon kinematics, with
`x^+/x^- = e^{ip}` and
`x^+ + 1/x^+ - x^- - 1/x^- = i/h(lambda)`. -/
structure ZhukovskyVariablesData where
  momentum : DimensionlessMomentum
  interpolatingCoupling : DimensionlessCoupling
  xPlus : ℂ
  xMinus : ℂ
  interpolatingCoupling_pos : interpolatingCoupling > 0
  xPlus_ne_zero : xPlus ≠ 0
  xMinus_ne_zero : xMinus ≠ 0
  ratio_eq : xPlus / xMinus = Complex.exp (Complex.I * (momentum : ℂ))
  constraint_eq :
    xPlus + 1 / xPlus - xMinus - 1 / xMinus = Complex.I / (interpolatingCoupling : ℂ)

/-- Scalar-factor consistency data for magnon two-body scattering, including
analytic unitarity and the crossing equation. -/
structure MagnonSMatrixConsistencyData where
  scalarFactor12 : ℂ
  scalarFactor21 : ℂ
  scalarFactorCrossed12 : ℂ
  crossingKernel : ℂ
  analytic_unitarity : scalarFactor12 * scalarFactor21 = 1
  crossing_equation : scalarFactor12 * scalarFactorCrossed12 = crossingKernel

/-- Cusp-anomalous-dimension data in the BES/ABA framework, with
`Gamma_cusp = 4 h^2 (1 + 4 h Int_BES)`. -/
structure CuspAnomalousDimensionData where
  interpolatingCoupling : DimensionlessCoupling
  besIntegralValue : ScalingDimension
  cuspAnomalousDimension : ScalingDimension
  interpolatingCoupling_nonneg : interpolatingCoupling ≥ 0
  cuspAnomalousDimension_eq :
    cuspAnomalousDimension =
      4 * interpolatingCoupling ^ (2 : ℕ) *
        (1 + 4 * interpolatingCoupling * besIntegralValue)

/-- Strong-coupling asymptotic data for the cusp anomalous dimension, represented
with an explicit remainder term. -/
structure CuspStrongCouplingData where
  interpolatingCoupling : DimensionlessCoupling
  cuspAnomalousDimension : ScalingDimension
  subleadingRemainder : ScalingDimension
  interpolatingCoupling_pos : interpolatingCoupling > 0
  cuspAnomalousDimension_eq :
    cuspAnomalousDimension =
      2 * interpolatingCoupling - (3 * Real.log 2) / (2 * Real.pi) + subleadingRemainder

/-- Bethe-Yang data for factorized nested scattering on a periodic chain. -/
structure BetheYangSystemData where
  chainLength : ℕ
  levelICount : ℕ
  momentum : Fin levelICount → DimensionlessMomentum
  levelIScatteringFactor : Fin levelICount → Fin levelICount → ℂ
  levelIILevelIIIFactor : Fin levelICount → ℂ
  transferEigenvalue : Fin levelICount → ℂ
  chainLength_pos : chainLength > 0
  bethe_yang_equations :
    ∀ k : Fin levelICount,
      transferEigenvalue k =
          Complex.exp (Complex.I * (momentum k : ℂ) * (chainLength : ℂ)) ∧
        transferEigenvalue k =
          (Finset.prod (Finset.univ.erase k) (fun j => levelIScatteringFactor j k)) *
            levelIILevelIIIFactor k

/-- Bound-state magnon data, with the `Q`-particle dispersion relation
`E = sqrt(Q^2 + 16 h(lambda)^2 sin^2(p/2))`. -/
structure BoundStateDispersionData where
  boundCharge : ℕ
  momentum : DimensionlessMomentum
  interpolatingCoupling : DimensionlessCoupling
  boundStateEnergy : DimensionlessEnergy
  boundCharge_pos : boundCharge > 0
  interpolatingCoupling_nonneg : interpolatingCoupling ≥ 0
  boundStateEnergy_eq :
    boundStateEnergy =
      Real.sqrt
        ((boundCharge : ℝ) ^ (2 : ℕ) +
          16 * interpolatingCoupling ^ (2 : ℕ) *
            Real.sin (momentum / 2) ^ (2 : ℕ))

end PhysicsLogic.StringTheory
