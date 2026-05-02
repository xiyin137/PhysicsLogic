import PhysicsLogic.Units
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.StringTheory

open scoped BigOperators

set_option autoImplicit false

/-- Symmetry labels appearing in the `N=4` SYM AdS/CFT dictionary. -/
inductive NFourSYMSymmetryLabel where
  | fourDimensionalConformal
  | su4RSymmetry
  | psu224Superconformal
deriving DecidableEq, Repr

/-- Coulomb-branch presentation labels for diagonal scalar-vev data. -/
inductive AdSCFTCoulombModuliPresentation where
  | diagonalScalarVevs
  | weylPermutationQuotient
  | r6PowerNQuotient
deriving DecidableEq, Repr

/-- Protection labels for supergraviton/chiral-primary sectors. -/
inductive AdSCFTProtectedSectorLabel where
  | halfBpsChiralPrimary
  | shortSuperconformalMultiplet
  | longUnprotectedMultiplet
deriving DecidableEq, Repr

/-- Boundary-operator dual labels for giant-graviton states. -/
inductive GiantGravitonOperatorDualLabel where
  | determinantOperator
  | subdeterminantOperator
  | singleTraceOperator
deriving DecidableEq, Repr

/-- Low-energy decoupling-limit control parameters for D3-brane holography. -/
structure D3DecouplingLimitData where
  stringLength : StringLength
  energyScale : Energy
  couplingScale : DimensionlessCoupling
  stringLength_pos : stringLength > 0
  energyScale_pos : energyScale > 0
  couplingScale_pos : couplingScale > 0
  stringLength_energy_lt_one : stringLength * energyScale < 1
  coupling_string_energy_lt_one : couplingScale * stringLength * energyScale < 1

/-- AdS/CFT parameter map data for the D3-brane system. -/
structure AdSCFTParameterMapData where
  gaugeCoupling : DimensionlessCoupling
  stringCoupling : DimensionlessCoupling
  rankN : ℕ
  tHooftCoupling : DimensionlessCoupling
  adsRadius : LengthScale
  alphaPrime : StringSlope
  gaugeCoupling_pos : gaugeCoupling > 0
  alphaPrime_pos : alphaPrime > 0
  stringCoupling_eq_gauge :
    stringCoupling = gaugeCoupling ^ (2 : ℕ) / (2 * Real.pi)
  tHooftCoupling_eq :
    tHooftCoupling = 2 * gaugeCoupling ^ (2 : ℕ) * (rankN : ℝ)
  radius_alpha_relation :
    adsRadius ^ (4 : ℕ) / alphaPrime ^ (2 : ℕ) = tHooftCoupling

/-- Minimal law data for `N=4` SYM conformal/superconformal structure.
The trace of the stress tensor is represented operatorially (not as a scalar). -/
structure NFourSYMConformalData (State : Type*) [Zero State] where
  betaFunctionValue : BetaFunctionValue
  traceStressTensorOperator : (Fin 4 → ℝ) → State → State
  symmetryLabel : NFourSYMSymmetryLabel
  betaFunctionValue_eq_zero : betaFunctionValue = 0
  traceStressTensorOperator_eq_zero :
    ∀ (x : Fin 4 → ℝ) (ψ : State), traceStressTensorOperator x ψ = 0
  hasPsu224SuperconformalSymmetry :
    symmetryLabel = NFourSYMSymmetryLabel.psu224Superconformal

/-- Coulomb-branch vacuum law data for diagonalized scalar vevs. -/
structure CoulombBranchVacuumData (N : ℕ) where
  scalarVEV : Fin N → Fin 6 → ℝ
  moduliPresentation : AdSCFTCoulombModuliPresentation
  moduliSpaceMatchesR6PowerNQuotient :
    moduliPresentation = AdSCFTCoulombModuliPresentation.r6PowerNQuotient
  wBosonMass : Fin N → Fin N → MassScale
  wBosonMass_eq_separation :
    ∀ a b : Fin N, a ≠ b →
      (wBosonMass a b).value =
        Real.sqrt (∑ i : Fin 6, (scalarVEV a i - scalarVEV b i) ^ (2 : ℕ))

/-- Squared Euclidean distance in the six scalar-vev directions. -/
def CoulombBranchSeparationSq {N : ℕ}
    (data : CoulombBranchVacuumData N) (a b : Fin N) : ℝ :=
  ∑ i : Fin 6, (data.scalarVEV a i - data.scalarVEV b i) ^ (2 : ℕ)

/-- Probe-D3 and Coulomb-branch EFT matching data. -/
structure ProbeD3CoulombMatchingData (FieldConfig : Type*) where
  probeAction : QFT.PathIntegral.ComplexActionFunctional FieldConfig
  coulombAction : QFT.PathIntegral.ComplexActionFunctional FieldConfig
  probeAction_eq_coulombAction :
    ∀ cfg : FieldConfig, probeAction.eval cfg = coulombAction.eval cfg

/-- Coordinate data for the Poincare-to-global Euclidean AdS map. -/
structure PoincareGlobalCoordinateData where
  euclideanTime : ScalingDimension
  radialNorm : ScalingDimension
  poincareZ : ScalingDimension
  rho : ScalingDimension
  poincareZ_pos : poincareZ > 0
  radialNorm_nonneg : radialNorm ≥ 0
  exp_euclideanTime_eq_radius :
    Real.exp euclideanTime = Real.sqrt (radialNorm ^ (2 : ℕ) + poincareZ ^ (2 : ℕ))
  tanh_rho_eq_ratio :
    Real.tanh rho = radialNorm / Real.sqrt (radialNorm ^ (2 : ℕ) + poincareZ ^ (2 : ℕ))

/-- State/operator map data for global AdS energy (in AdS units) and CFT dimension. -/
structure StateOperatorMapData where
  operatorDimension : ScalingDimension
  globalAdSEnergyInAdSUnits : ScalingDimension
  globalAdSEnergy_eq_operatorDimension :
    globalAdSEnergyInAdSUnits = operatorDimension

/-- Global holographic-dictionary data at generating-functional level. -/
structure AdSCFTDictionaryData (Source : Type*) where
  qgPartitionFunctional : Source → ComplexAmplitude
  cftGeneratingFunctional : Source → ComplexAmplitude
  partitionFunctional_eq_generatingFunctional :
    ∀ source : Source, qgPartitionFunctional source = cftGeneratingFunctional source

/-- Supergraviton chiral-primary law data in `N=4` SYM. -/
structure SupergravitonChiralPrimaryData where
  n : ℕ
  conformalWeight : ScalingDimension
  rSymmetryDynkin : ℕ × ℕ × ℕ
  protectedSector : AdSCFTProtectedSectorLabel
  rSymmetryDynkin_eq : rSymmetryDynkin = (0, n, 0)
  conformalWeight_eq : conformalWeight = (n : ℝ)
  halfBpsProtected :
    protectedSector = AdSCFTProtectedSectorLabel.halfBpsChiralPrimary

/-- Massive-string scaling law data at large 't Hooft coupling. -/
structure MassiveStringScalingData where
  excitationLevel : ℕ
  tHooftCoupling : DimensionlessCoupling
  conformalWeight : ScalingDimension
  tHooftCoupling_pos : tHooftCoupling > 0
  conformalWeight_eq_strong_coupling :
    conformalWeight =
      2 * Real.sqrt (excitationLevel : ℝ) * Real.sqrt (Real.sqrt tHooftCoupling)

/-- Large-spin folded-string twist law data. -/
structure SpinningStringTwistData where
  tHooftCoupling : DimensionlessCoupling
  spin : ScalingDimension
  twist : ScalingDimension
  tHooftCoupling_pos : tHooftCoupling > 0
  spin_pos : spin > 0
  spin_gt_sqrt_tHooftCoupling : spin > Real.sqrt tHooftCoupling
  twist_eq_large_spin :
    twist =
      (Real.sqrt tHooftCoupling / Real.pi) *
        Real.log (spin / Real.sqrt tHooftCoupling)

/-- Giant-graviton law data for BPS relation and operator dual. -/
structure GiantGravitonData where
  rankN : ℕ
  angularMomentum : ScalingDimension
  energy : ScalingDimension
  polarAngle : Angle
  maximalOperatorDual : GiantGravitonOperatorDualLabel
  submaximalOperatorDual : GiantGravitonOperatorDualLabel
  energy_eq_angularMomentum : energy = angularMomentum
  angularMomentum_eq_bps :
    angularMomentum = (rankN : ℝ) * (Real.sin polarAngle) ^ (2 : ℕ)
  maximalGiantMatchesDeterminantOperator_of_saturates :
    angularMomentum = (rankN : ℝ) →
      maximalOperatorDual = GiantGravitonOperatorDualLabel.determinantOperator
  submaximalGiantMatchesSubdeterminantOperator_of_below_rank :
    angularMomentum < (rankN : ℝ) →
      submaximalOperatorDual = GiantGravitonOperatorDualLabel.subdeterminantOperator

/-- Hawking-Page thermodynamic saddle law data in AdS5. -/
structure HawkingPageTransitionData where
  beta : InverseTemperatureScale
  horizonRadius : LengthScale
  criticalHorizonRadius : LengthScale
  fiveDimGravityCoupling : GravitationalCouplingScale
  euclideanActionShift : ActionScale
  criticalBeta : InverseTemperatureScale
  horizonRadius_pos : horizonRadius > 0
  criticalHorizonRadius_pos : criticalHorizonRadius > 0
  fiveDimGravityCoupling_pos : fiveDimGravityCoupling > 0
  beta_eq_horizonRadius :
    beta = (((2 * Real.pi * horizonRadius) /
      (1 + 2 * horizonRadius ^ (2 : ℕ))) : InverseTemperatureScale)
  criticalHorizonRadius_sq_eq_one :
    criticalHorizonRadius ^ (2 : ℕ) = 1
  criticalBeta_eq_criticalHorizonRadius :
    criticalBeta = (((2 * Real.pi * criticalHorizonRadius) /
      (1 + 2 * criticalHorizonRadius ^ (2 : ℕ))) : InverseTemperatureScale)
  euclideanActionShift_eq :
    euclideanActionShift =
      (((Real.pi ^ (2 : ℕ) : ℝ) : Dimful) * beta /
        fiveDimGravityCoupling ^ (2 : ℕ)) *
        horizonRadius ^ (2 : ℕ) * (horizonRadius ^ (2 : ℕ) - 1)

/-- Strong-coupling thermal free-energy coefficient law data for `N=4` SYM. -/
structure NFourThermalStrongCouplingData where
  freeEnergyDensityCoefficient : ScalingDimension
  freeEnergyDensityCoefficient_eq :
    freeEnergyDensityCoefficient = Real.pi ^ (2 : ℕ) / 8

end PhysicsLogic.StringTheory
