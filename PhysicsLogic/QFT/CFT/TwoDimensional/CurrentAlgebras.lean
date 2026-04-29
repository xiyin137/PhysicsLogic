import PhysicsLogic.Assumptions
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.QFT.CFT.TwoDimensional

set_option autoImplicit false

/-- Endomorphism algebra used for operator-valued CFT mode interfaces. -/
abbrev ModeEndomorphism (H : Type*) [AddCommGroup H] [Module ℂ H] := Module.End ℂ H

/-- Kronecker delta on integer mode labels. -/
def kroneckerDeltaInt (m n : ℤ) : ℝ :=
  if m = n then 1 else 0

/-- Bosonic AdS3 `SL(2,R)` WZW data in the 2D CFT lane. -/
structure AdS3Sl2BosonicWzwData where
  levelK : ScalingDimension
  radius : LengthScale
  alphaPrime : StringSlope
  levelK_gt_two : levelK > 2
  radius_pos : radius > 0
  alphaPrime_pos : alphaPrime > 0
  levelK_eq : levelK = radius ^ (2 : Nat) / alphaPrime

/-- AdS3 `SL(2,R)` spectral-flow data for affine currents and Sugawara Virasoro modes. -/
structure AdS3Sl2SpectralFlowData where
  levelK : ScalingDimension
  flowW : ℤ
  jPlusModeEigenvalue : ℤ → ℂ
  jMinusModeEigenvalue : ℤ → ℂ
  jThreeModeEigenvalue : ℤ → ℝ
  virasoroModeEigenvalue : ℤ → ℝ
  flowedJPlusModeEigenvalue : ℤ → ℂ
  flowedJMinusModeEigenvalue : ℤ → ℂ
  flowedJThreeModeEigenvalue : ℤ → ℝ
  flowedVirasoroModeEigenvalue : ℤ → ℝ
  levelK_gt_two : levelK > 2
  flowedJPlusModeEigenvalue_eq :
    forall n : ℤ, flowedJPlusModeEigenvalue n = jPlusModeEigenvalue (n + flowW)
  flowedJMinusModeEigenvalue_eq :
    forall n : ℤ, flowedJMinusModeEigenvalue n = jMinusModeEigenvalue (n - flowW)
  flowedJThreeModeEigenvalue_eq :
    forall n : ℤ,
      flowedJThreeModeEigenvalue n =
        jThreeModeEigenvalue n - (levelK / 2) * (flowW : ℝ) * kroneckerDeltaInt n 0
  flowedVirasoroModeEigenvalue_eq :
    forall n : ℤ,
      flowedVirasoroModeEigenvalue n =
        virasoroModeEigenvalue n + (flowW : ℝ) * jThreeModeEigenvalue n -
          (levelK / 4) * (flowW : ℝ) ^ (2 : Nat) * kroneckerDeltaInt n 0

/-- Operator-valued AdS3 `SL(2,R)` spectral-flow data:
affine-current and Virasoro modes act on a CFT state space. -/
structure AdS3Sl2SpectralFlowOperatorData
    (H : Type*) [AddCommGroup H] [Module ℂ H] where
  levelK : ScalingDimension
  flowW : ℤ
  jPlusMode : ℤ → ModeEndomorphism H
  jMinusMode : ℤ → ModeEndomorphism H
  jThreeMode : ℤ → ModeEndomorphism H
  virasoroMode : ℤ → ModeEndomorphism H
  flowedJPlusMode : ℤ → ModeEndomorphism H
  flowedJMinusMode : ℤ → ModeEndomorphism H
  flowedJThreeMode : ℤ → ModeEndomorphism H
  flowedVirasoroMode : ℤ → ModeEndomorphism H
  levelK_gt_two : levelK > 2
  flowedJPlusMode_eq : forall n : ℤ, flowedJPlusMode n = jPlusMode (n + flowW)
  flowedJMinusMode_eq : forall n : ℤ, flowedJMinusMode n = jMinusMode (n - flowW)
  flowedJThreeMode_eq :
    forall n : ℤ,
      flowedJThreeMode n =
        jThreeMode n -
          ((((levelK / 2) * (flowW : ℝ) * kroneckerDeltaInt n 0 : ℝ) : ℂ) •
            (1 : ModeEndomorphism H))
  flowedVirasoroMode_eq :
    forall n : ℤ,
      flowedVirasoroMode n =
        virasoroMode n + ((flowW : ℂ) • jThreeMode n) -
          ((((levelK / 4) * (flowW : ℝ) ^ (2 : Nat) * kroneckerDeltaInt n 0 : ℝ) : ℂ) •
            (1 : ModeEndomorphism H))

/-- AdS3 representation-window data for discrete/continuous spectral-flow sectors. -/
structure AdS3Sl2RepresentationSpectrumData where
  levelK : ScalingDimension
  jDiscrete : ScalingDimension
  jReflected : ScalingDimension
  jContinuousRealPart : ScalingDimension
  continuousParameter : ScalingDimension
  alphaParameter : ScalingDimension
  levelK_gt_two : levelK > 2
  jDiscrete_lower : (1 / 2 : ℝ) < jDiscrete
  jDiscrete_upper : jDiscrete < (levelK - 1) / 2
  jReflected_eq : jReflected = levelK / 2 - jDiscrete
  jReflected_lower : (1 / 2 : ℝ) < jReflected
  jReflected_upper : jReflected < (levelK - 1) / 2
  jContinuousRealPart_eq : jContinuousRealPart = (1 / 2 : ℝ)
  continuousParameter_nonneg : continuousParameter >= 0
  alphaParameter_nonneg : 0 <= alphaParameter
  alphaParameter_lt_one : alphaParameter < 1

/-- AdS3 bosonic mass-shell and spacetime scaling-data in the 2D CFT lane. -/
structure AdS3Sl2MassShellData where
  levelK : ScalingDimension
  spinJ : ScalingDimension
  mQuantum : ScalingDimension
  flowW : ℤ
  currentDescendantLevel : ScalingDimension
  virasoroDescendantLevel : ScalingDimension
  internalWeight : ScalingDimension
  j0Three : ScalingDimension
  spacetimeScalingDimension : ScalingDimension
  spacetimeSpin : ScalingDimension
  levelK_gt_two : levelK > 2
  currentDescendantLevel_nonneg : currentDescendantLevel >= 0
  virasoroDescendantLevel_nonneg : virasoroDescendantLevel >= 0
  internalWeight_nonneg : internalWeight >= 0
  j0Three_eq : j0Three = mQuantum + (levelK / 2) * (flowW : ℝ)
  spacetime_scaling_relation : (spacetimeScalingDimension + spacetimeSpin) / 2 = j0Three
  mass_shell_eq :
    -(spinJ * (spinJ - 1)) / (levelK - 2)
      - (flowW : ℝ) * mQuantum
      - (levelK / 4) * (flowW : ℝ) ^ (2 : Nat)
      + currentDescendantLevel + virasoroDescendantLevel + internalWeight - 1 = 0

/-- Purely `(NS,NS)` AdS3xS3xM4 worldsheet matter-SCFT data. -/
structure AdS3NsnsWorldsheetMatterData where
  levelK : ScalingDimension
  radius : LengthScale
  alphaPrime : StringSlope
  slCentralCharge : CentralCharge
  suCentralCharge : CentralCharge
  internalCentralCharge : CentralCharge
  totalMatterCentralCharge : CentralCharge
  levelK_pos : levelK > 0
  radius_pos : radius > 0
  alphaPrime_pos : alphaPrime > 0
  radius_sq_eq : radius ^ (2 : Nat) = levelK * alphaPrime
  slCentralCharge_eq : slCentralCharge = 3 * (levelK + 2) / levelK + (3 / 2 : ℝ)
  suCentralCharge_eq : suCentralCharge = 3 * (levelK - 2) / levelK + (3 / 2 : ℝ)
  internalCentralCharge_eq : internalCentralCharge = 6
  totalMatterCentralCharge_sum :
    totalMatterCentralCharge = slCentralCharge + suCentralCharge + internalCentralCharge
  totalMatterCentralCharge_eq : totalMatterCentralCharge = 15

/-- Bosonic-level shifts used in supersymmetric AdS3/S3 WZW current-algebra construction. -/
structure AdS3NsnsAffineLevelShiftData where
  levelK : ScalingDimension
  slBosonicLevel : ScalingDimension
  suBosonicLevel : ScalingDimension
  slCurrentShiftByFermionBilinear : SourceClaim
  suCurrentShiftByFermionBilinear : SourceClaim
  levelK_gt_two : levelK > 2
  slBosonicLevel_eq : slBosonicLevel = levelK + 2
  suBosonicLevel_eq : suBosonicLevel = levelK - 2
  sl_current_shift_by_fermion_bilinear : slCurrentShiftByFermionBilinear
  su_current_shift_by_fermion_bilinear : suCurrentShiftByFermionBilinear

/-- Sign assignment data for Ramond spin fields in the AdS3/S3/T4 worldsheet SCFT. -/
structure AdS3NsnsSpinFieldGsoData where
  epsilon1 : ℤ
  epsilon2 : ℤ
  epsilon3 : ℤ
  epsilon4 : ℤ
  epsilon5 : ℤ
  supersymmetryCurrentCount : Nat
  epsilon1_is_sign : epsilon1 = 1 \/ epsilon1 = -1
  epsilon2_is_sign : epsilon2 = 1 \/ epsilon2 = -1
  epsilon3_is_sign : epsilon3 = 1 \/ epsilon3 = -1
  epsilon4_is_sign : epsilon4 = 1 \/ epsilon4 = -1
  epsilon5_is_sign : epsilon5 = 1 \/ epsilon5 = -1
  epsilon123_product_eq : epsilon1 * epsilon2 * epsilon3 = 1
  epsilon45_product_eq : epsilon4 * epsilon5 = 1
  supersymmetryCurrentCount_eq : supersymmetryCurrentCount = 16

/-- Spectral-flow data for the supersymmetric `hatSL(2)_k` algebra in the `(NS,NS)` sector. -/
structure AdS3NsnsSl2SpectralFlowData where
  levelK : ScalingDimension
  flowW : ℤ
  psiPlusModeEigenvalue : ℚ → ℂ
  psiMinusModeEigenvalue : ℚ → ℂ
  psiThreeModeEigenvalue : ℚ → ℂ
  currentPlusModeEigenvalue : ℤ → ℂ
  currentMinusModeEigenvalue : ℤ → ℂ
  currentThreeModeEigenvalue : ℤ → ℝ
  virasoroModeEigenvalue : ℤ → ℝ
  supercurrentModeEigenvalue : ℚ → ℂ
  flowedPsiPlusModeEigenvalue : ℚ → ℂ
  flowedPsiMinusModeEigenvalue : ℚ → ℂ
  flowedPsiThreeModeEigenvalue : ℚ → ℂ
  flowedCurrentPlusModeEigenvalue : ℤ → ℂ
  flowedCurrentMinusModeEigenvalue : ℤ → ℂ
  flowedCurrentThreeModeEigenvalue : ℤ → ℝ
  flowedVirasoroModeEigenvalue : ℤ → ℝ
  flowedSupercurrentModeEigenvalue : ℚ → ℂ
  levelK_pos : levelK > 0
  flowedPsiPlusModeEigenvalue_eq :
    forall r : ℚ, flowedPsiPlusModeEigenvalue r = psiPlusModeEigenvalue (r + (flowW : ℚ))
  flowedPsiMinusModeEigenvalue_eq :
    forall r : ℚ, flowedPsiMinusModeEigenvalue r = psiMinusModeEigenvalue (r - (flowW : ℚ))
  flowedPsiThreeModeEigenvalue_eq :
    forall r : ℚ, flowedPsiThreeModeEigenvalue r = psiThreeModeEigenvalue r
  flowedCurrentPlusModeEigenvalue_eq :
    forall n : ℤ, flowedCurrentPlusModeEigenvalue n = currentPlusModeEigenvalue (n + flowW)
  flowedCurrentMinusModeEigenvalue_eq :
    forall n : ℤ, flowedCurrentMinusModeEigenvalue n = currentMinusModeEigenvalue (n - flowW)
  flowedCurrentThreeModeEigenvalue_eq :
    forall n : ℤ,
      flowedCurrentThreeModeEigenvalue n =
        currentThreeModeEigenvalue n - (levelK / 2) * (flowW : ℝ) * kroneckerDeltaInt n 0
  flowedVirasoroModeEigenvalue_eq :
    forall n : ℤ,
      flowedVirasoroModeEigenvalue n =
        virasoroModeEigenvalue n + (flowW : ℝ) * currentThreeModeEigenvalue n -
          (levelK / 4) * (flowW : ℝ) ^ (2 : Nat) * kroneckerDeltaInt n 0
  flowedSupercurrentModeEigenvalue_eq :
    forall r : ℚ,
      flowedSupercurrentModeEigenvalue r =
        supercurrentModeEigenvalue r + ((flowW : ℂ) * psiThreeModeEigenvalue r)

/-- Operator-valued spectral-flow data for the supersymmetric `hatSL(2)_k` algebra. -/
structure AdS3NsnsSl2SpectralFlowOperatorData
    (H : Type*) [AddCommGroup H] [Module ℂ H] where
  levelK : ScalingDimension
  flowW : ℤ
  psiPlusMode : ℚ → ModeEndomorphism H
  psiMinusMode : ℚ → ModeEndomorphism H
  psiThreeMode : ℚ → ModeEndomorphism H
  currentPlusMode : ℤ → ModeEndomorphism H
  currentMinusMode : ℤ → ModeEndomorphism H
  currentThreeMode : ℤ → ModeEndomorphism H
  virasoroMode : ℤ → ModeEndomorphism H
  supercurrentMode : ℚ → ModeEndomorphism H
  flowedPsiPlusMode : ℚ → ModeEndomorphism H
  flowedPsiMinusMode : ℚ → ModeEndomorphism H
  flowedPsiThreeMode : ℚ → ModeEndomorphism H
  flowedCurrentPlusMode : ℤ → ModeEndomorphism H
  flowedCurrentMinusMode : ℤ → ModeEndomorphism H
  flowedCurrentThreeMode : ℤ → ModeEndomorphism H
  flowedVirasoroMode : ℤ → ModeEndomorphism H
  flowedSupercurrentMode : ℚ → ModeEndomorphism H
  levelK_pos : levelK > 0
  flowedPsiPlusMode_eq :
    forall r : ℚ, flowedPsiPlusMode r = psiPlusMode (r + (flowW : ℚ))
  flowedPsiMinusMode_eq :
    forall r : ℚ, flowedPsiMinusMode r = psiMinusMode (r - (flowW : ℚ))
  flowedPsiThreeMode_eq : forall r : ℚ, flowedPsiThreeMode r = psiThreeMode r
  flowedCurrentPlusMode_eq :
    forall n : ℤ, flowedCurrentPlusMode n = currentPlusMode (n + flowW)
  flowedCurrentMinusMode_eq :
    forall n : ℤ, flowedCurrentMinusMode n = currentMinusMode (n - flowW)
  flowedCurrentThreeMode_eq :
    forall n : ℤ,
      flowedCurrentThreeMode n =
        currentThreeMode n -
          ((((levelK / 2) * (flowW : ℝ) * kroneckerDeltaInt n 0 : ℝ) : ℂ) •
            (1 : ModeEndomorphism H))
  flowedVirasoroMode_eq :
    forall n : ℤ,
      flowedVirasoroMode n =
        virasoroMode n + ((flowW : ℂ) • currentThreeMode n) -
          ((((levelK / 4) * (flowW : ℝ) ^ (2 : Nat) * kroneckerDeltaInt n 0 : ℝ) : ℂ) •
            (1 : ModeEndomorphism H))
  flowedSupercurrentMode_eq :
    forall r : ℚ,
      flowedSupercurrentMode r = supercurrentMode r + ((flowW : ℂ) • psiThreeMode r)

/-- `(NS,NS)` superstring mass-shell/BPS data in the AdS3/S3/M4 worldsheet SCFT. -/
structure AdS3NsnsSuperstringMassShellData where
  levelK : ScalingDimension
  spinJ : ScalingDimension
  mQuantum : ScalingDimension
  flowW : ℤ
  adsDescendantLevel : ScalingDimension
  suDescendantLevel : ScalingDimension
  internalWeight : ScalingDimension
  suSpin : ScalingDimension
  j0Three : ScalingDimension
  flowedLZero : ScalingDimension
  levelK_pos : levelK > 0
  adsDescendantLevel_nonneg : adsDescendantLevel >= 0
  suDescendantLevel_nonneg : suDescendantLevel >= 0
  internalWeight_nonneg : internalWeight >= 0
  j0Three_eq : j0Three = mQuantum + (levelK / 2) * (flowW : ℝ)
  flowedLZero_eq :
    flowedLZero =
      -(spinJ * (spinJ - 1)) / levelK -
        (flowW : ℝ) * mQuantum -
        (levelK / 4) * (flowW : ℝ) ^ (2 : Nat) +
        adsDescendantLevel
  mass_shell_eq : flowedLZero + suDescendantLevel + internalWeight = (1 / 2 : ℝ)
  bps_lower_bound : j0Three >= suSpin + internalWeight

/-- Mixed `(NS,NS)`/`(R,R)` AdS3 worldsheet deformation data in the 2D-CFT lane. -/
structure AdS3MixedFluxWorldsheetData where
  stringCoupling : DimensionlessCoupling
  alphaPrime : StringSlope
  nsFluxK5 : ℕ
  rrFluxQ5 : ℕ
  radius : LengthScale
  mu : ScalingDimension
  longStringContinuumPresent : SourceClaim
  longStringSpectrumDiscrete : SourceClaim
  shortLongDistinctionSharp : SourceClaim
  longStringsReachBoundaryAtFiniteEnergy : SourceClaim
  nsnsLongStringThresholdDimension : ScalingDimension
  stringCoupling_pos : stringCoupling > 0
  alphaPrime_pos : alphaPrime > 0
  nsFluxK5_pos : nsFluxK5 > 0
  radius_pos : radius > 0
  radius_sq_eq :
    radius ^ (2 : Nat) =
      alphaPrime *
        Real.sqrt
          ((nsFluxK5 : ℝ) ^ (2 : Nat) +
            (stringCoupling * (rrFluxQ5 : ℝ)) ^ (2 : Nat))
  mu_eq : mu = stringCoupling * (rrFluxQ5 : ℝ) / (nsFluxK5 : ℝ)
  long_string_continuum_if_nsns : mu = 0 -> longStringContinuumPresent
  long_string_discrete_not_nsns : mu = 0 -> ¬ longStringSpectrumDiscrete
  short_long_sharp_if_nsns : mu = 0 -> shortLongDistinctionSharp
  long_strings_reach_boundary_if_nsns : mu = 0 -> longStringsReachBoundaryAtFiniteEnergy
  nsnsLongStringThresholdDimension_eq :
    mu = 0 -> nsnsLongStringThresholdDimension = (nsFluxK5 : ℝ) / 2
  long_string_continuum_not_if_mixed : mu ≠ 0 -> ¬ longStringContinuumPresent
  long_string_discrete_if_mixed : mu ≠ 0 -> longStringSpectrumDiscrete
  long_strings_reach_boundary_not_if_mixed :
    mu ≠ 0 -> ¬ longStringsReachBoundaryAtFiniteEnergy
  short_long_sharp_not_if_mixed : mu ≠ 0 -> ¬ shortLongDistinctionSharp

/-- Data for the mixed-flux parameter-definition block `mu = g_B Q5 / K5`, `k = K5`
in the QFT lane. -/
structure AdS3MixedFluxMuKDefinitionCftData where
  stringCoupling : DimensionlessCoupling
  rrFluxQ5 : ℕ
  nsFluxK5 : ℕ
  mu : ScalingDimension
  levelK : ScalingDimension
  stringCoupling_pos : stringCoupling > 0
  rrFluxQ5_pos : rrFluxQ5 > 0
  nsFluxK5_pos : nsFluxK5 > 0
  levelK_pos : levelK > 0
  levelK_eq : levelK = (nsFluxK5 : ℝ)
  mu_eq : mu = stringCoupling * (rrFluxQ5 : ℝ) / (nsFluxK5 : ℝ)

/-- Data for the mixed-flux pulsating turning-point relation in the QFT lane. -/
structure AdS3MixedFluxPulsatingTurningPointCftData where
  alphaPrime : StringSlope
  radiusSquared : StringSlope
  k5Flux : FluxQuantum
  maximalRadius : LengthScale
  turningPointScalingDimension : ScalingDimension
  radialVelocityAtTurningPoint : VelocitySquared
  maximalRadiusIsTurningPoint : SourceClaim
  alphaPrime_pos : alphaPrime > 0
  radiusSquared_pos : radiusSquared > 0
  k5Flux_pos : k5Flux > 0
  maximalRadius_nonneg : maximalRadius >= 0
  maximal_radius_is_turning_point : maximalRadiusIsTurningPoint
  radialVelocityAtTurningPoint_eq : radialVelocityAtTurningPoint = 0
  turningPointScalingDimension_eq :
    turningPointScalingDimension =
      (radiusSquared / alphaPrime).value * maximalRadius.value *
        Real.sqrt (1 + maximalRadius.value ^ (2 : Nat)) -
        k5Flux * maximalRadius.value ^ (2 : Nat)

/-- Data for mixed-flux pulsating integral quantization in the QFT lane. -/
structure AdS3MixedFluxPulsatingIntegralQuantizationCftData where
  alphaPrime : StringSlope
  radiusSquared : StringSlope
  excitationNumber : ℤ
  maximalRadius : LengthScale
  bohrSommerfeldPeriod : Angle
  bohrSommerfeldPeriodRepresentsTwoPi : SourceClaim
  bohrSommerfeldIntegral : Angle
  alphaPrime_pos : alphaPrime > 0
  radiusSquared_pos : radiusSquared > 0
  maximalRadius_nonneg : maximalRadius >= 0
  excitationNumber_nonneg : (excitationNumber : ScalingDimension) >= 0
  bohrSommerfeldPeriod_pos : bohrSommerfeldPeriod > 0
  bohr_sommerfeld_period_represents_two_pi : bohrSommerfeldPeriodRepresentsTwoPi
  bohrSommerfeldIntegral_eq :
    bohrSommerfeldIntegral = bohrSommerfeldPeriod * (excitationNumber : ScalingDimension)

/-- Data for mixed-flux pulsating Bohr-Sommerfeld quantization in the QFT lane. -/
structure AdS3MixedFluxPulsatingBohrSommerfeldCftData where
  turningPoint : AdS3MixedFluxPulsatingTurningPointCftData
  integral : AdS3MixedFluxPulsatingIntegralQuantizationCftData
  alphaPrime_eq : turningPoint.alphaPrime = integral.alphaPrime
  radiusSquared_eq : turningPoint.radiusSquared = integral.radiusSquared
  maximalRadius_eq : turningPoint.maximalRadius = integral.maximalRadius

/-- Semiclassical circular-pulsating spectrum data in mixed-flux AdS3 backgrounds. -/
structure AdS3MixedFluxPulsatingSpectrumData where
  excitationNumber : ScalingDimension
  levelK : ScalingDimension
  mu : ScalingDimension
  delta : ScalingDimension
  excitationNumber_pos : excitationNumber > 0
  levelK_pos : levelK > 0
  mu_nonneg : mu >= 0
  delta_eq :
    delta =
      -2 * excitationNumber + 2 * Real.sqrt (excitationNumber * levelK) +
        mu ^ (2 : Nat) *
          (Real.sqrt (excitationNumber * levelK) / 2 +
            (2 * excitationNumber * levelK -
                3 * excitationNumber * Real.sqrt (excitationNumber * levelK)) /
              (2 * (2 * Real.sqrt excitationNumber - Real.sqrt levelK) ^ (2 : Nat)))

/-- Data for compositional reconstruction of the mixed-flux small-`mu`
circular-pulsating spectrum from the `mu`/`k` definition and Bohr-Sommerfeld
units in the QFT lane. -/
structure AdS3MixedFluxPulsatingSpectrumCompositionalData where
  muK : AdS3MixedFluxMuKDefinitionCftData
  bohr : AdS3MixedFluxPulsatingBohrSommerfeldCftData
  spectrum : AdS3MixedFluxPulsatingSpectrumData
  spectrum_levelK_eq : spectrum.levelK = muK.levelK
  spectrum_mu_eq : spectrum.mu = muK.mu
  spectrum_excitationNumber_eq :
    spectrum.excitationNumber = (bohr.integral.excitationNumber : ScalingDimension)
  bohr_excitationNumber_pos : (bohr.integral.excitationNumber : ScalingDimension) > 0

/-- Data for the mixed-flux pulsating-threshold relation in the QFT lane. -/
structure AdS3MixedFluxPulsatingThresholdCftData where
  excitationNumber : ScalingDimension
  levelK : ScalingDimension
  poleExcitationNumber : ScalingDimension
  muOrderTwoCorrectionDenominator : ScalingDimension
  shortStringScalingDimensionAtPole : ScalingDimension
  nsnsLongStringThresholdDimension : ScalingDimension
  excitationNumber_pos : excitationNumber > 0
  levelK_pos : levelK > 0
  poleExcitationNumber_eq : poleExcitationNumber = levelK / 4
  muOrderTwoCorrectionDenominator_eq :
    muOrderTwoCorrectionDenominator = 2 * Real.sqrt excitationNumber - Real.sqrt levelK
  denominator_zero_at_pole :
    excitationNumber = poleExcitationNumber -> muOrderTwoCorrectionDenominator = 0
  shortStringScalingDimensionAtPole_eq :
    shortStringScalingDimensionAtPole =
      -2 * poleExcitationNumber + 2 * Real.sqrt (poleExcitationNumber * levelK)
  nsnsLongStringThresholdDimension_eq : nsnsLongStringThresholdDimension = levelK / 2
  short_string_hits_threshold :
    shortStringScalingDimensionAtPole = nsnsLongStringThresholdDimension

/-- `(NS,NS)/(R,R)` mixed-flux RR-deformation data in the worldsheet-SFT/CFT lane. -/
structure AdS3MixedFluxSftRrDeformationCftData where
  mu : ScalingDimension
  levelK : ScalingDimension
  firstOrderRrVertex : SourceClaim
  projectedTwoStringBracketVanishesAtFiniteK : SourceClaim
  secondOrderFieldSetToZero : SourceClaim
  secondOrderCorrectionUsesSiegelResolvent : SourceClaim
  secondOrderEquationCoefficient : ScalingDimension
  largeKNormalizationMatching : SourceClaim
  mu_nonneg : mu >= 0
  levelK_pos : levelK > 0
  first_order_rr_vertex : firstOrderRrVertex
  projected_two_string_bracket_vanishes_at_finite_k :
    projectedTwoStringBracketVanishesAtFiniteK
  second_order_field_set_to_zero : secondOrderFieldSetToZero
  second_order_correction_uses_siegel_resolvent : secondOrderCorrectionUsesSiegelResolvent
  secondOrderEquationCoefficient_eq : secondOrderEquationCoefficient = (-(1 / 2 : ℝ))
  large_k_normalization_matching : largeKNormalizationMatching

/-- Mass-shift data from RR-deformation four-point amplitudes in mixed-flux AdS3. -/
structure AdS3MixedFluxMassShiftFromFourPointCftData where
  mu : ScalingDimension
  alphaPrime : StringSlope
  scalingDimensionMu : ScalingDimension
  scalingDimensionZero : ScalingDimension
  massSquaredShift : MassSquaredScale
  fourPointAmplitude : ScalingDimension
  noZeroWeightInWOneBracket : SourceClaim
  noZeroWeightInNestedBracket : SourceClaim
  mu_nonneg : mu >= 0
  alphaPrime_pos : alphaPrime > 0
  no_zero_weight_in_w_one_bracket : noZeroWeightInWOneBracket
  no_zero_weight_in_nested_bracket : noZeroWeightInNestedBracket
  scalingDimensionMu_eq :
    scalingDimensionMu = scalingDimensionZero - ((alphaPrime * massSquaredShift).value / 2)
  massSquaredShift_eq :
    massSquaredShift.value = mu ^ (2 : Nat) * fourPointAmplitude / alphaPrime.value

/-- Data for consistency between mixed-flux semiclassical circular-pulsating
shifts and RR four-point mass-shift relations in the QFT lane. -/
structure AdS3MixedFluxPulsatingMassShiftConsistencyCftData where
  spectrum : AdS3MixedFluxPulsatingSpectrumData
  massShift : AdS3MixedFluxMassShiftFromFourPointCftData
  mu_eq : spectrum.mu = massShift.mu
  delta_eq : spectrum.delta = massShift.scalingDimensionMu
  scalingDimensionZero_eq :
    massShift.scalingDimensionZero =
      -2 * spectrum.excitationNumber +
        2 * Real.sqrt (spectrum.excitationNumber * spectrum.levelK)

/-- Derive the induced RR mass shift from the QFT-lane circular-pulsating and
four-point mass-shift relations. -/
theorem ads3_mixed_flux_pulsating_mass_shift_formula_cft
    (data : AdS3MixedFluxPulsatingMassShiftConsistencyCftData) :
    data.massShift.massSquaredShift.value =
      -(2 / data.massShift.alphaPrime.value) *
        (data.spectrum.delta - data.massShift.scalingDimensionZero) := by
  have h_dim_delta :
      data.spectrum.delta =
        data.massShift.scalingDimensionZero -
          ((data.massShift.alphaPrime * data.massShift.massSquaredShift).value / 2) := by
    simpa [data.delta_eq] using data.massShift.scalingDimensionMu_eq
  have h_mul :
      ((data.massShift.alphaPrime * data.massShift.massSquaredShift).value / 2) =
        data.massShift.scalingDimensionZero - data.spectrum.delta := by
    linarith [h_dim_delta]
  have h_mul2 :
      data.massShift.alphaPrime.value * data.massShift.massSquaredShift.value =
        2 * (data.massShift.scalingDimensionZero - data.spectrum.delta) := by
    have h_mul_val :
        data.massShift.alphaPrime.value * data.massShift.massSquaredShift.value / 2 =
          data.massShift.scalingDimensionZero - data.spectrum.delta := by
      simpa using h_mul
    nlinarith [h_mul_val]
  have h_alpha_pos_real : 0 < data.massShift.alphaPrime.value := by
    have h_alpha_pos := data.massShift.alphaPrime_pos
    change (0 : StringSlope).value < data.massShift.alphaPrime.value at h_alpha_pos
    simpa using h_alpha_pos
  have h_alpha_ne : data.massShift.alphaPrime.value ≠ 0 := ne_of_gt h_alpha_pos_real
  have h_mass_formula_pos :
      data.massShift.massSquaredShift.value =
        (2 / data.massShift.alphaPrime.value) *
          (data.massShift.scalingDimensionZero - data.spectrum.delta) := by
    field_simp [h_alpha_ne]
    simpa [mul_comm] using h_mul2
  have h_mass_formula :
      data.massShift.massSquaredShift.value =
        -(2 / data.massShift.alphaPrime.value) *
          (data.spectrum.delta - data.massShift.scalingDimensionZero) := by
    calc
      data.massShift.massSquaredShift.value =
          (2 / data.massShift.alphaPrime.value) *
            (data.massShift.scalingDimensionZero - data.spectrum.delta) := h_mass_formula_pos
      _ = -(2 / data.massShift.alphaPrime.value) *
            (data.spectrum.delta - data.massShift.scalingDimensionZero) := by ring
  exact h_mass_formula

/-- Finite-`k` WZW four-point-reduction data in the mixed-flux AdS3 QFT lane. -/
structure AdS3MixedFluxFiniteKWzwFourPointReductionCftData where
  levelK : ScalingDimension
  mu : ScalingDimension
  slBosonicLevel : ScalingDimension
  suBosonicLevel : ScalingDimension
  usesSlFundamentalPair : SourceClaim
  usesSuFundamentalPair : SourceClaim
  usesSlGenericPair : SourceClaim
  usesSuGenericPair : SourceClaim
  reductionToSlFourPointFunctions : SourceClaim
  reductionToSuFourPointFunctions : SourceClaim
  largeKFiniteNOverKAgreementWithSemiclassical : SourceClaim
  levelK_gt_two : levelK > 2
  mu_nonneg : mu >= 0
  slBosonicLevel_eq : slBosonicLevel = levelK + 2
  suBosonicLevel_eq : suBosonicLevel = levelK - 2
  uses_sl_fundamental_pair : usesSlFundamentalPair
  uses_su_fundamental_pair : usesSuFundamentalPair
  uses_sl_generic_pair : usesSlGenericPair
  uses_su_generic_pair : usesSuGenericPair
  reduction_to_sl_four_point_functions : reductionToSlFourPointFunctions
  reduction_to_su_four_point_functions : reductionToSuFourPointFunctions
  large_k_agrees_with_semiclassical : largeKFiniteNOverKAgreementWithSemiclassical

/-- Finite-`k` WZW OPE-constant normalization data in the mixed-flux AdS3 QFT lane. -/
structure AdS3MixedFluxWzwOpeStructureConstantCftData where
  levelK : ScalingDimension
  cSuHalfHalfOne : OPECoefficient
  cSlMinusHalfMinusHalfMinusOne : OPECoefficient
  suIdentityOpeCoefficient : OPECoefficient
  slIdentityOpeCoefficient : OPECoefficient
  cSuLargeKAsymptoticValue : OPECoefficient
  cSlLargeKAsymptoticValue : OPECoefficient
  levelK_gt_three : levelK > 3
  suIdentityOpeCoefficient_eq : suIdentityOpeCoefficient = 1
  slIdentityOpeCoefficient_eq : slIdentityOpeCoefficient = 1
  cSuHalfHalfOne_pos : cSuHalfHalfOne > 0
  cSlMinusHalfMinusHalfMinusOne_pos : cSlMinusHalfMinusHalfMinusOne > 0
  cSlMinusHalfMinusHalfMinusOne_eq :
    cSlMinusHalfMinusHalfMinusOne = (4 / 3 : ℝ) / cSuHalfHalfOne
  cSuLargeKAsymptoticValue_eq : cSuLargeKAsymptoticValue = 2 / Real.sqrt 3
  cSlLargeKAsymptoticValue_eq : cSlLargeKAsymptoticValue = 2 / Real.sqrt 3

/-- Data for the explicit mixed-flux RR-deformation two-string bracket in the QFT lane. -/
structure AdS3MixedFluxRrTwoStringBracketCftData where
  levelK : ScalingDimension
  mu : ScalingDimension
  z0Abs : ℝ
  normalizationN1 : ℝ
  overallCoefficient : OPECoefficient
  cSlMinusHalfMinusHalfMinusOne : OPECoefficient
  cSuHalfHalfOne : OPECoefficient
  slPower : ScalingDimension
  suPower : ScalingDimension
  slRelativeSign : ℤ
  suRelativeSign : ℤ
  projectedZeroWeightVanishesAtFiniteK : SourceClaim
  levelK_pos : levelK > 0
  mu_nonneg : mu >= 0
  z0Abs_pos : z0Abs > 0
  normalizationN1_pos : normalizationN1 > 0
  cSlMinusHalfMinusHalfMinusOne_pos : cSlMinusHalfMinusHalfMinusOne > 0
  cSuHalfHalfOne_pos : cSuHalfHalfOne > 0
  overallCoefficient_eq : overallCoefficient = -16 * normalizationN1 ^ (2 : Nat)
  slPower_eq : slPower = -(4 / levelK)
  suPower_eq : suPower = 4 / levelK
  opposite_scaling_powers : suPower = -slPower
  slRelativeSign_eq : slRelativeSign = -1
  suRelativeSign_eq : suRelativeSign = 1
  projected_zero_weight_vanishes : projectedZeroWeightVanishesAtFiniteK

/-- Data for compositional reconstruction of the mixed-flux RR-deformation SFT
second-order block from explicit two-string-bracket data in the QFT lane. -/
structure AdS3MixedFluxSftRrSecondOrderCompositionalCftData where
  bracket : AdS3MixedFluxRrTwoStringBracketCftData
  sft : AdS3MixedFluxSftRrDeformationCftData
  levelK_eq : sft.levelK = bracket.levelK
  mu_eq : sft.mu = bracket.mu
  projectedBracket_eq :
    sft.projectedTwoStringBracketVanishesAtFiniteK =
      bracket.projectedZeroWeightVanishesAtFiniteK

/-- Data for compositional reconstruction of the mixed-flux RR-spectrum
correction in the QFT lane from SFT recursion, RR two-string bracket,
finite-`k` WZW reduction, and OPE-constant units. -/
structure AdS3MixedFluxRrSpectrumCorrectionCompositionalCftData where
  sft : AdS3MixedFluxSftRrDeformationCftData
  bracket : AdS3MixedFluxRrTwoStringBracketCftData
  reduction : AdS3MixedFluxFiniteKWzwFourPointReductionCftData
  ope : AdS3MixedFluxWzwOpeStructureConstantCftData
  massShift : AdS3MixedFluxMassShiftFromFourPointCftData
  massShift_mu_eq : massShift.mu = sft.mu
  sft_bracket_mu_eq : sft.mu = bracket.mu
  sft_reduction_mu_eq : sft.mu = reduction.mu
  sft_bracket_level_eq : sft.levelK = bracket.levelK
  sft_reduction_level_eq : sft.levelK = reduction.levelK
  sft_ope_level_eq : sft.levelK = ope.levelK
  bracket_sl_ope_eq :
    bracket.cSlMinusHalfMinusHalfMinusOne = ope.cSlMinusHalfMinusHalfMinusOne
  bracket_su_ope_eq : bracket.cSuHalfHalfOne = ope.cSuHalfHalfOne
  noZeroWeightInWOneBracket_eq :
    massShift.noZeroWeightInWOneBracket = bracket.projectedZeroWeightVanishesAtFiniteK
  noZeroWeightInNestedBracket_eq :
    massShift.noZeroWeightInNestedBracket = sft.projectedTwoStringBracketVanishesAtFiniteK

/-- Data for reconstructing mixed-flux RR-spectrum correction in the QFT lane
from the second-order RR-SFT compositional block plus finite-`k` WZW and OPE
units. -/
structure AdS3MixedFluxRrSpectrumFromSecondOrderCftData where
  secondOrder : AdS3MixedFluxSftRrSecondOrderCompositionalCftData
  reduction : AdS3MixedFluxFiniteKWzwFourPointReductionCftData
  ope : AdS3MixedFluxWzwOpeStructureConstantCftData
  massShift : AdS3MixedFluxMassShiftFromFourPointCftData
  massShift_mu_eq : massShift.mu = secondOrder.sft.mu
  sft_reduction_mu_eq : secondOrder.sft.mu = reduction.mu
  sft_reduction_level_eq : secondOrder.sft.levelK = reduction.levelK
  sft_ope_level_eq : secondOrder.sft.levelK = ope.levelK
  bracket_sl_ope_eq :
    secondOrder.bracket.cSlMinusHalfMinusHalfMinusOne = ope.cSlMinusHalfMinusHalfMinusOne
  bracket_su_ope_eq : secondOrder.bracket.cSuHalfHalfOne = ope.cSuHalfHalfOne
  noZeroWeightInWOneBracket_eq :
    massShift.noZeroWeightInWOneBracket =
      secondOrder.bracket.projectedZeroWeightVanishesAtFiniteK
  noZeroWeightInNestedBracket_eq :
    massShift.noZeroWeightInNestedBracket =
      secondOrder.sft.projectedTwoStringBracketVanishesAtFiniteK

/-- Data for end-to-end matching of semiclassical circular-pulsating shifts
with quantum RR four-point mass-shift corrections in the QFT lane. -/
structure AdS3MixedFluxSemiclassicalQuantumMatchCftData where
  spectrumCompositional : AdS3MixedFluxPulsatingSpectrumCompositionalData
  rrCompositional : AdS3MixedFluxRrSpectrumCorrectionCompositionalCftData
  consistency : AdS3MixedFluxPulsatingMassShiftConsistencyCftData
  consistency_spectrum_eq : consistency.spectrum = spectrumCompositional.spectrum
  consistency_massShift_eq : consistency.massShift = rrCompositional.massShift

/-- Derive the induced RR mass shift from end-to-end semiclassical/quantum
compositional match data in the QFT lane. -/
theorem ads3_mixed_flux_semiclassical_quantum_match_consistency_from_compositional_cft
    (data : AdS3MixedFluxSemiclassicalQuantumMatchCftData) :
    data.consistency.massShift.massSquaredShift.value =
      -(2 / data.consistency.massShift.alphaPrime.value) *
        (data.consistency.spectrum.delta -
          data.consistency.massShift.scalingDimensionZero) :=
  ads3_mixed_flux_pulsating_mass_shift_formula_cft data.consistency

/-- Data for end-to-end matching of semiclassical circular-pulsating shifts
with quantum RR four-point mass-shift corrections, using the second-order
RR-SFT-derived spectrum package in the QFT lane. -/
structure AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderCftData where
  spectrumCompositional : AdS3MixedFluxPulsatingSpectrumCompositionalData
  rrFromSecondOrder : AdS3MixedFluxRrSpectrumFromSecondOrderCftData
  consistency : AdS3MixedFluxPulsatingMassShiftConsistencyCftData
  consistency_spectrum_eq : consistency.spectrum = spectrumCompositional.spectrum
  consistency_massShift_eq : consistency.massShift = rrFromSecondOrder.massShift

/-- Derive the induced RR mass shift from end-to-end semiclassical/quantum
match data sourced from second-order RR-SFT units in the QFT lane. -/
theorem ads3_mixed_flux_semiclassical_quantum_match_consistency_from_second_order_cft
    (data : AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderCftData) :
    data.consistency.massShift.massSquaredShift.value =
      -(2 / data.consistency.massShift.alphaPrime.value) *
        (data.consistency.spectrum.delta -
          data.consistency.massShift.scalingDimensionZero) :=
  ads3_mixed_flux_pulsating_mass_shift_formula_cft data.consistency

end PhysicsLogic.QFT.CFT.TwoDimensional
