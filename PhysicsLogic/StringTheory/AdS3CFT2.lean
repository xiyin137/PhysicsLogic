import PhysicsLogic.StringTheory.SourceClaims
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-- Endomorphism algebra used for operator-valued worldsheet mode interfaces. -/
abbrev ModeEndomorphism (H : Type*) [AddCommGroup H] [Module ℂ H] := Module.End ℂ H

/-- Internal compact space choice for the D1-D5 system. -/
inductive D1D5InternalSpace where
  | t4
  | k3
  deriving DecidableEq, Repr

/-- D1/D5 charge and instanton-number data. -/
structure D1D5InstantonChargeData where
  q1 : ℕ
  q5 : ℕ
  instantonNumber : ℕ
  internalSpace : D1D5InternalSpace
  q1_pos : q1 > 0
  q5_pos : q5 > 0
  instantonNumber_eq :
    match internalSpace with
    | .t4 => instantonNumber = q1
    | .k3 => instantonNumber = q1 + q5

/-- Low-energy branch-structure data for the 2D `(4,4)` D1-D5 gauge theory. -/
structure D1D5BranchStructureData where
  fiDeformationScale : MassSquaredScale
  coulombBranchLifted : SourceClaim
  higgsBranchFromDTermQuotient : SourceClaim
  higgsBranchMatchesAdhmInstantonModuli : SourceClaim
  higgs_branch_from_dterm : higgsBranchFromDTermQuotient
  higgs_branch_matches_adhm : higgsBranchMatchesAdhmInstantonModuli
  coulomb_branch_lifted_if_fi :
    fiDeformationScale > 0 → coulombBranchLifted

/-- Dimension data for the D1-D5 Higgs-branch instanton moduli space. -/
structure D1D5InstantonModuliDimensionData where
  q1 : ℕ
  q5 : ℕ
  internalSpace : D1D5InternalSpace
  moduliDimension : ℕ
  q1_pos : q1 > 0
  q5_pos : q5 > 0
  moduliDimension_eq :
    match internalSpace with
    | .t4 => moduliDimension = 4 * q1 * q5
    | .k3 => moduliDimension = 4 * (q1 * q5 + 1)

/-- Near-horizon geometric parameter data for the D1-D5 black-brane system. -/
structure D1D5NearHorizonData where
  stringCoupling : DimensionlessCoupling
  alphaPrime : StringSlope
  m4Volume : VolumeScale
  q1 : ℕ
  q5 : ℕ
  r1Sq : AreaScale
  r5Sq : AreaScale
  geometryIsAdS3TimesS3TimesM4 : SourceClaim
  fluxQuantizationMatchesQ5Q1Charges : SourceClaim
  stringCoupling_pos : stringCoupling > 0
  alphaPrime_pos : alphaPrime > 0
  m4Volume_pos : m4Volume > 0
  q1_pos : q1 > 0
  q5_pos : q5 > 0
  r1Sq_eq :
    r1Sq =
      stringCoupling * (q1 : ℝ) * alphaPrime *
        ((2 * Real.pi * Real.sqrt alphaPrime) ^ (4 : ℕ) / m4Volume)
  r5Sq_eq : r5Sq = stringCoupling * (q5 : ℝ) * alphaPrime
  near_horizon_geometry : geometryIsAdS3TimesS3TimesM4
  flux_quantization_matches_charges : fluxQuantizationMatchesQ5Q1Charges

/-- Brown-Henneaux central-charge data for the D1-D5 AdS3 dual pair. -/
structure D1D5CentralChargeData where
  q1 : ℕ
  q5 : ℕ
  centralCharge : CentralCharge
  q1_pos : q1 > 0
  q5_pos : q5 > 0
  centralCharge_eq : centralCharge = 6 * (q1 : ℝ) * (q5 : ℝ)

/-- Conformal-manifold/U-duality data for D1-D5 CFT moduli. -/
structure D1D5ConformalManifoldData where
  q1 : ℕ
  q5 : ℕ
  gcdCharge : ℕ
  invariantK : ℕ
  tau : ℂ
  tauTilde : ℂ
  moduliSpaceMatchesQuaternionicCoset : SourceClaim
  gamma0SubgroupActsOnTau : SourceClaim
  q1_pos : q1 > 0
  q5_pos : q5 > 0
  gcdCharge_eq : gcdCharge = Nat.gcd q1 q5
  invariantK_relation : invariantK * gcdCharge ^ (2 : ℕ) = q1 * q5
  tauTilde_eq : tauTilde = ((q1 : ℂ) / (q5 : ℂ)) * tau
  moduli_space_matches_coset : moduliSpaceMatchesQuaternionicCoset
  gamma0_acts_on_tau : gamma0SubgroupActsOnTau

/-- Symmetric-product orbifold locus data in the D1-D5 conformal manifold. -/
structure D1D5SymmetricOrbifoldData where
  q1 : ℕ
  q5 : ℕ
  fiDeformationScale : MassSquaredScale
  orbifoldIsSymmetricProductT4 : SourceClaim
  orbifoldSymmetricLocusAtReTauHalf : SourceClaim
  coulombBranchLifted : SourceClaim
  q1_pos : q1 > 0
  q5_pos : q5 > 0
  symmetric_product_locus : orbifoldIsSymmetricProductT4
  symmetric_locus_at_re_tau_half : orbifoldSymmetricLocusAtReTauHalf
  coulomb_branch_lifted_if_fi : fiDeformationScale > 0 → coulombBranchLifted

/-- Bosonic AdS3 WZW parameter data. -/
structure AdS3BosonicWZWData where
  radius : LengthScale
  alphaPrime : StringSlope
  levelK : ScalingDimension
  radius_pos : radius > 0
  alphaPrime_pos : alphaPrime > 0
  levelK_eq : levelK = radius ^ (2 : ℕ) / alphaPrime

/-- Bosonic `SL(2,R)` spectral-flow mode-eigenvalue data. -/
structure AdS3BosonicSpectralFlowData where
  levelK : ScalingDimension
  flowW : ℤ
  j3ModeEigenvalue : ℤ → ℝ
  virasoroModeEigenvalue : ℤ → ℝ
  flowedJ3ModeEigenvalue : ℤ → ℝ
  flowedVirasoroModeEigenvalue : ℤ → ℝ
  levelK_gt_two : levelK > 2
  flowedJ3ModeEigenvalue_eq :
    ∀ n : ℤ,
      flowedJ3ModeEigenvalue n =
        j3ModeEigenvalue n -
          (levelK / 2) * (flowW : ℝ) * (if n = 0 then 1 else 0)
  flowedVirasoroModeEigenvalue_eq :
    ∀ n : ℤ,
      flowedVirasoroModeEigenvalue n =
        virasoroModeEigenvalue n + (flowW : ℝ) * j3ModeEigenvalue n -
          (levelK / 4) * (flowW : ℝ) ^ (2 : ℕ) * (if n = 0 then 1 else 0)

/-- Bosonic `SL(2,R)` spectral-flow data in operator form on a CFT state space. -/
structure AdS3BosonicSpectralFlowOperatorData
    (H : Type*) [AddCommGroup H] [Module ℂ H] where
  levelK : ScalingDimension
  flowW : ℤ
  j3Mode : ℤ → ModeEndomorphism H
  virasoroMode : ℤ → ModeEndomorphism H
  flowedJ3Mode : ℤ → ModeEndomorphism H
  flowedVirasoroMode : ℤ → ModeEndomorphism H
  levelK_gt_two : levelK > 2
  flowedJ3Mode_eq :
    ∀ n : ℤ,
      flowedJ3Mode n =
        j3Mode n -
          ((((levelK / 2) * (flowW : ℝ) * (if n = 0 then 1 else 0) : ℝ) : ℂ) •
            (1 : ModeEndomorphism H))
  flowedVirasoroMode_eq :
    ∀ n : ℤ,
      flowedVirasoroMode n =
        virasoroMode n + ((flowW : ℂ) • j3Mode n) -
          ((((levelK / 4) * (flowW : ℝ) ^ (2 : ℕ) * (if n = 0 then 1 else 0) : ℝ) : ℂ) •
            (1 : ModeEndomorphism H))

/-- AdS3 bosonic-string representation-space data. -/
structure AdS3BosonicPhysicalSpectrumData where
  levelK : ScalingDimension
  jDiscrete : ScalingDimension
  jContinuousRealPart : ScalingDimension
  continuousParameter : ScalingDimension
  includesDiscreteSpectralFlowedRepresentations : SourceClaim
  includesContinuousSpectralFlowedRepresentations : SourceClaim
  levelK_gt_two : levelK > 2
  discrete_lower_bound : (1 : ℝ) / 2 < jDiscrete
  discrete_upper_bound : jDiscrete < (levelK - 1) / 2
  continuous_real_part_eq : jContinuousRealPart = (1 : ℝ) / 2
  continuous_parameter_nonneg : continuousParameter ≥ 0
  includes_discrete_spectral_flowed : includesDiscreteSpectralFlowedRepresentations
  includes_continuous_spectral_flowed : includesContinuousSpectralFlowedRepresentations

/-- Bosonic AdS3 string mass-shell/spacetime-energy data. -/
structure AdS3BosonicMassShellData where
  levelK : ScalingDimension
  spinJ : ScalingDimension
  mQuantum : ScalingDimension
  flowW : ℤ
  currentDescendantLevel : ScalingDimension
  virasoroDescendantLevel : ScalingDimension
  internalWeight : ScalingDimension
  j0Three : ScalingDimension
  levelK_gt_two : levelK > 2
  currentDescendantLevel_nonneg : currentDescendantLevel ≥ 0
  virasoroDescendantLevel_nonneg : virasoroDescendantLevel ≥ 0
  j0Three_eq : j0Three = mQuantum + (levelK / 2) * (flowW : ℝ)
  mass_shell_eq :
    -(spinJ * (spinJ - 1)) / (levelK - 2) -
        (flowW : ℝ) * mQuantum -
        (levelK / 4) * (flowW : ℝ) ^ (2 : ℕ) +
        currentDescendantLevel + virasoroDescendantLevel + internalWeight - 1 = 0

/-- Purely `(NS,NS)` AdS3xS3xM4 superstring background data. -/
structure AdS3NSNSSuperstringBackgroundData where
  levelK : ScalingDimension
  radius : LengthScale
  alphaPrime : StringSlope
  matterCentralCharge : CentralCharge
  worldsheetMatterFactorizationClaim : SourceClaim
  levelK_pos : levelK > 0
  radius_pos : radius > 0
  alphaPrime_pos : alphaPrime > 0
  radius_sq_eq : radius ^ (2 : ℕ) = levelK * alphaPrime
  worldsheet_matter_factorization : worldsheetMatterFactorizationClaim
  matterCentralCharge_eq : matterCentralCharge = 15

/-- `(NS,NS)` AdS3 superstring mass-shell/BPS data. -/
structure AdS3NSNSSuperstringMassShellData where
  levelK : ScalingDimension
  spinJ : ScalingDimension
  mQuantum : ScalingDimension
  flowW : ℤ
  adsDescendantLevel : ScalingDimension
  suDescendantLevel : ScalingDimension
  internalWeight : ScalingDimension
  suSpin : ScalingDimension
  j0Three : ScalingDimension
  levelK_pos : levelK > 0
  adsDescendantLevel_nonneg : adsDescendantLevel ≥ 0
  suDescendantLevel_nonneg : suDescendantLevel ≥ 0
  internalWeight_nonneg : internalWeight ≥ 0
  j0Three_eq : j0Three = mQuantum + (levelK / 2) * (flowW : ℝ)
  mass_shell_eq :
    -(spinJ * (spinJ - 1)) / levelK -
        (flowW : ℝ) * mQuantum -
        (levelK / 4) * (flowW : ℝ) ^ (2 : ℕ) +
        adsDescendantLevel + suDescendantLevel + internalWeight = (1 : ℝ) / 2
  bps_lower_bound : j0Three ≥ suSpin + internalWeight

/-- Mixed `(NS,NS)`/`(R,R)` flux parameterization data in AdS3xS3xM4. -/
structure AdS3MixedFluxData where
  stringCoupling : DimensionlessCoupling
  alphaPrime : StringSlope
  nsFluxK5 : ℕ
  rrFluxQ5 : ℕ
  radius : LengthScale
  mu : ScalingDimension
  stringCoupling_pos : stringCoupling > 0
  alphaPrime_pos : alphaPrime > 0
  nsFluxK5_pos : nsFluxK5 > 0
  radius_pos : radius > 0
  radius_sq_eq :
    radius ^ (2 : ℕ) =
      alphaPrime *
        Real.sqrt
          ((nsFluxK5 : ℝ) ^ (2 : ℕ) +
            (stringCoupling * (rrFluxQ5 : ℝ)) ^ (2 : ℕ))
  mu_eq : mu = stringCoupling * (rrFluxQ5 : ℝ) / (nsFluxK5 : ℝ)

/-- Long-string transition data across `(NS,NS)` and mixed `(NS,NS)/(R,R)` AdS3 fluxes. -/
structure AdS3MixedFluxLongStringTransitionData where
  nsFluxK5 : ℕ
  mu : ScalingDimension
  longStringContinuumPresent : SourceClaim
  longStringSpectrumDiscrete : SourceClaim
  shortLongDistinctionSharp : SourceClaim
  longStringsReachBoundaryAtFiniteEnergy : SourceClaim
  nsnsLongStringThresholdDimension : ScalingDimension
  nsFluxK5_pos : nsFluxK5 > 0
  mu_nonneg : mu ≥ 0
  continuum_at_nsns : mu = 0 → longStringContinuumPresent
  not_discrete_at_nsns : mu = 0 → ¬ longStringSpectrumDiscrete
  sharp_distinction_at_nsns : mu = 0 → shortLongDistinctionSharp
  reaches_boundary_at_nsns : mu = 0 → longStringsReachBoundaryAtFiniteEnergy
  nsns_threshold_eq :
    mu = 0 → nsnsLongStringThresholdDimension = (nsFluxK5 : ℝ) / 2
  no_continuum_at_mixed_flux : mu ≠ 0 → ¬ longStringContinuumPresent
  discrete_at_mixed_flux : mu ≠ 0 → longStringSpectrumDiscrete
  no_sharp_distinction_at_mixed_flux : mu ≠ 0 → ¬ shortLongDistinctionSharp
  no_boundary_reach_at_mixed_flux : mu ≠ 0 → ¬ longStringsReachBoundaryAtFiniteEnergy

/-- Data for the mixed-flux parameter-definition block `mu = g_B Q5 / K5`, `k = K5`. -/
structure AdS3MixedFluxMuKDefinitionData where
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

/-- Data for the mixed-flux pulsating turning-point relation in AdS3. -/
structure AdS3MixedFluxPulsatingTurningPointData where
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
  maximalRadius_nonneg : maximalRadius ≥ 0
  maximal_radius_is_turning_point : maximalRadiusIsTurningPoint
  radialVelocityAtTurningPoint_eq : radialVelocityAtTurningPoint = 0
  turningPointScalingDimension_eq :
    turningPointScalingDimension =
      (radiusSquared / alphaPrime).value * maximalRadius.value *
        Real.sqrt (1 + maximalRadius.value ^ (2 : ℕ)) -
        k5Flux * maximalRadius.value ^ (2 : ℕ)

/-- Data for mixed-flux pulsating integral quantization in AdS3. -/
structure AdS3MixedFluxPulsatingIntegralQuantizationData where
  alphaPrime : StringSlope
  radiusSquared : StringSlope
  excitationNumber : ℤ
  maximalRadius : LengthScale
  bohrSommerfeldPeriod : Angle
  bohrSommerfeldPeriodRepresentsTwoPi : SourceClaim
  bohrSommerfeldIntegral : Angle
  alphaPrime_pos : alphaPrime > 0
  radiusSquared_pos : radiusSquared > 0
  maximalRadius_nonneg : maximalRadius ≥ 0
  excitationNumber_nonneg : (excitationNumber : ScalingDimension) ≥ 0
  bohrSommerfeldPeriod_pos : bohrSommerfeldPeriod > 0
  period_represents_two_pi : bohrSommerfeldPeriodRepresentsTwoPi
  bohrSommerfeldIntegral_eq :
    bohrSommerfeldIntegral =
      bohrSommerfeldPeriod * (excitationNumber : ScalingDimension)

/-- Data for the mixed-flux pulsating Bohr-Sommerfeld quantization package in AdS3. -/
structure AdS3MixedFluxPulsatingBohrSommerfeldData where
  turningPoint : AdS3MixedFluxPulsatingTurningPointData
  integral : AdS3MixedFluxPulsatingIntegralQuantizationData
  alphaPrime_eq : turningPoint.alphaPrime = integral.alphaPrime
  radiusSquared_eq : turningPoint.radiusSquared = integral.radiusSquared
  maximalRadius_eq : turningPoint.maximalRadius = integral.maximalRadius

/-- Circular pulsating-string energy-shift data at small mixed-flux parameter `mu`. -/
structure AdS3MixedFluxPulsatingData where
  n : ScalingDimension
  k : ScalingDimension
  mu : ScalingDimension
  delta : ScalingDimension
  n_pos : n > 0
  k_pos : k > 0
  mu_nonneg : mu ≥ 0
  delta_eq :
    delta =
      -2 * n + 2 * Real.sqrt (n * k) +
        mu ^ (2 : ℕ) *
          (Real.sqrt (n * k) / 2 +
            (2 * n * k - 3 * n * Real.sqrt (n * k)) /
              (2 * (2 * Real.sqrt n - Real.sqrt k) ^ (2 : ℕ)))

/-- Data for compositional reconstruction of the mixed-flux small-`mu`
pulsating spectrum from the `mu`/`k` definition and Bohr-Sommerfeld units. -/
structure AdS3MixedFluxPulsatingCompositionalData where
  muK : AdS3MixedFluxMuKDefinitionData
  bohr : AdS3MixedFluxPulsatingBohrSommerfeldData
  pulsating : AdS3MixedFluxPulsatingData
  pulsating_k_eq : pulsating.k = muK.levelK
  pulsating_mu_eq : pulsating.mu = muK.mu
  pulsating_n_eq : pulsating.n = (bohr.integral.excitationNumber : ScalingDimension)
  excitationNumber_pos : (bohr.integral.excitationNumber : ScalingDimension) > 0

/-- Data for the mixed-flux pulsating-threshold relation in AdS3. -/
structure AdS3MixedFluxPulsatingThresholdData where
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
    muOrderTwoCorrectionDenominator =
      2 * Real.sqrt excitationNumber - Real.sqrt levelK
  denominator_vanishes_at_pole :
    excitationNumber = poleExcitationNumber → muOrderTwoCorrectionDenominator = 0
  shortStringScalingDimensionAtPole_eq :
    shortStringScalingDimensionAtPole =
      -2 * poleExcitationNumber + 2 * Real.sqrt (poleExcitationNumber * levelK)
  nsnsLongStringThresholdDimension_eq : nsnsLongStringThresholdDimension = levelK / 2
  shortString_matches_threshold :
    shortStringScalingDimensionAtPole = nsnsLongStringThresholdDimension

/-- RR-deformation SFT recursion data in mixed-flux AdS3xS3xM4 backgrounds. -/
structure AdS3MixedFluxSftRrDeformationData where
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
  projected_two_string_bracket_vanishes :
    projectedTwoStringBracketVanishesAtFiniteK
  second_order_field_zero : secondOrderFieldSetToZero
  second_order_uses_siegel_resolvent : secondOrderCorrectionUsesSiegelResolvent
  secondOrderEquationCoefficient_eq : secondOrderEquationCoefficient = (-(1 / 2 : ℝ))
  large_k_normalization_matching : largeKNormalizationMatching

/-- RR-deformation mass-shift data from four-string amplitudes in mixed-flux AdS3. -/
structure AdS3MixedFluxMassShiftFromFourPointData where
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
    scalingDimensionMu =
      scalingDimensionZero - ((alphaPrime * massSquaredShift).value / 2)
  massSquaredShift_eq :
    massSquaredShift.value = mu ^ (2 : Nat) * fourPointAmplitude / alphaPrime.value

/-- Data for consistency between semiclassical pulsating shifts and RR
four-point mass-shift relations in mixed-flux AdS3. -/
structure AdS3MixedFluxPulsatingMassShiftConsistencyData where
  pulsating : AdS3MixedFluxPulsatingData
  massShift : AdS3MixedFluxMassShiftFromFourPointData
  mu_eq : pulsating.mu = massShift.mu
  delta_eq : pulsating.delta = massShift.scalingDimensionMu
  scalingDimensionZero_eq :
    massShift.scalingDimensionZero =
      -2 * pulsating.n + 2 * Real.sqrt (pulsating.n * pulsating.k)

/-- Derive the induced RR mass shift from the four-point scaling-dimension
relation and the semiclassical/quantum identification data. -/
theorem ads3_mixed_flux_pulsating_mass_shift_formula
    (data : AdS3MixedFluxPulsatingMassShiftConsistencyData) :
    data.massShift.massSquaredShift.value =
      -(2 / data.massShift.alphaPrime.value) *
        (data.pulsating.delta - data.massShift.scalingDimensionZero) := by
  have h_alpha_pos := data.massShift.alphaPrime_pos
  have h_dim_relation := data.massShift.scalingDimensionMu_eq
  have h_dim_delta :
      data.pulsating.delta =
        data.massShift.scalingDimensionZero -
          ((data.massShift.alphaPrime * data.massShift.massSquaredShift).value / 2) := by
    simpa [data.delta_eq] using h_dim_relation
  have h_mul :
      ((data.massShift.alphaPrime * data.massShift.massSquaredShift).value / 2) =
        data.massShift.scalingDimensionZero - data.pulsating.delta := by
    linarith [h_dim_delta]
  have h_mul2 :
      data.massShift.alphaPrime.value * data.massShift.massSquaredShift.value =
        2 * (data.massShift.scalingDimensionZero - data.pulsating.delta) := by
    have h_mul_val :
        data.massShift.alphaPrime.value * data.massShift.massSquaredShift.value / 2 =
          data.massShift.scalingDimensionZero - data.pulsating.delta := by
      simpa using h_mul
    nlinarith [h_mul_val]
  have h_alpha_pos_real : 0 < data.massShift.alphaPrime.value := by
    change (0 : StringSlope).value < data.massShift.alphaPrime.value at h_alpha_pos
    simpa using h_alpha_pos
  have h_alpha_ne : data.massShift.alphaPrime.value ≠ 0 := ne_of_gt h_alpha_pos_real
  have h_mass_formula_pos :
      data.massShift.massSquaredShift.value =
        (2 / data.massShift.alphaPrime.value) *
          (data.massShift.scalingDimensionZero - data.pulsating.delta) := by
    field_simp [h_alpha_ne]
    simpa [mul_comm] using h_mul2
  have h_mass_formula :
      data.massShift.massSquaredShift.value =
        -(2 / data.massShift.alphaPrime.value) *
          (data.pulsating.delta - data.massShift.scalingDimensionZero) := by
    calc
      data.massShift.massSquaredShift.value =
          (2 / data.massShift.alphaPrime.value) *
            (data.massShift.scalingDimensionZero - data.pulsating.delta) := h_mass_formula_pos
      _ = -(2 / data.massShift.alphaPrime.value) *
            (data.pulsating.delta - data.massShift.scalingDimensionZero) := by ring
  exact h_mass_formula

/-- Finite-`k` WZW four-point-reduction data for mixed-flux AdS3 RR-deformation shifts. -/
structure AdS3MixedFluxFiniteKWzwFourPointReductionData where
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

/-- Finite-`k` WZW OPE-constant normalization data for mixed-flux AdS3 RR deformation. -/
structure AdS3MixedFluxWzwOpeStructureConstantData where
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

/-- Data for the explicit mixed-flux RR-deformation two-string bracket `[W^(1) ⊗ W^(1)]`. -/
structure AdS3MixedFluxRrTwoStringBracketData where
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
second-order block from explicit two-string-bracket data. -/
structure AdS3MixedFluxSftRrSecondOrderCompositionalData where
  bracket : AdS3MixedFluxRrTwoStringBracketData
  sft : AdS3MixedFluxSftRrDeformationData
  levelK_eq : sft.levelK = bracket.levelK
  mu_eq : sft.mu = bracket.mu
  projectedBracket_eq :
    sft.projectedTwoStringBracketVanishesAtFiniteK =
      bracket.projectedZeroWeightVanishesAtFiniteK

/-- Data for compositional reconstruction of the mixed-flux RR-spectrum
correction from SFT recursion, RR two-string bracket, finite-`k` WZW reduction,
and OPE-constant units. -/
structure AdS3MixedFluxRrSpectrumCorrectionCompositionalData where
  sft : AdS3MixedFluxSftRrDeformationData
  bracket : AdS3MixedFluxRrTwoStringBracketData
  reduction : AdS3MixedFluxFiniteKWzwFourPointReductionData
  ope : AdS3MixedFluxWzwOpeStructureConstantData
  massShift : AdS3MixedFluxMassShiftFromFourPointData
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

/-- Data for reconstructing mixed-flux RR-spectrum correction from the
second-order RR-SFT compositional block plus finite-`k` WZW and OPE units. -/
structure AdS3MixedFluxRrSpectrumFromSecondOrderData where
  secondOrder : AdS3MixedFluxSftRrSecondOrderCompositionalData
  reduction : AdS3MixedFluxFiniteKWzwFourPointReductionData
  ope : AdS3MixedFluxWzwOpeStructureConstantData
  massShift : AdS3MixedFluxMassShiftFromFourPointData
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

/-- Data for end-to-end matching of semiclassical pulsating shifts with quantum
RR four-point mass-shift corrections in mixed-flux AdS3. -/
structure AdS3MixedFluxSemiclassicalQuantumMatchData where
  pulsatingCompositional : AdS3MixedFluxPulsatingCompositionalData
  rrCompositional : AdS3MixedFluxRrSpectrumCorrectionCompositionalData
  consistency : AdS3MixedFluxPulsatingMassShiftConsistencyData
  consistency_pulsating_eq :
    consistency.pulsating = pulsatingCompositional.pulsating
  consistency_massShift_eq : consistency.massShift = rrCompositional.massShift

/-- Derive the induced RR mass shift from end-to-end semiclassical/quantum
compositional match data. -/
theorem ads3_mixed_flux_semiclassical_quantum_match_consistency_from_compositional
    (data : AdS3MixedFluxSemiclassicalQuantumMatchData) :
    data.consistency.massShift.massSquaredShift.value =
      -(2 / data.consistency.massShift.alphaPrime.value) *
        (data.consistency.pulsating.delta -
          data.consistency.massShift.scalingDimensionZero) :=
  ads3_mixed_flux_pulsating_mass_shift_formula data.consistency

/-- Data for end-to-end matching of semiclassical pulsating shifts with quantum
RR four-point mass-shift corrections, using the second-order RR-SFT-derived
spectrum package. -/
structure AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderData where
  pulsatingCompositional : AdS3MixedFluxPulsatingCompositionalData
  rrFromSecondOrder : AdS3MixedFluxRrSpectrumFromSecondOrderData
  consistency : AdS3MixedFluxPulsatingMassShiftConsistencyData
  consistency_pulsating_eq :
    consistency.pulsating = pulsatingCompositional.pulsating
  consistency_massShift_eq : consistency.massShift = rrFromSecondOrder.massShift

/-- Derive the induced RR mass shift from end-to-end semiclassical/quantum
match data sourced from second-order RR-SFT units. -/
theorem ads3_mixed_flux_semiclassical_quantum_match_consistency_from_second_order
    (data : AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderData) :
    data.consistency.massShift.massSquaredShift.value =
      -(2 / data.consistency.massShift.alphaPrime.value) *
        (data.consistency.pulsating.delta -
          data.consistency.massShift.scalingDimensionZero) :=
  ads3_mixed_flux_pulsating_mass_shift_formula data.consistency

end PhysicsLogic.StringTheory
