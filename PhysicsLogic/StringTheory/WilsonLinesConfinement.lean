import PhysicsLogic.Assumptions
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-- Spin-structure choice for fermions around the Witten compactification circle. -/
inductive CircleFermionBoundaryCondition where
  | periodic
  | antiperiodic
deriving DecidableEq, Repr

/-- Chiral flavor symmetry-breaking pattern visible in the D8 holonomy. -/
inductive ChiralFlavorBreakingPattern where
  | leftRightFlavor
  | diagonalFlavor
deriving DecidableEq, Repr

/-- Label for the Klebanov-Witten conformal-family branch being modeled. -/
inductive KlebanovWittenSCFTBranch where
  | exactlyMarginalSuperpotential
  | orbifoldMassFlowEndpoint
deriving DecidableEq, Repr

/-- Gauge-rank pair for the two conifold quiver factors in a cascade step. -/
structure ConifoldGaugeRankPair where
  leftRank : ℕ
  rightRank : ℕ


/-- Maldacena-Wilson loop saddle-point data at strong coupling. -/
structure MaldacenaWilsonLoopSaddleData where
  adsRadius : LengthScale
  alphaPrime : StringSlope
  cutoff : LengthScale
  contourLength : LengthScale
  WorldsheetConfiguration : Type
  saddleConfiguration : WorldsheetConfiguration
  worldsheetActionFunctional :
    QFT.PathIntegral.ComplexActionFunctional WorldsheetConfiguration
  expectationValue : ComplexAmplitude
  ads_radius_pos : adsRadius > 0
  alpha_prime_pos : alphaPrime > 0
  cutoff_pos : cutoff > 0
  contour_length_nonneg : contourLength ≥ 0
  regulated_saddle_expectation :
    expectationValue =
      Complex.exp
        (-(worldsheetActionFunctional.eval saddleConfiguration -
          (((adsRadius / (2 * Real.pi * alphaPrime * cutoff)) *
              contourLength : LengthScale) : ℂ)))

/-- Rectangular-loop quark-antiquark potential data in AdS5/CFT4. -/
structure RectangularWilsonPotentialData where
  tHooftCoupling : DimensionlessCoupling
  separation : LengthScale
  gammaQuarter : Dimless
  potential : Energy
  t_hooft_coupling_pos : tHooftCoupling > 0
  separation_pos : separation > 0
  gamma_quarter_pos : gammaQuarter > 0
  strong_coupling_potential :
    potential =
      -(4 * Real.pi * Real.sqrt tHooftCoupling) /
        (gammaQuarter ^ (4 : ℕ) * separation)

/-- Cuspy Wilson-line data in the large Lorentzian-angle regime. -/
structure CuspLargeAngleData where
  tHooftCoupling : DimensionlessCoupling
  lorentzianAngle : Angle
  cuspAnomalousDimension : ScalingDimension
  cuspyLineDimension : ScalingDimension
  t_hooft_coupling_pos : tHooftCoupling > 0
  lorentzian_angle_pos : lorentzianAngle > 0
  cusp_anomalous_dimension_eq :
    cuspAnomalousDimension = Real.sqrt tHooftCoupling / (2 * Real.pi)
  cuspy_line_dimension_large_angle :
    cuspyLineDimension = (1 / 2 : ℝ) * cuspAnomalousDimension * lorentzianAngle

/-- Bremsstrahlung-function data for small-angle cusps and radiation. -/
structure BremsstrahlungFunctionData where
  tHooftCoupling : DimensionlessCoupling
  rankN : ℕ
  smallDeflectionAngle : Angle
  bremsstrahlungFunction : ScalingDimension
  cuspAnomalousDimension : ScalingDimension
  radiationCoefficient : ScalingDimension
  modifiedBesselI : ℕ → ℝ → ℝ
  t_hooft_coupling_pos : tHooftCoupling > 0
  rank_pos : rankN > 0
  small_deflection_angle_nonneg : smallDeflectionAngle ≥ 0
  bessel_i_one_nonzero : modifiedBesselI 1 (Real.sqrt tHooftCoupling) ≠ 0
  planar_localization_bremsstrahlung :
    bremsstrahlungFunction =
      (Real.sqrt tHooftCoupling / (4 * Real.pi ^ (2 : ℕ))) *
        (modifiedBesselI 2 (Real.sqrt tHooftCoupling) /
          modifiedBesselI 1 (Real.sqrt tHooftCoupling))
  small_angle_cusp_law :
    cuspAnomalousDimension =
      -bremsstrahlungFunction * smallDeflectionAngle ^ (2 : ℕ)
  radiation_coefficient_law :
    radiationCoefficient = 2 * Real.pi * bremsstrahlungFunction

/-- Witten D4-circle compactification data for holographic confinement. -/
structure WittenCompactificationData where
  adsScale : LengthScale
  capRadius : LengthScale
  circleLength : LengthScale
  gaugeCoupling5d : CouplingScale
  gaugeCoupling4d : DimensionlessCoupling
  kkMass : InvariantMass
  circleFermionBoundaryCondition : CircleFermionBoundaryCondition
  ads_scale_pos : adsScale > 0
  cap_radius_pos : capRadius > 0
  circle_length_pos : circleLength > 0
  circle_length_eq :
    circleLength =
      (4 * Real.pi / 3) * adsScale * Real.sqrt adsScale / Real.sqrt capRadius
  four_dimensional_coupling_eq : gaugeCoupling4d = gaugeCoupling5d / Real.sqrt circleLength
  kk_mass_eq : kkMass = 2 * Real.pi / circleLength
  fermions_antiperiodic_on_circle :
    circleFermionBoundaryCondition = CircleFermionBoundaryCondition.antiperiodic

/-- Confining-string data in Witten's holographic model. -/
structure WittenConfiningStringData where
  alphaPrime : StringSlope
  capRadius : LengthScale
  adsScale : LengthScale
  separation : LengthScale
  quarkPotential : Energy
  stringTension : TensionScale
  gaugeCoupling4d : DimensionlessCoupling
  rankN : ℕ
  kkMass : InvariantMass
  alpha_prime_pos : alphaPrime > 0
  cap_radius_pos : capRadius > 0
  ads_scale_pos : adsScale > 0
  separation_nonneg : separation ≥ 0
  string_tension_from_background :
    stringTension =
      (1 / (2 * Real.pi * alphaPrime)) *
        (capRadius / adsScale) *
        Real.sqrt (capRadius / adsScale)
  linear_quark_potential : quarkPotential = stringTension * separation
  string_tension_from_gauge_data :
    stringTension =
      (2 * gaugeCoupling4d ^ (2 : ℕ) * (rankN : ℝ) / (27 * Real.pi)) *
        kkMass ^ (2 : ℕ)

/-- D8-holonomy data encoding chiral flavor action in Sakai-Sugimoto. -/
structure D8HolonomyChiralData (G : Type*) [Group G] where
  holonomy : G
  leftBoundaryElement : G
  rightBoundaryElement : G
  transformedHolonomy : G
  vacuumHolonomy : G
  chiralFlavorBreakingPattern : ChiralFlavorBreakingPattern
  chiral_holonomy_transformation :
    transformedHolonomy = leftBoundaryElement * holonomy * rightBoundaryElement⁻¹
  diagonal_flavor_breaking_pattern :
    chiralFlavorBreakingPattern = ChiralFlavorBreakingPattern.diagonalFlavor
  diagonal_flavor_fixes_vacuum :
    ∀ g : G, g * vacuumHolonomy * g⁻¹ = vacuumHolonomy

/-- Pion/Skyrme effective-action coefficient data in Sakai-Sugimoto. -/
structure SakaiSugimotoPionActionData where
  capRadius : LengthScale
  adsScale : LengthScale
  skyrmeBCoefficient : Dimless
  effectivePrefactor : Dimless
  skyrmeA : MassSquaredScale
  skyrmeB : Dimless
  pionDecayConstant : InvariantMass
  kineticCoefficient : MassSquaredScale
  cap_radius_pos : capRadius > 0
  ads_scale_pos : adsScale > 0
  skyrme_b_coefficient_pos : skyrmeBCoefficient > 0
  skyrme_a_eq : skyrmeA.value = 9 * capRadius.value / (4 * Real.pi)
  skyrme_b_eq : skyrmeB.value = skyrmeBCoefficient.value * adsScale.value ^ (3 : ℕ)
  kinetic_coefficient_from_effective_prefactor :
    kineticCoefficient.value = effectivePrefactor.value * skyrmeA.value
  pion_decay_constant_relation :
    kineticCoefficient = (1 / 4 : ℝ) * pionDecayConstant ^ (2 : ℕ)

/-- Eta-prime mass data in Sakai-Sugimoto holographic QCD. -/
structure SakaiSugimotoEtaPrimeMassData where
  tHooftAtMkk : DimensionlessCoupling
  rankN : ℕ
  flavorCount : ℕ
  kkMass : InvariantMass
  etaPrimeMassSq : MassSquaredScale
  t_hooft_at_mkk_pos : tHooftAtMkk > 0
  rank_pos : rankN > 0
  flavor_count_pos : flavorCount > 0
  kk_mass_pos : kkMass > 0
  eta_prime_mass_sq_eq :
    etaPrimeMassSq =
      (tHooftAtMkk ^ (2 : ℕ) / (216 * Real.pi ^ (2 : ℕ))) *
        ((flavorCount : ℝ) / (rankN : ℝ)) *
        kkMass ^ (2 : ℕ)

/-- Low-lying scalar/vector meson data from D8 fluctuation spectra. -/
structure SakaiSugimotoMesonSpectrumData where
  kkMass : InvariantMass
  scalarMass1Ratio : Dimless
  scalarMass2Ratio : Dimless
  vectorMass1Ratio : Dimless
  vectorMass2Ratio : Dimless
  scalarMass1 : InvariantMass
  scalarMass2 : InvariantMass
  vectorMass1 : InvariantMass
  vectorMass2 : InvariantMass
  kk_mass_pos : kkMass > 0
  scalar_mass_1_ratio_pos : scalarMass1Ratio > 0
  scalar_mass_2_ratio_pos : scalarMass2Ratio > 0
  vector_mass_1_ratio_pos : vectorMass1Ratio > 0
  vector_mass_2_ratio_pos : vectorMass2Ratio > 0
  scalar_mass_1_eq : scalarMass1.value = scalarMass1Ratio.value * kkMass.value
  scalar_mass_2_eq : scalarMass2.value = scalarMass2Ratio.value * kkMass.value
  vector_mass_1_eq : vectorMass1.value = vectorMass1Ratio.value * kkMass.value
  vector_mass_2_eq : vectorMass2.value = vectorMass2Ratio.value * kkMass.value

/-- Klebanov-Witten SCFT fixed-point data on the conifold branch. -/
structure KlebanovWittenConifoldData where
  anomalousDimensionAB : ScalingDimension
  operatorScalingDimension : ScalingDimension
  superpotentialRCharge : ScalingDimension
  superpotentialScalingDimension : ScalingDimension
  scftBranch : KlebanovWittenSCFTBranch
  anomalous_dimension_ab_eq : anomalousDimensionAB = -(1 / 2 : ℝ)
  operator_scaling_dimension_eq : operatorScalingDimension = 3
  superpotential_r_charge_eq : superpotentialRCharge = 2
  superpotential_scaling_dimension_eq : superpotentialScalingDimension = 3
  exactly_marginal_family :
    scftBranch = KlebanovWittenSCFTBranch.exactlyMarginalSuperpotential

/-- AdS5 x T^{1,1} dual-geometry data for Klebanov-Witten theory. -/
structure KlebanovWittenAdSDualData where
  volumeT11 : Dimless
  stringCoupling : DimensionlessCoupling
  rankN : ℕ
  alphaPrime : StringSlope
  adsRadius : LengthScale
  volume_t11_eq : volumeT11.value = (16 / 27 : ℝ) * Real.pi ^ (3 : ℕ)
  string_coupling_pos : stringCoupling > 0
  alpha_prime_pos : alphaPrime > 0
  ads_radius_eq :
    adsRadius ^ (4 : ℕ) =
      4 * Real.pi * stringCoupling * (rankN : ℝ) *
        alphaPrime ^ (2 : ℕ) *
        (Real.pi ^ (3 : ℕ) / volumeT11.value)

/-- Klebanov-Tseytlin logarithmic effective-rank running data. -/
structure KlebanovTseytlinRunningData where
  rankN : ℕ
  fluxM : FluxQuantum
  stringCoupling : DimensionlessCoupling
  radialScale : LengthScale
  referenceScale : LengthScale
  effectiveRank : ScalingDimension
  reference_scale_pos : referenceScale > 0
  radial_scale_pos : radialScale > 0
  effective_rank_running :
    effectiveRank =
      (rankN : ℝ) +
        (3 / (2 * Real.pi)) * stringCoupling * fluxM ^ (2 : ℕ) *
          Real.log (radialScale / referenceScale)

/-- One cascade step of Seiberg-dual rank flow in conifold gauge theories. -/
structure CascadeSeibergDualStepData where
  initialLargeRank : ℕ
  initialSmallRank : ℕ
  rankShift : ℕ
  uvRankPair : ConifoldGaugeRankPair
  irRankPair : ConifoldGaugeRankPair
  finalSmallRank : ℕ
  rank_shift_pos : rankShift > 0
  initial_small_rank_exceeds_shift : initialSmallRank > rankShift
  initial_large_rank_eq : initialLargeRank = initialSmallRank + rankShift
  final_small_rank_after_duality : initialSmallRank = finalSmallRank + rankShift
  uv_left_rank_eq : uvRankPair.leftRank = initialLargeRank
  uv_right_rank_eq : uvRankPair.rightRank = initialSmallRank
  ir_left_rank_eq : irRankPair.leftRank = initialSmallRank
  ir_right_rank_eq : irRankPair.rightRank = finalSmallRank

/-- Warped-deformed-conifold confinement-scale data. -/
structure KlebanovStrasslerConfinementData where
  warpFactorAtTip : Dimless
  alphaPrime : StringSlope
  tipRadius : LengthScale
  tension : TensionScale
  kkMass : InvariantMass
  a0 : Dimless
  stringCoupling : DimensionlessCoupling
  fluxM : FluxQuantum
  kkMassToTensionFactor : Dimless
  warp_factor_at_tip_pos : warpFactorAtTip > 0
  alpha_prime_pos : alphaPrime > 0
  tip_radius_pos : tipRadius > 0
  a0_pos : a0 > 0
  string_coupling_pos : stringCoupling > 0
  flux_m_pos : fluxM > 0
  tension_eq :
    tension =
      (1 / (2 * Real.pi * alphaPrime)) * (1 / Real.sqrt warpFactorAtTip.value)
  kk_mass_eq :
    kkMass =
      (1 / Real.sqrt (Real.sqrt warpFactorAtTip.value)) / tipRadius
  kk_mass_to_tension_factor_eq :
    kkMassToTensionFactor =
      (Real.exp (Real.log 6 / 3) * Real.pi) /
        (Real.sqrt a0.value * stringCoupling * fluxM)
  kk_mass_squared_tension_relation :
    kkMass ^ (2 : ℕ) = kkMassToTensionFactor * tension

end PhysicsLogic.StringTheory
