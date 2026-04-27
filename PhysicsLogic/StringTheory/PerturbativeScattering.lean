import PhysicsLogic.StringTheory.SourceClaims
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-- Gauge-fixed perturbative string-amplitude data on `M_{h,n}`. -/
structure ModuliGaugeFixedAmplitudeData where
  genus : ℕ
  punctures : ℕ
  moduliRealDimension : ℤ
  normalization : ComplexAmplitude
  moduliIntegral : ComplexAmplitude
  connectedAmplitude : ComplexAmplitude

/-- Gauge-fixed perturbative package:
`dim_R(M_{h,n}) = 6h-6+2n` and `A_h = N_{h,n} * ∫_{M_{h,n}} Ω`. -/
def ModuliGaugeFixedAmplitudePackage
    (data : ModuliGaugeFixedAmplitudeData) : Prop :=
  data.moduliRealDimension =
    6 * (data.genus : ℤ) - 6 + 2 * (data.punctures : ℤ) ∧
  data.connectedAmplitude = data.normalization * data.moduliIntegral

/-- Source-claim discharge definition for gauge-fixed moduli-space amplitude package. -/
def moduli_gauge_fixed_amplitude_package_via_source_claim
    (data : ModuliGaugeFixedAmplitudeData)
    (h_source : StringSourceClaim
      AssumptionId.stringPerturbativeGaugeFixedModuliAmplitude
      (ModuliGaugeFixedAmplitudePackage data)) :
    ModuliGaugeFixedAmplitudePackage data :=
  h_source.discharge

/-- Beltrami-differential versus contour-representation data for `b`-ghost insertions. -/
structure BeltramiGhostInsertionData where
  beltramiIntegralRepresentation : ℂ
  contourRepresentation : ℂ

/-- Holomorphic-data package for `B_{t^k}` insertion:
Beltrami and contour representations agree. -/
def BeltramiGhostInsertionPackage (data : BeltramiGhostInsertionData) : Prop :=
  data.beltramiIntegralRepresentation = data.contourRepresentation

/-- Source-claim discharge definition for Beltrami/contour `b`-ghost insertion equivalence package. -/
def beltrami_ghost_insertion_package_via_source_claim
    (data : BeltramiGhostInsertionData)
    (h_source : StringSourceClaim
      AssumptionId.stringPerturbativeBeltramiBInsertion
      (BeltramiGhostInsertionPackage data)) :
    BeltramiGhostInsertionPackage data :=
  h_source.discharge

/-- Ghost-number anomaly data for `bc` and `\tilde b \tilde c` systems on genus-`h` worldsheets. -/
structure GhostNumberAnomalyData where
  genus : ℕ
  divergenceCoefficient : ℚ
  requiredHolomorphicGhostNumber : ℤ
  requiredAntiholomorphicGhostNumber : ℤ

/-- Ghost-number anomaly package:
`∇_a j_gh^a = -(3/4) R` and non-vanishing correlators require ghost number `3-3h`
in each chiral sector. -/
def GhostNumberAnomalyPackage (data : GhostNumberAnomalyData) : Prop :=
  data.divergenceCoefficient = (-3 : ℚ) / 4 ∧
  data.requiredHolomorphicGhostNumber = 3 - 3 * (data.genus : ℤ) ∧
  data.requiredAntiholomorphicGhostNumber = 3 - 3 * (data.genus : ℤ)

/-- Source-claim discharge definition for ghost-number anomaly package. -/
def ghost_number_anomaly_package_via_source_claim
    (data : GhostNumberAnomalyData)
    (h_source : StringSourceClaim
      AssumptionId.stringPerturbativeGhostNumberAnomaly
      (GhostNumberAnomalyPackage data)) :
    GhostNumberAnomalyPackage data :=
  h_source.discharge

/-- BRST variation data for moduli-space forms. -/
structure BrstBoundaryVariationData where
  formVariation : ℂ
  totalDerivativeContribution : ℂ
  boundaryContribution : ℂ

/-- BRST/moduli-boundary package:
variation of the integrated moduli form is exact up to boundary terms. -/
def BrstBoundaryVariationPackage (data : BrstBoundaryVariationData) : Prop :=
  data.formVariation =
    data.totalDerivativeContribution + data.boundaryContribution

/-- Source-claim discharge definition for BRST boundary-variation package on string moduli space. -/
def brst_boundary_variation_package_via_source_claim
    (data : BrstBoundaryVariationData)
    (h_source : StringSourceClaim
      AssumptionId.stringPerturbativeBrstBoundaryVariation
      (BrstBoundaryVariationPackage data)) :
    BrstBoundaryVariationPackage data :=
  h_source.discharge

/-- Plumbing-fixture degeneration data for a pinching worldsheet channel. -/
structure PlumbingFixtureDegenerationData where
  sewingParameter : ℂ
  localCoordinateZ : ℂ
  localCoordinateZPrime : ℂ
  cylinderModulus : ScalingDimension

/-- Plumbing-fixture package:
`z' = q/z`, `|q|<1`, and cylinder modulus `-log|q|`. -/
def PlumbingFixtureDegenerationPackage
    (data : PlumbingFixtureDegenerationData) : Prop :=
  data.sewingParameter ≠ 0 ∧
  ‖data.sewingParameter‖ < 1 ∧
  data.localCoordinateZ ≠ 0 ∧
  data.localCoordinateZPrime = data.sewingParameter / data.localCoordinateZ ∧
  data.cylinderModulus = -Real.log ‖data.sewingParameter‖

/-- Source-claim discharge definition for plumbing-fixture degeneration package. -/
def plumbing_fixture_degeneration_package_via_source_claim
    (data : PlumbingFixtureDegenerationData)
    (h_source : StringSourceClaim
      AssumptionId.stringPerturbativePlumbingFixtureDegeneration
      (PlumbingFixtureDegenerationPackage data)) :
    PlumbingFixtureDegenerationPackage data :=
  h_source.discharge

/-- Tree-level channel-factorization data for reduced amplitudes. -/
structure TreeUnitarityFactorizationData where
  channelMomentumSq : ComplexMomentumSquaredInvariant
  intermediateMassSq : ComplexMassSquaredInvariant
  iEpsilon : ℝ
  fullReducedAmplitude : ComplexAmplitude
  leftReducedAmplitude : ComplexAmplitude
  rightReducedAmplitude : ComplexAmplitude

/-- Tree-level unitarity/factorization package:
`A ~ A_L * 1/(P^2+M^2-iε) * A_R` near a one-particle channel pole. -/
def TreeUnitarityFactorizationPackage
    (data : TreeUnitarityFactorizationData) : Prop :=
  data.iEpsilon > 0 ∧
  data.fullReducedAmplitude =
    data.leftReducedAmplitude *
      (1 / (data.channelMomentumSq + data.intermediateMassSq - Complex.I * data.iEpsilon)) *
      data.rightReducedAmplitude

/-- Source-claim discharge definition for tree-level unitarity/factorization package. -/
def tree_unitarity_factorization_package_via_source_claim
    (data : TreeUnitarityFactorizationData)
    (h_source : StringSourceClaim
      AssumptionId.stringPerturbativeTreeUnitarityFactorization
      (TreeUnitarityFactorizationPackage data)) :
    TreeUnitarityFactorizationPackage data :=
  h_source.discharge

/-- Normalization-recursion data from channel factorization. -/
structure PerturbativeNormalizationRecursionData where
  alphaPrime : StringSlope
  sphereNormalization : ProbabilityWeight
  leftChannelNormalization : ComplexAmplitude
  rightChannelNormalization : ComplexAmplitude
  parentChannelNormalization : ComplexAmplitude
  factorizationPrefactor : ComplexAmplitude

/-- Normalization-recursion package:
`K_{S^2}=8π/α'` and channel factorization gives recursion among `N_{h,n}` factors. -/
def PerturbativeNormalizationRecursionPackage
    (data : PerturbativeNormalizationRecursionData) : Prop :=
  data.alphaPrime > 0 ∧
  data.sphereNormalization = 8 * Real.pi / data.alphaPrime ∧
  data.factorizationPrefactor =
    (-Complex.I) * (8 * Real.pi / (data.alphaPrime * data.sphereNormalization)) ∧
  data.leftChannelNormalization * data.rightChannelNormalization =
    data.parentChannelNormalization * data.factorizationPrefactor

/-- Source-claim discharge definition for perturbative normalization-recursion package. -/
def perturbative_normalization_recursion_package_via_source_claim
    (data : PerturbativeNormalizationRecursionData)
    (h_source : StringSourceClaim
      AssumptionId.stringPerturbativeNormalizationRecursion
      (PerturbativeNormalizationRecursionPackage data)) :
    PerturbativeNormalizationRecursionPackage data :=
  h_source.discharge

/-- Four-tachyon Virasoro-Shapiro data. -/
structure VirasoroShapiroAmplitudeData where
  alphaPrime : StringSlope
  stringCoupling : DimensionlessCoupling
  mandelstamS : ℝ
  mandelstamT : ℝ
  mandelstamU : ℝ
  virasoroShapiroKernel : ComplexAmplitude
  reducedAmplitude : ComplexAmplitude

/-- Virasoro-Shapiro package:
`s+t+u = 16/α'` (tachyon kinematics) and
`\hat A_0 = (8π/α') g_s^2 F(s,t,u)`. -/
def VirasoroShapiroAmplitudePackage
    (data : VirasoroShapiroAmplitudeData) : Prop :=
  data.alphaPrime > 0 ∧
  data.stringCoupling > 0 ∧
  data.mandelstamS + data.mandelstamT + data.mandelstamU =
    16 / data.alphaPrime ∧
  data.reducedAmplitude =
    ((8 * Real.pi / data.alphaPrime) * data.stringCoupling ^ (2 : ℕ)) *
      data.virasoroShapiroKernel

/-- Source-claim discharge definition for four-tachyon Virasoro-Shapiro package. -/
def virasoro_shapiro_amplitude_package_via_source_claim
    (data : VirasoroShapiroAmplitudeData)
    (h_source : StringSourceClaim
      AssumptionId.stringPerturbativeVirasoroShapiroKernel
      (VirasoroShapiroAmplitudePackage data)) :
    VirasoroShapiroAmplitudePackage data :=
  h_source.discharge

/-- One-loop torus-moduli data for closed-string perturbation theory. -/
structure OneLoopTorusMeasureData where
  tauRe : ℝ
  tauIm : ℝ
  etaAbsFourth : ℝ
  ghostMeasureWeight : ProbabilityWeight
  matterIntegratedCorrelator : ComplexAmplitude
  oneLoopAmplitude : ComplexAmplitude

/-- One-loop torus-measure package:
`tau` lies in the standard fundamental-domain inequalities and
the ghost measure weight is `|eta(tau)|^4/(2 tau_2)`. -/
def OneLoopTorusMeasurePackage
    (data : OneLoopTorusMeasureData) : Prop :=
  |data.tauRe| ≤ 1 / 2 ∧
  data.tauIm > 0 ∧
  data.tauRe ^ (2 : ℕ) + data.tauIm ^ (2 : ℕ) ≥ 1 ∧
  data.etaAbsFourth > 0 ∧
  data.ghostMeasureWeight = data.etaAbsFourth / (2 * data.tauIm) ∧
  data.oneLoopAmplitude =
    (1 / 2 : ℂ) * data.ghostMeasureWeight * data.matterIntegratedCorrelator

/-- Source-claim discharge definition for one-loop torus-measure package. -/
def one_loop_torus_measure_package_via_source_claim
    (data : OneLoopTorusMeasureData)
    (h_source : StringSourceClaim
      AssumptionId.stringPerturbativeOneLoopTorusMeasure
      (OneLoopTorusMeasurePackage data)) :
    OneLoopTorusMeasurePackage data :=
  h_source.discharge

/-- `c=1` thermal-circle T-duality data in the one-loop vacuum sector. -/
structure COneThermalDualityData where
  alphaPrime : StringSlope
  thermalRadius : LengthScale
  dualRadius : LengthScale
  vacuumAmplitudeDensity : DensityScale

/-- `c=1` thermal duality package:
`R_dual = α'/R` and
`A_1/V_phi = (1/12)(R/α' + 1/R)` is invariant under `R <-> α'/R`. -/
def COneThermalDualityPackage (data : COneThermalDualityData) : Prop :=
  data.alphaPrime > 0 ∧
  data.thermalRadius > 0 ∧
  data.dualRadius = data.alphaPrime / data.thermalRadius ∧
  data.vacuumAmplitudeDensity =
    (1 / 12 : ℝ) * (data.thermalRadius / data.alphaPrime + 1 / data.thermalRadius) ∧
  data.vacuumAmplitudeDensity =
    (1 / 12 : ℝ) * (data.dualRadius / data.alphaPrime + 1 / data.dualRadius)

/-- Source-claim discharge definition for `c=1` thermal T-duality package at one loop. -/
def c_one_thermal_duality_package_via_source_claim
    (data : COneThermalDualityData)
    (h_source : StringSourceClaim
      AssumptionId.stringPerturbativeCOneThermalDuality
      (COneThermalDualityPackage data)) :
    COneThermalDualityPackage data :=
  h_source.discharge

end PhysicsLogic.StringTheory
