import PhysicsLogic.StringTheory.SourceClaims
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.StringTheory

open scoped BigOperators

set_option autoImplicit false


/-- Positive real power represented via logarithm/exponential. -/
noncomputable def realPowerRatio (x : ℝ) (num den : ℝ) : ℝ :=
  Real.exp ((num / den) * Real.log x)

/-- BFSS uplift parameter data for the D0 near-horizon sector. -/
structure BFSSUpliftParameterData where
  stringCouplingIIA : DimensionlessCoupling
  alphaPrime : StringSlope
  alphaPrimeSqrt : StringLength
  mTheoryPlanckMass : MassScale
  mTheoryCircleRadius : LengthScale
  harmonicCoefficient : DimensionlessCoefficient

/-- BFSS uplift package:
`c0 = 60π^3 g_A (α')^(7/2) = 60π^3 M11^(-9) R10^(-2)`. -/
def BFSSUpliftParameterPackage (data : BFSSUpliftParameterData) : Prop :=
  data.stringCouplingIIA > 0 ∧
  data.alphaPrime > 0 ∧
  data.alphaPrimeSqrt ≥ 0 ∧
  data.alphaPrimeSqrt ^ (2 : ℕ) = data.alphaPrime ∧
  data.mTheoryPlanckMass > 0 ∧
  data.mTheoryCircleRadius > 0 ∧
  data.harmonicCoefficient =
    60 * Real.pi ^ (3 : ℕ) * data.stringCouplingIIA *
      data.alphaPrime ^ (3 : ℕ) * data.alphaPrimeSqrt ∧
  data.harmonicCoefficient =
    60 * Real.pi ^ (3 : ℕ) /
      (data.mTheoryPlanckMass ^ (9 : ℕ) * data.mTheoryCircleRadius ^ (2 : ℕ))

/-- Source-claim discharge for BFSS uplift-parameter package. -/
def bfss_uplift_parameter_package_via_source_claim
    (data : BFSSUpliftParameterData)
    (h_source : StringSourceClaim
      AssumptionId.stringMatrixBfssUpliftParameters
      (BFSSUpliftParameterPackage data)) :
    BFSSUpliftParameterPackage data :=
  h_source.discharge

/-- Near-horizon harmonic-profile data for D0/M-wave geometry. -/
structure BFSSNearHorizonData where
  harmonicCoefficient : DimensionlessCoefficient
  d0Charge : ℕ
  radialDistance : ℝ
  harmonicProfile : ℝ
  sourceDensityYY : DensityScale
  mTheoryCircleRadius : LengthScale

/-- BFSS near-horizon package:
`f0(r)=c0 N / r^7` and stress source scaling `T_yy ~ N/R10`. -/
def BFSSNearHorizonPackage (data : BFSSNearHorizonData) : Prop :=
  data.d0Charge > 0 ∧
  data.radialDistance > 0 ∧
  data.mTheoryCircleRadius > 0 ∧
  data.harmonicProfile =
    data.harmonicCoefficient * (data.d0Charge : ℝ) / data.radialDistance ^ (7 : ℕ) ∧
  data.sourceDensityYY = (data.d0Charge : ℝ) / data.mTheoryCircleRadius

/-- Source-claim discharge for BFSS near-horizon/source package. -/
def bfss_near_horizon_package_via_source_claim
    (data : BFSSNearHorizonData)
    (h_source : StringSourceClaim
      AssumptionId.stringMatrixBfssNearHorizonDuality
      (BFSSNearHorizonPackage data)) :
    BFSSNearHorizonPackage data :=
  h_source.discharge

/-- Thermal near-extremal D0 black-hole data in BFSS regime. -/
structure BFSSBlackHoleThermalData where
  harmonicCoefficient : DimensionlessCoefficient
  d0Charge : ℕ
  horizonRadius : LengthScale
  beta : InverseTemperatureScale
  hawkingTemperature : TemperatureScale

/-- BFSS black-hole thermodynamic package:
`beta = (4π/7) r0 sqrt(c0 N / r0^7)` and `T_H = 1/beta`. -/
def BFSSBlackHoleThermalPackage (data : BFSSBlackHoleThermalData) : Prop :=
  data.d0Charge > 0 ∧
  data.horizonRadius > 0 ∧
  data.beta > 0 ∧
  data.beta =
    (4 * Real.pi / 7) * data.horizonRadius *
      Real.sqrt
        (data.harmonicCoefficient * (data.d0Charge : ℝ) /
          data.horizonRadius ^ (7 : ℕ)) ∧
  data.hawkingTemperature = 1 / data.beta

/-- Source-claim discharge for BFSS near-extremal black-hole thermodynamic package. -/
def bfss_black_hole_thermal_package_via_source_claim
    (data : BFSSBlackHoleThermalData)
    (h_source : StringSourceClaim
      AssumptionId.stringMatrixBfssBlackHoleThermodynamics
      (BFSSBlackHoleThermalPackage data)) :
    BFSSBlackHoleThermalPackage data :=
  h_source.discharge

/-- Canonical and microcanonical entropy-scaling data in BFSS thermodynamics. -/
structure BFSSMicrocanonicalEntropyData where
  rankN : ℕ
  betaBar : InverseTemperatureScale
  energyOverM : ScalingDimension
  canonicalPrefactor : DimensionlessCoefficient
  microcanonicalPrefactor : DimensionlessCoefficient
  canonicalEntropy : EntropyMeasure
  microcanonicalEntropy : EntropyMeasure

/-- BFSS entropy-scaling package:
canonical `S ~ N^(7/5) betaBar^(-9/5)` and
microcanonical `S ~ N^(1/2) (E/M)^(9/14)`. -/
def BFSSMicrocanonicalEntropyPackage (data : BFSSMicrocanonicalEntropyData) : Prop :=
  data.rankN > 0 ∧
  data.betaBar > 0 ∧
  data.energyOverM > 0 ∧
  data.canonicalPrefactor > 0 ∧
  data.microcanonicalPrefactor > 0 ∧
  data.canonicalEntropy =
    data.canonicalPrefactor *
      realPowerRatio (data.rankN : ℝ) 7 5 *
      realPowerRatio data.betaBar (-9) 5 ∧
  data.microcanonicalEntropy =
    data.microcanonicalPrefactor *
      realPowerRatio (data.rankN : ℝ) 1 2 *
      realPowerRatio data.energyOverM 9 14

/-- Source-claim discharge for BFSS canonical/microcanonical entropy-scaling package. -/
def bfss_microcanonical_entropy_package_via_source_claim
    (data : BFSSMicrocanonicalEntropyData)
    (h_source : StringSourceClaim
      AssumptionId.stringMatrixBfssMicrocanonicalEntropyScaling
      (BFSSMicrocanonicalEntropyPackage data)) :
    BFSSMicrocanonicalEntropyPackage data :=
  h_source.discharge

/-- Momentum/energy map data between D0 labels and asymptotic supergraviton kinematics. -/
structure BFSSMomentumMapData where
  d0Charge : ℕ
  mTheoryCircleRadius : LengthScale
  velocityNormSq : VelocitySquared
  transverseVelocity : Fin 9 → ℝ
  energy : Energy
  momentumY : MomentumNorm
  transverseMomentum : Fin 9 → MomentumNorm

/-- BFSS momentum map package:
`E = N v^2/(2R10)`, `P_y = N/R10`, and `P_i = N v_i/R10`. -/
def BFSSMomentumMapPackage (data : BFSSMomentumMapData) : Prop :=
  data.d0Charge > 0 ∧
  data.mTheoryCircleRadius > 0 ∧
  data.energy =
    (data.d0Charge : ℝ) * data.velocityNormSq / (2 * data.mTheoryCircleRadius) ∧
  data.momentumY = (data.d0Charge : ℝ) / data.mTheoryCircleRadius ∧
  (∀ i : Fin 9,
    data.transverseMomentum i =
      (data.d0Charge : ℝ) * data.transverseVelocity i / data.mTheoryCircleRadius)

/-- Source-claim discharge for BFSS D0/supergraviton kinematic map package. -/
def bfss_momentum_map_package_via_source_claim
    (data : BFSSMomentumMapData)
    (h_source : StringSourceClaim
      AssumptionId.stringMatrixBfssMomentumMap
      (BFSSMomentumMapPackage data)) :
    BFSSMomentumMapPackage data :=
  h_source.discharge

/-- BFSS conjecture data: reduced amplitudes in gravity and MQM channels. -/
structure BFSSSmatrixConjectureData where
  gravitationalReducedAmplitude : ComplexAmplitude
  mqmReducedAmplitude : ℕ → ComplexAmplitude

/-- BFSS conjecture package:
large-`N` convergence of reduced MQM amplitudes to M-theory supergraviton amplitudes. -/
def BFSSSmatrixConjecturePackage
    (data : BFSSSmatrixConjectureData) : Prop :=
  ∀ ε : ℝ, ε > 0 →
    ∃ N0 : ℕ,
      ∀ N : ℕ, N ≥ N0 →
        ‖data.mqmReducedAmplitude N - data.gravitationalReducedAmplitude‖ < ε

/-- Source-claim discharge for BFSS S-matrix conjecture package. -/
def bfss_smatrix_conjecture_package_via_source_claim
    (data : BFSSSmatrixConjectureData)
    (h_source : StringSourceClaim
      AssumptionId.stringMatrixBfssSmatrixConjecture
      (BFSSSmatrixConjecturePackage data)) :
    BFSSSmatrixConjecturePackage data :=
  h_source.discharge

/-- Matrix-string gauge-coupling map data after S/T duality chain. -/
structure MatrixStringGaugeCouplingData where
  stringCouplingIIA : DimensionlessCoupling
  gaugeCoupling2d : CouplingScale
  circleRadius : LengthScale

/-- Matrix-string gauge-coupling package:
`g_A = 1 / (sqrt(2π) g_YM R)`. -/
def MatrixStringGaugeCouplingPackage
    (data : MatrixStringGaugeCouplingData) : Prop :=
  data.stringCouplingIIA > 0 ∧
  data.gaugeCoupling2d > 0 ∧
  data.circleRadius > 0 ∧
  data.stringCouplingIIA =
    1 / (Real.sqrt (2 * Real.pi) * data.gaugeCoupling2d * data.circleRadius)

/-- Source-claim discharge for matrix-string gauge-coupling map package. -/
def matrix_string_gauge_coupling_package_via_source_claim
    (data : MatrixStringGaugeCouplingData)
    (h_source : StringSourceClaim
      AssumptionId.stringMatrixGaugeCouplingDuality
      (MatrixStringGaugeCouplingPackage data)) :
    MatrixStringGaugeCouplingPackage data :=
  h_source.discharge

/-- Symmetric-product orbifold sector data in the matrix-string IR limit. -/
structure MatrixStringSymmetricOrbifoldData where
  rankN : ℕ
  maxCycleLength : ℕ
  cycleMultiplicity : ℕ → ℕ
  partitionTotal : ℕ
  moduliSpaceIsSymmetricProductR8 : SourceClaim
/-- Symmetric-product orbifold package:
`M = Sym^N(R^8)` and cycle decomposition `N = Σ_K n_K K` up to a cutoff. -/
def MatrixStringSymmetricOrbifoldPackage
    (data : MatrixStringSymmetricOrbifoldData) : Prop :=
  data.rankN > 0 ∧
  data.maxCycleLength > 0 ∧
  data.moduliSpaceIsSymmetricProductR8 ∧
  data.partitionTotal =
    Finset.sum (Finset.Icc 1 data.maxCycleLength) (fun K => data.cycleMultiplicity K * K) ∧
  data.partitionTotal = data.rankN

/-- Source-claim discharge for symmetric-product orbifold IR package for matrix string theory. -/
def matrix_string_symmetric_orbifold_package_via_source_claim
    (data : MatrixStringSymmetricOrbifoldData)
    (h_source : StringSourceClaim
      AssumptionId.stringMatrixSymmetricOrbifoldIrLimit
      (MatrixStringSymmetricOrbifoldPackage data)) :
    MatrixStringSymmetricOrbifoldPackage data :=
  h_source.discharge

/-- DVV twist-field deformation data. -/
structure DVVTwistDeformationData where
  gaugeCoupling2d : CouplingScale
  deformationConstant : Dimless
  twistWeightLeft : ScalingDimension
  twistWeightRight : ScalingDimension
  deformationCoefficient : LengthScale

/-- DVV twist-field package:
weight `(3/2,3/2)` operator and deformation coupling `a0/g_YM`. -/
def DVVTwistDeformationPackage
    (data : DVVTwistDeformationData) : Prop :=
  data.gaugeCoupling2d > 0 ∧
  data.twistWeightLeft = (3 / 2 : ℝ) ∧
  data.twistWeightRight = (3 / 2 : ℝ) ∧
  data.deformationCoefficient = data.deformationConstant / data.gaugeCoupling2d

/-- Source-claim discharge for DVV twist-field deformation package. -/
def dvv_twist_deformation_package_via_source_claim
    (data : DVVTwistDeformationData)
    (h_source : StringSourceClaim
      AssumptionId.stringMatrixDvvTwistDeformation
      (DVVTwistDeformationPackage data)) :
    DVVTwistDeformationPackage data :=
  h_source.discharge

/-- DVV-coupling normalization data. -/
structure DVVCoefficientNormalizationData where
  deformationConstant : Dimless

/-- DVV normalization package:
`a0 = -2^(5/2) π^(3/2) = -(4 sqrt 2) (π sqrt π)`. -/
def DVVCoefficientNormalizationPackage
    (data : DVVCoefficientNormalizationData) : Prop :=
  data.deformationConstant =
    -(4 * Real.sqrt 2) * (Real.pi * Real.sqrt Real.pi)

/-- Source-claim discharge for DVV-coupling normalization package. -/
def dvv_coefficient_normalization_package_via_source_claim
    (data : DVVCoefficientNormalizationData)
    (h_source : StringSourceClaim
      AssumptionId.stringMatrixDvvCoefficientNormalization
      (DVVCoefficientNormalizationPackage data)) :
    DVVCoefficientNormalizationPackage data :=
  h_source.discharge

/-- Matrix-string to covariant-string tree-level amplitude matching data. -/
structure MatrixStringTreeAmplitudeData where
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  kPlus1 : DimensionlessMomentum
  kPlus2 : DimensionlessMomentum
  kPlus3 : DimensionlessMomentum
  mstAmplitude : ComplexAmplitude
  covariantAmplitude : ComplexAmplitude
  deltaPlusConservation : ComplexAmplitude
  normalizedCovariantAmplitude : ComplexAmplitude

/-- Tree-level matching package:
`k_i^+ = N_i`, `N_3 = N_1 + N_2`,
and `A_MST = A_cov / delta(k_3^+ - k_1^+ - k_2^+)`. -/
def MatrixStringTreeAmplitudePackage
    (data : MatrixStringTreeAmplitudeData) : Prop :=
  data.n1 > 0 ∧
  data.n2 > 0 ∧
  data.n3 = data.n1 + data.n2 ∧
  data.kPlus1 = (data.n1 : ℝ) ∧
  data.kPlus2 = (data.n2 : ℝ) ∧
  data.kPlus3 = (data.n3 : ℝ) ∧
  data.deltaPlusConservation ≠ 0 ∧
  data.normalizedCovariantAmplitude =
    data.covariantAmplitude / data.deltaPlusConservation ∧
  data.mstAmplitude = data.normalizedCovariantAmplitude

/-- Source-claim discharge for matrix-string/covariant-string tree-level matching package. -/
def matrix_string_tree_amplitude_package_via_source_claim
    (data : MatrixStringTreeAmplitudeData)
    (h_source : StringSourceClaim
      AssumptionId.stringMatrixTreeAmplitudeMatching
      (MatrixStringTreeAmplitudePackage data)) :
    MatrixStringTreeAmplitudePackage data :=
  h_source.discharge

/-- Matrix-string conjecture data for connected amplitudes in the large-`N` limit. -/
structure MatrixStringLargeNConjectureData where
  boostFactor : DimensionlessCoefficient
  targetAmplitude : ComplexAmplitude
  mstConnectedAmplitude : ℕ → ComplexAmplitude

/-- Matrix-string large-`N` conjecture package:
`(1/(C N)) A_MST^conn -> A_cov^conn / delta(sum k^+)`. -/
def MatrixStringLargeNConjecturePackage
    (data : MatrixStringLargeNConjectureData) : Prop :=
  data.boostFactor > 0 ∧
  ∀ ε : ℝ, ε > 0 →
    ∃ N0 : ℕ,
      ∀ N : ℕ, N ≥ N0 →
        ‖
          (((1 / (data.boostFactor * (N : ℝ))) : ℂ) * data.mstConnectedAmplitude N -
            data.targetAmplitude)‖ < ε

/-- Source-claim discharge for matrix-string large-`N` conjecture package. -/
def matrix_string_large_n_conjecture_package_via_source_claim
    (data : MatrixStringLargeNConjectureData)
    (h_source : StringSourceClaim
      AssumptionId.stringMatrixStringConjectureLargeN
      (MatrixStringLargeNConjecturePackage data)) :
    MatrixStringLargeNConjecturePackage data :=
  h_source.discharge

end PhysicsLogic.StringTheory
