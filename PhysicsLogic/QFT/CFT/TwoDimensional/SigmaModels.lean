import PhysicsLogic.Units
import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace PhysicsLogic.QFT.CFT.TwoDimensional

set_option autoImplicit false

/-- Nonlinear-sigma-model background couplings in a 2D CFT interface. -/
structure SigmaModelBackground (Target : Type*) where
  metric : Target → Target → ScalingDimension
  bField : Target → Target → ScalingDimension
  dilaton : Target → ScalingDimension

/-- Hatted Weyl-anomaly coefficients that multiply renormalized worldsheet operators. -/
structure HattedWeylAnomaly (Target : Type*) where
  betaMetric : Target → Target → ScalingDimension
  betaBField : Target → Target → ScalingDimension
  betaDilaton : Target → ScalingDimension

/-- Nonlinear sigma-model conformal-point data: the hatted Weyl-anomaly
coefficients vanish against the chosen background. -/
structure NlsmWeylInvariantData (Target : Type*) where
  background : SigmaModelBackground Target
  anomaly : HattedWeylAnomaly Target
  betaMetricVanishes : ∀ x y : Target, anomaly.betaMetric x y = 0
  betaBFieldVanishes : ∀ x y : Target, anomaly.betaBField x y = 0
  betaDilatonVanishes : ∀ x : Target, anomaly.betaDilaton x = 0

/-- Buscher T-duality data along one isometry circle direction. -/
structure BuscherCircleData (Base : Type*) where
  alphaPrime : StringSlope
  metricCircle : Base → ScalingDimension
  dualMetricCircle : Base → ScalingDimension
  dilaton : Base → ScalingDimension
  dualDilaton : Base → ScalingDimension
  alphaPrimePositive : alphaPrime > 0
  metricCirclePositive : ∀ x : Base, metricCircle x > 0
  dualMetricCircleRule :
    ∀ x : Base, dualMetricCircle x = alphaPrime ^ (2 : ℕ) / metricCircle x
  dualDilatonShift :
    ∀ x : Base, dualDilaton x =
      dilaton x - (1 / 2 : ℝ) * Real.log ((1 / alphaPrime) * metricCircle x)

/-- Minimal gauged-WZW/coset-flow package. -/
structure GaugedWzwCosetData where
  alphaPrime : StringSlope
  level : ℕ
  radiusSq : StringSlope
  irCosetTheory : Type*
  /-- Distinguished vacuum/state object of the IR coset theory. This witness
      prevents the coset target from being merely a nonempty type label. -/
  cosetVacuum : irCosetTheory
  /-- The sigma-model slope is positive. -/
  alphaPrimePositive : alphaPrime > 0
  /-- The WZW level is positive. -/
  levelPositive : level > 0
  /-- Radius-square relation in the coset sigma-model limit. -/
  radiusSqFromLevel : radiusSq = alphaPrime * (level : ScalingDimension)
  /-- The induced coset radius is positive. -/
  radiusSqPositive : radiusSq > 0

/-- Liouville marginality and central-charge compatibility data at a conformal
point. -/
structure LiouvilleMarginalityData where
  b : ScalingDimension
  Q : ScalingDimension
  c : CentralCharge
  bNonzero : b ≠ 0
  backgroundCharge : Q = b + 1 / b
  centralCharge : c = 1 + 6 * Q ^ (2 : ℕ)

/-- Degenerate-field bootstrap recursion interface for Liouville structure constants. -/
structure LiouvilleDozzRecursionData where
  C : ScalingDimension → ScalingDimension → ScalingDimension → ComplexAmplitude
  b : ScalingDimension
  bNonzero : b ≠ 0
  shiftNonzeroEquivalence : ∀ P₁ P₂ P₃ : ScalingDimension,
    C (P₁ + b) P₂ P₃ ≠ 0 ↔ C P₁ P₂ P₃ ≠ 0

end PhysicsLogic.QFT.CFT.TwoDimensional
