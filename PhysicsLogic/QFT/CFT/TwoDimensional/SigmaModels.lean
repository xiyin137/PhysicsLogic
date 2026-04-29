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

/-- Conformal fixed-point condition: hatted Weyl-anomaly coefficients vanish. -/
def NlsmWeylAnomalyVanishing {Target : Type*}
    (β : HattedWeylAnomaly Target) : Prop :=
  (∀ x y : Target, β.betaMetric x y = 0) ∧
  (∀ x y : Target, β.betaBField x y = 0) ∧
  (∀ x : Target, β.betaDilaton x = 0)

/-- Minimal Buscher-T-duality data along one isometry circle direction. -/
structure BuscherCircleData (Base : Type*) where
  alphaPrime : StringSlope
  metricCircle : Base → ScalingDimension
  dualMetricCircle : Base → ScalingDimension
  dilaton : Base → ScalingDimension
  dualDilaton : Base → ScalingDimension

/-- Buscher-rule interface: circle-radius inversion and dilaton shift. -/
def BuscherRules {Base : Type*} (data : BuscherCircleData Base) : Prop :=
  data.alphaPrime > 0 ∧
  (∀ x : Base, data.metricCircle x > 0) ∧
  (∀ x : Base, data.dualMetricCircle x = data.alphaPrime ^ (2 : ℕ) / data.metricCircle x) ∧
  (∀ x : Base, data.dualDilaton x =
    data.dilaton x - (1 / 2 : ℝ) * Real.log ((1 / data.alphaPrime) * data.metricCircle x))

/-- Minimal gauged-WZW/coset-flow package. -/
structure GaugedWzwCosetData where
  alphaPrime : StringSlope
  level : ℕ
  radiusSq : StringSlope
  irCosetTheory : Type*
  /-- Distinguished vacuum/state object of the IR coset theory. This witness
      prevents the coset target from being merely a nonempty type label. -/
  cosetVacuum : irCosetTheory

/-- IR-flow interface from gauged WZW description to a conformal coset model. -/
def GaugedWzwCosetFlow (data : GaugedWzwCosetData) : Prop :=
  data.alphaPrime > 0 ∧
  data.level > 0 ∧
  data.radiusSq = data.alphaPrime * (data.level : ScalingDimension) ∧
  data.radiusSq > 0

/-- Liouville background-charge relation for marginal exponential interaction. -/
def LiouvilleMarginality (b Q : ScalingDimension) : Prop :=
  b ≠ 0 ∧ Q = b + 1 / b

/-- Liouville central-charge relation. -/
def LiouvilleCentralCharge (Q : ScalingDimension) (c : CentralCharge) : Prop :=
  c = 1 + 6 * Q ^ (2 : ℕ)

/-- Liouville marginality and central-charge compatibility at a conformal point. -/
def LiouvilleMarginalityData (b Q : ScalingDimension) (c : CentralCharge) : Prop :=
  LiouvilleMarginality b Q ∧ LiouvilleCentralCharge Q c

/-- Degenerate-field bootstrap recursion interface for Liouville structure constants. -/
def LiouvilleDozzRecursion
    (C : ScalingDimension → ScalingDimension → ScalingDimension →
      ComplexAmplitude) (b : ScalingDimension) : Prop :=
  b ≠ 0 ∧
  ∀ P₁ P₂ P₃ : ScalingDimension,
    C (P₁ + b) P₂ P₃ ≠ 0 ↔ C P₁ P₂ P₃ ≠ 0

end PhysicsLogic.QFT.CFT.TwoDimensional
