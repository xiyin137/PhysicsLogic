import PhysicsLogic.Assumptions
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

/-- Assumption-discharge definition for vanishing of hatted Weyl-anomaly coefficients at conformal points. -/
def nlsm_weyl_anomaly_vanishing_via_assumption {Target : Type*}
    (β : HattedWeylAnomaly Target)
    (h_phys : PhysicsAssumption
      AssumptionId.cft2dNlsmWeylAnomalyVanishing
      (NlsmWeylAnomalyVanishing β)) :
    NlsmWeylAnomalyVanishing β := by
  exact h_phys.proof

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

/-- Assumption-discharge definition for Buscher-rule validity in the current abstraction layer. -/
def buscher_rules_via_assumption {Base : Type*}
    (data : BuscherCircleData Base)
    (h_phys : PhysicsAssumption
      AssumptionId.cft2dBuscherRules
      (BuscherRules data)) :
    BuscherRules data := by
  exact h_phys.proof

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

/-- Assumption-discharge definition for gauged-WZW to coset-CFT flow relation. -/
def gauged_wzw_coset_flow_via_assumption
    (data : GaugedWzwCosetData)
    (h_phys : PhysicsAssumption
      AssumptionId.cft2dGaugedWzwCosetFlow
      (GaugedWzwCosetFlow data)) :
    GaugedWzwCosetFlow data := by
  exact h_phys.proof

/-- Liouville background-charge relation for marginal exponential interaction. -/
def LiouvilleMarginality (b Q : ScalingDimension) : Prop :=
  b ≠ 0 ∧ Q = b + 1 / b

/-- Liouville central-charge relation. -/
def LiouvilleCentralCharge (Q : ScalingDimension) (c : CentralCharge) : Prop :=
  c = 1 + 6 * Q ^ (2 : ℕ)

/-- Assumption-discharge definition for Liouville marginality/central-charge compatibility at conformal point. -/
def LiouvilleMarginalityData (b Q : ScalingDimension) (c : CentralCharge) : Prop :=
  LiouvilleMarginality b Q ∧ LiouvilleCentralCharge Q c

/-- Assumption-discharge definition for Liouville marginality relation used in this abstraction layer. -/
def liouville_marginality_via_assumption
    (b Q : ScalingDimension) (c : CentralCharge)
    (h_phys : PhysicsAssumption
      AssumptionId.cft2dLiouvilleMarginality
      (LiouvilleMarginalityData b Q c)) :
    LiouvilleMarginalityData b Q c := by
  exact h_phys.proof

/-- Degenerate-field bootstrap recursion interface for Liouville structure constants. -/
def LiouvilleDozzRecursion
    (C : ScalingDimension → ScalingDimension → ScalingDimension →
      ComplexAmplitude) (b : ScalingDimension) : Prop :=
  b ≠ 0 ∧
  ∀ P₁ P₂ P₃ : ScalingDimension,
    C (P₁ + b) P₂ P₃ ≠ 0 ↔ C P₁ P₂ P₃ ≠ 0

/-- Assumption-discharge definition for DOZZ-type recursion constraints from degenerate Liouville insertions. -/
def liouville_dozz_recursion_via_assumption
    (C : ScalingDimension → ScalingDimension → ScalingDimension →
      ComplexAmplitude) (b : ScalingDimension)
    (h_phys : PhysicsAssumption
      AssumptionId.cft2dLiouvilleDozzRecursion
      (LiouvilleDozzRecursion C b)) :
    LiouvilleDozzRecursion C b := by
  exact h_phys.proof

end PhysicsLogic.QFT.CFT.TwoDimensional
