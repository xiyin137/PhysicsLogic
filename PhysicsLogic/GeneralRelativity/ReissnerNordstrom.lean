import PhysicsLogic.GeneralRelativity.Singularities
import PhysicsLogic.ClassicalFieldTheory.Fields
import Mathlib.Tactic

namespace PhysicsLogic.GeneralRelativity

open SpaceTime ClassicalFieldTheory

/-- Radial coordinate used in the Reissner-Nordstrom chart. -/
noncomputable def rnSpatialRadius (x : SpaceTimePoint) : ℝ :=
  Real.sqrt ((x 1)^2 + (x 2)^2 + (x 3)^2)

/-- Reissner-Nordstrom lapse factor
`Delta(r)=1-2GM/(rc^2)+GQ^2/(r^2 c^4)` in the current coordinate chart. -/
noncomputable def reissnerNordstromLapseFactor
    (consts : GRConstants) (M : MassScale) (Q : ChargeScale) (r : ℝ) : ℝ :=
  1 - 2 * (consts.G : ℝ) * M.value / (r * (consts.c : ℝ)^2) +
    (consts.G : ℝ) * Q.value^2 / (r^2 * (consts.c : ℝ)^4)

/-- Regular part of the displayed Reissner-Nordstrom coordinate chart. -/
def ReissnerNordstromRegularCoordinate
    (consts : GRConstants) (M : MassScale) (Q : ChargeScale)
    (x : SpaceTimePoint) : Prop :=
  0 < rnSpatialRadius x ∧
    reissnerNordstromLapseFactor consts M Q (rnSpatialRadius x) ≠ 0

/-- Reissner-Nordström metric (charged, non-rotating):

    ds² = -(1 - 2GM/rc² + GQ²/r²c⁴)c²dt² + (1 - 2GM/rc² + GQ²/r²c⁴)⁻¹dr² + r²dΩ²
-/
noncomputable def reissnerNordstromMetricTensor
    (consts : GRConstants) (M : MassScale) (Q : ChargeScale)
    (x : SpaceTimePoint) (mu nu : Fin 4) : ℝ :=
  let r := rnSpatialRadius x
  let delta := reissnerNordstromLapseFactor consts M Q r
  match mu, nu with
  | 0, 0 => -delta * (consts.c : ℝ)^2
  | 1, 1 => 1 / delta
  | 2, 2 => r^2
  | 3, 3 => r^2 * (Real.sin (x 2))^2
  | _, _ => 0

noncomputable def reissnerNordstromInverseMetricTensor
    (consts : GRConstants) (M : MassScale) (Q : ChargeScale)
    (x : SpaceTimePoint) (mu nu : Fin 4) : ℝ :=
  let r := rnSpatialRadius x
  let delta := reissnerNordstromLapseFactor consts M Q r
  match mu, nu with
  | 0, 0 => -(1 / delta) / (consts.c : ℝ)^2
  | 1, 1 => delta
  | 2, 2 => 1 / r^2
  | 3, 3 => 1 / (r^2 * (Real.sin (x 2))^2)
  | _, _ => 0

noncomputable def reissnerNordstromMetricDeterminant
    (consts : GRConstants) (x : SpaceTimePoint) : ℝ :=
  -(consts.c : ℝ)^2 * (rnSpatialRadius x)^4 * (Real.sin (x 2))^2

/-- The coordinate tensor is diagonal, hence symmetric. -/
theorem reissnerNordstromMetricTensor_symmetric
    (consts : GRConstants) (M : MassScale) (Q : ChargeScale)
    (x : SpaceTimePoint) (mu nu : Fin 4) :
    reissnerNordstromMetricTensor consts M Q x mu nu =
      reissnerNordstromMetricTensor consts M Q x nu mu := by
  dsimp [reissnerNordstromMetricTensor]
  fin_cases mu <;> fin_cases nu <;> simp

/-- Coordinate chart data tying a genuine metric object to the
Reissner-Nordstrom coordinate formulas on a nonempty regular chart domain. -/
structure ReissnerNordstromMetricChartData
    (consts : GRConstants) (M : MassScale) (Q : ChargeScale) where
  domain : Set SpaceTimePoint
  domain_nonempty : ∃ x, x ∈ domain
  regular_on_domain :
    ∀ x, x ∈ domain → ReissnerNordstromRegularCoordinate consts M Q x
  angular_regular_on_domain : ∀ x, x ∈ domain → Real.sin (x 2) ≠ 0
  metric : SpacetimeMetric
  metric_agrees :
    ∀ x, x ∈ domain →
      ∀ mu nu, metric.g x mu nu = reissnerNordstromMetricTensor consts M Q x mu nu
  inverse_agrees :
    ∀ x, x ∈ domain →
      ∀ mu nu, metric.inverseMetric x mu nu =
        reissnerNordstromInverseMetricTensor consts M Q x mu nu
  determinant_agrees :
    ∀ x, x ∈ domain →
      metric.metricDeterminant x = reissnerNordstromMetricDeterminant consts x

noncomputable def reissnerNordstromMetric
    (consts : GRConstants) (M : MassScale) (Q : ChargeScale)
    (chart : ReissnerNordstromMetricChartData consts M Q) :
    SpacetimeMetric :=
  chart.metric

/-- Mass-length parameter `GM/c²` in the Reissner-Nordstrom horizon
quadratic. -/
noncomputable def rnMassLengthValue (consts : GRConstants) (M : MassScale) : ℝ :=
  (consts.G : ℝ) * M.value / (consts.c : ℝ)^2

/-- Charge-length-squared parameter `GQ²/c⁴` in the Reissner-Nordstrom horizon
quadratic. -/
noncomputable def rnChargeLengthSq (consts : GRConstants) (Q : ChargeScale) : ℝ :=
  (consts.G : ℝ) * Q.value^2 / (consts.c : ℝ)^4

/-- Discriminant of the Reissner-Nordstrom radial horizon quadratic. -/
noncomputable def rnHorizonDiscriminant
    (consts : GRConstants) (M : MassScale) (Q : ChargeScale) : ℝ :=
  (rnMassLengthValue consts M)^2 - rnChargeLengthSq consts Q

/-- Inner (Cauchy) horizon -/
noncomputable def rnInnerHorizon (consts : GRConstants) (M : MassScale) (Q : ChargeScale) :
    LengthScale :=
  (rnMassLengthValue consts M -
    Real.sqrt (rnHorizonDiscriminant consts M Q) : ℝ)

/-- Outer (event) horizon -/
noncomputable def rnOuterHorizon (consts : GRConstants) (M : MassScale) (Q : ChargeScale) :
    LengthScale :=
  (rnMassLengthValue consts M +
    Real.sqrt (rnHorizonDiscriminant consts M Q) : ℝ)

/-- When the Reissner-Nordstrom horizon discriminant vanishes, the inner and
outer horizon radii coincide. -/
theorem rnHorizons_coincide_of_zero_discriminant
    (consts : GRConstants) (M : MassScale) (Q : ChargeScale)
    (hdisc : rnHorizonDiscriminant consts M Q = 0) :
    (rnInnerHorizon consts M Q).value = (rnOuterHorizon consts M Q).value := by
  dsimp [rnInnerHorizon, rnOuterHorizon]
  rw [hdisc, Real.sqrt_zero]
  ring

/-- Structure for Reissner-Nordström black hole theory -/
structure RNTheory (consts : GRConstants) (M : MassScale) (Q : ChargeScale) where
  /-- Chart-level RN coordinate data for the selected metric. -/
  metric_chart : ReissnerNordstromMetricChartData consts M Q
  /-- Connection theory for RN metric -/
  connection : ConnectionTheory (reissnerNordstromMetric consts M Q metric_chart)
  /-- Curvature theory for RN metric -/
  curvature : CurvatureTheory (reissnerNordstromMetric consts M Q metric_chart)
  /-- RN metric solves Einstein-Maxwell equations -/
  solves_einstein_maxwell : ∃ (T : TensorField 4 4),
    satisfiesEFE consts curvature T
  /-- RN reduces to Schwarzschild when Q = 0 -/
  reduces_to_schwarzschild : Q = 0 →
    ∀ (hM : M > 0)
      (chart : SchwarzschildMetricChartData consts M hM),
      reissnerNordstromMetric consts M Q metric_chart =
        schwarzschildMetric consts M hM chart
  /-- Electric field of charged black hole -/
  electricField : LengthScale → ElectricFieldScale  -- as function of radius
  /-- Electric field formula: E = Q/(4πε₀r²) -/
  electric_field_formula :
    ∀ (r : LengthScale), r > 0 → electricField r = Q / (4 * Real.pi * r.value ^ (2 : ℕ))

/-- Charged (Reissner-Nordström) black hole parameters -/
structure RNBlackHoleParams (consts : GRConstants) where
  mass : InvariantMass
  mass_pos : mass > 0
  charge : ChargeScale

/-- Extremal condition: Q² = (GM/c²)² (horizons coincide) -/
def IsExtremalRN (consts : GRConstants) (params : RNBlackHoleParams consts) : Prop :=
  params.charge.value ^ (2 : ℕ) =
    (((consts.G : ℝ) * params.mass / (consts.c : ℝ)^2) ^ (2 : ℕ))

end PhysicsLogic.GeneralRelativity
