import PhysicsLogic.GeneralRelativity.EinsteinEquations
import PhysicsLogic.ClassicalFieldTheory.EnergyMomentum
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

namespace PhysicsLogic.GeneralRelativity

open SpaceTime ClassicalFieldTheory

/-- Radial denominator appearing in the FLRW coordinate chart. -/
noncomputable def flrwRadialDenominator (k : ℤ) (x : SpaceTimePoint) : ℝ :=
  1 - (k : ℝ) * (x 1)^2

/-- Coordinate points where the displayed FLRW spherical chart has no coordinate
singularity in the inverse metric or determinant. -/
def FLRWRegularCoordinate (consts : GRConstants) (a : ℝ → ℝ) (k : ℤ)
    (x : SpaceTimePoint) : Prop :=
  consts.c ≠ 0 ∧
    a (x 0) ≠ 0 ∧
    x 1 ≠ 0 ∧
    Real.sin (x 2) ≠ 0 ∧
    flrwRadialDenominator k x ≠ 0

/-- Friedmann-Lemaître-Robertson-Walker (FLRW) metric:

    ds² = -c²dt² + a(t)²[dr²/(1-kr²) + r²(dθ² + sin²θ dφ²)]

    where k = +1 (closed), 0 (flat), -1 (open)
-/
noncomputable def flrwMetricTensor (consts : GRConstants) (a : ℝ → ℝ) (k : ℤ)
    (_hk : k = -1 ∨ k = 0 ∨ k = 1)
    (x : SpaceTimePoint) (mu nu : Fin 4) : ℝ :=
  let t := x 0
  let r := x 1
  let denom := flrwRadialDenominator k x
  match mu, nu with
  | 0, 0 => -consts.c^2
  | 1, 1 => (a t)^2 / denom
  | 2, 2 => (a t)^2 * r^2
  | 3, 3 => (a t)^2 * r^2 * (Real.sin (x 2))^2
  | _, _ => 0

noncomputable def flrwInverseMetricTensor (consts : GRConstants) (a : ℝ → ℝ) (k : ℤ)
    (_hk : k = -1 ∨ k = 0 ∨ k = 1)
    (x : SpaceTimePoint) (mu nu : Fin 4) : ℝ :=
  let t := x 0
  let r := x 1
  let denom := flrwRadialDenominator k x
  match mu, nu with
  | 0, 0 => -(1 / consts.c^2)
  | 1, 1 => denom / (a t)^2
  | 2, 2 => 1 / ((a t)^2 * r^2)
  | 3, 3 => 1 / ((a t)^2 * r^2 * (Real.sin (x 2))^2)
  | _, _ => 0

noncomputable def flrwMetricDeterminant (consts : GRConstants) (a : ℝ → ℝ) (k : ℤ)
    (_hk : k = -1 ∨ k = 0 ∨ k = 1)
    (x : SpaceTimePoint) : ℝ :=
  -consts.c^2 * (a (x 0))^6 * (x 1)^4 * (Real.sin (x 2))^2 /
    flrwRadialDenominator k x

/-- The FLRW coordinate tensor is diagonal, hence symmetric. -/
theorem flrwMetricTensor_symmetric
    (consts : GRConstants) (a : ℝ → ℝ) (k : ℤ)
    (hk : k = -1 ∨ k = 0 ∨ k = 1)
    (x : SpaceTimePoint) (mu nu : Fin 4) :
    flrwMetricTensor consts a k hk x mu nu =
      flrwMetricTensor consts a k hk x nu mu := by
  dsimp [flrwMetricTensor]
  fin_cases mu <;> fin_cases nu <;> simp

/-- Coordinate chart data tying a genuine global metric object to the FLRW
coordinate formulas on a nonempty regular chart domain.

The displayed tensor is a coordinate expression with singular loci in the
spherical chart.  It is not promoted directly to a global `SpacetimeMetric`;
concrete cosmology developments must supply a metric object and prove agreement
with these formulas on the chosen regular domain. -/
structure FLRWMetricChartData (consts : GRConstants) (a : ℝ → ℝ) (k : ℤ)
    (hk : k = -1 ∨ k = 0 ∨ k = 1) where
  domain : Set SpaceTimePoint
  domain_nonempty : ∃ x, x ∈ domain
  regular_on_domain : ∀ x, x ∈ domain → FLRWRegularCoordinate consts a k x
  metric : SpacetimeMetric
  metric_agrees :
    ∀ x, x ∈ domain →
      ∀ mu nu, metric.g x mu nu = flrwMetricTensor consts a k hk x mu nu
  inverse_agrees :
    ∀ x, x ∈ domain →
      ∀ mu nu, metric.inverseMetric x mu nu =
        flrwInverseMetricTensor consts a k hk x mu nu
  determinant_agrees :
    ∀ x, x ∈ domain →
      metric.metricDeterminant x = flrwMetricDeterminant consts a k hk x

noncomputable def flrwMetric (consts : GRConstants) (a : ℝ → ℝ) (k : ℤ)
    (hk : k = -1 ∨ k = 0 ∨ k = 1)
    (chart : FLRWMetricChartData consts a k hk) :
    SpacetimeMetric :=
  chart.metric

/-- Hubble parameter: H(t) = ȧ(t)/a(t) -/
noncomputable def hubbleParameter (a : ℝ → ℝ) (t : ℝ) : FrequencyScale :=
  deriv a t / a t

/-- Critical density: ρ_crit = 3H²/(8πG) -/
noncomputable def criticalDensity (consts : GRConstants) (H : FrequencyScale) : DensityScale :=
  3 * H^2 / (8 * Real.pi * consts.G)

/-- Density parameter: Ω = ρ/ρ_crit -/
noncomputable def densityParameter (ρ ρ_crit : ℝ) : ℝ :=
  ρ / ρ_crit

/-- Equation of state: w = p/ρ -/
noncomputable def equationOfState (p ρ : ℝ) : ℝ :=
  p / ρ

/-- First Friedmann equation: H² = (8πG/3)ρ - kc²/a² + Λc²/3 -/
def satisfiesFriedmann1 (consts : GRConstants) (a : ℝ → ℝ) (ρ : ℝ → DensityScale) (k : ℤ) : Prop :=
  ∀ t, (hubbleParameter a t).value^2 =
       (8 * Real.pi * consts.G / 3) * (ρ t).value -
         (k : ℝ) * consts.c^2 / (a t)^2 + consts.Λ.value * consts.c^2 / 3

/-- In a flat, zero-cosmological-constant FLRW model, the critical-density
formula is exactly the density that makes the first Friedmann equation read
`H² = (8πG/3)ρ`. -/
theorem criticalDensity_satisfies_flat_friedmann1_noLambda
    (consts : GRConstants) (a : ℝ → ℝ)
    (hΛ : consts.Λ.value = 0) :
    satisfiesFriedmann1 consts a
      (fun t => criticalDensity consts (hubbleParameter a t)) 0 := by
  intro t
  dsimp [satisfiesFriedmann1, criticalDensity, hubbleParameter]
  have hG : consts.G.value ≠ 0 := by
    have h : (0 : Units.Dimful).value < consts.G.value := consts.G_pos
    simpa [Units.Dimful.value_zero] using ne_of_gt h
  simp [hΛ, OfNat.ofNat]
  field_simp [hG]
  ring_nf

/-- Second Friedmann equation (acceleration equation):
    ä/a = -(4πG/3)(ρ + 3p/c²) + Λc²/3
-/
def satisfiesFriedmann2 (consts : GRConstants) (a : ℝ → ℝ)
    (ρ p : ℝ → DensityScale) : Prop :=
  ∀ t, deriv (deriv a) t / a t =
       -(4 * Real.pi * consts.G / 3) *
          ((ρ t).value + 3 * (p t).value / consts.c^2) +
        consts.Λ.value * consts.c^2 / 3

/-- Fluid equation (continuity): ρ̇ + 3H(ρ + p/c²) = 0 -/
def satisfiesFluidEquation (consts : GRConstants) (a : ℝ → ℝ)
    (ρ p : ℝ → DensityScale) : Prop :=
  ∀ t, deriv (fun s => (ρ s).value) t +
    3 * (hubbleParameter a t).value * ((ρ t).value + (p t).value / consts.c^2) = 0

/-- Structure for cosmological parameters -/
structure CosmologicalParameters (consts : GRConstants) where
  /-- Scale factor a(t) describes cosmic expansion -/
  scaleFactor : ScalingDimension → ScalingDimension
  /-- Present-day Hubble constant H₀ ≈ 70 km/s/Mpc -/
  hubbleConstant : FrequencyScale
  /-- Hubble constant is positive -/
  hubbleConstant_positive : hubbleConstant > 0
  /-- Present time t₀ -/
  presentTime : TimeScale
  /-- Hubble constant equals H at present time -/
  hubble_at_present : hubbleParameter scaleFactor presentTime.value = hubbleConstant

/-- Structure for FLRW cosmology solutions -/
structure FLRWCosmology (consts : GRConstants) (k : ℤ) (hk : k = -1 ∨ k = 0 ∨ k = 1) where
  /-- Scale factor -/
  a : ℝ → ℝ
  /-- Density -/
  ρ : ℝ → DensityScale
  /-- Pressure -/
  p : ℝ → DensityScale
  /-- Chart-level FLRW coordinate data for the selected metric. -/
  metric_chart : FLRWMetricChartData consts a k hk
  /-- Curvature theory for FLRW metric -/
  curvature : CurvatureTheory (flrwMetric consts a k hk metric_chart)
  /-- Satisfies first Friedmann equation -/
  friedmann1 : satisfiesFriedmann1 consts a ρ k
  /-- Satisfies second Friedmann equation -/
  friedmann2 : satisfiesFriedmann2 consts a ρ p
  /-- Satisfies fluid equation -/
  fluid_equation : satisfiesFluidEquation consts a ρ p
  /-- FLRW with perfect fluid satisfies Einstein equations -/
  satisfies_efe : ∀ (u : SpaceTimePoint → Fin 4 → ℝ),
    satisfiesEFE consts curvature
                 (perfectFluidStressEnergy (flrwMetric consts a k hk metric_chart)
                   (fun x => (ρ (x 0)).value)
                   (fun x => (p (x 0)).value)
                   u)

/-- Structure for standard cosmological solutions -/
structure CosmologicalSolutions (consts : GRConstants) where
  /-- Matter-dominated universe: w = 0, ρ ∝ a⁻³ -/
  matter_dominated : ∀ (k : ℤ),
    ∃ (a : ℝ → ℝ) (ρ : ℝ → DensityScale), satisfiesFriedmann1 consts a ρ k
  /-- Radiation-dominated universe: w = 1/3, ρ ∝ a⁻⁴ -/
  radiation_dominated : ∀ (k : ℤ),
    ∃ (a : ℝ → ℝ) (ρ : ℝ → DensityScale), satisfiesFriedmann1 consts a ρ k
  /-- Dark energy (cosmological constant): w = -1, ρ = const -/
  dark_energy_dominated : ∀ (k : ℤ),
    ∃ (a : ℝ → ℝ) (ρ : ℝ → DensityScale),
      (∀ (t₁ t₂ : ℝ), ρ t₁ = ρ t₂) ∧
      satisfiesFriedmann1 consts a ρ k
  /-- Flat matter-dominated: a ∝ t^(2/3) -/
  flat_matter_scaling : ∃ (a : ℝ → ℝ) (ρ : ℝ → DensityScale), satisfiesFriedmann1 consts a ρ 0
  /-- Flat radiation-dominated: a ∝ t^(1/2) -/
  flat_radiation_scaling : ∃ (a : ℝ → ℝ) (ρ : ℝ → DensityScale), satisfiesFriedmann1 consts a ρ 0

/-- de Sitter scale factor in flat slicing. -/
noncomputable def deSitterScaleFactor (consts : GRConstants) (Λ_val : CurvatureScale) :
    ℝ → ℝ :=
  fun t => Real.exp (Real.sqrt (Λ_val.value / 3) * consts.c * t)

/-- de Sitter spacetime in flat FLRW slicing.  A caller must provide chart data
for the exponential scale factor instead of promoting the coordinate tensor by a
global well-formedness token. -/
noncomputable def deSitterMetric (consts : GRConstants) (Λ_val : CurvatureScale) (_hΛ : Λ_val > 0)
    (chart :
      FLRWMetricChartData
        consts
        (deSitterScaleFactor consts Λ_val)
        0
        (Or.inr (Or.inl rfl))) :
    SpacetimeMetric :=
  flrwMetric consts (deSitterScaleFactor consts Λ_val) 0 (Or.inr (Or.inl rfl)) chart

/-- Structure for de Sitter and anti-de Sitter spacetimes -/
structure MaximalSymmetrySpacetimes (consts : GRConstants) where
  /-- Anti-de Sitter metric -/
  antiDeSitterMetric : (Λ_val : CurvatureScale) → Λ_val < 0 → SpacetimeMetric

/-- Cosmological redshift: z = a₀/a - 1 -/
noncomputable def cosmologicalRedshift (a : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  a t₀ / a t - 1

/-- Structure for observational cosmology -/
structure ObservationalCosmology (consts : GRConstants) where
  /-- Cosmic microwave background (CMB) temperature evolution: T ∝ 1/a -/
  cmb_temperature_scaling : ∀ (a : ℝ → ℝ) (T₀ : TemperatureScale) (t t₀ : ℝ),
    ∃ T : TemperatureScale, T.value = T₀.value * a t₀ / a t
  /-- Age of universe from scale factor -/
  universeAge : (a : ℝ → ℝ) → (present : TimeScale) → TimeScale
  /-- Big Bang singularity at t = 0 (a → 0) -/
  big_bang_singularity : ∀ (a : ℝ → ℝ) (ρ : ℝ → DensityScale),
    satisfiesFriedmann1 consts a ρ 0 →
    (∀ ε > 0, ∃ t : TimeScale, t > 0 ∧ a t.value < ε) →
    ∃ t : TimeScale, t > 0 ∧ a t.value < 1

end PhysicsLogic.GeneralRelativity
