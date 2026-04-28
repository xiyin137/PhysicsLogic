import PhysicsLogic.GeneralRelativity.EnergyConditions
import PhysicsLogic.SpaceTime.Symmetries
import Mathlib.Tactic

namespace PhysicsLogic.GeneralRelativity

open SpaceTime

/-- Coordinate radial distance from the chosen origin. -/
noncomputable def spatialRadius (x : SpaceTimePoint) : LengthScale :=
  ⟨Real.sqrt ((x 1)^2 + (x 2)^2 + (x 3)^2)⟩

/-- The mass length `GM/c²` used in Schwarzschild coordinates.

This is a scale parameter in the coordinate metric, not a named horizon result.
The horizon claim is the zero of the lapse factor below. -/
noncomputable def gravitationalLengthScale (consts : GRConstants) (M : MassScale) : LengthScale :=
  consts.G * M / consts.c^2

/-- Schwarzschild lapse factor `f(r)=1-2GM/(c²r)`.

Geometric claims such as horizon location must be stated as facts about this
factor, not as standalone literal radius definitions. -/
noncomputable def schwarzschildLapseFactor
    (consts : GRConstants) (M : MassScale) (r : LengthScale) : ℝ :=
  1 - 2 * (gravitationalLengthScale consts M).value / r.value

/-- Coordinate points where the Schwarzschild chart is regular away from the
origin and the Killing horizon. -/
def SchwarzschildRegularCoordinate
    (consts : GRConstants) (M : MassScale) (x : SpaceTimePoint) : Prop :=
  0 < (spatialRadius x).value ∧
    schwarzschildLapseFactor consts M (spatialRadius x) ≠ 0

/-- Exterior coordinate region, characterized by positive lapse. -/
def SchwarzschildExterior
    (consts : GRConstants) (M : MassScale) (x : SpaceTimePoint) : Prop :=
  0 < schwarzschildLapseFactor consts M (spatialRadius x)

/-- Interior coordinate region, characterized by negative lapse. -/
def SchwarzschildInterior
    (consts : GRConstants) (M : MassScale) (x : SpaceTimePoint) : Prop :=
  schwarzschildLapseFactor consts M (spatialRadius x) < 0

/-- Killing-horizon candidate for the Schwarzschild chart: the zero locus of the
static lapse factor. -/
def SchwarzschildHorizon
    (consts : GRConstants) (M : MassScale) : Set SpaceTimePoint :=
  {x | schwarzschildLapseFactor consts M (spatialRadius x) = 0}

/-- A coordinate point on the positive `x¹` axis at radial coordinate `r`. -/
noncomputable def schwarzschildAxisPoint (r : LengthScale) : SpaceTimePoint :=
  fun i => if i = (1 : Fin 4) then r.value else 0

/-- The spatial radius of an axis point is the absolute value of its displayed
radial coordinate. -/
theorem spatialRadius_schwarzschildAxisPoint_value (r : LengthScale) :
    (spatialRadius (schwarzschildAxisPoint r)).value = |r.value| := by
  simp [spatialRadius, schwarzschildAxisPoint, Real.sqrt_sq_eq_abs]

/-- For nonnegative displayed radius, the axis point has exactly that spatial
radius. -/
theorem spatialRadius_schwarzschildAxisPoint_of_nonneg
    (r : LengthScale) (hr : 0 ≤ r.value) :
    spatialRadius (schwarzschildAxisPoint r) = r := by
  cases r with
  | mk rv =>
    simp [spatialRadius, schwarzschildAxisPoint, Real.sqrt_sq_eq_abs,
      abs_of_nonneg hr]

/-- The displayed Schwarzschild horizon point on the positive `x¹` axis. -/
noncomputable def schwarzschildAxisPointAtTwiceGravLength
    (consts : GRConstants) (M : MassScale) : SpaceTimePoint :=
  schwarzschildAxisPoint (2 * gravitationalLengthScale consts M)

/-- The lapse factor vanishes at twice the mass length.  This is the algebraic
coordinate calculation behind the usual `r = 2GM/c²` statement. -/
theorem schwarzschildLapseFactor_vanishes_at_twice_gravitationalLength
    (consts : GRConstants) (M : MassScale) (hM : M > 0) :
    schwarzschildLapseFactor consts M (2 * gravitationalLengthScale consts M) = 0 := by
  dsimp [schwarzschildLapseFactor, gravitationalLengthScale]
  have hGpos : 0 < consts.G.value := by
    have h := consts.G_pos
    change (0 : GravitationalCouplingScale) < consts.G at h
    change (0 : GravitationalCouplingScale).value < consts.G.value at h
    simpa using h
  have hMpos : 0 < M.value := by
    have h := hM
    change (0 : MassScale) < M at h
    change (0 : MassScale).value < M.value at h
    simpa using h
  have hcpos : 0 < consts.c.value := by
    have h := consts.c_pos
    change (0 : SpeedScale) < consts.c at h
    change (0 : SpeedScale).value < consts.c.value at h
    simpa using h
  have hG_ne : consts.G.value ≠ 0 := ne_of_gt hGpos
  have hM_ne : M.value ≠ 0 := ne_of_gt hMpos
  have hc_ne : consts.c.value ≠ 0 := ne_of_gt hcpos
  have h_length : (consts.G * M / consts.c ^ 2).value ≠ 0 := by
    simp [hG_ne, hM_ne, hc_ne]
  field_simp [h_length]
  have htwo : (2 : Units.Dimful).value = 2 := by
    change (OfNat.ofNat 2 : Units.Dimful).value = 2
    rfl
  rw [htwo]
  norm_num

/-- The explicit positive-axis point at `r = 2GM/c²` belongs to the lapse-zero
Schwarzschild horizon set. -/
theorem schwarzschildAxisPointAtTwiceGravLength_mem
    (consts : GRConstants) (M : MassScale) (hM : M > 0) :
    schwarzschildAxisPointAtTwiceGravLength consts M ∈ SchwarzschildHorizon consts M := by
  change schwarzschildLapseFactor consts M
    (spatialRadius (schwarzschildAxisPointAtTwiceGravLength consts M)) = 0
  have hGpos : 0 < consts.G.value := by
    have h := consts.G_pos
    change (0 : GravitationalCouplingScale) < consts.G at h
    change (0 : GravitationalCouplingScale).value < consts.G.value at h
    simpa using h
  have hMpos : 0 < M.value := by
    have h := hM
    change (0 : MassScale) < M at h
    change (0 : MassScale).value < M.value at h
    simpa using h
  have h_nonneg : 0 ≤ (2 * gravitationalLengthScale consts M).value := by
    dsimp [gravitationalLengthScale]
    apply mul_nonneg
    · change (0 : ℝ) ≤ (2 : ℝ)
      norm_num
    · apply div_nonneg
      · exact mul_nonneg hGpos.le hMpos.le
      · exact sq_nonneg consts.c.value
  rw [schwarzschildAxisPointAtTwiceGravLength,
    spatialRadius_schwarzschildAxisPoint_of_nonneg _ h_nonneg]
  exact schwarzschildLapseFactor_vanishes_at_twice_gravitationalLength consts M hM

/-- Schwarzschild metric in Schwarzschild coordinates (t,r,θ,φ):

    ds² = -(1-r_s/r)c²dt² + (1-r_s/r)⁻¹dr² + r²(dθ² + sin²θ dφ²)

    Describes static, spherically symmetric vacuum solution
-/
noncomputable def schwarzschildMetricTensor (consts : GRConstants) (M : MassScale) (_hM : M > 0)
    (x : SpaceTimePoint) (μ ν : Fin 4) : ℝ :=
  let r := spatialRadius x
  let f := schwarzschildLapseFactor consts M r
  if 0 < r.value ∧ f ≠ 0 then
    match μ, ν with
    | 0, 0 => -f * consts.c^2
    | 1, 1 => f⁻¹
    | 2, 2 => r.value^2
    | 3, 3 => r.value^2 * (Real.sin (x 2))^2
    | _, _ => 0
  else 0

noncomputable def schwarzschildInverseMetricTensor (consts : GRConstants) (M : MassScale) (_hM : M > 0)
    (x : SpaceTimePoint) (μ ν : Fin 4) : ℝ :=
  let r := spatialRadius x
  let f := schwarzschildLapseFactor consts M r
  if 0 < r.value ∧ f ≠ 0 then
    match μ, ν with
    | 0, 0 => -f⁻¹ / consts.c^2
    | 1, 1 => f
    | 2, 2 => r.value⁻¹^2
    | 3, 3 => (r.value^2 * (Real.sin (x 2))^2)⁻¹
    | _, _ => 0
  else 0

noncomputable def schwarzschildMetricDeterminant (consts : GRConstants) (M : MassScale) (_hM : M > 0)
    (x : SpaceTimePoint) : ℝ :=
  let r := spatialRadius x
  let f := schwarzschildLapseFactor consts M r
  if 0 < r.value ∧ f ≠ 0 then -consts.c^2 * r.value^4 * (Real.sin (x 2))^2 else 0

/-- The coordinate metric is diagonal, hence symmetric. -/
theorem schwarzschildMetricTensor_symmetric
    (consts : GRConstants) (M : MassScale) (hM : M > 0)
    (x : SpaceTimePoint) (μ ν : Fin 4) :
    schwarzschildMetricTensor consts M hM x μ ν =
      schwarzschildMetricTensor consts M hM x ν μ := by
  dsimp [schwarzschildMetricTensor]
  by_cases hregular :
      0 < (spatialRadius x).value ∧
        schwarzschildLapseFactor consts M (spatialRadius x) ≠ 0
  · simp [hregular]
    fin_cases μ <;> fin_cases ν <;> simp
  · simp [hregular]

/-- Coordinate chart data tying a genuine global metric object to the
Schwarzschild coordinate formulas on a nonempty regular chart domain.

The coordinate tensor above is intentionally not promoted directly to a global
`SpacetimeMetric`: it is singular at the horizon, at the origin, and on angular
coordinate axes.  A concrete Schwarzschild development must provide a metric
object and prove that these formulas describe it on the chosen regular chart. -/
structure SchwarzschildMetricChartData
    (consts : GRConstants) (M : MassScale) (hM : M > 0) where
  domain : Set SpaceTimePoint
  domain_nonempty : ∃ x, x ∈ domain
  regular_on_domain : ∀ x, x ∈ domain → SchwarzschildRegularCoordinate consts M x
  angular_regular_on_domain : ∀ x, x ∈ domain → Real.sin (x 2) ≠ 0
  metric : SpacetimeMetric
  metric_agrees :
    ∀ x, x ∈ domain →
      ∀ μ ν, metric.g x μ ν = schwarzschildMetricTensor consts M hM x μ ν
  inverse_agrees :
    ∀ x, x ∈ domain →
      ∀ μ ν, metric.inverseMetric x μ ν =
        schwarzschildInverseMetricTensor consts M hM x μ ν
  determinant_agrees :
    ∀ x, x ∈ domain →
      metric.metricDeterminant x = schwarzschildMetricDeterminant consts M hM x

noncomputable def schwarzschildMetric
    (consts : GRConstants) (M : MassScale) (hM : M > 0)
    (chart : SchwarzschildMetricChartData consts M hM) :
    SpacetimeMetric :=
  chart.metric

/-- Structure for Schwarzschild spacetime theory -/
structure SchwarzschildTheory (consts : GRConstants) (M : MassScale) (hM : M > 0) where
  /-- Chart-level Schwarzschild coordinate data for the selected metric. -/
  metric_chart : SchwarzschildMetricChartData consts M hM
  /-- Connection theory for Schwarzschild metric -/
  connection : ConnectionTheory (schwarzschildMetric consts M hM metric_chart)
  /-- Curvature theory for Schwarzschild metric -/
  curvature : CurvatureTheory (schwarzschildMetric consts M hM metric_chart)
  /-- Schwarzschild metric solves vacuum Einstein equations -/
  solves_vacuum_efe : VacuumEFE consts curvature
  /-- Schwarzschild is static: has timelike Killing vector ∂_t -/
  is_static : Static connection
  /-- Timelike Killing vector (time translation) -/
  timeKilling : SpaceTimePoint → Fin 4 → ℝ
  /-- Rotational Killing vectors (spherical symmetry) -/
  rotKilling : Fin 3 → SpaceTimePoint → Fin 4 → ℝ
  /-- Time translation is a Killing vector. -/
  time_is_killing : KillingVector connection timeKilling
  /-- In the exterior region r > r_s, the Schwarzschild time Killing vector is timelike. -/
  time_timelike_exterior : ∀ x,
    SchwarzschildExterior consts M x →
      (∑ μ, ∑ ν,
      (schwarzschildMetric consts M hM metric_chart).g x μ ν *
        timeKilling x μ * timeKilling x ν) < 0
  /-- In the interior region r < r_s, the Schwarzschild time Killing vector is spacelike. -/
  time_spacelike_interior : ∀ x,
    SchwarzschildInterior consts M x →
      (∑ μ, ∑ ν,
      (schwarzschildMetric consts M hM metric_chart).g x μ ν *
        timeKilling x μ * timeKilling x ν) > 0
  /-- Rotations are spacelike Killing -/
  rot_is_spacelike_killing : ∀ i, SpacelikeKilling connection (rotKilling i)
  /-- Event horizon located at r = r_s = 2GM/c² -/
  horizon_location :
    KillingHorizon connection timeKilling = SchwarzschildHorizon consts M
  /-- Curvature singularity at r = 0 (coordinate-independent)

      The Kretschmann scalar K = R_μνρσ R^μνρσ diverges as r → 0.
      For Schwarzschild: K = 48G²M²/r⁶ → ∞ as r → 0.

      This is a true curvature singularity, not a coordinate artifact. -/
  singularity_at_origin :
    ∀ (seq : ℕ → SpaceTimePoint),
      (∀ n, Real.sqrt ((seq n 1)^2 + (seq n 2)^2 + (seq n 3)^2) > 0) →
      (Filter.Tendsto (fun n => Real.sqrt ((seq n 1)^2 + (seq n 2)^2 + (seq n 3)^2))
        Filter.atTop (nhds 0)) →
      -- Kretschmann scalar diverges
      Filter.Tendsto (fun n =>
        ∑ μ, ∑ ν, ∑ ρ, ∑ σ,
          (curvature.riemannTensor (seq n) μ ν ρ σ)^2)
        Filter.atTop Filter.atTop

end PhysicsLogic.GeneralRelativity
