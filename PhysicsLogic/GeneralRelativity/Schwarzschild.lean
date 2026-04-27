import PhysicsLogic.GeneralRelativity.EnergyConditions
import PhysicsLogic.SpaceTime.Symmetries
import PhysicsLogic.Assumptions
import Mathlib.Tactic

namespace PhysicsLogic.GeneralRelativity

open SpaceTime

/-- Schwarzschild radius: r_s = 2GM/c² -/
noncomputable def schwarzschildRadius (consts : GRConstants) (M : MassScale) : LengthScale :=
  2 * consts.G * M / consts.c^2

/-- The Schwarzschild-radius formula rearranged as `r_s c² = 2GM` on numeric
representatives. -/
theorem schwarzschildRadius_value_mul_c_sq
    (consts : GRConstants) (M : MassScale) (hc : consts.c.value ≠ 0) :
    (schwarzschildRadius consts M).value * consts.c.value ^ (2 : Nat) =
      2 * consts.G.value * M.value := by
  simp [schwarzschildRadius, OfNat.ofNat]
  field_simp [hc]

/-- Schwarzschild horizon area `A = 4π r_s²`. -/
noncomputable def schwarzschildHorizonArea
    (consts : GRConstants) (M : MassScale) : AreaScale :=
  4 * Real.pi * (schwarzschildRadius consts M)^2

theorem schwarzschildHorizonArea_value_radius
    (consts : GRConstants) (M : MassScale) :
    (schwarzschildHorizonArea consts M).value =
      4 * Real.pi * (schwarzschildRadius consts M).value ^ (2 : Nat) := by
  simp [schwarzschildHorizonArea, OfNat.ofNat]

/-- Substituting `r_s = 2GM/c²` into `A = 4πr_s²` gives the standard
Schwarzschild horizon-area formula. -/
theorem schwarzschildHorizonArea_value
    (consts : GRConstants) (M : MassScale) :
    (schwarzschildHorizonArea consts M).value =
      16 * Real.pi * consts.G.value ^ (2 : Nat) * M.value ^ (2 : Nat) /
        consts.c.value ^ (4 : Nat) := by
  simp [schwarzschildHorizonArea, schwarzschildRadius, OfNat.ofNat]
  ring_nf

/-- Schwarzschild photon-sphere radius `r_ph = 3GM/c²`. -/
noncomputable def schwarzschildPhotonSphereRadius
    (consts : GRConstants) (M : MassScale) : LengthScale :=
  3 * consts.G * M / consts.c^2

/-- Schwarzschild innermost stable circular orbit radius
`r_ISCO = 6GM/c²` for massive particles. -/
noncomputable def schwarzschildISCORadius
    (consts : GRConstants) (M : MassScale) : LengthScale :=
  6 * consts.G * M / consts.c^2

theorem schwarzschildPhotonSphereRadius_value_mul_c_sq
    (consts : GRConstants) (M : MassScale) (hc : consts.c.value ≠ 0) :
    (schwarzschildPhotonSphereRadius consts M).value *
        consts.c.value ^ (2 : Nat) =
      3 * consts.G.value * M.value := by
  simp [schwarzschildPhotonSphereRadius, OfNat.ofNat]
  field_simp [hc]

theorem schwarzschildISCORadius_value_mul_c_sq
    (consts : GRConstants) (M : MassScale) (hc : consts.c.value ≠ 0) :
    (schwarzschildISCORadius consts M).value *
        consts.c.value ^ (2 : Nat) =
      6 * consts.G.value * M.value := by
  simp [schwarzschildISCORadius, OfNat.ofNat]
  field_simp [hc]

theorem schwarzschildPhotonSphereRadius_value_eq_three_halves_radius
    (consts : GRConstants) (M : MassScale) :
    (schwarzschildPhotonSphereRadius consts M).value =
      (3 / 2 : ℝ) * (schwarzschildRadius consts M).value := by
  norm_num [schwarzschildPhotonSphereRadius, schwarzschildRadius]
  have hc : consts.c.value ≠ 0 := by
    intro h
    have hc_pos_value : (0 : Units.Dimful).value < consts.c.value := consts.c_pos
    simp at hc_pos_value
    linarith
  field_simp [hc]
  have h3 : Units.Dimful.value (3 : Units.Dimful) = (3 : ℝ) := rfl
  have h2 : Units.Dimful.value (2 : Units.Dimful) = (2 : ℝ) := rfl
  simp only [h3, h2]
  ring_nf

theorem schwarzschildISCORadius_value_eq_three_radius
    (consts : GRConstants) (M : MassScale) :
    (schwarzschildISCORadius consts M).value =
      3 * (schwarzschildRadius consts M).value := by
  norm_num [schwarzschildISCORadius, schwarzschildRadius]
  have hc : consts.c.value ≠ 0 := by
    intro h
    have hc_pos_value : (0 : Units.Dimful).value < consts.c.value := consts.c_pos
    simp at hc_pos_value
    linarith
  field_simp [hc]
  have h6 : Units.Dimful.value (6 : Units.Dimful) = (6 : ℝ) := rfl
  have h2 : Units.Dimful.value (2 : Units.Dimful) = (2 : ℝ) := rfl
  simp only [h6, h2]
  ring_nf

theorem schwarzschildISCORadius_value_eq_two_photonSphereRadius
    (consts : GRConstants) (M : MassScale) :
    (schwarzschildISCORadius consts M).value =
      2 * (schwarzschildPhotonSphereRadius consts M).value := by
  norm_num [schwarzschildISCORadius, schwarzschildPhotonSphereRadius]
  have hc : consts.c.value ≠ 0 := by
    intro h
    have hc_pos_value : (0 : Units.Dimful).value < consts.c.value := consts.c_pos
    simp at hc_pos_value
    linarith
  field_simp [hc]
  have h6 : Units.Dimful.value (6 : Units.Dimful) = (6 : ℝ) := rfl
  have h3 : Units.Dimful.value (3 : Units.Dimful) = (3 : ℝ) := rfl
  simp only [h6, h3]
  ring_nf

/-- Schwarzschild metric in Schwarzschild coordinates (t,r,θ,φ):

    ds² = -(1-r_s/r)c²dt² + (1-r_s/r)⁻¹dr² + r²(dθ² + sin²θ dφ²)

    Describes static, spherically symmetric vacuum solution
-/
noncomputable def schwarzschildMetricTensor (consts : GRConstants) (M : MassScale) (_hM : M > 0)
    (x : SpaceTimePoint) (μ ν : Fin 4) : ℝ :=
  let r := Real.sqrt ((x 1)^2 + (x 2)^2 + (x 3)^2)
  let rs := (schwarzschildRadius consts M).value
  if r > rs then
    match μ, ν with
    | 0, 0 => -(1 - rs / r) * consts.c^2
    | 1, 1 => (1 - rs / r)⁻¹
    | 2, 2 => r^2
    | 3, 3 => r^2 * (Real.sin (x 2))^2
    | _, _ => 0
  else 0

noncomputable def schwarzschildInverseMetricTensor (consts : GRConstants) (M : MassScale) (_hM : M > 0)
    (x : SpaceTimePoint) (μ ν : Fin 4) : ℝ :=
  let r := Real.sqrt ((x 1)^2 + (x 2)^2 + (x 3)^2)
  let rs := (schwarzschildRadius consts M).value
  if r > rs then
    match μ, ν with
    | 0, 0 => -(1 - rs / r)⁻¹ / consts.c^2
    | 1, 1 => (1 - rs / r)
    | 2, 2 => r⁻¹^2
    | 3, 3 => (r^2 * (Real.sin (x 2))^2)⁻¹
    | _, _ => 0
  else 0

noncomputable def schwarzschildMetricDeterminant (consts : GRConstants) (M : MassScale) (_hM : M > 0)
    (x : SpaceTimePoint) : ℝ :=
  let r := Real.sqrt ((x 1)^2 + (x 2)^2 + (x 3)^2)
  let rs := (schwarzschildRadius consts M).value
  if r > rs then -consts.c^2 * r^4 * (Real.sin (x 2))^2 else 0

/-- Well-formedness package for abstract Schwarzschild metric data. -/
def SchwarzschildMetricWellFormed (consts : GRConstants) (M : MassScale) (hM : M > 0) : Prop :=
  (∀ x μ ν,
      schwarzschildMetricTensor consts M hM x μ ν = schwarzschildMetricTensor consts M hM x ν μ) ∧
  (∀ x, schwarzschildMetricDeterminant consts M hM x ≠ 0) ∧
  (∀ x μ ν,
      ∑ ρ,
        schwarzschildInverseMetricTensor consts M hM x μ ρ *
          schwarzschildMetricTensor consts M hM x ρ ν = if μ = ν then 1 else 0)

noncomputable def schwarzschildMetric (consts : GRConstants) (M : MassScale) (hM : M > 0)
    (h_phys :
      PhysicsLogic.PhysicsAssumption
        PhysicsLogic.AssumptionId.schwarzschildMetricWellFormed
        (SchwarzschildMetricWellFormed consts M hM)) :
    SpacetimeMetric := by
  rcases h_phys with ⟨h_symm, h_nondeg, h_inv⟩
  refine
    { g := schwarzschildMetricTensor consts M hM
      symmetric := ?_
      inverseMetric := schwarzschildInverseMetricTensor consts M hM
      metricDeterminant := schwarzschildMetricDeterminant consts M hM
      metric_nondegenerate := ?_
      inverse_metric_identity := ?_
      signature := fun _ μ => if μ = 0 then -1 else 1 }
  · exact h_symm
  · exact h_nondeg
  · exact h_inv

/-- Structure for Schwarzschild spacetime theory -/
structure SchwarzschildTheory (consts : GRConstants) (M : MassScale) (hM : M > 0) where
  /-- Assumed well-formedness of Schwarzschild metric data. -/
  metric_well_formed :
    PhysicsLogic.PhysicsAssumption
      PhysicsLogic.AssumptionId.schwarzschildMetricWellFormed
      (SchwarzschildMetricWellFormed consts M hM)
  /-- Connection theory for Schwarzschild metric -/
  connection : ConnectionTheory (schwarzschildMetric consts M hM metric_well_formed)
  /-- Curvature theory for Schwarzschild metric -/
  curvature : CurvatureTheory (schwarzschildMetric consts M hM metric_well_formed)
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
    Real.sqrt ((x 1)^2 + (x 2)^2 + (x 3)^2) > schwarzschildRadius consts M →
    (∑ μ, ∑ ν,
      (schwarzschildMetric consts M hM metric_well_formed).g x μ ν *
        timeKilling x μ * timeKilling x ν) < 0
  /-- In the interior region r < r_s, the Schwarzschild time Killing vector is spacelike. -/
  time_spacelike_interior : ∀ x,
    Real.sqrt ((x 1)^2 + (x 2)^2 + (x 3)^2) < schwarzschildRadius consts M →
    (∑ μ, ∑ ν,
      (schwarzschildMetric consts M hM metric_well_formed).g x μ ν *
        timeKilling x μ * timeKilling x ν) > 0
  /-- Rotations are spacelike Killing -/
  rot_is_spacelike_killing : ∀ i, SpacelikeKilling connection (rotKilling i)
  /-- Event horizon located at r = r_s = 2GM/c² -/
  horizon_location :
    KillingHorizon connection timeKilling =
      {x : SpaceTimePoint | Real.sqrt ((x 1)^2 + (x 2)^2 + (x 3)^2) = schwarzschildRadius consts M}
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

/-- Structure for uniqueness theorems (Birkhoff) -/
  structure UniquenessTheorems (consts : GRConstants) where
  /-- Birkhoff's theorem: Schwarzschild is unique spherically symmetric vacuum solution -/
  birkhoff_theorem : ∀ (metric : SpacetimeMetric) (conn : ConnectionTheory metric)
    (curv : CurvatureTheory metric),
    VacuumEFE consts curv →
    (∃ (ξs : Fin 3 → SpaceTimePoint → Fin 4 → ℝ),
      ∀ i, KillingVector conn (ξs i)) →
    ∃ (M : MassScale) (hM : M > 0)
      (h_phys :
        PhysicsLogic.PhysicsAssumption
          PhysicsLogic.AssumptionId.schwarzschildMetricWellFormed
          (SchwarzschildMetricWellFormed consts M hM)),
      metric = schwarzschildMetric consts M hM h_phys

/-- Structure for Schwarzschild geodesic motion -/
structure SchwarzschildGeodesics (consts : GRConstants) (M : MassScale) (hM : M > 0)
    (st : SchwarzschildTheory consts M hM) where
  /-- Circular orbit radii for massive particles -/
  circularOrbitRadius : ScalingDimension → LengthScale
  /-- ISCO (Innermost Stable Circular Orbit) radius -/
  iscoRadius : LengthScale
  /-- ISCO = 6GM/c² for Schwarzschild -/
  isco_value : iscoRadius = 6 * consts.G * M / consts.c^2
  /-- Photon sphere radius -/
  photonSphereRadius : LengthScale
  /-- Photon sphere = 3GM/c² for Schwarzschild -/
  photon_sphere_value : photonSphereRadius = 3 * consts.G * M / consts.c^2

end PhysicsLogic.GeneralRelativity
