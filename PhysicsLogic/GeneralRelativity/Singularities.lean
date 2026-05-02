import PhysicsLogic.GeneralRelativity.BlackHoles
import PhysicsLogic.SpaceTime.Conformal
import Mathlib.Tactic

namespace PhysicsLogic.GeneralRelativity

open SpaceTime

variable {metric : SpacetimeMetric}

/-- Curvature singularity: curvature invariants diverge approaching x.
    For any bound C and neighborhood size ε, there is a point within ε of x
    where some curvature invariant exceeds C.

    NOTE: In Lean, 1/0 = 0, so we CANNOT use |R| = 1/0. Instead we use
    the proper mathematical definition: unboundedness in every neighborhood. -/
structure CurvatureSingularity (curv : CurvatureTheory metric) (x : SpaceTimePoint) : Prop where
  unbounded_in_every_neighborhood :
    ∀ C : ℝ, ∀ ε > 0, ∃ y : SpaceTimePoint, ‖y - x‖ < ε ∧
      (|ricciScalar curv y| > C ∨
       ∃ μ ν ρ σ, |curv.riemannTensor y μ ν ρ σ| > C)

/-- Singularity set: all singular points -/
def Singularity (curv : CurvatureTheory metric) : Set SpaceTimePoint :=
  {x | CurvatureSingularity curv x}

/-- Coordinate singularity: metric degenerates but curvature stays bounded.
    The metric determinant vanishes (coordinate breakdown) but curvature
    invariants remain bounded (removable by coordinate change, e.g. r=2M in Schwarzschild). -/
structure CoordinateSingularity (curv : CurvatureTheory metric) (x : SpaceTimePoint) : Prop where
  determinant_zero : metric.metricDeterminant x = 0
  not_curvature_singularity : ¬CurvatureSingularity curv x

/-- Geodesically incomplete: some geodesic cannot be extended beyond a finite parameter -/
structure GeodesicallyIncomplete (ct : ConnectionTheory metric) where
  geodesic : Curve
  is_geodesic : Geodesic ct geodesic
  terminalParameter : ℝ
  constant_after_terminal : ∀ t > terminalParameter, geodesic t = geodesic terminalParameter

/-- Singularity theorems require generic causal and curvature conditions. -/
structure GenericityCondition (ct : ConnectionTheory metric) : Prop where
  no_closed_timelike_geodesic :
    ¬∃ (γ : Curve), TimelikeGeodesic ct γ ∧
      ∃ t₁ t₂, t₁ ≠ t₂ ∧ γ t₁ = γ t₂
  nonzero_tangent_component :
    ∀ (γ : Curve), TimelikeGeodesic ct γ →
      ∃ t, ∃ μ ν, tangentVector γ t μ * tangentVector γ t ν ≠ 0

/-- The simplest displayed curvature blow-up profile, proportional to `1/r`. -/
noncomputable def inverseRadiusInvariant (strength : ℝ) (r : ℝ) : ℝ :=
  strength / r

/-- A positive inverse-radius curvature profile is unbounded in every punctured
neighborhood of the origin. -/
theorem inverseRadiusInvariant_blowsUpAtOrigin
    (strength : ℝ) (hstrength : 0 < strength) :
    ∀ C : ℝ, ∀ ε > 0, ∃ r : ℝ,
      0 < r ∧ r < ε ∧ inverseRadiusInvariant strength r > C := by
  intro C ε hε
  let B : ℝ := |C| + 1
  have hB_pos : 0 < B := by
    dsimp [B]
    have h_abs_nonneg : 0 ≤ |C| := abs_nonneg C
    linarith
  let r : ℝ := min (ε / 2) (strength / (2 * B)) / 2
  have h_eps_half_pos : 0 < ε / 2 := by linarith
  have h_strength_part_pos : 0 < strength / (2 * B) := by positivity
  have h_min_pos : 0 < min (ε / 2) (strength / (2 * B)) := by
    exact lt_min h_eps_half_pos h_strength_part_pos
  have hr_pos : 0 < r := by
    dsimp [r]
    linarith
  refine ⟨r, hr_pos, ?_, ?_⟩
  · have hmin_le_eps :
      min (ε / 2) (strength / (2 * B)) ≤ ε / 2 := min_le_left _ _
    dsimp [r]
    linarith
  · have hmin_le_strength :
      min (ε / 2) (strength / (2 * B)) ≤ strength / (2 * B) :=
      min_le_right _ _
    have hr_le : r ≤ (strength / (2 * B)) / 2 := by
      dsimp [r]
      linarith [hmin_le_strength]
    have h4B_nonneg : 0 ≤ 4 * B := by positivity
    have hmul : r * (4 * B) ≤ strength := by
      calc
        r * (4 * B) ≤ ((strength / (2 * B)) / 2) * (4 * B) := by
          exact mul_le_mul_of_nonneg_right hr_le h4B_nonneg
        _ = strength := by
          field_simp [ne_of_gt hB_pos]
          ring
    have h_inv_ge : strength / r ≥ 4 * B := by
      change 4 * B ≤ strength / r
      rw [le_div_iff₀ hr_pos]
      nlinarith [hmul]
    have hC_le_abs : C ≤ |C| := le_abs_self C
    dsimp [inverseRadiusInvariant]
    nlinarith

end PhysicsLogic.GeneralRelativity
