import PhysicsLogic.SpaceTime.Connections
import PhysicsLogic.SpaceTime.Curves
import PhysicsLogic.SpaceTime.Curvature

namespace PhysicsLogic.SpaceTime

variable {metric : SpacetimeMetric}

/-- Geodesic equation - PURELY GEOMETRIC

    A curve is a geodesic if its tangent vector is parallel transported.

    d²x^μ/dλ² + Γ^μ_νρ (dx^ν/dλ)(dx^ρ/dλ) = 0

    This is true for ANY metric, whether or not it satisfies Einstein equations.
-/
structure Geodesic (ct : ConnectionTheory metric) (γ : Curve) : Prop where
  /-- Coordinate form of the geodesic equation for every component. -/
  equation : ∀ t μ,
    deriv (deriv (fun s => γ s μ)) t +
    (∑ ν, ∑ ρ, ct.christoffel (γ t) μ ν ρ *
      deriv (fun s => γ s ν) t *
      deriv (fun s => γ s ρ) t) = 0

/-- Timelike geodesic -/
structure TimelikeGeodesic (ct : ConnectionTheory metric) (γ : Curve) : Prop where
  /-- The curve obeys the geodesic equation. -/
  geodesic : Geodesic ct γ
  /-- The geodesic tangent is timelike. -/
  timelike : TimelikeCurve metric γ

/-- Null geodesic -/
structure NullGeodesic (ct : ConnectionTheory metric) (γ : Curve) : Prop where
  /-- The curve obeys the geodesic equation. -/
  geodesic : Geodesic ct γ
  /-- The geodesic tangent is null. -/
  null : NullCurve metric γ

/-- Spacelike geodesic -/
structure SpacelikeGeodesic (ct : ConnectionTheory metric) (γ : Curve) : Prop where
  /-- The curve obeys the geodesic equation. -/
  geodesic : Geodesic ct γ
  /-- The geodesic tangent is spacelike. -/
  spacelike : SpacelikeCurve metric γ

/-- Geodesic-deviation residual

    `D²ξ^μ/dλ² + R^μ_{νρσ} u^ν ξ^ρ u^σ`, written in the coordinate-level
    interface used by this spacetime layer.  Vanishing of this residual is the
    tidal-force/geodesic-deviation equation. -/
noncomputable def GeodesicDeviationResidual (curv : CurvatureTheory metric)
    (γ : Curve) (ξ : ℝ → Fin 4 → ℝ) (t : ℝ) (μ : Fin 4) : ℝ :=
  deriv (deriv (fun s => ξ s μ)) t +
    (∑ ν, ∑ ρ, ∑ σ,
      curv.riemannTensor (γ t) μ ν ρ σ *
        deriv (fun s => γ s ν) t *
        ξ t ρ *
        deriv (fun s => γ s σ) t)

/-- Geodesic-deviation equation for a deviation vector field along `γ`. -/
structure GeodesicDeviation (curv : CurvatureTheory metric)
    (γ : Curve) (ξ : ℝ → Fin 4 → ℝ) : Prop where
  /-- The displayed tidal-force residual vanishes componentwise. -/
  residual_zero : ∀ t μ, GeodesicDeviationResidual curv γ ξ t μ = 0

/-- Structure for geodesic theory -/
structure GeodesicTheory (metric : SpacetimeMetric) where
  /-- The underlying connection theory -/
  connTheory : ConnectionTheory metric
  /-- The underlying curvature theory -/
  curvTheory : CurvatureTheory metric
  /-- Affine parameter for geodesics -/
  AffineParameter : (γ : Curve) → Geodesic connTheory γ → Type _

/-- The geodesic-deviation predicate is derived from the displayed curvature
residual rather than stored as arbitrary theory data. -/
structure GeodesicTheory.geodesicDeviation (gt : GeodesicTheory metric)
    (γ : Curve) (ξ : ℝ → Fin 4 → ℝ) (_hγ : Geodesic gt.connTheory γ) :
    Prop where
  deviation_equation : GeodesicDeviation gt.curvTheory γ ξ

/-- In Minkowski space, inertial observers follow geodesics -/
theorem inertial_is_geodesic (ct : ConnectionTheory minkowskiMetric) (γ : Worldline) :
    (∀ x μ ν ρ, ct.christoffel x μ ν ρ = 0) →
    (∀ t μ, deriv (deriv (fun s => γ s μ)) t = 0) →
    Geodesic ct γ := by
  intro h_christoffel_zero h_inertial
  constructor
  intro t μ
  have h_second_deriv : deriv (deriv (fun s => γ s μ)) t = 0 := h_inertial t μ
  simp [h_christoffel_zero, h_second_deriv]

end PhysicsLogic.SpaceTime
