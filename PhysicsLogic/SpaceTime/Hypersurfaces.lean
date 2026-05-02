import PhysicsLogic.SpaceTime.Causality
import PhysicsLogic.SpaceTime.Curves

namespace PhysicsLogic.SpaceTime

/-- Squared norm of a hypersurface normal vector field at a point. -/
noncomputable def hypersurfaceNormalNormSq
    (metric : SpacetimeMetric)
    (normal : SpaceTimePoint → Fin 4 → ℝ)
    (x : SpaceTimePoint) : ℝ :=
  ∑ μ, ∑ ν, metric.g x μ ν * normal x μ * normal x ν

/-- Normal vector field on a hypersurface region, with nonvanishing built into
the selected field rather than supplied as a separate predicate. -/
structure HypersurfaceNormalField (S : Set SpaceTimePoint) where
  /-- Ambient-coordinate normal vector field. -/
  normal : SpaceTimePoint → Fin 4 → ℝ
  /-- The normal is nonzero at every point of the hypersurface region. -/
  nonzero_on : ∀ x ∈ S, ∃ μ : Fin 4, normal x μ ≠ 0

/-- Spacelike hypersurface (Cauchy surface candidate), witnessed by a timelike normal. -/
structure SpacelikeHypersurface (metric : SpacetimeMetric) (S : Set SpaceTimePoint) where
  normalField : HypersurfaceNormalField S
  normal_timelike : ∀ x ∈ S, hypersurfaceNormalNormSq metric normalField.normal x < 0

/-- Timelike hypersurface, witnessed by a spacelike normal. -/
structure TimelikeHypersurface (metric : SpacetimeMetric) (S : Set SpaceTimePoint) where
  normalField : HypersurfaceNormalField S
  normal_spacelike : ∀ x ∈ S, hypersurfaceNormalNormSq metric normalField.normal x > 0

/-- Null hypersurface with respect to a given metric (event horizon is an example):
    the normal is null on the surface. -/
structure NullHypersurface (metric : SpacetimeMetric) (S : Set SpaceTimePoint) where
  normalField : HypersurfaceNormalField S
  normal_null : ∀ x ∈ S, hypersurfaceNormalNormSq metric normalField.normal x = 0

/-- Foliation of spacetime by spacelike hypersurfaces -/
structure Foliation (metric : SpacetimeMetric) where
  leaves : ℝ → Set SpaceTimePoint
  spacelike : ∀ t, SpacelikeHypersurface metric (leaves t)
  covers : ∀ x : SpaceTimePoint, ∃ t, x ∈ leaves t

/-- Cauchy surface: spacelike surface intersected exactly once by every inextendible timelike curve.
    The inextendibility condition is essential — without it, any spacelike surface would trivially
    satisfy the intersection property (a curve segment might not reach S). -/
structure CauchySurface (metric : SpacetimeMetric) (S : Set SpaceTimePoint) where
  spacelike : SpacelikeHypersurface metric S
  intersects_once :
    ∀ γ : Curve, TimelikeCurve metric γ → Inextendible γ →
      ∃! t : ℝ, γ t ∈ S

/-- Globally hyperbolic spacetime: witnessed by a Cauchy surface. -/
structure GloballyHyperbolic (metric : SpacetimeMetric) where
  surface : Set SpaceTimePoint
  cauchy : CauchySurface metric surface

/-- Achronal set: no two points are timelike separated. -/
structure Achronal (metric : SpacetimeMetric) (S : Set SpaceTimePoint) : Prop where
  no_timelike_pair : ∀ x ∈ S, ∀ y ∈ S, ¬Timelike metric x y

/-- Edgeless achronal set: achronal and closed under causal limits.
    A point p is on the edge of S if every neighborhood of p contains points
    q, r with q ≪ p ≪ r (chronologically) and a timelike curve from q to r
    not meeting S. An edgeless set has no such points. -/
structure Edgeless (metric : SpacetimeMetric) (S : Set SpaceTimePoint) : Prop where
  achronal : Achronal metric S
  no_edge :
    ∀ p ∈ S, ¬∃ (q r : SpaceTimePoint),
      Timelike metric q p ∧ Timelike metric p r ∧
      ∃ γ : Curve, TimelikeCurve metric γ ∧ γ 0 = q ∧ (∃ t, γ t = r) ∧
      ∀ t, γ t ∉ S

/-- Domain of dependence: region determined by data on S.
    A point x is in D(S) if every inextendible timelike curve through x intersects S. -/
def DomainOfDependence (metric : SpacetimeMetric) (S : Set SpaceTimePoint) :
    Set SpaceTimePoint :=
  {x | ∀ γ : Curve, TimelikeCurve metric γ → Inextendible γ →
       (∃ t₀, γ t₀ = x) → (∃ t₁, γ t₁ ∈ S)}

/-- Structure for hypersurface geometry -/
structure HypersurfaceTheory (metric : SpacetimeMetric) (S : Set SpaceTimePoint) where
  /-- Normal vector to hypersurface -/
  normalVector : (x : SpaceTimePoint) → x ∈ S → Fin 4 → ℝ
  /-- Extrinsic curvature (second fundamental form) of embedded hypersurface -/
  extrinsicCurvature : SpaceTimePoint → Fin 4 → Fin 4 → ℝ
  /-- Induced metric on hypersurface -/
  inducedMetric : SpacetimeMetric

end PhysicsLogic.SpaceTime
