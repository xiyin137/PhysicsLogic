import PhysicsLogic.SpaceTime.Metrics
import PhysicsLogic.SpaceTime.Causality
import PhysicsLogic.SpaceTime.Curvature
import PhysicsLogic.Assumptions

namespace PhysicsLogic.SpaceTime

/-- Conformally related metrics: g₂ = Ω² g₁ -/
def ConformallyRelated (g₁ g₂ : SpacetimeMetric) : Prop :=
  ∃ Ω : SpaceTimePoint → Dimless,
    (∀ x, Ω x > 0) ∧
    ∀ x μ ν, g₂.g x μ ν = (Ω x)^2 * g₁.g x μ ν

/-- Conformal transformation (Weyl transformation) -/
structure ConformalTransform (metric : SpacetimeMetric) where
  conformal_factor : SpaceTimePoint → Dimless
  positive : ∀ x, conformal_factor x > 0
  new_metric : SpacetimeMetric
  /-- The stored conformal factor is the one relating the metrics.  This avoids
      a fake conformal transform whose factor is unrelated to `new_metric`. -/
  new_metric_formula : ∀ x μ ν,
    new_metric.g x μ ν = (conformal_factor x)^2 * metric.g x μ ν
  conformally_related : ConformallyRelated metric new_metric

/-- Conformal transformation preserves null curves -/
def conformal_preserves_null_via_assumption (g₁ g₂ : SpacetimeMetric)
    (_h : ConformallyRelated g₁ g₂) (x y : SpaceTimePoint)
    (h_phys :
      PhysicsLogic.MathSupportAssumption
        PhysicsLogic.AssumptionId.conformalPreservesNull
        (Lightlike g₁ x y → Lightlike g₂ x y)) :
  Lightlike g₁ x y → Lightlike g₂ x y := by
  exact h_phys.proof

/-- Conformal transformation preserves causal structure -/
def conformal_preserves_causal_structure_via_assumption (g₁ g₂ : SpacetimeMetric)
    (_h : ConformallyRelated g₁ g₂)
    (h_phys :
      PhysicsLogic.MathSupportAssumption
        PhysicsLogic.AssumptionId.conformalPreservesCausalStructure
        ((∀ x y, Timelike g₁ x y ↔ Timelike g₂ x y) ∧
         (∀ x y, Spacelike g₁ x y ↔ Spacelike g₂ x y) ∧
         (∀ x y, Lightlike g₁ x y ↔ Lightlike g₂ x y))) :
  (∀ x y, Timelike g₁ x y ↔ Timelike g₂ x y) ∧
  (∀ x y, Spacelike g₁ x y ↔ Spacelike g₂ x y) ∧
  (∀ x y, Lightlike g₁ x y ↔ Lightlike g₂ x y) := by
  exact h_phys.proof

/-- Conformally flat: locally conformally equivalent to Minkowski -/
def ConformallyFlat (metric : SpacetimeMetric) : Prop :=
  ∀ x, ∃ (U : Set SpaceTimePoint) (Ω : SpaceTimePoint → Dimless),
    x ∈ U ∧ ∀ y ∈ U, ∀ μ ν,
      metric.g y μ ν = (Ω y)^2 * minkowskiMetric.g y μ ν

/-- Penrose diagram: conformal compactification -/
structure PenroseDiagram (metric : SpacetimeMetric) where
  compactified_space : Type _
  conformal_embedding : SpaceTimePoint → compactified_space
  /-- Physical spacetime embeds faithfully into the compactified space. -/
  embedding_injective : Function.Injective conformal_embedding
  boundary : Set compactified_space
  /-- The conformal boundary is not part of the physical image. -/
  boundary_disjoint_from_image : ∀ x : SpaceTimePoint, conformal_embedding x ∉ boundary
  /-- The compactification has a genuine boundary. -/
  boundary_nonempty : boundary.Nonempty

variable {metric : SpacetimeMetric}

/-- Structure for conformal theory with curvature -/
structure ConformalTheory (metric : SpacetimeMetric) where
  /-- Curvature theory for this metric -/
  curvature : CurvatureTheory metric
  /-- Weyl tensor is conformally invariant -/
  weyl_conformal_invariant : ∀ (g₂ : SpacetimeMetric) (_h : ConformallyRelated metric g₂)
    (ct₂ : CurvatureTheory g₂) (x : SpaceTimePoint) (μ ν ρ σ : Fin 4),
    curvature.weylTensor x μ ν ρ σ = ct₂.weylTensor x μ ν ρ σ
  /-- Conformally flat iff Weyl tensor vanishes -/
  conformally_flat_iff_weyl_vanishes :
    ConformallyFlat metric ↔
    ∀ x μ ν ρ σ, curvature.weylTensor x μ ν ρ σ = 0

/-- Structure for asymptotic structure of spacetime -/
structure AsymptoticStructure (metric : SpacetimeMetric) where
  /-- Curvature theory for this metric -/
  curvature : CurvatureTheory metric
  /-- Asymptotic radial coordinate for defining falloff -/
  asymptoticRadius : SpaceTimePoint → LengthScale
  /-- Null infinity (I⁺, I⁻, I⁰) -/
  nullInfinity : Set SpaceTimePoint
  /-- Future null infinity I⁺ -/
  futureNullInfinity : Set SpaceTimePoint
  /-- Past null infinity I⁻ -/
  pastNullInfinity : Set SpaceTimePoint
  /-- Spatial infinity i⁰ -/
  spatialInfinity : Set SpaceTimePoint
  /-- Timelike infinity i⁺, i⁻ -/
  timelikeInfinity : Set SpaceTimePoint
  /-- Future timelike infinity i⁺ -/
  futureTimelikeInfinity : SpaceTimePoint
  /-- Past timelike infinity i⁻ -/
  pastTimelikeInfinity : SpaceTimePoint
  /-- Conformal boundary at infinity -/
  conformalBoundary : Set SpaceTimePoint
  /-- Future null infinity is part of null infinity. -/
  future_subset_null : futureNullInfinity ⊆ nullInfinity
  /-- Past null infinity is part of null infinity. -/
  past_subset_null : pastNullInfinity ⊆ nullInfinity
  /-- Null infinity is part of the conformal boundary. -/
  null_subset_boundary : nullInfinity ⊆ conformalBoundary
  /-- Spatial infinity is part of the conformal boundary. -/
  spatial_subset_boundary : spatialInfinity ⊆ conformalBoundary
  /-- Timelike infinities are boundary points. -/
  timelike_subset_boundary :
    futureTimelikeInfinity ∈ conformalBoundary ∧
      pastTimelikeInfinity ∈ conformalBoundary
  /-- Future and past null infinity are distinguished components, not merely
      duplicate names for the same unconstrained set. -/
  future_past_disjoint :
    Disjoint futureNullInfinity pastNullInfinity

/-- Asymptotically flat: approaches Minkowski at infinity

    The metric approaches Minkowski as r → ∞ with appropriate falloff:
    g_μν = η_μν + O(1/r) with specific decay rates for different components.

    This includes:
    - Metric approaches flat at spatial infinity
    - Existence of well-defined null infinity (I⁺, I⁻)
    - Appropriate falloff for physical quantities -/
structure AsymptoticallyFlat (asymp : AsymptoticStructure metric) where
  /-- Metric deviation from Minkowski falls off as 1/r -/
  metric_falloff : ∀ x μ ν, ∃ (C : ℝ),
    asymp.asymptoticRadius x > 1 →
    |metric.g x μ ν - minkowskiMetric.g x μ ν| ≤ C / asymp.asymptoticRadius x
  /-- Curvature falls off faster (as 1/r³) -/
  curvature_falloff : ∀ x μ ν ρ σ, ∃ (C : ℝ),
    asymp.asymptoticRadius x > 1 →
    |asymp.curvature.riemannTensor x μ ν ρ σ| ≤ C / (asymp.asymptoticRadius x)^3
  /-- The spacetime admits a conformal compactification with null infinity -/
  admits_null_infinity : ∃ (Ω : SpaceTimePoint → Dimless),
    (∀ x, asymp.asymptoticRadius x > 1 → Ω x > 0) ∧
    (∀ x, asymp.asymptoticRadius x > 1 → Ω x ≤ 1 / asymp.asymptoticRadius x)
  /-- Bondi mass (mass measured at null infinity) -/
  bondiMass : MassScale
  /-- ADM mass (mass measured at spatial infinity) -/
  admMass : MassScale

end PhysicsLogic.SpaceTime
