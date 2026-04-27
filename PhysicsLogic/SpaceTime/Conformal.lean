import PhysicsLogic.SpaceTime.Metrics
import PhysicsLogic.SpaceTime.Causality
import PhysicsLogic.SpaceTime.Curvature
import Mathlib.Algebra.BigOperators.Fin

namespace PhysicsLogic.SpaceTime

open scoped BigOperators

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

/-- The coordinate inner product rescales by `Omega x ^ 2` under a conformal metric relation. -/
theorem innerProduct_eq_conformal_factor_mul (g₁ g₂ : SpacetimeMetric)
    (Ω : SpaceTimePoint → Dimless)
    (hΩ : ∀ x μ ν, g₂.g x μ ν = (Ω x).value ^ (2 : ℕ) * g₁.g x μ ν)
    (x : SpaceTimePoint) (v : Fin 4 → ℝ) :
    innerProduct g₂ x v v = (Ω x).value ^ (2 : ℕ) * innerProduct g₁ x v v := by
  calc
    innerProduct g₂ x v v
        = ∑ μ, ∑ ν, ((Ω x).value ^ (2 : ℕ)) * g₁.g x μ ν * v μ * v ν := by
          simp [innerProduct, hΩ]
    _ = ∑ μ, ((Ω x).value ^ (2 : ℕ)) * (∑ ν, g₁.g x μ ν * v μ * v ν) := by
          apply Finset.sum_congr rfl
          intro μ _hμ
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ν _hν
          ring
    _ = ((Ω x).value ^ (2 : ℕ)) * ∑ μ, ∑ ν, g₁.g x μ ν * v μ * v ν := by
          rw [Finset.mul_sum]
    _ = ((Ω x).value ^ (2 : ℕ)) * innerProduct g₁ x v v := by
          rfl

/-- A positive conformal factor has a strictly positive square at each point. -/
theorem conformalFactor_sq_pos {Ω : SpaceTimePoint → Dimless}
    (hΩ_pos : ∀ x, Ω x > 0) (x : SpaceTimePoint) :
    (Ω x).value ^ (2 : ℕ) > 0 := by
  have hxq := hΩ_pos x
  change (0 : Dimless).value < (Ω x).value at hxq
  have hx : (Ω x).value > 0 := by
    simpa using hxq
  nlinarith [sq_pos_of_pos hx]

/-- Positive conformal rescaling preserves timelike coordinate separations. -/
theorem conformal_preserves_timelike (g₁ g₂ : SpacetimeMetric)
    (h : ConformallyRelated g₁ g₂) (x y : SpaceTimePoint) :
    Timelike g₁ x y ↔ Timelike g₂ x y := by
  rcases h with ⟨Ω, hΩ_pos, hΩ⟩
  let v : Fin 4 → ℝ := fun μ => x μ - y μ
  have h_inner := innerProduct_eq_conformal_factor_mul g₁ g₂ Ω hΩ x v
  have h_scale_pos := conformalFactor_sq_pos hΩ_pos x
  constructor
  · intro ht
    have h_neg : innerProduct g₁ x v v < 0 := by
      simpa [Timelike, TangentTimelike, v] using ht
    have h_scaled : innerProduct g₂ x v v < 0 := by
      rw [h_inner]
      nlinarith
    simpa [Timelike, TangentTimelike, v] using h_scaled
  · intro ht
    have h_neg₂ : innerProduct g₂ x v v < 0 := by
      simpa [Timelike, TangentTimelike, v] using ht
    have h_neg₁ : innerProduct g₁ x v v < 0 := by
      rw [h_inner] at h_neg₂
      nlinarith
    simpa [Timelike, TangentTimelike, v] using h_neg₁

/-- Positive conformal rescaling preserves spacelike coordinate separations. -/
theorem conformal_preserves_spacelike (g₁ g₂ : SpacetimeMetric)
    (h : ConformallyRelated g₁ g₂) (x y : SpaceTimePoint) :
    Spacelike g₁ x y ↔ Spacelike g₂ x y := by
  rcases h with ⟨Ω, hΩ_pos, hΩ⟩
  let v : Fin 4 → ℝ := fun μ => x μ - y μ
  have h_inner := innerProduct_eq_conformal_factor_mul g₁ g₂ Ω hΩ x v
  have h_scale_pos := conformalFactor_sq_pos hΩ_pos x
  constructor
  · intro hs
    have h_pos : innerProduct g₁ x v v > 0 := by
      simpa [Spacelike, TangentSpacelike, v] using hs
    have h_scaled : innerProduct g₂ x v v > 0 := by
      rw [h_inner]
      nlinarith
    simpa [Spacelike, TangentSpacelike, v] using h_scaled
  · intro hs
    have h_pos₂ : innerProduct g₂ x v v > 0 := by
      simpa [Spacelike, TangentSpacelike, v] using hs
    have h_pos₁ : innerProduct g₁ x v v > 0 := by
      rw [h_inner] at h_pos₂
      nlinarith
    simpa [Spacelike, TangentSpacelike, v] using h_pos₁

/-- Positive conformal rescaling preserves null coordinate separations. -/
theorem conformal_preserves_lightlike (g₁ g₂ : SpacetimeMetric)
    (h : ConformallyRelated g₁ g₂) (x y : SpaceTimePoint) :
    Lightlike g₁ x y ↔ Lightlike g₂ x y := by
  rcases h with ⟨Ω, hΩ_pos, hΩ⟩
  let v : Fin 4 → ℝ := fun μ => x μ - y μ
  have h_inner := innerProduct_eq_conformal_factor_mul g₁ g₂ Ω hΩ x v
  have h_scale_pos := conformalFactor_sq_pos hΩ_pos x
  constructor
  · intro hl
    have h_zero : innerProduct g₁ x v v = 0 := by
      simpa [Lightlike, TangentLightlike, v] using hl
    have h_scaled : innerProduct g₂ x v v = 0 := by
      rw [h_inner]
      nlinarith
    simpa [Lightlike, TangentLightlike, v] using h_scaled
  · intro hl
    have h_zero₂ : innerProduct g₂ x v v = 0 := by
      simpa [Lightlike, TangentLightlike, v] using hl
    have h_zero₁ : innerProduct g₁ x v v = 0 := by
      rw [h_inner] at h_zero₂
      nlinarith
    simpa [Lightlike, TangentLightlike, v] using h_zero₁

/-- Positive conformal rescaling preserves the coordinate-separation causal classification. -/
theorem conformal_preserves_causal_structure (g₁ g₂ : SpacetimeMetric)
    (h : ConformallyRelated g₁ g₂) :
    (∀ x y, Timelike g₁ x y ↔ Timelike g₂ x y) ∧
    (∀ x y, Spacelike g₁ x y ↔ Spacelike g₂ x y) ∧
    (∀ x y, Lightlike g₁ x y ↔ Lightlike g₂ x y) := by
  constructor
  · intro x y
    exact conformal_preserves_timelike g₁ g₂ h x y
  constructor
  · intro x y
    exact conformal_preserves_spacelike g₁ g₂ h x y
  · intro x y
    exact conformal_preserves_lightlike g₁ g₂ h x y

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
