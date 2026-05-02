import PhysicsLogic.SpaceTime.Metrics
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace PhysicsLogic.SpaceTime

/-- Coordinate line through `x` in the `ρ` coordinate direction. -/
def coordinateLine (x : SpaceTimePoint) (ρ : Fin 4) (t : ℝ) : SpaceTimePoint :=
  fun μ => if μ = ρ then x μ + t else x μ

/-- Coordinate partial derivative of a scalar field.

This is the derivative along the coordinate line through the point. It gives the
connection layer a concrete differential operator instead of an opaque
user-supplied `partial` predicate. -/
noncomputable def coordinatePartial (f : SpaceTimePoint → ℝ) (ρ : Fin 4)
    (x : SpaceTimePoint) : ℝ :=
  deriv (fun t => f (coordinateLine x ρ t)) 0

/-- Levi-Civita Christoffel symbols derived from the metric in a coordinate
chart:
`Γ^μ_{νρ} = 1/2 g^{μσ}(∂_ν g_{σρ} + ∂_ρ g_{σν} - ∂_σ g_{νρ})`. -/
noncomputable def leviCivitaChristoffel (metric : SpacetimeMetric)
    (x : SpaceTimePoint) (μ ν ρ : Fin 4) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ σ : Fin 4, metric.inverseMetric x μ σ *
      (coordinatePartial (fun y => metric.g y σ ρ) ν x +
        coordinatePartial (fun y => metric.g y σ ν) ρ x -
        coordinatePartial (fun y => metric.g y ν ρ) σ x)

/-- Structure for connection and covariant derivative operations -/
structure ConnectionTheory (metric : SpacetimeMetric) where
  /-- Christoffel symbols Γ^μ_νρ (Levi-Civita connection) -/
  christoffel : SpaceTimePoint → Fin 4 → Fin 4 → Fin 4 → ℝ
  /-- Christoffel symbols are the Levi-Civita symbols derived from the metric,
      not an independent user-supplied tensor. -/
  christoffel_eq_leviCivita : ∀ x μ ν ρ,
    christoffel x μ ν ρ = leviCivitaChristoffel metric x μ ν ρ
  /-- Covariant derivative of a vector field -/
  covariantDerivativeVector : (SpaceTimePoint → Fin 4 → ℝ) → Fin 4 → SpaceTimePoint → Fin 4 → ℝ
  /-- Covariant derivative of a one-form (covector) -/
  covariantDerivativeCovector : (SpaceTimePoint → Fin 4 → ℝ) → Fin 4 → SpaceTimePoint → Fin 4 → ℝ
  /-- Covariant derivative of a scalar -/
  covariantDerivativeScalar : (SpaceTimePoint → ℝ) → Fin 4 → SpaceTimePoint → ℝ
  /-- On scalars, covariant derivative is the coordinate partial derivative. -/
  covariantDerivativeScalar_eq_partial : ∀ f ρ x,
    covariantDerivativeScalar f ρ x = coordinatePartial f ρ x
  /-- Metric compatibility: ∇_ρ g_μν = 0 -/
  metric_compatible : ∀ x ρ μ ν,
    ∑ σ, christoffel x σ ρ μ * metric.g x σ ν +
    ∑ σ, christoffel x σ ρ ν * metric.g x μ σ =
    covariantDerivativeScalar (fun y => metric.g y μ ν) ρ x
  /-- Torsion-free: Γ^μ_νρ = Γ^μ_ρν -/
  torsion_free : ∀ x μ ν ρ, christoffel x μ ν ρ = christoffel x μ ρ ν

variable {metric : SpacetimeMetric}

/-- Parallel transport along a curve

    A vector is parallel transported if ∇_γ̇ V = 0
-/
structure ParallelTransport (ct : ConnectionTheory metric) (γ : ℝ → SpaceTimePoint)
    (V : ℝ → Fin 4 → ℝ) : Prop where
  covariant_derivative_zero :
    ∀ t μ,
    deriv (fun s => V s μ) t +
    (∑ ν, ∑ ρ, ct.christoffel (γ t) μ ν ρ * V t ν * deriv (fun s => γ s ρ) t) = 0

end PhysicsLogic.SpaceTime
