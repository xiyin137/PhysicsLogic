import PhysicsLogic.SpaceTime.Metrics
import PhysicsLogic.SpaceTime.Connections
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace PhysicsLogic.SpaceTime

variable {metric : SpacetimeMetric}

/-- Metric norm of a spacetime vector field at a point. -/
noncomputable def vectorFieldNormSq (metric : SpacetimeMetric)
    (ξ : SpaceTimePoint → Fin 4 → ℝ) (x : SpaceTimePoint) : ℝ :=
  ∑ μ, ∑ ν, metric.g x μ ν * ξ x μ * ξ x ν

/-- Killing vector field (generates isometry of metric)

    A vector field ξ is Killing if Lie derivative of metric vanishes:
    ℒ_ξ g = 0

    Equivalently (Killing equation):
    ∇_μ ξ_ν + ∇_ν ξ_μ = 0
-/
structure KillingVector (ct : ConnectionTheory metric)
    (ξ : SpaceTimePoint → Fin 4 → ℝ) : Prop where
  killing_equation : ∀ x μ ν,
    ct.covariantDerivativeCovector ξ μ x ν +
    ct.covariantDerivativeCovector ξ ν x μ = 0

/-- Timelike Killing vector (time translation symmetry) -/
structure TimelikeKilling (ct : ConnectionTheory metric)
    (ξ : SpaceTimePoint → Fin 4 → ℝ) : Prop where
  killing : KillingVector ct ξ
  norm_timelike : ∀ x, vectorFieldNormSq metric ξ x < 0

/-- Spacelike Killing vector -/
structure SpacelikeKilling (ct : ConnectionTheory metric)
    (ξ : SpaceTimePoint → Fin 4 → ℝ) : Prop where
  killing : KillingVector ct ξ
  norm_spacelike : ∀ x, vectorFieldNormSq metric ξ x > 0

/-- Null Killing vector -/
structure NullKilling (ct : ConnectionTheory metric)
    (ξ : SpaceTimePoint → Fin 4 → ℝ) : Prop where
  killing : KillingVector ct ξ
  norm_null : ∀ x, vectorFieldNormSq metric ξ x = 0

/-- Stationary spacetime, witnessed by a selected timelike Killing vector. -/
structure Stationary (ct : ConnectionTheory metric) where
  timeKilling : SpaceTimePoint → Fin 4 → ℝ
  timeKilling_timelike : TimelikeKilling ct timeKilling

/-- Static spacetime (stationary + hypersurface orthogonal)

    Stronger than stationary: the timelike Killing vector is
    orthogonal to a family of spacelike hypersurfaces.

    Hypersurface orthogonality is equivalent to Frobenius' condition:
    ξ_{[μ} ∇_ν ξ_{ρ]} = 0  (totally antisymmetric part vanishes).

    This means ξ = f dτ for some scalar functions f and τ, so the
    integral curves of ξ are orthogonal to the τ = const hypersurfaces. -/
structure Static (ct : ConnectionTheory metric) where
  stationary : Stationary ct
  frobenius_integrability : ∀ x μ ν ρ,
    let ξ := stationary.timeKilling
    let ξ_low : Fin 4 → ℝ := fun α => ∑ β, metric.g x α β * ξ x β
    ξ_low μ * ct.covariantDerivativeCovector ξ ν x ρ -
    ξ_low μ * ct.covariantDerivativeCovector ξ ρ x ν +
    ξ_low ν * ct.covariantDerivativeCovector ξ ρ x μ -
    ξ_low ν * ct.covariantDerivativeCovector ξ μ x ρ +
    ξ_low ρ * ct.covariantDerivativeCovector ξ μ x ν -
    ξ_low ρ * ct.covariantDerivativeCovector ξ ν x μ = 0

/-- Isometry: diffeomorphism preserving metric -/
structure Isometry (metric : SpacetimeMetric) where
  map : SpaceTimePoint → SpaceTimePoint
  inverse : SpaceTimePoint → SpaceTimePoint
  left_inv : ∀ x, inverse (map x) = x
  right_inv : ∀ x', map (inverse x') = x'
  /-- Jacobian of the map: ∂(map^ρ)/∂x^μ at point x. -/
  jacobian : SpaceTimePoint → Fin 4 → Fin 4 → ℝ
  /-- Pullback metric preservation: (φ* g)_{μν} = g_{μν}. -/
  preserves_metric : ∀ x μ ν,
    (∑ ρ, ∑ σ,
      jacobian x ρ μ * jacobian x σ ν * metric.g (map x) ρ σ) =
    metric.g x μ ν

/-- Killing horizon: surface where Killing vector becomes null -/
def KillingHorizon (ct : ConnectionTheory metric)
    (ξ : SpaceTimePoint → Fin 4 → ℝ) : Set SpaceTimePoint :=
  {x | KillingVector ct ξ ∧
       vectorFieldNormSq metric ξ x = 0}

/-- Structure for spacetime symmetry theory -/
structure SymmetryTheory (metric : SpacetimeMetric) where
  /-- The underlying connection theory -/
  connection : ConnectionTheory metric
  /-- Surface gravity of Killing horizon -/
  surfaceGravity : (ξ : SpaceTimePoint → Fin 4 → ℝ) →
    (horizon : Set SpaceTimePoint) →
    (h : horizon = KillingHorizon connection ξ) → ℝ

/-- Structure for Minkowski spacetime with its symmetries -/
structure MinkowskiSymmetries where
  /-- Connection theory for Minkowski spacetime -/
  connection : ConnectionTheory minkowskiMetric
  /-- 10 Killing vectors (4 translations + 6 rotations/boosts) -/
  killingVectors : Fin 10 → SpaceTimePoint → Fin 4 → ℝ
  /-- Each is a Killing vector -/
  all_killing : ∀ i, @KillingVector minkowskiMetric connection (killingVectors i)

/-- Structure for Schwarzschild spacetime

    In Schwarzschild coordinates (t, r, θ, φ):
    ds² = -(1-2M/r)dt² + (1-2M/r)⁻¹dr² + r²(dθ² + sin²θ dφ²)
-/
structure SchwarzschildSpacetime (M : ℝ) (h : M > 0) where
  /-- The Schwarzschild metric -/
  metric : SpacetimeMetric
  /-- Connection theory for this metric -/
  connection : ConnectionTheory metric
  /-- Schwarzschild is static -/
  is_static : Static connection
  /-- Timelike Killing vector (time translation) -/
  timeKilling : SpaceTimePoint → Fin 4 → ℝ
  /-- Rotational Killing vectors (spherical symmetry) -/
  rotKilling : Fin 3 → SpaceTimePoint → Fin 4 → ℝ
  /-- Time translation is a Killing vector. -/
  time_is_killing : KillingVector connection timeKilling
  /-- Norm of the Schwarzschild time Killing vector can be timelike, null, or spacelike
      depending on region (outside horizon / on horizon / inside horizon). -/
  time_killing_norm_classification : ∀ x,
    vectorFieldNormSq metric timeKilling x < 0 ∨
    vectorFieldNormSq metric timeKilling x = 0 ∨
    vectorFieldNormSq metric timeKilling x > 0
  /-- Rotations are spacelike Killing -/
  rot_is_spacelike_killing : ∀ i, SpacelikeKilling connection (rotKilling i)

end PhysicsLogic.SpaceTime
