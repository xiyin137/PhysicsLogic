import PhysicsLogic.SpaceTime.Metrics
import PhysicsLogic.SpaceTime.Minkowski
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace PhysicsLogic.SpaceTime

/-- Curve through spacetime -/
def Curve := ℝ → SpaceTimePoint

/-- Tangent vector to curve -/
noncomputable def tangentVector (γ : Curve) (t : ℝ) : Fin 4 → ℝ :=
  fun μ => deriv (fun s => γ s μ) t

/-- Timelike curve (valid particle worldline) -/
structure TimelikeCurve (metric : SpacetimeMetric) (γ : Curve) : Prop where
  /-- The tangent vector has negative norm at every parameter value. -/
  timelike_tangent : ∀ t, innerProduct metric (γ t) (tangentVector γ t) (tangentVector γ t) < 0

/-- Null curve (light ray) -/
structure NullCurve (metric : SpacetimeMetric) (γ : Curve) : Prop where
  /-- The tangent vector has zero norm at every parameter value. -/
  null_tangent : ∀ t, innerProduct metric (γ t) (tangentVector γ t) (tangentVector γ t) = 0

/-- Spacelike curve (unphysical) -/
structure SpacelikeCurve (metric : SpacetimeMetric) (γ : Curve) : Prop where
  /-- The tangent vector has positive norm at every parameter value. -/
  spacelike_tangent : ∀ t, innerProduct metric (γ t) (tangentVector γ t) (tangentVector γ t) > 0

/-- Inextendible curve: has no future or past endpoint.
    For a curve γ : ℝ → M, inextendibility means γ does not converge
    to a limit as the parameter approaches +∞ or -∞. -/
structure Inextendible (γ : Curve) : Prop where
  /-- No spacetime point is a future endpoint approached by the curve. -/
  future_no_endpoint :
    ∀ p : SpaceTimePoint, ∃ ε > 0, ∀ T : ℝ, ∃ t, t > T ∧ ‖γ t - p‖ ≥ ε
  /-- No spacetime point is a past endpoint approached by the curve. -/
  past_no_endpoint :
    ∀ p : SpaceTimePoint, ∃ ε > 0, ∀ T : ℝ, ∃ t, t < T ∧ ‖γ t - p‖ ≥ ε

/-- Worldline (synonym for curve, emphasizing physical interpretation) -/
abbrev Worldline := Curve

/-- Timelike worldline (from old SpaceTime.lean for backward compatibility) -/
structure TimelikeWorldline (γ : Worldline) : Prop where
  timelike_curve : TimelikeCurve minkowskiMetric γ

/-- Spacelike worldline -/
structure SpacelikeWorldline (γ : Worldline) : Prop where
  spacelike_curve : SpacelikeCurve minkowskiMetric γ

/-- Null worldline -/
structure NullWorldline (γ : Worldline) : Prop where
  null_curve : NullCurve minkowskiMetric γ

/-- Four-velocity (tangent to worldline) -/
noncomputable def FourVelocity (γ : Worldline) (t : ℝ) : SpaceTimePoint :=
  tangentVector γ t

/-- Four-acceleration -/
noncomputable def FourAcceleration (γ : Worldline) (t : ℝ) : SpaceTimePoint :=
  fun μ => deriv (fun s => FourVelocity γ s μ) t

/-- Inertial observer (unaccelerated in Minkowski space) -/
structure InertialObserver (γ : Worldline) : Prop where
  /-- Inertial observers follow timelike worldlines. -/
  timelike_worldline : TimelikeWorldline γ
  /-- Four-acceleration vanishes in inertial coordinates. -/
  fourVelocity_deriv_zero : ∀ t, deriv (FourVelocity γ) t = fun _ => 0

/-- Structure for worldline theory bundling normalization properties -/
structure WorldlineTheory (metric : SpacetimeMetric) where
  /-- Proper time along timelike curve -/
  properTimeAlongCurve : (γ : Curve) → TimelikeCurve metric γ → ℝ → ℝ → ℝ
  /-- Four-velocity is normalized for timelike worldlines -/
  fourVelocity_normalized : ∀ (γ : Worldline) (t : ℝ) (_h : TimelikeCurve metric γ),
    innerProduct metric (γ t) (FourVelocity γ t) (FourVelocity γ t) = -1

/-- Structure for Minkowski worldline theory -/
structure MinkowskiWorldlineTheory where
  /-- Underlying worldline theory for Minkowski metric -/
  theory : WorldlineTheory minkowskiMetric
  /-- Four-velocity normalization in Minkowski space -/
  fourVelocity_timelike : ∀ (γ : Worldline) (t : ℝ) (_h : TimelikeWorldline γ),
    minkowskiInnerProduct (FourVelocity γ t) (FourVelocity γ t) = -1

end PhysicsLogic.SpaceTime
