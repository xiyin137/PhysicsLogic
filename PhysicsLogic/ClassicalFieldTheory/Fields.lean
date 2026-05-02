import PhysicsLogic.SpaceTime.Basic
import PhysicsLogic.SpaceTime.Metrics
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace PhysicsLogic.ClassicalFieldTheory

open SpaceTime

/-- Classical field configuration: maps spacetime points to values -/
def ClassicalField (F : Type*) := SpaceTimePoint → F

/-- Scalar field -/
abbrev ScalarField := ClassicalField ℝ

/-- Complex scalar field -/
abbrev ComplexScalarField := ClassicalField ℂ

/-- Vector field (4-vector at each point) -/
abbrev VectorField := ClassicalField (Fin 4 → ℝ)

/-- Tensor field -/
def TensorField (m n : ℕ) := ClassicalField (Fin m → Fin n → ℝ)

/-- Structure for spinor field types -/
structure SpinorTypes where
  /-- Spinor field type -/
  SpinorField : Type*
  /-- Dirac spinor type -/
  DiracSpinor : Type*

/-- Analytic differentiability condition for a classical field.  This is a
Mathlib calculus condition, not model-supplied physics data. -/
structure AnalyticallyDifferentiableField
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (phi : ClassicalField F) : Prop where
  differentiable_at : ∀ x : SpaceTimePoint, DifferentiableAt ℝ phi x

/-- Structure for derivative operations on fields.

The partial derivative is not an arbitrary operation: it is required to agree
with Mathlib's Frechet derivative in the coordinate basis direction. Covariant
and Lie derivatives remain framework data because their exact form depends on
the connection/representation carried by the model, but the flat partial
derivative is fixed by calculus rather than by user choice. -/
structure FieldDerivatives (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- Partial derivative ∂_μ φ -/
  partialDerivative : ClassicalField F → Fin 4 → ClassicalField F
  /-- Partial derivatives are directional Frechet derivatives in the μ-th
      coordinate basis direction for analytically differentiable fields. -/
  partialDerivative_eq_fderiv :
    ∀ (phi : ClassicalField F) (_hphi : AnalyticallyDifferentiableField F phi)
      (mu : Fin 4) (x : SpaceTimePoint),
      partialDerivative phi mu x =
        fderiv ℝ phi x (fun nu : Fin 4 => if nu = mu then (1 : ℝ) else 0)
  /-- Covariant derivative ∇_μ (uses metric connection) -/
  covariantDerivative : SpacetimeMetric → ClassicalField F → Fin 4 → ClassicalField F
  /-- Lie derivative along vector field -/
  lieDerivative : VectorField → ClassicalField F → ClassicalField F

/-- Structure for scalar field differential operators -/
structure ScalarFieldOperators where
  /-- Field derivatives for scalars -/
  derivatives : FieldDerivatives ℝ
  /-- d'Alembertian operator □ = ∂_μ ∂^μ (flat spacetime) -/
  dalembertian : ScalarField → ScalarField
  /-- Laplacian in curved spacetime -/
  laplacian : SpacetimeMetric → ScalarField → ScalarField

/-- Structure for vector field differential operators -/
structure VectorFieldOperators where
  /-- Field derivatives for vectors -/
  derivatives : FieldDerivatives (Fin 4 → ℝ)
  /-- Exterior derivative -/
  exteriorDerivative : VectorField → TensorField 4 4

end PhysicsLogic.ClassicalFieldTheory
