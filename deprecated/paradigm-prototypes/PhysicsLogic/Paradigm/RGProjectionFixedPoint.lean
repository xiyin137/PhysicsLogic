import PhysicsLogic.Paradigm.RenormalizationGroup

/-!
# Deprecated RG Projection Fixed-Point Prototype

This context records elementary equality facts about a full transformation
and an arbitrary projection. It had no paper or framework client. The active
exact projected-flow semantics are instead owned by
`Framework/ExactRegulatedScaleFlow.lean`, independently realized by
Wegner-Houghton 1973 and Wetterich 1993. Fixed-point interpretations remain
paper-local until repeated use demonstrates a shared proposition.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.RenormalizationGroup

universe u v w

structure ProjectionContext
    (FullDescription : Type u) (EffectiveDescription : Type v)
    (Scale : Type w) where
  exactTransform : Scale → FullDescription → FullDescription
  project : FullDescription → EffectiveDescription

def ProjectionContext.ExactFixedAt
    {FullDescription : Type u} {EffectiveDescription : Type v}
    {Scale : Type w}
    (context :
      ProjectionContext FullDescription EffectiveDescription Scale)
    (scale : Scale) (description : FullDescription) : Prop :=
  context.exactTransform scale description = description

def ProjectionContext.ProjectedFixedAt
    {FullDescription : Type u} {EffectiveDescription : Type v}
    {Scale : Type w}
    (context :
      ProjectionContext FullDescription EffectiveDescription Scale)
    (scale : Scale) (description : FullDescription) : Prop :=
  context.project (context.exactTransform scale description) =
    context.project description

theorem exact_fixed_point_implies_projected_fixed_point
    {FullDescription : Type u} {EffectiveDescription : Type v}
    {Scale : Type w}
    (context :
      ProjectionContext FullDescription EffectiveDescription Scale)
    (scale : Scale) (description : FullDescription)
    (fixed : context.ExactFixedAt scale description) :
    context.ProjectedFixedAt scale description := by
  unfold ProjectionContext.ExactFixedAt at fixed
  unfold ProjectionContext.ProjectedFixedAt
  rw [fixed]

theorem exact_fixed_point_from_injective_projection
    {FullDescription : Type u} {EffectiveDescription : Type v}
    {Scale : Type w}
    (context :
      ProjectionContext FullDescription EffectiveDescription Scale)
    (scale : Scale) (description : FullDescription)
    (projectInjective : Function.Injective context.project)
    (projectedFixed : context.ProjectedFixedAt scale description) :
    context.ExactFixedAt scale description :=
  projectInjective projectedFixed

namespace Countermodels

def lossyProjection :
    ProjectionContext Bool Unit Unit where
  exactTransform := fun _ state => !state
  project := fun _ => ()

theorem every_state_is_projectedly_fixed :
    lossyProjection.ProjectedFixedAt () false := by
  rfl

theorem state_is_not_exactly_fixed :
    ¬lossyProjection.ExactFixedAt () false := by
  simp [ProjectionContext.ExactFixedAt, lossyProjection]

theorem projected_fixed_point_does_not_imply_exact_fixed_point :
    lossyProjection.ProjectedFixedAt () false ∧
      ¬lossyProjection.ExactFixedAt () false :=
  ⟨every_state_is_projectedly_fixed, state_is_not_exactly_fixed⟩

end Countermodels

end PhysicsLogic.Paradigm.RenormalizationGroup
