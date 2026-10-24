import PhysicsLogic.Philosophy.Evidence

open PhysicsLogic.Philosophy.Evidence
universe u v w
variable {Model : Type u} {Evidence : Type v} {Regime : Type w}

example (accessible obtains : Evidence → Regime → Prop)
    (supports : Evidence → Model → Regime → Prop) :
    (ModelEvidenceContext.mk accessible obtains supports).accessible = accessible ∧
      (ModelEvidenceContext.mk accessible obtains supports).obtains = obtains ∧
      (ModelEvidenceContext.mk accessible obtains supports).supportsModel = supports :=
  ⟨rfl, rfl, rfl⟩

variable (context : ModelEvidenceContext Model Evidence Regime)
  (left right : Model) (regime : Regime) (evidence : Evidence)

example : context.SupportsModel evidence left regime =
    (context.accessible evidence regime ∧ context.obtains evidence regime ∧
      context.supportsModel evidence left regime) := rfl
example : context.ObtainedEvidenceExistsAt regime =
    (∃ e, context.accessible e regime ∧ context.obtains e regime) := rfl
example : context.SharedSupportingEvidenceExistsAt left right regime =
    (∃ e, context.accessible e regime ∧ context.obtains e regime ∧
      context.supportsModel e left regime ∧ context.supportsModel e right regime) := rfl
example : context.SupportAgreementLaw left right regime =
    (∀ e, context.accessible e regime → context.obtains e regime →
      (context.supportsModel e left regime ↔ context.supportsModel e right regime)) := rfl
example : context.EmpiricallyUnderdetermined left right regime =
    (left ≠ right ∧
      (∃ e, context.accessible e regime ∧ context.obtains e regime ∧
        context.supportsModel e left regime ∧ context.supportsModel e right regime) ∧
      (∀ e, context.accessible e regime → context.obtains e regime →
        (context.supportsModel e left regime ↔ context.supportsModel e right regime))) := rfl
example : context.Discriminates evidence left right regime =
    ((context.SupportsModel evidence left regime ∧ ¬context.SupportsModel evidence right regime) ∨
      (context.SupportsModel evidence right regime ∧ ¬context.SupportsModel evidence left regime)) := rfl
