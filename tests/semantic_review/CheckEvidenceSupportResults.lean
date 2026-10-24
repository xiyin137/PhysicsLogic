import PhysicsLogic.Philosophy.Evidence

open PhysicsLogic.Philosophy.Evidence
universe u v w

example : ∀ {Model : Type u} {Evidence : Type v} {Regime : Type w}
    (context : ModelEvidenceContext Model Evidence Regime) (left right : Model) (regime : Regime),
    context.SharedSupportingEvidenceExistsAt left right regime ↔
      ∃ e, context.SupportsModel e left regime ∧ context.SupportsModel e right regime :=
  shared_support_iff_two_obtained_supports

example : ∀ {Model : Type u} {Evidence : Type v} {Regime : Type w}
    (context : ModelEvidenceContext Model Evidence Regime) (left right : Model) (regime : Regime),
    context.SupportAgreementLaw left right regime ↔
      ∀ e, context.accessible e regime →
        (context.SupportsModel e left regime ↔ context.SupportsModel e right regime) :=
  support_agreement_iff_obtained_support_equivalence

example : ∀ {Model : Type u} {Evidence : Type v} {Regime : Type w}
    (context : ModelEvidenceContext Model Evidence Regime) (left right : Model) (regime : Regime),
    context.EmpiricallyUnderdetermined left right regime ↔
      left ≠ right ∧
        (∃ e, context.accessible e regime ∧ context.obtains e regime ∧
          context.supportsModel e left regime ∧ context.supportsModel e right regime) ∧
        (∀ e, context.accessible e regime → context.obtains e regime →
          (context.supportsModel e left regime ↔ context.supportsModel e right regime)) :=
  empirical_underdetermination_iff_explicit_obtained_support

#print axioms shared_support_iff_two_obtained_supports
#print axioms support_agreement_iff_obtained_support_equivalence
#print axioms empirical_underdetermination_iff_explicit_obtained_support
