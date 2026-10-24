import PhysicsLogic.Philosophy.Determination

set_option autoImplicit false
open PhysicsLogic.Philosophy.Determination

universe u v w
variable {Full : Type u} {Reduced : Type v} {Condition : Type w}
variable (exactContext : DeterminationContext Full Reduced Condition)
variable (context : EquivalenceQualifiedDeterminationContext Full Reduced Condition)
variable (condition : Condition)

example : exactContext = (⟨exactContext.reduce, exactContext.admissible⟩ :
    DeterminationContext Full Reduced Condition) := rfl
example : context = (⟨context.reduce, context.admissible, context.equivalent⟩ :
    EquivalenceQualifiedDeterminationContext Full Reduced Condition) := rfl

example : exactContext.AdmissibleDomainInhabitedAt condition ↔
    ∃ full, exactContext.admissible full condition := Iff.rfl
example : exactContext.ReducedInjectiveOnAdmissibleAt condition ↔
    ∀ left right, exactContext.admissible left condition →
      exactContext.admissible right condition →
        exactContext.reduce left = exactContext.reduce right → left = right := Iff.rfl
example : exactContext.ReducedDeterminesFullAt condition ↔
    (∃ full, exactContext.admissible full condition) ∧
      ∀ left right, exactContext.admissible left condition →
        exactContext.admissible right condition →
          exactContext.reduce left = exactContext.reduce right → left = right := Iff.rfl

example : context.AdmissibleDomainInhabitedAt condition ↔
    ∃ full, context.admissible full condition := Iff.rfl
example : context.EquivalenceLawsAt condition ↔
    (∀ full, context.admissible full condition → context.equivalent full full condition) ∧
    (∀ left right, context.admissible left condition → context.admissible right condition →
      context.equivalent left right condition → context.equivalent right left condition) ∧
    (∀ first second third, context.admissible first condition →
      context.admissible second condition → context.admissible third condition →
        context.equivalent first second condition → context.equivalent second third condition →
          context.equivalent first third condition) := Iff.rfl
example : context.ReducedDeterminationLawUpToAt condition ↔
    ∀ left right, context.admissible left condition → context.admissible right condition →
      context.reduce left = context.reduce right → context.equivalent left right condition := Iff.rfl
example : context.EquivalentDescriptionsHaveSameReductionAt condition ↔
    ∀ left right, context.admissible left condition → context.admissible right condition →
      context.equivalent left right condition → context.reduce left = context.reduce right := Iff.rfl
example : context.ReducedClassificationLawUpToAt condition ↔
    ∀ left right, context.admissible left condition → context.admissible right condition →
      (context.reduce left = context.reduce right ↔ context.equivalent left right condition) := Iff.rfl
example : context.ReducedDeterminesFullUpToAt condition ↔
    (∃ full, context.admissible full condition) ∧ context.EquivalenceLawsAt condition ∧
      ∀ left right, context.admissible left condition → context.admissible right condition →
        context.reduce left = context.reduce right → context.equivalent left right condition := Iff.rfl
example : context.ReducedClassifiesFullUpToAt condition ↔
    (∃ full, context.admissible full condition) ∧
      ∀ left right, context.admissible left condition → context.admissible right condition →
        (context.reduce left = context.reduce right ↔ context.equivalent left right condition) := Iff.rfl
example : exactContext.toEqualityQualifiedContext =
    (⟨exactContext.reduce, exactContext.admissible, fun left right _ => left = right⟩ :
      EquivalenceQualifiedDeterminationContext Full Reduced Condition) := rfl
