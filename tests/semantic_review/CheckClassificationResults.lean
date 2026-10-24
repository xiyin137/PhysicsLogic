import PhysicsLogic.Philosophy.Determination

set_option autoImplicit false
open PhysicsLogic.Philosophy.Determination
open EquivalenceQualifiedDeterminationContext

universe u v w

example : ∀ {Full : Type u} {Reduced : Type v} {Condition : Type w}
    (context : EquivalenceQualifiedDeterminationContext Full Reduced Condition)
    (condition : Condition), context.ReducedClassificationLawUpToAt condition →
      context.EquivalenceLawsAt condition := classification_law_implies_equivalence_laws
example : ∀ {Full : Type u} {Reduced : Type v} {Condition : Type w}
    (context : EquivalenceQualifiedDeterminationContext Full Reduced Condition)
    (condition : Condition), context.ReducedClassifiesFullUpToAt condition ↔
      context.AdmissibleDomainInhabitedAt condition ∧ context.EquivalenceLawsAt condition ∧
        context.ReducedClassificationLawUpToAt condition :=
  classification_iff_inhabited_equivalence_and_reduction_law

open Countermodels

example : emptyEquivalenceQualifiedDomain.ReducedClassificationLawUpToAt .empty ∧
    ¬emptyEquivalenceQualifiedDomain.ReducedClassifiesFullUpToAt .empty :=
  empty_equivalence_domain_makes_classification_law_vacuous
example : unsoundEquivalence.ReducedDeterminesFullUpToAt .restricted ∧
    ¬unsoundEquivalence.ReducedClassifiesFullUpToAt .restricted :=
  determination_without_equivalence_soundness_does_not_classify
example : quotientDetermination.ReducedDeterminesFullUpToAt .restricted ∧
    quotientDetermination.reduce .first = quotientDetermination.reduce .second ∧
      quotientDetermination.equivalent .first .second .restricted ∧ GaugeVariant.first ≠ GaugeVariant.second :=
  determination_up_to_equivalence_does_not_imply_exact_identity
