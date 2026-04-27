import PhysicsLogic.Philosophy.Paradigm

/-!
# Technical Framework Layer

Technical frameworks are introduced only after a paradigm context is fixed.
This prevents broad concepts such as phase, universality, RG flow, observable,
or measurement from being silently defined inside an incompatible paradigm.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy

universe u v

inductive TechnicalConceptKind where
  | stateSpace
  | observable
  | measurement
  | symmetry
  | dynamics
  | phase
  | universality
  | renormalizationGroup
  | effectiveTheory
  | thermalization
  | scattering
  | gaugeStructure
  | anomaly
  | duality
deriving DecidableEq, Repr

structure TechnicalConcept where
  id : ConceptId
  kind : TechnicalConceptKind
  carrier : Type u
  meaning : carrier -> Prop
  nonemptyMeaning : ∃ x, meaning x
  compatibleWithParadigm : ParadigmContext -> Prop
  paradigmPremisesUsed : List PremiseId
  paradigmPremisesUsed_nonempty : paradigmPremisesUsed ≠ []
  paradigmPremisesInContext :
    ∀ context premise,
      compatibleWithParadigm context ->
      premise ∈ paradigmPremisesUsed ->
      context.UsesPremise premise
  summary : String
  summary_nonempty : summary ≠ ""
  notes : String := ""

structure TechnicalFramework where
  id : FrameworkId
  name : HumanName
  paradigm : ParadigmContext
  concepts : List TechnicalConcept.{u}
  nonemptyConcepts : concepts ≠ []
  conceptsCompatible :
    ∀ concept, concept ∈ concepts -> concept.compatibleWithParadigm paradigm
  assumptions : List ParadigmPremise
  assumptionsSubstantive :
    ∀ premise, premise ∈ assumptions -> premise.Substantive
  notes : String := ""

def TechnicalFramework.HasConcept
    (framework : TechnicalFramework.{u}) (concept : ConceptId) : Prop :=
  ∃ c, c ∈ framework.concepts ∧ c.id = concept

/-- A uniform theory-level view of a technical framework.

This is deliberately small: it records the selected object, the framework id
under which it is being used, and a validity predicate that must hold of that
selected object.  Concrete physics frameworks can expose richer APIs while
still having this common philosophical view. -/
structure TheoryView where
  id : FrameworkId
  Theory : Type u
  theory : Theory
  validity : Theory -> Prop
  validity_holds : validity theory
  notes : String := ""

/-- A concrete object realizes a framework view when it has an interpretation
as the selected theory object and admissibility of the concrete object implies
the framework validity predicate after interpretation.

The relation is intentionally evidence-bearing rather than a label: downstream
examples must supply the concrete object, the interpretation map, and the proof
that admissible concrete data lands inside the framework's validity domain. -/
structure FrameworkRealization
    (view : TheoryView.{u}) (Concrete : Type v) where
  concrete : Concrete
  toTheory : Concrete -> view.Theory
  admissible : Concrete -> Prop
  concrete_admissible : admissible concrete
  selected_eq : toTheory concrete = view.theory
  validity_of_admissible :
    ∀ object, admissible object -> view.validity (toTheory object)

/-- Predicate form of a load-bearing framework instance. -/
def IsFrameworkInstance
    (view : TheoryView.{u}) (Concrete : Type v) : Prop :=
  Nonempty (FrameworkRealization view Concrete)

namespace FrameworkRealization

theorem selected_validity
    {view : TheoryView.{u}} {Concrete : Type v}
    (realization : FrameworkRealization view Concrete) :
    view.validity view.theory := by
  rw [← realization.selected_eq]
  exact realization.validity_of_admissible realization.concrete
    realization.concrete_admissible

end FrameworkRealization

namespace IsFrameworkInstance

theorem validity_holds
    {view : TheoryView.{u}} {Concrete : Type v}
    (hinstance : IsFrameworkInstance view Concrete) :
    view.validity view.theory := by
  rcases hinstance with ⟨realization⟩
  exact realization.selected_validity

end IsFrameworkInstance

/-- Typeclass for framework objects that carry a canonical theory-level view.

The class is meant for structures with enough internal data to choose their own
framework id.  Structures whose id is context-dependent should provide an
explicit `toTheoryView` function taking a `FrameworkId` instead. -/
class FrameworkToTheory (α : Type u) where
  toTheoryView : α -> TheoryView.{u}

end PhysicsLogic.Philosophy
