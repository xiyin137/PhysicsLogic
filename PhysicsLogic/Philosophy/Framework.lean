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
  MeaningWitness : Type u
  meaningRealization : MeaningWitness -> carrier
  meaningWitness_nonempty : Nonempty MeaningWitness
  paradigmPremisesUsed : List PremiseId
  paradigmPremisesUsed_nonempty : paradigmPremisesUsed ≠ []
  summary : String
  summary_nonempty : summary ≠ ""
  notes : String := ""

/-- Evidence that a carrier element is meaningful because it is realized by
one of the concept's typed meaning witnesses. -/
structure TechnicalConcept.meaning (concept : TechnicalConcept.{u})
    (x : concept.carrier) : Prop where
  realized_by_witness :
    ∃ witness : concept.MeaningWitness, concept.meaningRealization witness = x

theorem TechnicalConcept.nonemptyMeaning (concept : TechnicalConcept.{u}) :
    ∃ x, concept.meaning x := by
  rcases concept.meaningWitness_nonempty with ⟨witness⟩
  exact ⟨concept.meaningRealization witness, ⟨⟨witness, rfl⟩⟩⟩

/-- Evidence that every premise required by the concept is present among the
commitments of the paradigm context. -/
structure TechnicalConcept.compatibleWithParadigm
    (concept : TechnicalConcept.{u}) (context : ParadigmContext) : Prop where
  premise_in_context :
    ∀ premise,
      premise ∈ concept.paradigmPremisesUsed ->
        ∃ p, p ∈ context.commitments ∧ p.id = premise

theorem TechnicalConcept.paradigmPremisesInContext
    (concept : TechnicalConcept.{u})
    {context : ParadigmContext} {premise : PremiseId}
    (hcompat : concept.compatibleWithParadigm context)
    (hpremise : premise ∈ concept.paradigmPremisesUsed) :
    ∃ p, p ∈ context.commitments ∧ p.id = premise :=
  hcompat.premise_in_context premise hpremise

structure TechnicalFramework where
  id : FrameworkId
  name : HumanName
  paradigm : ParadigmContext
  concepts : List TechnicalConcept.{u}
  nonemptyConcepts : concepts ≠ []
  conceptsCompatible :
    ∀ concept, concept ∈ concepts -> concept.compatibleWithParadigm paradigm
  assumptions : List ParadigmPremise
  notes : String := ""

/-- A uniform theory-level view of a technical framework.

This is deliberately small: it records the selected object, the framework id
under which it is being used, and a typed carrier of valid theory witnesses.
Concrete physics frameworks can expose richer APIs while still having this
common philosophical view. -/
structure TheoryView where
  id : FrameworkId
  Theory : Type u
  theory : Theory
  ValidTheory : Type u
  validTheory : ValidTheory -> Theory
  selectedValidTheory : ValidTheory
  selected_eq : validTheory selectedValidTheory = theory
  notes : String := ""

/-- Evidence that a candidate theory is represented by the typed validity
carrier. -/
structure TheoryView.validity (view : TheoryView.{u}) (candidate : view.Theory) :
    Prop where
  valid_witness :
    ∃ witness : view.ValidTheory, view.validTheory witness = candidate

theorem TheoryView.validity_holds (view : TheoryView.{u}) :
    view.validity view.theory :=
  ⟨⟨view.selectedValidTheory, view.selected_eq⟩⟩

/-- A concrete object realizes a framework view when it has an interpretation
as the selected theory object and each typed admissible concrete witness maps
to a typed validity witness for the interpreted theory.

The relation is intentionally evidence-bearing rather than a label: downstream
examples must supply the concrete object, the interpretation map, and the proof
that admissible concrete data lands inside the framework's validity domain. -/
structure FrameworkRealization
    (view : TheoryView.{u}) (Concrete : Type v) where
  concrete : Concrete
  toTheory : Concrete -> view.Theory
  AdmissibleConcrete : Type v
  admissibleObject : AdmissibleConcrete -> Concrete
  selectedAdmissible : AdmissibleConcrete
  concrete_eq : admissibleObject selectedAdmissible = concrete
  selected_eq : toTheory concrete = view.theory
  validTheoryOf : AdmissibleConcrete -> view.ValidTheory
  validity_of_admissible :
    ∀ object,
      view.validTheory (validTheoryOf object) =
        toTheory (admissibleObject object)

namespace FrameworkRealization

/-- Evidence that a concrete object is represented by a typed admissible
concrete witness. -/
structure admissible
    {view : TheoryView.{u}} {Concrete : Type v}
    (realization : FrameworkRealization view Concrete)
    (object : Concrete) : Prop where
  admissible_witness :
    ∃ witness : realization.AdmissibleConcrete,
      realization.admissibleObject witness = object

theorem concrete_admissible
    {view : TheoryView.{u}} {Concrete : Type v}
    (realization : FrameworkRealization view Concrete) :
    realization.admissible realization.concrete :=
  ⟨⟨realization.selectedAdmissible, realization.concrete_eq⟩⟩

theorem selected_validity
    {view : TheoryView.{u}} {Concrete : Type v}
    (realization : FrameworkRealization view Concrete) :
    view.validity view.theory := by
  refine ⟨⟨realization.validTheoryOf realization.selectedAdmissible, ?_⟩⟩
  calc
    view.validTheory (realization.validTheoryOf realization.selectedAdmissible) =
        realization.toTheory
          (realization.admissibleObject realization.selectedAdmissible) :=
      realization.validity_of_admissible realization.selectedAdmissible
    _ = realization.toTheory realization.concrete := by
      rw [realization.concrete_eq]
    _ = view.theory := realization.selected_eq

end FrameworkRealization

/-- Typeclass for framework objects that carry a canonical theory-level view.

The class is meant for structures with enough internal data to choose their own
framework id.  Structures whose id is context-dependent should provide an
explicit `toTheoryView` function taking a `FrameworkId` instead. -/
class FrameworkToTheory (α : Type u) where
  toTheoryView : α -> TheoryView.{u}

end PhysicsLogic.Philosophy
