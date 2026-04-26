import PhysicsLogic.Philosophy.Paradigm

/-!
# Technical Framework Layer

Technical frameworks are introduced only after a paradigm context is fixed.
This prevents broad concepts such as phase, universality, RG flow, observable,
or measurement from being silently defined inside an incompatible paradigm.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy

universe u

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

end PhysicsLogic.Philosophy
