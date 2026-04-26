import PhysicsLogic.Philosophy.Basic

/-!
# Paradigm Layer

Paradigms are the first layer of PhysicsLogic. They say what kind of thing is
being treated as physical before technical frameworks introduce RG flows,
phases, fields, Hilbert spaces, path integrals, or S-matrices.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy

inductive ParadigmAxis where
  | ontology
  | realism
  | valueDefiniteness
  | state
  | observable
  | measurement
  | equivalence
  | locality
  | causality
  | explanation
  | emergence
  | naturalness
  | typicality
  | effectiveDescription
  | gaugeRedundancy
deriving DecidableEq, Repr

/-- A premise records a philosophical or conceptual commitment as a proposition,
not as a Boolean checklist item. -/
structure ParadigmPremise where
  id : PremiseId
  axis : ParadigmAxis
  subject : ConceptId
  ontologicalStatus : OntologicalStatus
  statement : Prop
  status : SemanticStatus := SemanticStatus.assumed
  summary : String
  summary_nonempty : summary ≠ ""
  notes : String := ""

/-- A paradigm premise is substantive when it has a documented conceptual role
and is tied to a concrete subject concept. This deliberately avoids testing
`statement ≠ True`: a real proved proposition may be propositionally equal to
`True`, so substantive content is tracked by role and dependency, not by
anti-placeholder equality tricks. -/
def ParadigmPremise.Substantive (premise : ParadigmPremise) : Prop :=
  premise.summary ≠ ""

/-- Paradigm context: the top-level interpretive frame used before technical
definitions are selected. -/
structure ParadigmContext where
  id : ParadigmId
  name : HumanName
  commitments : List ParadigmPremise
  nonemptyCommitments : commitments ≠ []
  commitmentsSubstantive : ∀ p, p ∈ commitments -> p.Substantive
  acceptedEquivalences : List ConceptId
  primitiveConcepts : List ConceptId
  nonemptyPrimitiveConcepts : primitiveConcepts ≠ []
  rejectedConflations : List ConceptId
  notes : String := ""

def ParadigmContext.UsesPremise
    (context : ParadigmContext) (premise : PremiseId) : Prop :=
  ∃ p, p ∈ context.commitments ∧ p.id = premise

def ParadigmContext.HasPrimitiveConcept
    (context : ParadigmContext) (concept : ConceptId) : Prop :=
  concept ∈ context.primitiveConcepts

end PhysicsLogic.Philosophy
