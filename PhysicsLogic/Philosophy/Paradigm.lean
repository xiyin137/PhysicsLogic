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

/-- Paradigm context: the top-level interpretive frame used before technical
definitions are selected. -/
structure ParadigmContext where
  id : ParadigmId
  name : HumanName
  commitments : List ParadigmPremise
  nonemptyCommitments : commitments ≠ []
  acceptedEquivalences : List ConceptId
  primitiveConcepts : List ConceptId
  nonemptyPrimitiveConcepts : primitiveConcepts ≠ []
  rejectedConflations : List ConceptId
  notes : String := ""

end PhysicsLogic.Philosophy
