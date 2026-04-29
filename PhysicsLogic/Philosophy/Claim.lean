import PhysicsLogic.Philosophy.Framework

/-!
# Claim Layer

Detailed claims are stated only after the paradigm and technical framework are
fixed. A claim must say which framework concepts and paradigm premises it uses.

This layer does not try to solve the undecidable problem of detecting every
vacuous proposition syntactically. Substantiveness is enforced by explicit
concept/premise dependencies and reviewable summaries; concrete claim
predicates should still be named definitions or existing theorem statements.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy

inductive ClaimRole where
  | definition
  | hypothesis
  | lemma
  | theorem
  | bridgeStatement
  | noGoStatement
  | interpretation
deriving DecidableEq, Repr

structure DetailedClaim where
  id : ClaimId
  role : ClaimRole
  framework : TechnicalFramework
  usesConcepts : List ConceptId
  nonemptyConceptUse : usesConcepts ≠ []
  conceptsInFramework :
    ∀ concept, concept ∈ usesConcepts ->
      ∃ c, c ∈ framework.concepts ∧ c.id = concept
  usesParadigmPremises : List PremiseId
  nonemptyPremiseUse : usesParadigmPremises ≠ []
  premisesInParadigm :
    ∀ premise, premise ∈ usesParadigmPremises ->
      ∃ p, p ∈ framework.paradigm.commitments ∧ p.id = premise
  statement : Prop
  summary : String
  summary_nonempty : summary ≠ ""
  notes : String := ""

end PhysicsLogic.Philosophy
