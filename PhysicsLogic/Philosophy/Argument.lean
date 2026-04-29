import PhysicsLogic.Philosophy.Claim

/-!
# Argument And Derivation Layer

Arguments are the last layer. They may import mathematical support or detailed
proof infrastructure, but only after a claim has already been situated inside a
paradigm and a technical framework.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy

inductive ArgumentStepKind where
  | mathematicalDerivation
  | frameworkInference
  | paradigmInference
  | bridgeUse
  | approximation
  | importedResult
deriving DecidableEq, Repr

structure ArgumentStep (claim : DetailedClaim) where
  kind : ArgumentStepKind
  usesConcepts : List ConceptId
  usesConcepts_nonempty : usesConcepts ≠ []
  conceptsInClaimFramework :
    ∀ concept, concept ∈ usesConcepts ->
      ∃ c, c ∈ claim.framework.concepts ∧ c.id = concept
  premise : Prop
  conclusion : Prop
  conclusionMatchesClaim : conclusion -> claim.statement
  summary : String
  summary_nonempty : summary ≠ ""
  notes : String := ""

structure ClaimArgument (claim : DetailedClaim) where
  id : ArgumentId
  steps : List (ArgumentStep claim)
  nonemptySteps : steps ≠ []
  establishesClaim : Prop
  soundForClaim : establishesClaim -> claim.statement
  notes : String := ""

end PhysicsLogic.Philosophy
