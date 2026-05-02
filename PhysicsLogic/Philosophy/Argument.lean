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
  /-- Evidence required by this step, such as a proved lemma, imported result,
  or explicitly available framework/premise datum. -/
  PremiseEvidence : Type
  /-- A step cannot be registered with an empty evidence carrier. -/
  premiseEvidence_nonempty : Nonempty PremiseEvidence
  /-- Evidence produced by this step before it is compared with the claim. -/
  ConclusionEvidence : Type
  /-- The displayed inference performed by this argument step. -/
  deriveConclusion : PremiseEvidence -> ConclusionEvidence
  /-- The step's produced evidence entails the claim statement. -/
  conclusionMatchesClaim : ConclusionEvidence -> claim.statement
  summary : String
  summary_nonempty : summary ≠ ""
  notes : String := ""

structure ClaimArgument (claim : DetailedClaim) where
  id : ArgumentId
  steps : List (ArgumentStep claim)
  nonemptySteps : steps ≠ []
  /-- Evidence that the whole argument has been assembled from its steps. -/
  ArgumentEvidence : Type
  /-- A claimed argument cannot be registered with an empty evidence carrier. -/
  argumentEvidence_nonempty : Nonempty ArgumentEvidence
  /-- The assembled argument evidence entails the claim statement. -/
  soundForClaim : ArgumentEvidence -> claim.statement
  notes : String := ""

end PhysicsLogic.Philosophy
