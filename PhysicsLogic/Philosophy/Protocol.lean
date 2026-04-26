import PhysicsLogic.Philosophy.Argument

/-!
# Formalization Protocol

This file records the required order for any serious parsing or formalization:
paradigm first, technical framework second, detailed claims third, arguments or
mathematical derivations last.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy

structure FormalizationStack where
  paradigm : ParadigmContext
  framework : TechnicalFramework
  frameworkUsesParadigm : framework.paradigm = paradigm
  claims : List DetailedClaim
  nonemptyClaims : claims ≠ []
  claimsUseFramework :
    ∀ claim, claim ∈ claims -> claim.framework = framework
  arguments : List (Σ claim : DetailedClaim, ClaimArgument claim)
  argumentsTargetListedClaims :
    ∀ packaged, packaged ∈ arguments -> packaged.1 ∈ claims
  notes : String := ""

def FormalizationStack.HasClaim
    (stack : FormalizationStack) (claimId : ClaimId) : Prop :=
  ∃ claim, claim ∈ stack.claims ∧ claim.id = claimId

end PhysicsLogic.Philosophy
