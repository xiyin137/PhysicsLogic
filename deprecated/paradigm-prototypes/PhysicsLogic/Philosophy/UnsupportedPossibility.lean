import PhysicsLogic.Philosophy.EpistemicStatus

/-!
# Archived Unsupported-Possibility Packaging

This conjunction is logically valid but has no remaining primary-paper client.
The former Penzias-Wilson use incorrectly inferred absent evidential support
from a possible explanation and a closed-world theory selector. The corrected
paper retains possibility and an independent support assessment instead.

Preserve this definition and its generic examples outside the active library
until two independent sources actually require this stronger status. The
separate possibility, support, and establishment interfaces remain active.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.EpistemicStatus

universe uClaim uEvidence uRegime

variable {Claim : Type uClaim} {Evidence : Type uEvidence} {Regime : Type uRegime}

def PossibilityStatusContext.UnsupportedPossibilityAt
    (possibility : PossibilityStatusContext Claim Regime)
    (evidential : EvidentialStatusContext Evidence Claim Regime)
    (evidence : Evidence) (claim : Claim) (regime : Regime) : Prop :=
  possibility.consideredPossibleAt claim regime ∧
    ¬evidential.supportsAt evidence claim regime

theorem unsupported_possibility_retains_possibility_and_missing_support
    (possibility : PossibilityStatusContext Claim Regime)
    (evidential : EvidentialStatusContext Evidence Claim Regime)
    (evidence : Evidence) (claim : Claim) (regime : Regime)
    (unsupported : possibility.UnsupportedPossibilityAt evidential evidence claim regime) :
    possibility.consideredPossibleAt claim regime ∧
      ¬evidential.supportsAt evidence claim regime :=
  unsupported

namespace Countermodels

def truePropositionPossible : PossibilityStatusContext Prop TestRegime where
  consideredPossibleAt := fun proposition regime =>
    proposition /\ regime = .declared

def noPropositionSupported :
    EvidentialStatusContext TestEvidence Prop TestRegime where
  supportsAt := fun evidence proposition regime =>
    evidence = .controlObservation /\ proposition /\ regime = .control

theorem true_proposition_status_distinguishes_evidence_and_regimes :
    truePropositionPossible.consideredPossibleAt True .declared /\
      Not (truePropositionPossible.consideredPossibleAt True .control) /\
      noPropositionSupported.supportsAt
        .controlObservation True .control /\
      Not (noPropositionSupported.supportsAt
        .selectedObservation True .declared) /\
      Not (noPropositionSupported.supportsAt
        .controlObservation False .control) := by
  simp [truePropositionPossible, noPropositionSupported]

theorem unsupported_possibility_can_hold_for_a_true_proposition :
    truePropositionPossible.UnsupportedPossibilityAt
      noPropositionSupported .selectedObservation True .declared :=
  ⟨true_proposition_status_distinguishes_evidence_and_regimes.1,
    true_proposition_status_distinguishes_evidence_and_regimes.2.2.2.1⟩

end Countermodels

end PhysicsLogic.Philosophy.EpistemicStatus
