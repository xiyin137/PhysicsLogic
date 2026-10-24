/-!
# Epistemic Status of Claims and Interpretive Alternatives

Possibility, establishment, evidential support, and selection are independent
relations.  The contexts below are deliberately compositional: a paper that
only calls an interpretation possible need not manufacture an evidential or
truth-commitment relation in order to use the shared vocabulary.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.EpistemicStatus

universe uClaim uEvidence uAlternative uRegime

structure PossibilityStatusContext
    (Claim : Type uClaim) (Regime : Type uRegime) where
  consideredPossibleAt : Claim -> Regime -> Prop

structure EstablishmentStatusContext
    (Claim : Type uClaim) (Regime : Type uRegime) where
  establishedAt : Claim -> Regime -> Prop

structure EvidentialStatusContext
    (Evidence : Type uEvidence) (Claim : Type uClaim)
    (Regime : Type uRegime) where
  supportsAt : Evidence -> Claim -> Regime -> Prop

structure AlternativeSelectionStatusContext
    (Alternative : Type uAlternative) (Regime : Type uRegime) where
  proposedAt : Alternative -> Regime -> Prop
  alternativesDistinctAt : Alternative -> Alternative -> Regime -> Prop
  uniquelySelectedAt : Alternative -> Regime -> Prop

variable
  {Claim : Type uClaim} {Evidence : Type uEvidence}
  {Alternative : Type uAlternative} {Regime : Type uRegime}

def PossibilityStatusContext.TentativeAt
    (possibility : PossibilityStatusContext Claim Regime)
    (establishment : EstablishmentStatusContext Claim Regime)
    (claim : Claim) (regime : Regime) : Prop :=
  possibility.consideredPossibleAt claim regime ∧
    ¬establishment.establishedAt claim regime

def EvidentialStatusContext.SupportEstablishesAt
    (evidential : EvidentialStatusContext Evidence Claim Regime)
    (establishment : EstablishmentStatusContext Claim Regime)
    (evidence : Evidence) (claim : Claim) (regime : Regime) : Prop :=
  evidential.supportsAt evidence claim regime ->
    establishment.establishedAt claim regime

def AlternativeSelectionStatusContext.OpenAlternativePairAt
    (selection : AlternativeSelectionStatusContext Alternative Regime)
    (left right : Alternative) (regime : Regime) : Prop :=
  selection.alternativesDistinctAt left right regime ∧
    selection.proposedAt left regime ∧
      selection.proposedAt right regime ∧
        ¬selection.uniquelySelectedAt left regime ∧
          ¬selection.uniquelySelectedAt right regime

theorem tentative_status_retains_possibility_and_nonestablishment
    (possibility : PossibilityStatusContext Claim Regime)
    (establishment : EstablishmentStatusContext Claim Regime)
    (claim : Claim) (regime : Regime)
    (tentative : possibility.TentativeAt establishment claim regime) :
    possibility.consideredPossibleAt claim regime ∧
      ¬establishment.establishedAt claim regime :=
  tentative

theorem support_establishes_claim_only_through_explicit_bridge
    (evidential : EvidentialStatusContext Evidence Claim Regime)
    (establishment : EstablishmentStatusContext Claim Regime)
    (evidence : Evidence) (claim : Claim) (regime : Regime)
    (support : evidential.supportsAt evidence claim regime)
    (bridge :
      evidential.SupportEstablishesAt
        establishment evidence claim regime) :
    establishment.establishedAt claim regime :=
  bridge support

theorem open_alternative_pair_retains_distinct_unselected_proposals
    (selection : AlternativeSelectionStatusContext Alternative Regime)
    (left right : Alternative) (regime : Regime)
    (openPair : selection.OpenAlternativePairAt left right regime) :
    selection.alternativesDistinctAt left right regime ∧
      selection.proposedAt left regime ∧
        selection.proposedAt right regime ∧
          ¬selection.uniquelySelectedAt left regime ∧
            ¬selection.uniquelySelectedAt right regime :=
  openPair

namespace Countermodels

inductive TestClaim where
  | selected
  | control
deriving DecidableEq

inductive TestEvidence where
  | selectedObservation
  | controlObservation
deriving DecidableEq

inductive TestRegime where
  | declared
  | control
deriving DecidableEq

def selectedClaimPossible : PossibilityStatusContext TestClaim TestRegime where
  consideredPossibleAt := fun claim regime =>
    (claim = .selected /\ regime = .declared) \/
      (claim = .control /\ regime = .control)

def noClaimEstablished : EstablishmentStatusContext TestClaim TestRegime where
  establishedAt := fun claim regime =>
    claim = .control /\ regime = .control

def selectedClaimSupported :
    EvidentialStatusContext TestEvidence TestClaim TestRegime where
  supportsAt := fun evidence claim regime =>
    (evidence = .selectedObservation /\ claim = .selected /\
      regime = .declared) \/
      (evidence = .controlObservation /\ claim = .control /\
        regime = .control)

theorem selected_and_control_claims_distinguish_possibility_support_and_establishment :
    selectedClaimPossible.consideredPossibleAt .selected .declared /\
      selectedClaimPossible.consideredPossibleAt .control .control /\
      Not (selectedClaimPossible.consideredPossibleAt .selected .control) /\
      selectedClaimSupported.supportsAt
        .selectedObservation .selected .declared /\
      Not (selectedClaimSupported.supportsAt
        .selectedObservation .control .declared) /\
      noClaimEstablished.establishedAt .control .control /\
      Not (noClaimEstablished.establishedAt .selected .declared) := by
  simp [selectedClaimPossible, selectedClaimSupported, noClaimEstablished]

theorem possibility_does_not_imply_establishment :
    selectedClaimPossible.consideredPossibleAt .selected .declared /\
      Not (noClaimEstablished.establishedAt .selected .declared) :=
  ⟨selected_and_control_claims_distinguish_possibility_support_and_establishment.1,
    selected_and_control_claims_distinguish_possibility_support_and_establishment.2.2.2.2.2.2⟩

theorem support_does_not_imply_establishment :
    selectedClaimSupported.supportsAt
        .selectedObservation .selected .declared /\
      Not (noClaimEstablished.establishedAt .selected .declared) :=
  ⟨selected_and_control_claims_distinguish_possibility_support_and_establishment.2.2.2.1,
    selected_and_control_claims_distinguish_possibility_support_and_establishment.2.2.2.2.2.2⟩

inductive TestAlternative where
  | first
  | second
deriving DecidableEq

def firstAlternativeSelected :
    AlternativeSelectionStatusContext TestAlternative TestRegime where
  proposedAt := fun alternative regime =>
    (regime = .declared /\
      (alternative = .first \/ alternative = .second)) \/
      (regime = .control /\ alternative = .second)
  alternativesDistinctAt := fun left right regime =>
    left ≠ right /\ regime = .declared
  uniquelySelectedAt := fun alternative regime =>
    (alternative = .first /\ regime = .declared) \/
      (alternative = .second /\ regime = .control)

theorem alternative_selection_distinguishes_proposals_selection_and_regimes :
    firstAlternativeSelected.proposedAt .first .declared /\
      firstAlternativeSelected.proposedAt .second .declared /\
      Not (firstAlternativeSelected.proposedAt .first .control) /\
      firstAlternativeSelected.proposedAt .second .control /\
      firstAlternativeSelected.uniquelySelectedAt .first .declared /\
      Not (firstAlternativeSelected.uniquelySelectedAt
        .second .declared) /\
      firstAlternativeSelected.alternativesDistinctAt
        .first .second .declared /\
      Not (firstAlternativeSelected.alternativesDistinctAt
        .first .second .control) := by
  simp [firstAlternativeSelected]

theorem two_proposals_do_not_imply_open_alternatives :
    firstAlternativeSelected.proposedAt .first .declared /\
      firstAlternativeSelected.proposedAt .second .declared /\
        Not (firstAlternativeSelected.OpenAlternativePairAt
          .first .second .declared) := by
  refine
    ⟨alternative_selection_distinguishes_proposals_selection_and_regimes.1,
      alternative_selection_distinguishes_proposals_selection_and_regimes.2.1,
      ?_⟩
  intro openPair
  exact
    openPair.2.2.2.1
      alternative_selection_distinguishes_proposals_selection_and_regimes.2.2.2.2.1

end Countermodels

end PhysicsLogic.Philosophy.EpistemicStatus
