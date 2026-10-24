import PhysicsLogic.Paradigm.ComputationalEvidence

/-!
# Deprecated Computational-Evidence Physical and Transfer Extensions

This executable historical module preserves the former generic physical-
establishment and cross-regime transfer contracts. No independent active
paper pair used either contract. The active computational-evidence core now
contains only model-scoped support, validation scope, and the separately
earned mathematical-certification extension.
-/

set_option autoImplicit false

namespace PhysicsLogic.Deprecated.ComputationalEvidencePhysicalAndTransferExtensions

open PhysicsLogic.Paradigm.ComputationalEvidence

universe uModel uRun uResult uClaim uCheck uRegime

structure PhysicalEstablishmentContext
    (Model : Type uModel) (Run : Type uRun) (Result : Type uResult)
    (Claim : Type uClaim) (Check : Type uCheck) (Regime : Type uRegime) where
  evidence : ComputationalEvidenceContext Model Run Result Claim Check Regime
  claimPhysicallyEstablishedAt : Claim -> Regime -> Prop

variable
  {Model : Type uModel} {Run : Type uRun} {Result : Type uResult}
  {Claim : Type uClaim} {Check : Type uCheck} {Regime : Type uRegime}

def PhysicalEstablishmentContext.PhysicallyEstablishedComputationalClaimAt
    (context : PhysicalEstablishmentContext
      Model Run Result Claim Check Regime)
    (selected : Check -> Prop) (run : Run) (model : Model)
    (result : Result) (claim : Claim) (regime : Regime) : Prop :=
  context.evidence.ScopedComputationalEvidenceAt
      selected run model result claim regime /\
    context.claimPhysicallyEstablishedAt claim regime

def SupportTransferBridgeAt
    (context : ComputationalEvidenceContext
      Model Run Result Claim Check Regime)
    (result : Result) (claim : Claim) (run : Run) (model : Model)
    (source target : Regime) : Prop :=
  context.resultSupportsClaimAt result claim run model source ->
    context.resultSupportsClaimAt result claim run model target

theorem scoped_evidence_with_physical_bridge_is_physically_established
    (context : PhysicalEstablishmentContext
      Model Run Result Claim Check Regime)
    (selected : Check -> Prop) (run : Run) (model : Model)
    (result : Result) (claim : Claim) (regime : Regime)
    (evidence : context.evidence.ScopedComputationalEvidenceAt
      selected run model result claim regime)
    (physical : context.claimPhysicallyEstablishedAt claim regime) :
    context.PhysicallyEstablishedComputationalClaimAt
      selected run model result claim regime :=
  ⟨evidence, physical⟩

theorem scoped_evidence_and_transfer_bridge_yield_target_support
    (context : ComputationalEvidenceContext
      Model Run Result Claim Check Regime)
    (selected : Check -> Prop) (run : Run) (model : Model)
    (result : Result) (claim : Claim) (source target : Regime)
    (evidence : context.ScopedComputationalEvidenceAt
      selected run model result claim source)
    (bridge : SupportTransferBridgeAt
      context result claim run model source target) :
    context.resultSupportsClaimAt result claim run model target :=
  bridge evidence.2.2.2.2.2

namespace Countermodels

inductive TestRegime where
  | source
  | target
deriving DecidableEq

def evidence :
    ComputationalEvidenceContext Unit Unit Unit Unit Unit TestRegime where
  modelScopedAt := fun _ regime => regime = .source
  runRepresentsModelAt := fun _ _ regime => regime = .source
  runExecutedAt := fun _ _ regime => regime = .source
  resultProducedAt := fun _ _ _ regime => regime = .source
  checkRelevantAt := fun _ _ _ _ _ regime => regime = .source
  checkPassedAt := fun _ _ _ _ _ regime => regime = .source
  resultSupportsClaimAt := fun _ _ _ _ regime => regime = .source

def physical :
    PhysicalEstablishmentContext Unit Unit Unit Unit Unit TestRegime where
  evidence := evidence
  claimPhysicallyEstablishedAt := fun _ _ => False

def selected (_ : Unit) : Prop := True

theorem scopedEvidence :
    evidence.ScopedComputationalEvidenceAt
      selected () () () () .source :=
  ⟨rfl, rfl, rfl, rfl, ⟨⟨⟨(), trivial⟩, fun _ _ => rfl⟩,
    fun _ _ => rfl⟩, rfl⟩

theorem scoped_computational_evidence_does_not_supply_physical_establishment :
    evidence.ScopedComputationalEvidenceAt selected () () () () .source /\
      ¬physical.PhysicallyEstablishedComputationalClaimAt
        selected () () () () .source := by
  refine ⟨scopedEvidence, ?_⟩
  intro established
  exact established.2

theorem scoped_computational_evidence_does_not_transfer_regimes :
    evidence.ScopedComputationalEvidenceAt selected () () () () .source /\
      ¬evidence.resultSupportsClaimAt () () () () .target /\
      ¬SupportTransferBridgeAt evidence () () () () .source .target := by
  refine ⟨scopedEvidence, ?_, ?_⟩
  · intro support
    cases support
  · intro bridge
    have target := bridge rfl
    cases target

end Countermodels

end PhysicsLogic.Deprecated.ComputationalEvidencePhysicalAndTransferExtensions
