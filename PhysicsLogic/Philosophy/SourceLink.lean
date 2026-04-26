import PhysicsLogic.Philosophy.Protocol
import PhysicsLogic.PaperLogic

/-!
# Source Links For The Philosophy Spine

`PhysicsLogic.Philosophy` is the architecture spine. `PaperLogic` is retained
as source/provenance metadata. This module states the intended relationship:
paper metadata links to, but does not replace, paradigm-first formalization
stacks.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy

def ParadigmId.toPaperLogic (id : ParadigmId) :
    PhysicsLogic.PaperLogic.ParadigmId :=
  id

def ParadigmId.ofPaperLogic (id : PhysicsLogic.PaperLogic.ParadigmId) :
    ParadigmId :=
  id

def FrameworkId.toPaperLogic (id : FrameworkId) :
    PhysicsLogic.PaperLogic.FrameworkId :=
  id

def FrameworkId.ofPaperLogic (id : PhysicsLogic.PaperLogic.FrameworkId) :
    FrameworkId :=
  id

def ClaimId.toPaperLogic (id : ClaimId) :
    PhysicsLogic.PaperLogic.ClaimId :=
  id

def ClaimId.ofPaperLogic (id : PhysicsLogic.PaperLogic.ClaimId) :
    ClaimId :=
  id

def BridgeId.toPaperLogic (id : BridgeId) :
    PhysicsLogic.PaperLogic.BridgeId :=
  id

def BridgeId.ofPaperLogic (id : PhysicsLogic.PaperLogic.BridgeId) :
    BridgeId :=
  id

structure ParadigmSourceLink where
  philosophyParadigm : ParadigmId
  paperParadigm : PhysicsLogic.PaperLogic.ParadigmId
  supports : List PhysicsLogic.PaperLogic.SupportId
  notes : String := ""
deriving Repr

structure FrameworkSourceLink where
  philosophyFramework : FrameworkId
  paperFramework : PhysicsLogic.PaperLogic.FrameworkId
  supports : List PhysicsLogic.PaperLogic.SupportId
  notes : String := ""
deriving Repr

structure ClaimSourceLink where
  philosophyClaim : ClaimId
  paperClaim : PhysicsLogic.PaperLogic.ClaimId
  source : PhysicsLogic.PaperLogic.SourceLocator
  supports : List PhysicsLogic.PaperLogic.SupportId
  notes : String := ""
deriving Repr

/-- A source-linked stack is the migration target for paper benchmarks: the
paper keeps provenance metadata, while the actual architecture is the
`FormalizationStack`. -/
structure SourceLinkedFormalizationStack where
  stack : FormalizationStack
  paper : PhysicsLogic.PaperLogic.PaperRecord
  paradigmLink : ParadigmSourceLink
  paradigmLinkTargetsStack : paradigmLink.philosophyParadigm = stack.paradigm.id
  frameworkLinks : List FrameworkSourceLink
  nonemptyFrameworkLinks : frameworkLinks ≠ []
  frameworkLinksTargetStack :
    ∀ link, link ∈ frameworkLinks -> link.philosophyFramework = stack.framework.id
  claimLinks : List ClaimSourceLink
  nonemptyClaimLinks : claimLinks ≠ []
  claimLinksTargetStack :
    ∀ link, link ∈ claimLinks -> stack.HasClaim link.philosophyClaim
  notes : String := ""

end PhysicsLogic.Philosophy
