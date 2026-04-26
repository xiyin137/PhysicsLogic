import PhysicsLogic.PaperLogic.Basic
import PhysicsLogic.PaperLogic.Source

/-!
# Support Records

Supports are typed, source-auditable assumptions or premises. `SupportToken`
keeps an assumption id visible in theorem signatures when a paper-level claim
needs that traceability.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

inductive SupportOrigin where
  | sourcePremise
  | technicalFramework
  | philosophicalParadigm
  | convention
  | mathematicalSupport
  | physicsLiterature
  | bridge
  | modelingChoice
deriving DecidableEq, Repr

inductive SupportStatus where
  | active
  | provisional
  | deferred
  | deprecated
  | toReclassify
deriving DecidableEq, Repr

structure SupportHeader where
  id : SupportId
  origin : SupportOrigin
  status : SupportStatus
  source : Option SourceLocator := none
  frameworks : List FrameworkId := []
  paradigms : List ParadigmId := []
  summary : String
  notes : String := ""
deriving Repr

structure SupportToken
    (id : SupportId) (origin : SupportOrigin) (P : Prop) : Prop where
  proof : P

def SupportToken.use {id : SupportId} {origin : SupportOrigin} {P : Prop}
    (h : SupportToken id origin P) : P :=
  h.proof

def SupportHeader.isLevelOne (support : SupportHeader) : Prop :=
  support.origin = SupportOrigin.mathematicalSupport

def SupportHeader.isFrameworkSupport (support : SupportHeader) : Prop :=
  support.origin = SupportOrigin.technicalFramework

def SupportHeader.isParadigmSupport (support : SupportHeader) : Prop :=
  support.origin = SupportOrigin.philosophicalParadigm

end PhysicsLogic.PaperLogic
