import PhysicsLogic.PaperLogic.Basic
import PhysicsLogic.PaperLogic.Source

/-!
# Support Records

Supports are source-auditable records for paper premises, imported literature,
mathematical support, and bridge obligations.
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

end PhysicsLogic.PaperLogic
