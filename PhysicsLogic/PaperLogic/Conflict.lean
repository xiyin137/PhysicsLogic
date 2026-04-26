import PhysicsLogic.PaperLogic.Claim
import PhysicsLogic.PaperLogic.Dependency

/-!
# Conflict Records

Conflict records represent no-go arguments, inconsistent assumption families,
and possible escape hatches without forcing the whole paper into one theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

structure EscapeHatch where
  id : String
  target : DependencyEndpoint
  description : String
  source : Option SourceLocator := none
  cost : String := ""
  notes : String := ""
deriving Repr

structure ConflictHeader where
  id : ConflictId
  paper : PaperId
  source : SourceLocator
  target : DependencyEndpoint
  assumptions : List DependencyEndpoint
  summary : String
  notes : String := ""
deriving Repr

inductive MinimalityStatus where
  /-- The source or formalization has not assessed minimality. This is not a
      claim that minimality is unknown in the physics; it is metadata about the
      current record. -/
  | notAssessed
  | minimal
  | knownNonminimal
deriving DecidableEq, Repr

structure InconsistentFamily where
  members : List DependencyEndpoint
  target : DependencyEndpoint
  minimality : MinimalityStatus := MinimalityStatus.notAssessed
  source : Option SourceLocator := none
  notes : String := ""
deriving Repr

structure FormalConflict (P : Prop) where
  header : ConflictHeader
  inconsistent : InconsistentFamily
  escapeHatches : List EscapeHatch := []
  dependencies : DependencyGraph
  statementAnchor : LeanAnchor
deriving Repr

end PhysicsLogic.PaperLogic
