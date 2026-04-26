import PhysicsLogic.PaperLogic.Framework
import PhysicsLogic.PaperLogic.Paradigm
import PhysicsLogic.PaperLogic.Dependency

/-!
# Framework Bridges

Bridge records make explicit when a paper moves between frameworks, regulators,
limits, interpretations, or languages. A bridge should record what is preserved
and what caveats or losses are present.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

structure TransportedObject where
  name : HumanName
  sourceDescription : String
  targetDescription : String
  preservedStructure : List String := []
  lostStructure : List String := []
  notes : String := ""
deriving Repr

structure BridgeHeader where
  id : BridgeId
  sourceFrameworks : List FrameworkId
  targetFrameworks : List FrameworkId
  paradigms : List ParadigmId := []
  source : Option SourceLocator := none
  transportedObjects : List TransportedObject := []
  supports : List SupportId := []
  validityConditions : List SupportId := []
  caveats : List String := []
  summary : String
  notes : String := ""
deriving Repr

structure BridgeClaim (P : Prop) where
  header : BridgeHeader
  dependencies : DependencyGraph
  statementAnchor : LeanAnchor
deriving Repr

structure BridgeCaveat where
  bridge : BridgeId
  source : Option SourceLocator := none
  summary : String
  affectedClaims : List ClaimId := []
  notes : String := ""
deriving Repr

end PhysicsLogic.PaperLogic
