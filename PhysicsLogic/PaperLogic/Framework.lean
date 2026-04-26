import PhysicsLogic.PaperLogic.Basic
import PhysicsLogic.PaperLogic.Levels
import PhysicsLogic.PaperLogic.Source
import PhysicsLogic.PaperLogic.Support

/-!
# Source-Audited Framework Metadata

These records support benchmark/source tracing. They do not define the primary
technical-framework architecture. New framework definitions should be organized
under the paradigm-first `PhysicsLogic.Philosophy` spine and the relevant domain
module.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

structure FrameworkObject where
  name : HumanName
  role : FrameworkObjectRole
  semantics : String
  equivalenceRelations : List EquivalenceRelationKind := []
  caveats : List String := []
deriving Repr

structure FrameworkContext where
  id : FrameworkId
  name : HumanName
  levelProfile : LevelProfile
  source : Option SourceLocator := none
  objects : List FrameworkObject := []
  invariances : List InvarianceKind := []
  conventions : List SupportId := []
  supports : List SupportId := []
  validityRegime : List ValidityRegimeKind := []
  notes : String := ""
deriving Repr

structure FrameworkInstance where
  context : FrameworkContext
  source : Option SourceLocator := none
  objects : List FrameworkObject := []
  supports : List SupportId := []
  notes : String := ""
deriving Repr

def FrameworkContext.hasSupport
    (context : FrameworkContext) (support : SupportId) : Prop :=
  support ∈ context.supports

end PhysicsLogic.PaperLogic
