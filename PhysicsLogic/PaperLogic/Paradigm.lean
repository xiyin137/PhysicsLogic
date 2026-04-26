import PhysicsLogic.PaperLogic.Basic
import PhysicsLogic.PaperLogic.Levels
import PhysicsLogic.PaperLogic.Source
import PhysicsLogic.PaperLogic.Support

/-!
# Source-Audited Paradigm Metadata

These records are legacy source/benchmark metadata. They should not be used as
the primary paradigm architecture for new physics definitions. Use
`PhysicsLogic.Philosophy.Paradigm` for the paradigm-first library spine.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

inductive ParadigmAxis where
  | measurement
  | observable
  | locality
  | realism
  | naturalness
  | effectiveDescription
  | emergence
  | gaugeRedundancy
  | typicality
  | explanation
  | sourceDefined
  | other
deriving DecidableEq, Repr

structure ParadigmCommitment where
  id : ParadigmId
  name : HumanName
  axis : ParadigmAxis
  summary : String
  source : Option SourceLocator := none
  supports : List SupportId := []
  caveats : List String := []
deriving Repr

structure ParadigmContext where
  id : ParadigmId
  name : HumanName
  levelProfile : LevelProfile
  commitments : List ParadigmCommitment := []
  supports : List SupportId := []
  notes : String := ""
deriving Repr

def ParadigmContext.hasCommitment
    (context : ParadigmContext) (commitment : ParadigmId) : Prop :=
  ∃ c, c ∈ context.commitments ∧ c.id = commitment

end PhysicsLogic.PaperLogic
