import PhysicsLogic.PaperLogic.Claim
import PhysicsLogic.PaperLogic.Support
import PhysicsLogic.PaperLogic.Framework
import PhysicsLogic.PaperLogic.Paradigm
import PhysicsLogic.PaperLogic.Bridge
import PhysicsLogic.PaperLogic.Conflict

/-!
# Paper Coverage

Coverage records say which parts of a source are represented and which remain
omitted or awaiting review.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

structure SectionCoverage where
  locator : SourceLocator
  representedClaims : List ClaimId := []
  representedSupports : List SupportId := []
  omittedMaterial : List String := []
  maturity : Maturity
  notes : String := ""
deriving Repr

structure PaperCoverage where
  paper : PaperId
  maturity : Maturity
  sections : List SectionCoverage := []
  claims : List ClaimId := []
  supports : List SupportId := []
  frameworks : List FrameworkId := []
  paradigms : List ParadigmId := []
  bridges : List BridgeId := []
  conflicts : List ConflictId := []
  omittedMaterial : List String := []
  notes : String := ""
deriving Repr

def PaperCoverage.hasClaim
    (coverage : PaperCoverage) (claim : ClaimId) : Prop :=
  claim ∈ coverage.claims

def PaperCoverage.hasSupport
    (coverage : PaperCoverage) (support : SupportId) : Prop :=
  support ∈ coverage.supports

def PaperCoverage.usesFramework
    (coverage : PaperCoverage) (framework : FrameworkId) : Prop :=
  framework ∈ coverage.frameworks

def PaperCoverage.usesParadigm
    (coverage : PaperCoverage) (paradigm : ParadigmId) : Prop :=
  paradigm ∈ coverage.paradigms

end PhysicsLogic.PaperLogic
