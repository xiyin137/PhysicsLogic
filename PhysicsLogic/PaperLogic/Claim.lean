import PhysicsLogic.PaperLogic.Basic
import PhysicsLogic.PaperLogic.Levels
import PhysicsLogic.PaperLogic.Source
import PhysicsLogic.PaperLogic.Support
import PhysicsLogic.PaperLogic.Framework
import PhysicsLogic.PaperLogic.Paradigm
import PhysicsLogic.Philosophy.Basic

/-!
# Paper Claims

Claims pair a Lean proposition with source, framework, paradigm, support, and
maturity metadata. A claim may faithfully represent a paper even when the
mathematical theorem is imported, assumed, or intentionally left as paper-test
debt.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

inductive ClaimRole where
  | definition
  | hypothesis
  | lemma
  | mainTheorem
  | corollary
  | noGo
  | bridge
  | interpretation
  | example
  | conventionFix
deriving DecidableEq, Repr

inductive ClaimStatus where
  | sourceLocated
  | normalized
  | formalized
  | tested
  | sourceReviewed
deriving DecidableEq, Repr

inductive FaithfulnessStatus where
  | verbatim
  | normalized
  | weakened
  | strengthened
  | interpretive
  | needsSourceReview
deriving DecidableEq, Repr

inductive ClaimJustificationKind where
  | substantiveDerivation
  | importedTheorem
  | assumptionDischarge
  | argumentMapAnchor
  | sourceEvidenceOnly
deriving DecidableEq, Repr

structure ClaimHeader where
  id : ClaimId
  paper : PaperId
  source : SourceLocator
  role : ClaimRole
  status : ClaimStatus
  faithfulness : FaithfulnessStatus
  levels : List FormalizationLevel := []
  frameworks : List FrameworkId := []
  paradigms : List ParadigmId := []
  supports : List SupportId := []
  dependencies : List ClaimId := []
  summary : String
  notes : String := ""
deriving Repr

structure FormalClaim (P : Prop) where
  header : ClaimHeader
  statementAnchor : LeanAnchor
  justification : ClaimJustificationKind := ClaimJustificationKind.argumentMapAnchor
deriving Repr

def FormalClaim.IsSubstantiveDerivation {P : Prop} (claim : FormalClaim P) :
    Prop :=
  claim.justification = ClaimJustificationKind.substantiveDerivation

def FormalClaim.IsAssumptionDischarge {P : Prop} (claim : FormalClaim P) :
    Prop :=
  claim.justification = ClaimJustificationKind.assumptionDischarge

inductive EvidenceKind where
  | sourceText
  | leanStatement
  | importedTheorem
  | externalReview
deriving DecidableEq, Repr

structure ClaimEvidence where
  claim : ClaimId
  kind : EvidenceKind
  source : Option SourceLocator := none
  referenceName : Option Lean.Name := none
  summary : String
  notes : String := ""
deriving Repr

inductive MisconceptionCategory where
  | falseProposition
  | categoryError
  | incompleteSlogan
deriving DecidableEq, Repr

/-- Formal anchor for a misconception record. The prose fields preserve the
physicists' slogan, while this payload records where the formal correction
lives. Category-error and incomplete-slogan corrections usually live in typed
structures; false-proposition entries may additionally carry Lean propositions
for the mistaken statement and corrected statement. -/
inductive MisconceptionFormalization where
  | falseProposition
      (wrongProposition : Prop)
      (correctionProposition : Prop)
      (formalAnchor : LeanAnchor)
  | typeLevelCorrection (formalAnchor : LeanAnchor)
  | dependencyCorrection (formalAnchor : LeanAnchor)

def MisconceptionFormalization.anchor : MisconceptionFormalization -> LeanAnchor
  | .falseProposition _ _ anchor => anchor
  | .typeLevelCorrection anchor => anchor
  | .dependencyCorrection anchor => anchor

def MisconceptionFormalization.category :
    MisconceptionFormalization -> MisconceptionCategory
  | .falseProposition .. => MisconceptionCategory.falseProposition
  | .typeLevelCorrection _ => MisconceptionCategory.categoryError
  | .dependencyCorrection _ => MisconceptionCategory.incompleteSlogan

structure MisconceptionRecord where
  id : String
  correctedClaim : ClaimId
  misconception : String
  correction : String
  formalization : MisconceptionFormalization
  mistakenOntologicalStatuses : List PhysicsLogic.Philosophy.OntologicalStatus := []
  correctedOntologicalStatuses : List PhysicsLogic.Philosophy.OntologicalStatus := []
  affectedFrameworks : List FrameworkId := []
  affectedParadigms : List ParadigmId := []
  support : List SupportId := []
  notes : String := ""

def MisconceptionRecord.category (record : MisconceptionRecord) :
    MisconceptionCategory :=
  record.formalization.category

def MisconceptionRecord.formalAnchor (record : MisconceptionRecord) :
    LeanAnchor :=
  record.formalization.anchor

def MisconceptionRecord.CorrectedClaimAudited
    (record : MisconceptionRecord) : Prop :=
  record.correctedClaim.IsAudited

def MisconceptionRecord.FormalAnchorNamed
    (record : MisconceptionRecord) : Prop :=
  record.formalAnchor.name ≠ Lean.Name.anonymous

theorem MisconceptionRecord.formalAnchor_named
    (record : MisconceptionRecord) : record.FormalAnchorNamed :=
  record.formalAnchor.nonanonymous

def paperClaim
    (id : ClaimId) (source : SourceLocator) (role : ClaimRole)
    (status : ClaimStatus) (faithfulness : FaithfulnessStatus)
    (summary : String) (P : Prop) (statementAnchor : LeanAnchor) : FormalClaim P :=
  { header :=
      { id := id
        paper := source.paper
        source := source
        role := role
        status := status
        faithfulness := faithfulness
        summary := summary }
    statementAnchor := statementAnchor }

def ClaimHeader.hasSupport (claim : ClaimHeader) (support : SupportId) : Prop :=
  support ∈ claim.supports

def ClaimHeader.usesFramework (claim : ClaimHeader) (framework : FrameworkId) : Prop :=
  framework ∈ claim.frameworks

def ClaimHeader.usesParadigm (claim : ClaimHeader) (paradigm : ParadigmId) : Prop :=
  paradigm ∈ claim.paradigms

def ClaimHeader.dependsOn (claim : ClaimHeader) (dependency : ClaimId) : Prop :=
  dependency ∈ claim.dependencies

end PhysicsLogic.PaperLogic
