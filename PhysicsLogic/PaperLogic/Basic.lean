import Lean
import Std
import PhysicsLogic.Philosophy.Basic

/-!
# Source/Benchmark Metadata Basics

Legacy note: this namespace is still called `PaperLogic`, but it is not the
architecture layer of PhysicsLogic. It supplies source IDs, benchmark coverage
metadata, and provenance identifiers for paper test files. The paradigm-first
architecture lives in `PhysicsLogic.Philosophy`.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

/-- Canonical concept identifiers are owned by the Philosophy spine. -/
abbrev CanonicalConceptId := PhysicsLogic.Philosophy.CanonicalConceptId

/-- Canonical framework identifiers are owned by the Philosophy spine. -/
abbrev CanonicalFrameworkId := PhysicsLogic.Philosophy.CanonicalFrameworkId

/-- Canonical paradigm identifiers are owned by the Philosophy spine. -/
abbrev CanonicalParadigmId := PhysicsLogic.Philosophy.CanonicalParadigmId

/-- Canonical bridge identifiers are owned by the Philosophy spine. -/
abbrev CanonicalBridgeId := PhysicsLogic.Philosophy.CanonicalBridgeId

/-- Canonical claim identifiers are owned by the Philosophy spine. -/
abbrev CanonicalClaimId := PhysicsLogic.Philosophy.CanonicalClaimId

/-- Canonical argument identifiers are owned by the Philosophy spine. -/
abbrev CanonicalArgumentId := PhysicsLogic.Philosophy.CanonicalArgumentId

/-- Canonical premise identifiers are owned by the Philosophy spine. -/
abbrev CanonicalPremiseId := PhysicsLogic.Philosophy.CanonicalPremiseId

/-- PaperLogic claim IDs are the same IDs used by the Philosophy spine. -/
abbrev ClaimId := PhysicsLogic.Philosophy.ClaimId

/-- PaperLogic concept IDs are the same IDs used by the Philosophy spine. -/
abbrev ConceptId := PhysicsLogic.Philosophy.ConceptId

/-- PaperLogic framework IDs are the same IDs used by the Philosophy spine. -/
abbrev FrameworkId := PhysicsLogic.Philosophy.FrameworkId

/-- PaperLogic paradigm IDs are the same IDs used by the Philosophy spine. -/
abbrev ParadigmId := PhysicsLogic.Philosophy.ParadigmId

/-- PaperLogic bridge IDs are the same IDs used by the Philosophy spine. -/
abbrev BridgeId := PhysicsLogic.Philosophy.BridgeId

/-- PaperLogic argument IDs are the same IDs used by the Philosophy spine. -/
abbrev ArgumentId := PhysicsLogic.Philosophy.ArgumentId

/-- PaperLogic premise IDs are the same IDs used by the Philosophy spine. -/
abbrev PremiseId := PhysicsLogic.Philosophy.PremiseId

/-- Shared human-readable names come from the Philosophy spine. -/
abbrev HumanName := PhysicsLogic.Philosophy.HumanName

structure PaperId where
  value : String
deriving DecidableEq, Repr, Inhabited

structure SupportId where
  value : String
deriving DecidableEq, Repr, Inhabited

structure ConflictId where
  value : String
deriving DecidableEq, Repr, Inhabited

/-- A Lean declaration anchor used by paper/provenance metadata.

The `nonanonymous` proof prevents silent placeholder anchors. For cases where
the current file can import the declaration, `#check_physics_anchor Foo.Bar`
adds an environment-level check that the referenced declaration is present. -/
structure LeanAnchor where
  name : Lean.Name
  nonanonymous : name ≠ Lean.Name.anonymous
deriving DecidableEq, Repr

def mkLeanAnchor (name : Lean.Name) (nonanonymous : name ≠ Lean.Name.anonymous) :
    LeanAnchor where
  name := name
  nonanonymous := nonanonymous

def LeanAnchor.ResolvesIn (anchor : LeanAnchor) (env : Lean.Environment) : Prop :=
  env.contains anchor.name = true

open Lean Elab Command in
syntax (name := checkPhysicsAnchorCmd) "#check_physics_anchor " ident : command

open Lean Elab Command in
@[command_elab checkPhysicsAnchorCmd]
def elabCheckPhysicsAnchorCmd : CommandElab := fun stx => do
  let name := stx[1].getId
  let env ← getEnv
  unless env.contains name do
    throwError "Lean anchor {name} does not resolve in the current environment"

def mkPaperId (s : String) : PaperId := { value := s }
/-- Legacy open-string claim id constructor. Prefer `mkCanonicalClaimId` or
`mkAdhocClaimId`. -/
def mkClaimId (s : String) : ClaimId := PhysicsLogic.Philosophy.mkClaimId s
def mkSupportId (s : String) : SupportId := { value := s }
/-- Legacy open-string framework id constructor. Prefer
`mkCanonicalFrameworkId` or `mkAdhocFrameworkId`. -/
def mkFrameworkId (s : String) : FrameworkId := PhysicsLogic.Philosophy.mkFrameworkId s
/-- Legacy open-string paradigm id constructor. Prefer
`mkCanonicalParadigmId` or `mkAdhocParadigmId`. -/
def mkParadigmId (s : String) : ParadigmId := PhysicsLogic.Philosophy.mkParadigmId s
/-- Legacy open-string bridge id constructor. Prefer `mkCanonicalBridgeId` or
`mkAdhocBridgeId`. -/
def mkBridgeId (s : String) : BridgeId := PhysicsLogic.Philosophy.mkBridgeId s
def mkConflictId (s : String) : ConflictId := { value := s }

def mkCanonicalFrameworkId (id : CanonicalFrameworkId) : FrameworkId :=
  PhysicsLogic.Philosophy.mkCanonicalFrameworkId id

def mkCanonicalConceptId (id : CanonicalConceptId) : ConceptId :=
  PhysicsLogic.Philosophy.mkCanonicalConceptId id

def mkCanonicalParadigmId (id : CanonicalParadigmId) : ParadigmId :=
  PhysicsLogic.Philosophy.mkCanonicalParadigmId id

def mkCanonicalBridgeId (id : CanonicalBridgeId) : BridgeId :=
  PhysicsLogic.Philosophy.mkCanonicalBridgeId id

def mkCanonicalClaimId (id : CanonicalClaimId) : ClaimId :=
  PhysicsLogic.Philosophy.mkCanonicalClaimId id

def mkCanonicalArgumentId (id : CanonicalArgumentId) : ArgumentId :=
  PhysicsLogic.Philosophy.mkCanonicalArgumentId id

def mkCanonicalPremiseId (id : CanonicalPremiseId) : PremiseId :=
  PhysicsLogic.Philosophy.mkCanonicalPremiseId id

def mkAdhocFrameworkId (s rationale sourceTag : String) : FrameworkId :=
  PhysicsLogic.Philosophy.mkAdhocFrameworkId s rationale sourceTag

def mkAdhocConceptId (s rationale sourceTag : String) : ConceptId :=
  PhysicsLogic.Philosophy.mkAdhocConceptId s rationale sourceTag

def mkAdhocParadigmId (s rationale sourceTag : String) : ParadigmId :=
  PhysicsLogic.Philosophy.mkAdhocParadigmId s rationale sourceTag

def mkAdhocBridgeId (s rationale sourceTag : String) : BridgeId :=
  PhysicsLogic.Philosophy.mkAdhocBridgeId s rationale sourceTag

def mkAdhocClaimId (s rationale sourceTag : String) : ClaimId :=
  PhysicsLogic.Philosophy.mkAdhocClaimId s rationale sourceTag

def mkAdhocArgumentId (s rationale sourceTag : String) : ArgumentId :=
  PhysicsLogic.Philosophy.mkAdhocArgumentId s rationale sourceTag

def mkAdhocPremiseId (s rationale sourceTag : String) : PremiseId :=
  PhysicsLogic.Philosophy.mkAdhocPremiseId s rationale sourceTag

def FrameworkId.isCanonical (id : FrameworkId) : Prop :=
  id.canonical.isSome

def ConceptId.isCanonical (id : ConceptId) : Prop :=
  id.canonical.isSome

def ParadigmId.isCanonical (id : ParadigmId) : Prop :=
  id.canonical.isSome

def BridgeId.isCanonical (id : BridgeId) : Prop :=
  id.canonical.isSome

def ClaimId.isCanonical (id : ClaimId) : Prop :=
  id.canonical.isSome

def ArgumentId.isCanonical (id : ArgumentId) : Prop :=
  id.canonical.isSome

def PremiseId.isCanonical (id : PremiseId) : Prop :=
  id.canonical.isSome

def FrameworkId.isAudited (id : FrameworkId) : Prop :=
  id.IsAudited

def ConceptId.isAudited (id : ConceptId) : Prop :=
  id.IsAudited

def ParadigmId.isAudited (id : ParadigmId) : Prop :=
  id.IsAudited

def BridgeId.isAudited (id : BridgeId) : Prop :=
  id.IsAudited

def ClaimId.isAudited (id : ClaimId) : Prop :=
  id.IsAudited

def ArgumentId.isAudited (id : ArgumentId) : Prop :=
  id.IsAudited

def PremiseId.isAudited (id : PremiseId) : Prop :=
  id.IsAudited

def FrameworkId.isLegacyString (id : FrameworkId) : Prop :=
  id.IsLegacyString

def ConceptId.isLegacyString (id : ConceptId) : Prop :=
  id.IsLegacyString

def ParadigmId.isLegacyString (id : ParadigmId) : Prop :=
  id.IsLegacyString

def BridgeId.isLegacyString (id : BridgeId) : Prop :=
  id.IsLegacyString

def ClaimId.isLegacyString (id : ClaimId) : Prop :=
  id.IsLegacyString

def ArgumentId.isLegacyString (id : ArgumentId) : Prop :=
  id.IsLegacyString

def PremiseId.isLegacyString (id : PremiseId) : Prop :=
  id.IsLegacyString

inductive Maturity where
  | scratch
  | exampleSketch
  | representationTest
  | sourceInventoried
  | partialFormalMap
  | frameworkComplete
  | logicComplete
  | sourceReviewed
deriving DecidableEq, Repr

def Maturity.rank : Maturity -> Nat
  | .scratch => 0
  | .exampleSketch => 1
  | .representationTest => 2
  | .sourceInventoried => 3
  | .partialFormalMap => 4
  | .frameworkComplete => 5
  | .logicComplete => 6
  | .sourceReviewed => 7

def Maturity.le (a b : Maturity) : Prop :=
  a.rank <= b.rank

def Maturity.requiresClaimDependencies (m : Maturity) : Prop :=
  Maturity.le .partialFormalMap m

inductive LibraryLane where
  | metadata
  | mathSupport
  | physicalObjects
  | technicalFramework
  | bridge
  | paperTest
  | documentation
deriving DecidableEq, Repr

inductive ModuleMaturity where
  | sketch
  | interfaceCandidate
  | paperTested
  | hardened
  | sourceAudited
deriving DecidableEq, Repr

inductive ProofContentLevel where
  | metadataOnly
  | assumptionWrapper
  | structuralConstraint
  | importedTheorem
  | substantiveProof
deriving DecidableEq, Repr

def ProofContentLevel.rank : ProofContentLevel -> Nat
  | .metadataOnly => 0
  | .assumptionWrapper => 1
  | .structuralConstraint => 2
  | .importedTheorem => 3
  | .substantiveProof => 4

structure PositiveRigorGate where
  moduleName : Lean.Name
  minimumLevel : ProofContentLevel
  requiresConcreteInstance : Prop
  requiresMathDebtAudit : Prop
  requiredSubstantiveTheorems : Nat
  notes : String

def PositiveRigorGate.SatisfiedBy
    (gate : PositiveRigorGate)
    (highestProofLevel : ProofContentLevel)
    (concreteInstances substantiveTheorems : Nat)
    (mathDebtAudited : Prop) : Prop :=
  gate.minimumLevel.rank ≤ highestProofLevel.rank ∧
  (gate.requiresConcreteInstance -> concreteInstances > 0) ∧
  (gate.requiresMathDebtAudit -> mathDebtAudited) ∧
  gate.requiredSubstantiveTheorems ≤ substantiveTheorems

inductive FrameworkObjectRole where
  | stateSpace
  | operator
  | observable
  | fieldConfiguration
  | actionFunctional
  | measure
  | symmetryGroup
  | gaugeData
  | boundaryCondition
  | regulator
  | parameter
  | other
deriving DecidableEq, Repr

inductive EquivalenceRelationKind where
  | gaugeEquivalence
  | diffeomorphism
  | reparameterization
  | unitaryEquivalence
  | fieldRedefinition
  | schemeChange
  | duality
  | quotientByConjugation
  | projection
  | other
deriving DecidableEq, Repr

inductive InvarianceKind where
  | gauge
  | diffeomorphism
  | lorentz
  | poincare
  | euclidean
  | translation
  | rotation
  | conformal
  | supersymmetry
  | brst
  | globalInternal
  | other
deriving DecidableEq, Repr

inductive ValidityRegimeKind where
  | exact
  | perturbative
  | semiclassical
  | effective
  | regularized
  | finiteModel
  | finiteVolume
  | continuumLimit
  | lowEnergy
  | highEnergy
  | thermal
  | paperMetadata
  | sourceSpecified
  | other
deriving DecidableEq, Repr

/-- Classification for prose notes found during paper formalization audits.

The point is not to keep important physics in strings. A note may remain
ordinary commentary only when it carries no independent source status,
assumption, framework commitment, validation restriction, or derivational
content. Anything else should be paired with a typed Lean replacement and then
migrated into the library surface.
-/
inductive NoteSemanticClass where
  | commentaryOnly
  | sourceStatus
  | hiddenAssumption
  | conjectureStatus
  | frameworkCommitment
  | validationScope
  | derivationStatus
deriving DecidableEq, Repr

namespace NoteSemanticClass

/-- Non-commentary notes carry formal content and therefore require a typed replacement. -/
def RequiresTypedReplacement : NoteSemanticClass → Prop
  | .commentaryOnly => False
  | _ => True

end NoteSemanticClass

/-- Audit record for prose notes whose semantic status has been reviewed.

`typedReplacement` names the declaration that now carries the formal content of
a non-commentary note. The `SemanticallyClosed` predicate below is the local
gate used by audit scripts and review notes: commentary-only entries are
allowed to remain prose; all other classes should point at a Lean declaration.
-/
structure NotesAuditRecord where
  target : Lean.Name
  classification : NoteSemanticClass
  typedReplacement : Option Lean.Name := none
  reviewedBy : String := ""
  reviewedOn : String := ""
deriving Repr

namespace NotesAuditRecord

/-- The record has a named declaration carrying the audited content. -/
def HasTypedReplacement (record : NotesAuditRecord) : Prop :=
  record.typedReplacement ≠ none

/-- A prose-note audit is closed once substantive content has a typed Lean home. -/
def SemanticallyClosed (record : NotesAuditRecord) : Prop :=
  ¬ record.classification.RequiresTypedReplacement ∨ record.HasTypedReplacement

/-- Constructor for notes that are genuinely prose-only. -/
def commentary (target : Lean.Name) (reviewedBy reviewedOn : String := "") : NotesAuditRecord where
  target := target
  classification := .commentaryOnly
  reviewedBy := reviewedBy
  reviewedOn := reviewedOn

/-- Constructor for substantive notes after their content has been migrated to Lean. -/
def withTypedReplacement
    (target replacement : Lean.Name)
    (classification : NoteSemanticClass)
    (reviewedBy reviewedOn : String := "") : NotesAuditRecord where
  target := target
  classification := classification
  typedReplacement := some replacement
  reviewedBy := reviewedBy
  reviewedOn := reviewedOn

theorem commentary_semanticallyClosed
    (target : Lean.Name) (reviewedBy reviewedOn : String := "") :
    (commentary target reviewedBy reviewedOn).SemanticallyClosed := by
  simp [SemanticallyClosed, commentary, NoteSemanticClass.RequiresTypedReplacement]

theorem withTypedReplacement_semanticallyClosed
    (target replacement : Lean.Name)
    (classification : NoteSemanticClass)
    (reviewedBy reviewedOn : String := "") :
    (withTypedReplacement target replacement classification reviewedBy reviewedOn).SemanticallyClosed := by
  simp [SemanticallyClosed, HasTypedReplacement, withTypedReplacement]

end NotesAuditRecord

/-- A notes-audit entry whose semantic-closure obligation is carried in the type. -/
structure ClosedNotesAuditRecord where
  record : NotesAuditRecord
  semanticallyClosed : record.SemanticallyClosed
deriving Repr

namespace ClosedNotesAuditRecord

/-- Closed audit entry for prose-only commentary. -/
def commentary (target : Lean.Name) (reviewedBy reviewedOn : String := "") :
    ClosedNotesAuditRecord :=
  { record := NotesAuditRecord.commentary target reviewedBy reviewedOn
    semanticallyClosed :=
      NotesAuditRecord.commentary_semanticallyClosed target reviewedBy reviewedOn }

/-- Closed audit entry for substantive notes after typed migration. -/
def withTypedReplacement
    (target replacement : Lean.Name)
    (classification : NoteSemanticClass)
    (reviewedBy reviewedOn : String := "") : ClosedNotesAuditRecord :=
  { record :=
      NotesAuditRecord.withTypedReplacement
        target replacement classification reviewedBy reviewedOn
    semanticallyClosed :=
      NotesAuditRecord.withTypedReplacement_semanticallyClosed
        target replacement classification reviewedBy reviewedOn }

end ClosedNotesAuditRecord

structure ModuleContract where
  moduleName : Lean.Name
  lane : LibraryLane
  maturity : ModuleMaturity
  allowedImports : List Lean.Name
  exportedConcepts : List String
  forbiddenPatterns : List String
  requiredPaperTests : List PaperId
  notes : String
deriving Repr

structure DefinitionAccuracyReview where
  targetName : Lean.Name
  lane : LibraryLane
  objectSemantics : String
  technicalFrameworks : List FrameworkId
  paradigmCommitments : List ParadigmId
  equivalenceRelations : List EquivalenceRelationKind
  conventions : List SupportId
  validityRegime : List ValidityRegimeKind
  sourceOrLiteratureSupport : List SupportId
  knownCaveats : List String
  reviewerNotes : String := ""
deriving Repr

end PhysicsLogic.PaperLogic
