import PhysicsLogic.Assumptions

/-!
# Faithfulness Ledgers

Paper benchmarks may eventually migrate into reusable library theorems.  A
faithfulness ledger records the source hypotheses, unresolved gaps,
misconception anchors, and sibling theorem relationship that must stay visible
when that migration happens.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

/-- How a paper gap is represented on the Lean side.

Assumption ids are the stable strings in `PhysicsLogic.AssumptionId`.  Source
claims are represented by their support id, since `SourceClaim` itself is
proof-carrying and proposition-indexed.  Theorem boundaries name local Lean
declarations that package or close a source step. -/
inductive PaperGapCapture where
  | assumption : String -> PaperGapCapture
  | sourceClaim : SupportId -> PaperGapCapture
  | theoremBoundary : Lean.Name -> PaperGapCapture
deriving DecidableEq, Repr

/-- A paper hypothesis and the Lean parameter or structure field that carries
it in an absorbed theorem signature. -/
structure PaperHypothesis where
  description : String
  leanParameter : Lean.Name
  paperLocation : String
  support : Option SupportId := none
deriving Repr

/-- A paper step not proved by the absorbed theorem itself. -/
structure PaperGap where
  description : String
  capturedAs : PaperGapCapture
  paperLocation : String
  closedBy : Option Lean.Name := none
deriving Repr

/-- How a sibling theorem relates to an absorbed paper theorem. -/
inductive SiblingKind where
  | gapClosure
  | strengthening
  | generalization
  | corollary
deriving DecidableEq, Repr

/-- A theorem that strengthens, specializes, or closes a gap for an absorbed
paper theorem without changing the absorbed theorem's exact source-faithful
statement. -/
structure LibrarySibling where
  theoremName : Lean.Name
  kind : SiblingKind
  closesGap : Option PaperGapCapture := none
  strengthens : Option String := none
deriving Repr

/-- Ledger tying a reusable library theorem back to the paper result it
absorbs. -/
structure FaithfulnessLedger where
  libraryTheorem : Lean.Name
  source : PaperId
  paperLocation : String
  paperHypotheses : List PaperHypothesis
  paperGaps : List PaperGap
  associatedMisconceptions : List Lean.Name
  siblings : List LibrarySibling
deriving Repr

namespace FaithfulnessLedger

def HasHypothesis (ledger : FaithfulnessLedger) (parameter : Lean.Name) : Prop :=
  parameter ∈ ledger.paperHypotheses.map PaperHypothesis.leanParameter

def HasGapCapture (ledger : FaithfulnessLedger) (capture : PaperGapCapture) : Prop :=
  capture ∈ ledger.paperGaps.map PaperGap.capturedAs

def HasMisconception (ledger : FaithfulnessLedger) (misconception : Lean.Name) : Prop :=
  misconception ∈ ledger.associatedMisconceptions

def HasSibling (ledger : FaithfulnessLedger) (theoremName : Lean.Name) : Prop :=
  theoremName ∈ ledger.siblings.map LibrarySibling.theoremName

def SiblingClosesListedGap
    (ledger : FaithfulnessLedger) (theoremName : Lean.Name) (capture : PaperGapCapture) :
    Prop :=
  ledger.HasGapCapture capture ∧
    ∃ sibling ∈ ledger.siblings,
      sibling.theoremName = theoremName ∧ sibling.closesGap = some capture

theorem sibling_gap_is_listed
    {ledger : FaithfulnessLedger} {theoremName : Lean.Name} {capture : PaperGapCapture}
    (h : ledger.SiblingClosesListedGap theoremName capture) :
    ledger.HasGapCapture capture :=
  h.1

end FaithfulnessLedger

/-- Queryable status for whether a paper benchmark can be reconstructed from
Lean objects without relying on external memory of the source paper. -/
inductive ReaderReconstructionStatus where
  | passes
  | partiallyReconstructible
  | fails
deriving DecidableEq, Repr

/-- Reader-reconstruction audit record for a paper benchmark. -/
structure ReaderReconstructionTest where
  paper : PaperId
  benchmark : Lean.Name
  status : ReaderReconstructionStatus
  blockingGaps : List Lean.Name
  requiredLedgers : List Lean.Name
deriving Repr

namespace ReaderReconstructionTest

def RequiresLedger (test : ReaderReconstructionTest) (ledger : Lean.Name) : Prop :=
  ledger ∈ test.requiredLedgers

def HasBlockingGap (test : ReaderReconstructionTest) (gap : Lean.Name) : Prop :=
  gap ∈ test.blockingGaps

def IsPassing (test : ReaderReconstructionTest) : Prop :=
  test.status = ReaderReconstructionStatus.passes

def IsPartial (test : ReaderReconstructionTest) : Prop :=
  test.status = ReaderReconstructionStatus.partiallyReconstructible

def IsFailing (test : ReaderReconstructionTest) : Prop :=
  test.status = ReaderReconstructionStatus.fails

end ReaderReconstructionTest

end PhysicsLogic.PaperLogic
