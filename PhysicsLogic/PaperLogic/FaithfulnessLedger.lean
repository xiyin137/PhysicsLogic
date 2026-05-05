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

/-- Queryable status for whether a paper benchmark can be reconstructed from
Lean objects without relying on external memory of the source paper. -/
inductive ReaderReconstructionStatus where
  | passes
  | partiallyReconstructible
  | fails
deriving DecidableEq, Repr

/-- Role played by one entry of a typed paper-reconstruction ledger. -/
inductive PaperArgumentStepKind where
  | setup
  | definition
  | hypothesis
  | derivation
  | theorem
  | bridge
  | obstruction
  | corollary
  | gap
deriving DecidableEq, Repr

/-- Dependency-aware reconstruction step for a paper argument.

Each entry names the Lean declaration carrying the step, records what kind of
paper move it represents, lists earlier declarations it depends on, and exposes
the claims, support records, and gap captures it produces or closes. -/
structure PaperArgumentStep where
  step : Lean.Name
  kind : PaperArgumentStepKind
  dependsOn : List Lean.Name := []
  produces : List Lean.Name := []
  supports : List SupportId := []
  closes : List PaperGapCapture := []
deriving DecidableEq, Repr

/-- Whether a paper-reconstruction item is proved content or an accepted
boundary.

This classification is deliberately separate from `PaperArgumentStepKind`.
Argument-step kinds describe the role a declaration plays in the paper's
logical shape; content-boundary kinds describe whether the underlying physics
or mathematics is actually derived in Lean or supplied by the paper interface. -/
inductive PaperContentBoundaryKind where
  | derivedInLean
  | suppliedParameter
  | sourceBoundary
  | physicsAssumption
  | externalMathematics
  | argumentShape
deriving DecidableEq, Repr

/-- Reader-facing content classification for a declaration named by a paper
benchmark.

`item` names the declaration being classified.  Dependencies and supports
record why the classification is legitimate; captures point at the explicit
assumption, source claim, or theorem boundary that keeps non-derived content
visible. -/
structure PaperContentBoundary where
  item : Lean.Name
  kind : PaperContentBoundaryKind
  dependsOn : List Lean.Name := []
  supports : List SupportId := []
  captures : List PaperGapCapture := []
deriving DecidableEq, Repr

/-- Reader-reconstruction audit record for a paper benchmark. -/
structure ReaderReconstructionTest where
  paper : PaperId
  benchmark : Lean.Name
  status : ReaderReconstructionStatus
  /-- Lean declarations that let a reader recover the paper's argument chain
      without relying on docstrings or external memory of the source. -/
  argumentChain : List Lean.Name := []
  /-- Typed dependency-aware ledger carrying the reconstruction argument. -/
  argumentLedger : List PaperArgumentStep := []
  /-- Distinguished theorem that states the paper benchmark's main conclusion,
      with the paper argument exposed by its hypotheses and proof steps. -/
  mainConclusionTheorem : Option Lean.Name := none
  /-- Theorem declarations whose proof terms compose the reconstruction steps,
      rather than merely listing source anchors or support metadata. -/
  derivationTheorems : List Lean.Name := []
  /-- Content-boundary ledger distinguishing derived paper content from
      supplied parameters, source boundaries, physics assumptions, external
      mathematics, and argument-shape-only compositions. -/
  contentBoundaries : List PaperContentBoundary
  /-- Theorem-bearing declarations available to support the reconstruction
      benchmark; metadata-only declarations should not be counted here. -/
  theoremInventory : List Lean.Name := []
  blockingGaps : List Lean.Name
  /-- Typed captures for unresolved reader-reconstruction blockers.  Raw
      assumptions are allowed here because these are still open gaps, unlike
      the gap closures in `argumentLedger`. -/
  blockingGapCaptures : List PaperGapCapture := []
  requiredLedgers : List Lean.Name
deriving Repr

end PhysicsLogic.PaperLogic
