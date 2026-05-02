import PhysicsLogic.PaperLogic.Claim
import PhysicsLogic.PaperLogic.Support
import Mathlib.Data.Real.Basic

/-!
# Frontier Content Records

Frontier papers often contribute conjectures, worked computations, numerical
bounds, proposed structures, and selection rules before they contribute closed
Lean theorems.  This module gives those forms distinct typed records so they do
not collapse into prose notes or theorem-shaped assumption discharges.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

universe u v

/-- Kind of evidence supporting an unproved or partially proved frontier claim. -/
inductive FrontierEvidenceKind where
  | sourceDerivation
  | consistencyCheck
  | limitingCase
  | workedExample
  | numericalComputation
  | peerReviewedReference
  | benchmarkFormalization
deriving DecidableEq, Repr

/-- A proof-carrying evidence item. The indexed proposition is evidence for a
claim, not necessarily the claim itself. The anchor prevents evidence payloads
from living only as anonymous local propositions. -/
structure EvidenceRecord (statement : Prop) where
  kind : FrontierEvidenceKind
  support : SupportId
  source : Option SourceLocator := none
  statementAnchor : LeanAnchor
  evidence : statement
  notes : String := ""

/-- Heterogeneous package for evidence items with different proved statements. -/
abbrev EvidencePackage := Σ statement : Prop, EvidenceRecord statement

namespace EvidencePackage

def anchor (record : EvidencePackage) : LeanAnchor :=
  record.2.statementAnchor

end EvidencePackage

/-- Status of a conjectural frontier claim. -/
inductive ConjectureStatus where
  | open
  | partiallyDerived
  | provenElsewhere
  | refuted
deriving DecidableEq, Repr

/-- How a formerly conjectural claim is promoted or retired. -/
inductive ConjectureProofMethod where
  | rigorousLeanDerivation
  | importedMathematicalTheorem
  | sourceProofAcceptedAsPhysicsArgument
  | numericalCertificate
deriving DecidableEq, Repr

/-- A conjecture is a typed proposition with evidence, not a theorem. -/
structure Conjecture (P : Prop) where
  header : ClaimHeader
  status : ConjectureStatus
  statementAnchor : LeanAnchor
  supportingEvidence : List EvidencePackage
  evidence_nonempty : supportingEvidence ≠ []
  notes : String := ""

/-- Promotion path from a conjecture to a theorem/proof-carrying claim. -/
structure ConjecturePromotion {P : Prop} (conjecture : Conjecture P) where
  proofMethod : ConjectureProofMethod
  proofAnchor : LeanAnchor
  proof : P
  promotedClaim : FormalClaim P
  sameClaimId : promotedClaim.header.id = conjecture.header.id

/-- How a conjecture is retired after a proof of its negation. -/
inductive ConjectureRefutationMethod where
  | rigorousLeanCounterexample
  | importedCounterexample
  | sourceRefutationAcceptedAsPhysicsArgument
  | numericalCounterexample
deriving DecidableEq, Repr

/-- Refutation path for a conjecture. This is separate from promotion because
a refuted conjecture carries a proof of `¬ P`, not a proof of `P`. -/
structure ConjectureRefutation {P : Prop} (conjecture : Conjecture P) where
  refutationMethod : ConjectureRefutationMethod
  refutationAnchor : LeanAnchor
  refutation : ¬ P
  retiredClaim : FormalClaim (¬ P)
  sameClaimId : retiredClaim.header.id = conjecture.header.id

/-- An evaluator-backed computation procedure. The evaluator is the typed
computation surface; method support records the source or implementation
justification for using it. -/
structure ComputationProcedure (InputT : Type u) (OutputT : Type v) where
  evaluator : InputT -> OutputT
  methodSupport : SupportId
  source : Option SourceLocator := none
  notes : String := ""

/-- A computed example whose output is tied to an evaluator rather than to an
unconstrained validity relation supplied by the record. -/
structure ComputedExample (InputT : Type u) (OutputT : Type v) where
  procedure : ComputationProcedure InputT OutputT
  input : InputT
  output : OutputT
  output_eq_evaluator : output = procedure.evaluator input
  crossChecks : List EvidencePackage := []
  notes : String := ""

/-- A real-valued numerical bound together with proved bracketing inequalities. -/
structure NumericalBound where
  quantityName : String
  quantity : ℝ
  lower : ℝ
  upper : ℝ
  lower_le_quantity : lower ≤ quantity
  quantity_le_upper : quantity ≤ upper
  methodSupport : SupportId
  source : Option SourceLocator := none
  notes : String := ""

/-- A proved inequality record.  This lets frontier bounds be composed as
mathematical objects rather than archived as prose. -/
structure Inequality (α : Type u) [LE α] where
  lhs : α
  rhs : α
  proof : lhs ≤ rhs
  support : SupportId
  source : Option SourceLocator := none
  notes : String := ""

/-- Verdict assigned by a selection rule to a process. -/
inductive SelectionVerdict where
  | allowed
  | forbidden
  | undecided
deriving DecidableEq, Repr

/-- Selection rule: processes are classified into allowed, forbidden, or
undecided cases. Contradictory allowed/forbidden predicates are impossible
because both notions are derived from one verdict. -/
structure SelectionRule (ProcessT : Type u) where
  verdict : ProcessT -> SelectionVerdict
  support : SupportId
  source : Option SourceLocator := none
  notes : String := ""

namespace SelectionRule

structure Allowed {ProcessT : Type u} (rule : SelectionRule ProcessT)
    (process : ProcessT) : Prop where
  verdict_allowed : rule.verdict process = SelectionVerdict.allowed

structure Forbidden {ProcessT : Type u} (rule : SelectionRule ProcessT)
    (process : ProcessT) : Prop where
  verdict_forbidden : rule.verdict process = SelectionVerdict.forbidden

theorem forbidden_not_allowed
    {ProcessT : Type u} (rule : SelectionRule ProcessT) (process : ProcessT) :
    rule.Forbidden process -> ¬ rule.Allowed process := by
  intro h_forbidden h_allowed
  have h_contra : SelectionVerdict.forbidden = SelectionVerdict.allowed := by
    calc
      SelectionVerdict.forbidden = rule.verdict process := h_forbidden.verdict_forbidden.symm
      _ = SelectionVerdict.allowed := h_allowed.verdict_allowed
  cases h_contra

end SelectionRule

/-- A proposed new physical structure backed by an actual Lean carrier and
definition anchor. The carrier, not a free predicate field, is where the
formal laws of the proposal live. -/
structure ProposedStructure (Carrier : Type u) where
  id : String
  definitionAnchor : LeanAnchor
  witness : Carrier
  frameworks : List FrameworkId
  paradigms : List ParadigmId
  supports : List SupportId
  supports_nonempty : supports ≠ []
  notes : String := ""

/-- Registration bundle for a newly introduced concept.  It links the concept
to a definition, framework/paradigm context, support records, and at least one
claim that uses it. -/
structure NewConceptRegistration where
  concept : ConceptId
  definitionSupport : SupportId
  definitionAnchor : LeanAnchor
  frameworks : List FrameworkId
  paradigms : List ParadigmId
  firstClaims : List ClaimId
  firstClaims_nonempty : firstClaims ≠ []
  notes : String := ""

end PhysicsLogic.PaperLogic
