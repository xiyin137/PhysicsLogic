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

/-- A proof-carrying evidence item.  The proposition is evidence for a claim,
not necessarily the claim itself. -/
structure EvidenceRecord where
  kind : FrontierEvidenceKind
  support : SupportId
  source : Option SourceLocator := none
  statement : Prop
  evidence : statement
  notes : String := ""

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
  | refutation
deriving DecidableEq, Repr

/-- A conjecture is a typed proposition with evidence, not a theorem. -/
structure Conjecture (P : Prop) where
  header : ClaimHeader
  status : ConjectureStatus
  supportingEvidence : List EvidenceRecord
  evidence_nonempty : supportingEvidence ≠ []
  statementAnchor : Option Lean.Name := none
  notes : String := ""

/-- Promotion path from a conjecture to a theorem/proof-carrying claim. -/
structure ConjecturePromotion {P : Prop} (conjecture : Conjecture P) where
  replacedConjecture : Conjecture P
  replacedConjecture_eq : replacedConjecture = conjecture
  proofMethod : ConjectureProofMethod
  proofAnchor : LeanAnchor
  proof : P
  promotedClaim : FormalClaim P
  sameClaimId : promotedClaim.header.id = replacedConjecture.header.id

/-- A computed example with a machine-checkable validity predicate. -/
structure ComputedExample (InputT : Type u) (OutputT : Type v) where
  input : InputT
  output : OutputT
  validOutput : InputT → OutputT → Prop
  output_valid : validOutput input output
  methodSupport : SupportId
  source : Option SourceLocator := none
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

/-- Selection rule: a class of processes is excluded by a typed obstruction. -/
structure SelectionRule (ProcessT : Type u) where
  allowed : ProcessT → Prop
  forbidden : ProcessT → Prop
  exclusion : ∀ process, forbidden process → ¬ allowed process
  support : SupportId
  source : Option SourceLocator := none
  notes : String := ""

/-- A proposed new physical structure together with enough typed data to
distinguish it from a name-only catalog entry. -/
structure ProposedStructure where
  id : String
  Carrier : Type u
  definingProperty : Carrier → Prop
  witness : Carrier
  witness_satisfies : definingProperty witness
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
  frameworks : List FrameworkId
  paradigms : List ParadigmId
  firstClaims : List ClaimId
  firstClaims_nonempty : firstClaims ≠ []
  replacementTarget : Option Lean.Name := none
  notes : String := ""

namespace NumericalBound

theorem lower_le_upper (bound : NumericalBound) : bound.lower ≤ bound.upper :=
  bound.lower_le_quantity.trans bound.quantity_le_upper

end NumericalBound

namespace SelectionRule

theorem not_allowed_of_forbidden {ProcessT : Type u} (rule : SelectionRule ProcessT)
    {process : ProcessT} (h : rule.forbidden process) : ¬ rule.allowed process :=
  rule.exclusion process h

end SelectionRule

end PhysicsLogic.PaperLogic
