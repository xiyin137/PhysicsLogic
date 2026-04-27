import PhysicsLogic.Assumptions

/-!
# String-Theory Source Claims

String-theory files contain many source-facing packages imported from standard
textbook or paper calculations.  This module gives those imports a typed
provenance boundary: a package can be discharged only from a `SourceClaim`
whose support id and statement are aligned with the package being used.
-/

set_option autoImplicit false

namespace PhysicsLogic.StringTheory

/-- A source-attributed string-theory input.

The string `id` is the corresponding `AssumptionId.*` key.  The wrapped
`SourceClaim` must carry the matching support id and a statement equivalent to
the proposition being discharged. -/
structure StringSourceClaim (id : String) (P : Prop) where
  claim : SourceClaim
  support_eq : claim.id = PaperLogic.mkSupportId id
  statement_iff : claim.statement ↔ P

namespace StringSourceClaim

/-- Discharge a string-theory source claim into its formal statement. -/
theorem discharge {id : String} {P : Prop}
    (h : StringSourceClaim id P) : P :=
  h.statement_iff.mp h.claim.evidence

/-- The wrapped source claim has the support id named by the string-theory
assumption key. -/
theorem claim_id_eq {id : String} {P : Prop}
    (h : StringSourceClaim id P) :
    h.claim.id = PaperLogic.mkSupportId id :=
  h.support_eq

/-- Build a string-source claim when the source statement is definitionally the
target proposition. -/
def exact (id : String) (claim : SourceClaim)
    (h_id : claim.id = PaperLogic.mkSupportId id)
    {P : Prop} (h_statement : claim.statement = P) :
    StringSourceClaim id P :=
  { claim := claim
    support_eq := h_id
    statement_iff := by
      subst h_statement
      exact Iff.rfl }

/-- Turn a string-source claim into a support header for paper/lane ledgers. -/
def toSupportHeader {id : String} {P : Prop}
    (h : StringSourceClaim id P) (summary : String) :
    PaperLogic.SupportHeader :=
  h.claim.toSupportHeader summary

end StringSourceClaim

end PhysicsLogic.StringTheory
