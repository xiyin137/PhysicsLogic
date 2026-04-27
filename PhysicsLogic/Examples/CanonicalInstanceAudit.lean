import PhysicsLogic.PaperLogic.Basic

/-!
# Canonical Instance Audits

Reusable scope records for validation examples.

The project uses small executable examples before full canonical physics
benchmarks are ready.  This file makes the scope of those examples machine
readable: what the example actually validates, what canonical capabilities are
still missing, and whether the example is only an interface smoke test, a
partial validation, or a full canonical validation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples

open PhysicsLogic.PaperLogic

universe u v

/-- Maturity level of a concrete validation example. -/
inductive InstanceValidationMaturity where
  | interfaceSmoke
  | partialValidation
  | canonicalValidation
deriving DecidableEq, Repr

/-- Machine-readable audit record for examples that are meant to validate
physics interfaces.

`ValidatedCapability` names the positive capabilities exercised by the example.
`MissingCanonicalCapability` names capabilities that a real canonical benchmark
would still need.  Partial examples must list missing canonical capabilities;
canonical examples must list none. -/
structure CanonicalInstanceAudit
    (ValidatedCapability : Type u) (MissingCanonicalCapability : Type v) where
  exampleId : String
  maturity : InstanceValidationMaturity
  validatedCapabilities : List ValidatedCapability
  missingCanonicalCapabilities : List MissingCanonicalCapability
  validated_nonempty : validatedCapabilities ≠ []
  noncanonical_has_missing :
    maturity ≠ InstanceValidationMaturity.canonicalValidation ->
      missingCanonicalCapabilities ≠ []
  canonical_has_no_missing :
    maturity = InstanceValidationMaturity.canonicalValidation ->
      missingCanonicalCapabilities = []
  support : SupportId

namespace CanonicalInstanceAudit

/-- Predicate that a concrete audit validates a named capability. -/
def Validates {ValidatedCapability : Type u} {MissingCanonicalCapability : Type v}
    (audit : CanonicalInstanceAudit ValidatedCapability MissingCanonicalCapability)
    (capability : ValidatedCapability) : Prop :=
  capability ∈ audit.validatedCapabilities

/-- Predicate that a concrete audit records a missing canonical capability. -/
def MissingCanonical
    {ValidatedCapability : Type u} {MissingCanonicalCapability : Type v}
    (audit : CanonicalInstanceAudit ValidatedCapability MissingCanonicalCapability)
    (capability : MissingCanonicalCapability) : Prop :=
  capability ∈ audit.missingCanonicalCapabilities

theorem missing_empty_of_canonical
    {ValidatedCapability : Type u} {MissingCanonicalCapability : Type v}
    (audit : CanonicalInstanceAudit ValidatedCapability MissingCanonicalCapability)
    (h : audit.maturity = InstanceValidationMaturity.canonicalValidation) :
    audit.missingCanonicalCapabilities = [] :=
  audit.canonical_has_no_missing h

theorem missing_nonempty_of_noncanonical
    {ValidatedCapability : Type u} {MissingCanonicalCapability : Type v}
    (audit : CanonicalInstanceAudit ValidatedCapability MissingCanonicalCapability)
    (h : audit.maturity ≠ InstanceValidationMaturity.canonicalValidation) :
    audit.missingCanonicalCapabilities ≠ [] :=
  audit.noncanonical_has_missing h

end CanonicalInstanceAudit

end PhysicsLogic.Examples
