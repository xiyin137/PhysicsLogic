import PhysicsLogic.QFT.Frameworks
import Mathlib.Data.Complex.Basic

/-!
# Perturbative Derivative-Expansion EFT

This module models the EFT sense relevant to the Standard Model viewed as a
low-energy theory: a symmetry-constrained operator basis organized by
derivative/order counting and used with a truncation and matching prescription.
It is intentionally distinct from Wilsonian effective actions derived by
nonperturbative coarse graining.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.EFT

open PhysicsLogic.PaperLogic
open PhysicsLogic.QFT

universe u v w x

/-- Operator data for a derivative-expansion EFT. -/
structure DerivativeExpansionOperator (FieldConfiguration : Type u) where
  id : String
  functional : FieldConfiguration -> ℂ
  derivativeOrder : Nat
  powerCountingOrder : Nat
  massDimension : ScalingDimension
  /-- Evidence type certifying that this operator is allowed by the EFT symmetry
  selection rule. Operators without such evidence should not inhabit the basis. -/
  SymmetryCertificate : Type
  /-- Selected evidence that the operator satisfies the symmetry selection rule. -/
  symmetryCertificate : SymmetryCertificate
  symmetryCertificateSupport : SupportId
  support : SupportId

/-- A perturbative derivative-expansion EFT: cutoff/validity scale, operator
basis, truncation, matching, and perturbative expansion data. -/
structure PerturbativeDerivativeEFT (FieldConfiguration : Type u) where
  OperatorBasis : Type v
  operator : OperatorBasis -> DerivativeExpansionOperator FieldConfiguration
  coefficient : OperatorBasis -> Type w
  coefficientValue : (op : OperatorBasis) -> coefficient op
  cutoffScale : Energy
  cutoffScale_pos : cutoffScale > 0
  validityRegime : ValidityRegimeKind
  validity_is_perturbative_or_lowEnergy :
    validityRegime = ValidityRegimeKind.perturbative ∨
    validityRegime = ValidityRegimeKind.lowEnergy ∨
    validityRegime = ValidityRegimeKind.effective
  truncationOrder : Nat
  MatchingDatum : Type x
  selectedMatchingDatum : MatchingDatum
  /-- Residual of the matching condition for an operator at a datum. -/
  matchingResidual : MatchingDatum -> OperatorBasis -> ℝ
  matchingResidual_vanishes_for_included :
    ∀ op,
      (operator op).powerCountingOrder ≤ truncationOrder ->
        (operator op).SymmetryCertificate ->
          matchingResidual selectedMatchingDatum op = 0
  ExpansionParameter : Type x
  expansionValue : ExpansionParameter -> ℝ
  selectedExpansionParameter : ExpansionParameter
  expansionParameter_in_perturbative_domain :
    0 ≤ expansionValue selectedExpansionParameter ∧
      expansionValue selectedExpansionParameter < 1
  expansionSupport : SupportId

structure PerturbativeDerivativeEFT.IncludedAtTruncationWitness
    {FieldConfiguration : Type u}
    (eft : PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration)
    (op : eft.OperatorBasis) (order : Nat) where
  /-- The operator lies within the selected derivative/power-counting order. -/
  within_truncation : (eft.operator op).powerCountingOrder ≤ order
  /-- The operator carries a symmetry-admissibility certificate. -/
  symmetry_certificate : (eft.operator op).SymmetryCertificate

/-- Derived predicate view: an operator is included at a truncation when it has
both a power-counting bound and a typed symmetry-admissibility certificate. -/
abbrev PerturbativeDerivativeEFT.includedAtTruncation
    {FieldConfiguration : Type u}
    (eft : PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration)
    (op : eft.OperatorBasis) (order : Nat) :=
  Nonempty (PerturbativeDerivativeEFT.IncludedAtTruncationWitness eft op order)

def PerturbativeDerivativeEFT.definitionMode
    {FieldConfiguration : Type u}
    (_eft : PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration) :
    QFTDefinitionMode :=
  QFTDefinitionMode.perturbativeDerivativeEFT

theorem PerturbativeDerivativeEFT.included_operator_symmetryCertificate
    {FieldConfiguration : Type u}
    (eft : PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration)
    {op : eft.OperatorBasis}
    (h : eft.includedAtTruncation op eft.truncationOrder) :
    Nonempty (eft.operator op).SymmetryCertificate := by
  rcases h with ⟨witness⟩
  exact ⟨witness.symmetry_certificate⟩

theorem PerturbativeDerivativeEFT.included_operator_within_truncation
    {FieldConfiguration : Type u}
    (eft : PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration)
    {op : eft.OperatorBasis}
    (h : eft.includedAtTruncation op eft.truncationOrder) :
    (eft.operator op).powerCountingOrder ≤ eft.truncationOrder := by
  rcases h with ⟨witness⟩
  exact witness.within_truncation

theorem PerturbativeDerivativeEFT.matchingResidual_vanishes
    {FieldConfiguration : Type u}
    (eft : PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration)
    {op : eft.OperatorBasis}
    (h : eft.includedAtTruncation op eft.truncationOrder) :
    eft.matchingResidual eft.selectedMatchingDatum op = 0 := by
  rcases h with ⟨witness⟩
  exact eft.matchingResidual_vanishes_for_included op witness.within_truncation
    witness.symmetry_certificate

/-- Forget a derivative-expansion EFT to the public QFT-framework
classification.  The EFT's operators serve as observables and field
configurations as the states/configurations on which inserted functionals are
evaluated. -/
def PerturbativeDerivativeEFT.toQFTFramework
    {FieldConfiguration : Type u}
    (eft : PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration)
    (id : FrameworkId) : QFTFramework where
  id := id
  definitionMode := eft.definitionMode
  uvStatus := UVCompletionStatus.perturbativeDerivativeExpansionOnly
  Theory := PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration
  theory := eft
  Observable := eft.OperatorBasis
  State := FieldConfiguration
  PredictionValue := ℂ
  prediction := fun op configuration => (eft.operator op).functional configuration
  validityRegime := eft.validityRegime
  definitionCertificate :=
    { definedTheory := eft
      definedTheory_eq := rfl
      kind :=
        QFTDefinitionEvidenceKind.perturbativeDerivativeExpansion
          eft.validityRegime
      support := eft.expansionSupport }
  definitionCertificate_agrees :=
    QFTDefinitionCertificateStatusAgreement.perturbativeDerivativeExpansion
      eft.validityRegime
  modeAgreement := QFTFrameworkModeAgreement.perturbativeDerivativeExpansion
  validityAgreement :=
    QFTFrameworkValidityAgreement.of_derivativeEFT_validity
      eft.validity_is_perturbative_or_lowEnergy
  support := eft.expansionSupport

/-- Canonical philosophy-layer view of a perturbative derivative-expansion EFT.
The canonical id records the framework role, not a claim that this object is
the full Standard Model. -/
def PerturbativeDerivativeEFT.toTheoryView
    {FieldConfiguration : Type u}
    (eft : PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration) :
    PhysicsLogic.Philosophy.TheoryView where
  id := mkCanonicalFrameworkId .qftRenormalized
  Theory := PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration
  theory := eft
  ValidTheory :=
    { candidate :
        PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration //
      candidate.definitionMode = QFTDefinitionMode.perturbativeDerivativeEFT ∧
      candidate.validityRegime = eft.validityRegime ∧
      candidate.truncationOrder = eft.truncationOrder }
  validTheory := fun candidate => candidate.1
  selectedValidTheory := ⟨eft, ⟨rfl, rfl, rfl⟩⟩
  selected_eq := rfl
  notes := ""

instance {FieldConfiguration : Type u} :
    PhysicsLogic.Philosophy.FrameworkToTheory
      (PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration) where
  toTheoryView := PerturbativeDerivativeEFT.toTheoryView

/-- A matching bridge from a UV-complete local QFT to a perturbative
derivative-expansion EFT.  This is the EFT relation relevant to the Standard
Model when higher-dimensional operators are organized by power counting. -/
structure UVToDerivativeEFTMatching
    (UVTheory : Type u) (FieldConfiguration : Type v) where
  uvTheory : UVCompleteLocalQFT.{u, v, w, x} UVTheory
  eft : PerturbativeDerivativeEFT.{v, w, x, u} FieldConfiguration
  matchedOperator : uvTheory.LocalObservable -> eft.OperatorBasis
  matchedOperator_included :
    ∀ obs, eft.includedAtTruncation (matchedOperator obs) eft.truncationOrder
  selectedScale : Energy
  selectedScale_below_cutoff : selectedScale < eft.cutoffScale
  /-- Residual of the matched UV/EFT prediction comparison for a configuration. -/
  predictionResidual : uvTheory.LocalObservable -> FieldConfiguration -> ℝ
  predictionResidual_vanishes :
    ∀ obs cfg, predictionResidual obs cfg = 0
  support : SupportId

end PhysicsLogic.QFT.EFT
