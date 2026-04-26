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
  symmetryAllowed : Prop
  support : SupportId
  notes : String := ""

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
  includedAtTruncation : OperatorBasis -> Nat -> Prop
  included_implies_powerCounting_le :
    ∀ op,
      includedAtTruncation op truncationOrder ->
        (operator op).powerCountingOrder ≤ truncationOrder
  included_implies_symmetryAllowed :
    ∀ op,
      includedAtTruncation op truncationOrder ->
        (operator op).symmetryAllowed
  MatchingDatum : Type x
  selectedMatchingDatum : MatchingDatum
  matchingCondition : MatchingDatum -> OperatorBasis -> Prop
  matchingCondition_holds_for_included :
    ∀ op,
      includedAtTruncation op truncationOrder ->
        matchingCondition selectedMatchingDatum op
  perturbativeExpansionParameter : Type x
  perturbativeExpansion : perturbativeExpansionParameter -> Prop
  expansionSupport : SupportId
  notes : String := ""

def PerturbativeDerivativeEFT.definitionMode
    {FieldConfiguration : Type u}
    (_eft : PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration) :
    QFTDefinitionMode :=
  QFTDefinitionMode.perturbativeDerivativeEFT

theorem PerturbativeDerivativeEFT.mode_eq_perturbativeDerivativeEFT
    {FieldConfiguration : Type u}
    (eft : PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration) :
    eft.definitionMode = QFTDefinitionMode.perturbativeDerivativeEFT :=
  rfl

theorem PerturbativeDerivativeEFT.included_operator_symmetryAllowed
    {FieldConfiguration : Type u}
    (eft : PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration)
    {op : eft.OperatorBasis}
    (h : eft.includedAtTruncation op eft.truncationOrder) :
    (eft.operator op).symmetryAllowed :=
  eft.included_implies_symmetryAllowed op h

theorem PerturbativeDerivativeEFT.included_operator_within_truncation
    {FieldConfiguration : Type u}
    (eft : PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration)
    {op : eft.OperatorBasis}
    (h : eft.includedAtTruncation op eft.truncationOrder) :
    (eft.operator op).powerCountingOrder ≤ eft.truncationOrder :=
  eft.included_implies_powerCounting_le op h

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
  nonperturbativeDefinition := fun _theory => False
  nonperturbativeDefinition_holds := by
    intro hstatus
    cases hstatus
  perturbativeDefinition := fun theory =>
    theory.definitionMode = QFTDefinitionMode.perturbativeDerivativeEFT
  perturbativeDefinition_holds := by
    intro _hstatus
    rfl
  modeAgreement := QFTFrameworkModeAgreement.perturbativeDerivativeExpansion
  validityAgreement :=
    QFTFrameworkValidityAgreement.of_derivativeEFT_validity
      eft.validity_is_perturbative_or_lowEnergy
  support := eft.expansionSupport
  notes := eft.notes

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
  validity := fun candidate =>
    candidate.definitionMode = QFTDefinitionMode.perturbativeDerivativeEFT ∧
      candidate.validityRegime = eft.validityRegime ∧
      candidate.truncationOrder = eft.truncationOrder
  validity_holds := ⟨rfl, rfl, rfl⟩
  notes := eft.notes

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
  matchedObservable : uvTheory.LocalObservable -> eft.OperatorBasis -> Prop
  matchingScaleBelowCutoff : Energy -> Prop
  selectedScale : Energy
  selectedScale_valid : matchingScaleBelowCutoff selectedScale
  predictionAgreement :
    ∀ obs op,
      matchedObservable obs op ->
        eft.includedAtTruncation op eft.truncationOrder ->
          Prop
  predictionAgreement_holds :
    ∀ obs op (hmatch : matchedObservable obs op)
      (hincluded : eft.includedAtTruncation op eft.truncationOrder),
        predictionAgreement obs op hmatch hincluded
  support : SupportId
  notes : String := ""

end PhysicsLogic.QFT.EFT
