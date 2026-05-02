import PhysicsLogic.QFT.FrameworkTaxonomy

/-!
# QFT Framework Status

This module is the public QFT-framework classification API.  It turns the
UV-complete/local QFT versus perturbative derivative-EFT versus Wilsonian
effective-action distinction into a typed interface that downstream physics
modules can import before they state detailed claims.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT

open PhysicsLogic.PaperLogic

universe u v w x

/-- UV/completion status of a QFT-like framework.

The cases deliberately separate:

* rigorous or otherwise nonperturbatively defined local QFTs,
* asymptotically-free sectors such as QCD inside a larger EFT,
* perturbative derivative-expansion EFTs,
* Wilsonian effective actions descended from a microscopic nonperturbative
  theory.
-/
inductive UVCompletionStatus where
  | rigorousUVComplete
  | asymptoticallyFreeUVCompleteSector
  | perturbativeDerivativeExpansionOnly
  | nonperturbativeWilsonianDescendant
deriving DecidableEq, Repr

/-- Statuses whose framework has a nonperturbative definition as part of its
physical meaning. -/
inductive UVCompletionStatus.NonperturbativelyDefined :
    UVCompletionStatus -> Prop where
  | rigorousUVComplete :
      UVCompletionStatus.NonperturbativelyDefined
        UVCompletionStatus.rigorousUVComplete
  | asymptoticallyFreeSector :
      UVCompletionStatus.NonperturbativelyDefined
        UVCompletionStatus.asymptoticallyFreeUVCompleteSector
  | wilsonianDescendant :
      UVCompletionStatus.NonperturbativelyDefined
        UVCompletionStatus.nonperturbativeWilsonianDescendant

/-- Statuses whose defining presentation is perturbative.  An
asymptotically-free sector may have a perturbative UV regime, but perturbation
theory is not its definition, so it is intentionally absent here. -/
structure UVCompletionStatus.PerturbativeByDefinition
    (status : UVCompletionStatus) : Prop where
  status_eq_derivativeExpansionOnly :
    status = UVCompletionStatus.perturbativeDerivativeExpansionOnly

def UVCompletionStatus.PerturbativeByDefinition.derivativeExpansion :
    UVCompletionStatus.PerturbativeByDefinition
      UVCompletionStatus.perturbativeDerivativeExpansionOnly :=
  ⟨rfl⟩

/-- Statuses that have a controlled perturbative regime, even if they are not
perturbatively defined. -/
inductive UVCompletionStatus.HasPerturbativeRegime :
    UVCompletionStatus -> Prop where
  | asymptoticallyFreeSector :
      UVCompletionStatus.HasPerturbativeRegime
        UVCompletionStatus.asymptoticallyFreeUVCompleteSector
  | derivativeExpansion :
      UVCompletionStatus.HasPerturbativeRegime
        UVCompletionStatus.perturbativeDerivativeExpansionOnly

/-- Coherence between the typed definition certificate and public
UV/completion status. -/
inductive QFTDefinitionCertificateStatusAgreement :
    QFTDefinitionEvidenceKind -> UVCompletionStatus -> Prop where
  | rigorousLocal (approach : RigorousLocalQFTApproach) :
      QFTDefinitionCertificateStatusAgreement
        (QFTDefinitionEvidenceKind.rigorousLocal approach)
        UVCompletionStatus.rigorousUVComplete
  | asymptoticallyFreeSector (approach : RigorousLocalQFTApproach) :
      QFTDefinitionCertificateStatusAgreement
        (QFTDefinitionEvidenceKind.asymptoticallyFreeSector approach)
        UVCompletionStatus.asymptoticallyFreeUVCompleteSector
  | perturbativeDerivativeExpansion (regime : ValidityRegimeKind) :
      QFTDefinitionCertificateStatusAgreement
        (QFTDefinitionEvidenceKind.perturbativeDerivativeExpansion regime)
        UVCompletionStatus.perturbativeDerivativeExpansionOnly
  | wilsonianDescendant {realization : RGFlowRealizationKind}
      (hrealization :
        realization = RGFlowRealizationKind.nonperturbativeCoarseGraining ∨
          realization = RGFlowRealizationKind.exactRenormalizationGroup ∨
            realization = RGFlowRealizationKind.latticeContinuumTuning) :
      QFTDefinitionCertificateStatusAgreement
        (QFTDefinitionEvidenceKind.wilsonianDescendant realization)
        UVCompletionStatus.nonperturbativeWilsonianDescendant

/-- A nonperturbatively defined status is not perturbative by definition.
Asymptotic freedom may give a perturbative regime, but it does not make the
sector perturbatively defined. -/
theorem UVCompletionStatus.NonperturbativelyDefined.not_perturbativeByDefinition
    {status : UVCompletionStatus}
    (hstatus : UVCompletionStatus.NonperturbativelyDefined status) :
    ¬ UVCompletionStatus.PerturbativeByDefinition status := by
  intro hpert
  cases hstatus <;> cases hpert.status_eq_derivativeExpansionOnly

/-- Coherence between UV/completion status and the broader QFT definition
mode. -/
inductive QFTFrameworkModeAgreement :
    UVCompletionStatus -> QFTDefinitionMode -> Prop where
  | rigorousUVComplete :
      QFTFrameworkModeAgreement
        UVCompletionStatus.rigorousUVComplete
        QFTDefinitionMode.uvCompleteLocal
  | asymptoticallyFreeSector :
      QFTFrameworkModeAgreement
        UVCompletionStatus.asymptoticallyFreeUVCompleteSector
        QFTDefinitionMode.sectorUVCompleteInsideLargerEFT
  | perturbativeDerivativeExpansion :
      QFTFrameworkModeAgreement
        UVCompletionStatus.perturbativeDerivativeExpansionOnly
        QFTDefinitionMode.perturbativeDerivativeEFT
  | wilsonianDescendant :
      QFTFrameworkModeAgreement
        UVCompletionStatus.nonperturbativeWilsonianDescendant
        QFTDefinitionMode.nonperturbativeWilsonianEffectiveAction

/-- Coherence between UV/completion status and the validity regime exposed to
downstream arguments.  This prevents, for example, accidentally presenting a
derivative-expansion EFT as an exact UV-complete theory. -/
inductive QFTFrameworkValidityAgreement :
    UVCompletionStatus -> ValidityRegimeKind -> Prop where
  | rigorousExact :
      QFTFrameworkValidityAgreement
        UVCompletionStatus.rigorousUVComplete
        ValidityRegimeKind.exact
  | rigorousRegularized :
      QFTFrameworkValidityAgreement
        UVCompletionStatus.rigorousUVComplete
        ValidityRegimeKind.regularized
  | asymptoticallyFreeHighEnergy :
      QFTFrameworkValidityAgreement
        UVCompletionStatus.asymptoticallyFreeUVCompleteSector
        ValidityRegimeKind.highEnergy
  | asymptoticallyFreeContinuumLimit :
      QFTFrameworkValidityAgreement
        UVCompletionStatus.asymptoticallyFreeUVCompleteSector
        ValidityRegimeKind.continuumLimit
  | derivativePerturbative :
      QFTFrameworkValidityAgreement
        UVCompletionStatus.perturbativeDerivativeExpansionOnly
        ValidityRegimeKind.perturbative
  | derivativeLowEnergy :
      QFTFrameworkValidityAgreement
        UVCompletionStatus.perturbativeDerivativeExpansionOnly
        ValidityRegimeKind.lowEnergy
  | derivativeEffective :
      QFTFrameworkValidityAgreement
        UVCompletionStatus.perturbativeDerivativeExpansionOnly
        ValidityRegimeKind.effective
  | wilsonianRegularized :
      QFTFrameworkValidityAgreement
        UVCompletionStatus.nonperturbativeWilsonianDescendant
        ValidityRegimeKind.regularized
  | wilsonianContinuumLimit :
      QFTFrameworkValidityAgreement
        UVCompletionStatus.nonperturbativeWilsonianDescendant
        ValidityRegimeKind.continuumLimit
  | wilsonianEffective :
      QFTFrameworkValidityAgreement
        UVCompletionStatus.nonperturbativeWilsonianDescendant
        ValidityRegimeKind.effective

theorem QFTFrameworkModeAgreement.ne_perturbativeDerivativeEFT
    {status : UVCompletionStatus} {mode : QFTDefinitionMode}
    (agreement : QFTFrameworkModeAgreement status mode)
    (hstatus : UVCompletionStatus.NonperturbativelyDefined status) :
    mode ≠ QFTDefinitionMode.perturbativeDerivativeEFT := by
  intro hmode
  cases agreement
  · cases hmode
  · cases hmode
  · cases hstatus
  · cases hmode

theorem QFTFrameworkModeAgreement.eq_perturbativeDerivativeEFT
    {status : UVCompletionStatus} {mode : QFTDefinitionMode}
    (agreement : QFTFrameworkModeAgreement status mode)
    (hstatus : UVCompletionStatus.PerturbativeByDefinition status) :
    mode = QFTDefinitionMode.perturbativeDerivativeEFT := by
  cases agreement
  · cases hstatus.status_eq_derivativeExpansionOnly
  · cases hstatus.status_eq_derivativeExpansionOnly
  · rfl
  · cases hstatus.status_eq_derivativeExpansionOnly

theorem QFTFrameworkValidityAgreement.of_derivativeEFT_validity
    {regime : ValidityRegimeKind}
    (h :
      regime = ValidityRegimeKind.perturbative ∨
      regime = ValidityRegimeKind.lowEnergy ∨
      regime = ValidityRegimeKind.effective) :
    QFTFrameworkValidityAgreement
      UVCompletionStatus.perturbativeDerivativeExpansionOnly regime := by
  rcases h with h | h | h
  · rw [h]
    exact QFTFrameworkValidityAgreement.derivativePerturbative
  · rw [h]
    exact QFTFrameworkValidityAgreement.derivativeLowEnergy
  · rw [h]
    exact QFTFrameworkValidityAgreement.derivativeEffective

/-- Public framework package for QFT-like theories.  It is intentionally
lighter than a full Wightman/AQFT/path-integral structure: the purpose is to
type the framework's UV/completion status, observables, states, predictions,
and domain of validity before detailed paper claims are imported. -/
structure QFTFramework where
  id : FrameworkId
  definitionMode : QFTDefinitionMode
  uvStatus : UVCompletionStatus
  Theory : Type u
  theory : Theory
  Observable : Type v
  State : Type w
  PredictionValue : Type x
  prediction : Observable -> State -> PredictionValue
  validityRegime : ValidityRegimeKind
  definitionCertificate : QFTDefinitionCertificate Theory theory
  definitionCertificate_agrees :
    QFTDefinitionCertificateStatusAgreement
      definitionCertificate.kind uvStatus
  modeAgreement : QFTFrameworkModeAgreement uvStatus definitionMode
  validityAgreement : QFTFrameworkValidityAgreement uvStatus validityRegime
  support : SupportId

/-- Canonical philosophy-layer view of an already-id-carrying QFT framework. -/
def QFTFramework.toTheoryView
    (framework : QFTFramework.{u, v, w, x}) :
    PhysicsLogic.Philosophy.TheoryView where
  id := framework.id
  Theory := QFTFramework.{u, v, w, x}
  theory := framework
  ValidTheory :=
    { candidate : QFTFramework.{u, v, w, x} //
      candidate.id = framework.id ∧
        candidate.definitionMode = framework.definitionMode ∧
        candidate.uvStatus = framework.uvStatus ∧
        candidate.validityRegime = framework.validityRegime }
  validTheory := fun candidate => candidate.1
  selectedValidTheory := ⟨framework, ⟨rfl, rfl, rfl, rfl⟩⟩
  selected_eq := rfl
  notes := ""

instance : PhysicsLogic.Philosophy.FrameworkToTheory
    QFTFramework.{u, v, w, x} where
  toTheoryView := QFTFramework.toTheoryView

/-- The framework carries a nonperturbative definition in the sense selected
by its status. -/
structure QFTFramework.IsNonPerturbativelyDefined
    (framework : QFTFramework.{u, v, w, x}) : Prop where
  status_nonperturbative :
    UVCompletionStatus.NonperturbativelyDefined framework.uvStatus

/-- The framework's defining presentation is perturbative.  This is stronger
than merely having a perturbative regime. -/
structure QFTFramework.IsPerturbative
    (framework : QFTFramework.{u, v, w, x}) : Prop where
  status_perturbative :
    UVCompletionStatus.PerturbativeByDefinition framework.uvStatus

theorem QFTFramework.nonperturbative_of_status
    (framework : QFTFramework.{u, v, w, x})
    (hstatus :
      UVCompletionStatus.NonperturbativelyDefined framework.uvStatus) :
    framework.IsNonPerturbativelyDefined :=
  ⟨hstatus⟩

theorem QFTFramework.perturbative_of_status
    (framework : QFTFramework.{u, v, w, x})
    (hstatus : UVCompletionStatus.PerturbativeByDefinition framework.uvStatus) :
    framework.IsPerturbative :=
  ⟨hstatus⟩

theorem QFTFramework.mode_ne_perturbativeDerivativeEFT_of_nonperturbativeStatus
    (framework : QFTFramework.{u, v, w, x})
    (hstatus :
      UVCompletionStatus.NonperturbativelyDefined framework.uvStatus) :
    framework.definitionMode ≠ QFTDefinitionMode.perturbativeDerivativeEFT := by
  exact framework.modeAgreement.ne_perturbativeDerivativeEFT hstatus

/-- Nonperturbatively defined frameworks are not perturbative by definition.
This rules out treating QCD-like sectors or Wilsonian descendants as mere
derivative-expansion EFTs, even when a perturbative regime exists. -/
theorem QFTFramework.not_perturbativeByDefinition_of_nonperturbativeStatus
    (framework : QFTFramework.{u, v, w, x})
    (hstatus :
      UVCompletionStatus.NonperturbativelyDefined framework.uvStatus) :
    ¬ UVCompletionStatus.PerturbativeByDefinition framework.uvStatus :=
  UVCompletionStatus.NonperturbativelyDefined.not_perturbativeByDefinition
    hstatus

theorem QFTFramework.not_IsPerturbative_of_nonperturbativeStatus
    (framework : QFTFramework.{u, v, w, x})
    (hstatus :
      UVCompletionStatus.NonperturbativelyDefined framework.uvStatus) :
    ¬ framework.IsPerturbative := by
  intro hpert
  exact
    (framework.not_perturbativeByDefinition_of_nonperturbativeStatus hstatus)
      hpert.status_perturbative

/-- Forget a fully specified UV-complete local QFT to its public framework
classification. -/
def UVCompleteLocalQFT.toQFTFramework
    {Theory : Type u}
    (qft : UVCompleteLocalQFT.{u, v, w, x} Theory)
    (id : FrameworkId) : QFTFramework where
  id := id
  definitionMode := qft.definitionMode
  uvStatus := UVCompletionStatus.rigorousUVComplete
  Theory := Theory
  theory := qft.theory
  Observable := qft.LocalObservable
  State := qft.State
  PredictionValue := ℂ
  prediction := qft.prediction
  validityRegime := ValidityRegimeKind.exact
  definitionCertificate :=
    { definedTheory := qft.theory
      definedTheory_eq := rfl
      kind :=
        QFTDefinitionEvidenceKind.rigorousLocal
          qft.nonperturbativeDefinition.approach
      support := qft.nonperturbativeDefinition.support }
  definitionCertificate_agrees :=
    QFTDefinitionCertificateStatusAgreement.rigorousLocal
      qft.nonperturbativeDefinition.approach
  modeAgreement := QFTFrameworkModeAgreement.rigorousUVComplete
  validityAgreement := QFTFrameworkValidityAgreement.rigorousExact
  support := qft.support

end PhysicsLogic.QFT
