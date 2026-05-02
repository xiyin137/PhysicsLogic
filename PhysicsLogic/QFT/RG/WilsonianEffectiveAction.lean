import PhysicsLogic.QFT.Frameworks
import PhysicsLogic.Philosophy.Relations

/-!
# Nonperturbative Wilsonian Effective Actions

This module models Wilsonian effective actions as scale-dependent actions
obtained by coarse graining an already nonperturbatively defined microscopic
theory.  This is not the same logical object as a perturbative
derivative-expansion EFT.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.RG

open PhysicsLogic.PaperLogic
open PhysicsLogic.QFT

universe u v w

/-- Order of Wilsonian RG scales, oriented from UV data toward IR effective
descriptions.  The relation is still supplied by the model because cutoffs may
be represented by energies, lattice spacings, block-spin steps, or other
parameters, but it must at least be a transitive reflexive order. -/
structure WilsonianScaleOrder (Scale : Type w) where
  order : Preorder Scale

/-- Witness that two scales are ordered by the selected Wilsonian preorder. -/
structure WilsonianScaleOrder.le {Scale : Type w}
    (scaleOrder : WilsonianScaleOrder Scale) (s t : Scale) : Prop where
  ordered_in_preorder :
    letI : Preorder Scale := scaleOrder.order
    s ≤ t

theorem WilsonianScaleOrder.le_refl {Scale : Type w}
    (scaleOrder : WilsonianScaleOrder Scale) (scale : Scale) :
    scaleOrder.le scale scale := by
  exact ⟨by
    letI : Preorder Scale := scaleOrder.order
    exact le_rfl⟩

theorem WilsonianScaleOrder.le_trans {Scale : Type w}
    (scaleOrder : WilsonianScaleOrder Scale) {s t u : Scale}
    (hst : scaleOrder.le s t) (htu : scaleOrder.le t u) :
    scaleOrder.le s u := by
  exact ⟨by
    letI : Preorder Scale := scaleOrder.order
    exact @Preorder.le_trans Scale scaleOrder.order s t u
      hst.ordered_in_preorder htu.ordered_in_preorder⟩

/-- The sense in which a Wilsonian coarse-graining step is controlled. -/
inductive WilsonianCoarseGrainingControlKind where
  | exact
  | exactRenormalizationGroup
  | latticeBlockSpin
  | approximationWithErrorBound
deriving DecidableEq, Repr

/-- Per-scale certificate that the effective action really comes from applying
the chosen coarse-graining map to the microscopic theory, together with a
declared control/error bound for the approximation used at that scale. -/
structure WilsonianCoarseGrainingCertificate
    {MicroscopicTheory : Type u} {EffectiveField : Type v} {Scale : Type w}
    (microscopicTheory : MicroscopicTheory)
    (coarseGrainingMap : Scale -> MicroscopicTheory -> EffectiveField)
    (wilsonianAction : Scale -> EffectiveField -> ActionScale)
    (scale : Scale) where
  effectiveField : EffectiveField
  effectiveField_eq : effectiveField = coarseGrainingMap scale microscopicTheory
  actionValue : ActionScale
  actionValue_eq : actionValue = wilsonianAction scale effectiveField
  controlKind : WilsonianCoarseGrainingControlKind
  errorBound : ℝ
  errorBound_nonnegative : 0 ≤ errorBound
  exact_has_zero_error :
    controlKind = WilsonianCoarseGrainingControlKind.exact -> errorBound = 0
  support : SupportId

/-- Wilsonian effective action obtained from a nonperturbatively defined
microscopic theory by scale-dependent coarse graining. -/
structure WilsonianEffectiveActionFromNonperturbativeTheory
    (MicroscopicTheory : Type u) (EffectiveField : Type v) (Scale : Type w) where
  microscopicTheory : MicroscopicTheory
  scaleOrder : WilsonianScaleOrder Scale
  uvScale : Scale
  irScale : Scale
  uv_le_ir : scaleOrder.le uvScale irScale
  coarseGrainingMap : Scale -> MicroscopicTheory -> EffectiveField
  wilsonianAction : Scale -> EffectiveField -> ActionScale
  microscopicNonperturbativeDefinition :
    NonperturbativeDefinitionCertificate MicroscopicTheory microscopicTheory
  coarseGrainingCertificate :
    ∀ scale,
      WilsonianCoarseGrainingCertificate
        microscopicTheory coarseGrainingMap wilsonianAction scale
  rgRealization : RGFlowRealizationKind
  rgRealization_nonperturbative :
    rgRealization = RGFlowRealizationKind.nonperturbativeCoarseGraining ∨
    rgRealization = RGFlowRealizationKind.exactRenormalizationGroup ∨
    rgRealization = RGFlowRealizationKind.latticeContinuumTuning
  support : SupportId

def WilsonianEffectiveActionFromNonperturbativeTheory.definitionMode
    {MicroscopicTheory : Type u} {EffectiveField : Type v} {Scale : Type w}
    (_action :
      WilsonianEffectiveActionFromNonperturbativeTheory
        MicroscopicTheory EffectiveField Scale) :
    QFTDefinitionMode :=
  QFTDefinitionMode.nonperturbativeWilsonianEffectiveAction

theorem WilsonianEffectiveActionFromNonperturbativeTheory.not_derivative_eft
    {MicroscopicTheory : Type u} {EffectiveField : Type v} {Scale : Type w}
    (action :
      WilsonianEffectiveActionFromNonperturbativeTheory
        MicroscopicTheory EffectiveField Scale) :
    action.definitionMode ≠ QFTDefinitionMode.perturbativeDerivativeEFT := by
  change QFTDefinitionMode.nonperturbativeWilsonianEffectiveAction ≠
    QFTDefinitionMode.perturbativeDerivativeEFT
  decide

/-- The selected UV/IR endpoints are comparable in the Wilsonian scale order. -/
theorem WilsonianEffectiveActionFromNonperturbativeTheory.uv_le_ir_in_scaleOrder
    {MicroscopicTheory : Type u} {EffectiveField : Type v} {Scale : Type w}
    (action :
      WilsonianEffectiveActionFromNonperturbativeTheory
        MicroscopicTheory EffectiveField Scale) :
    action.scaleOrder.le action.uvScale action.irScale :=
  action.uv_le_ir

/-- Every scale carries a coarse-graining certificate with a nonnegative
control/error bound. -/
theorem WilsonianEffectiveActionFromNonperturbativeTheory.coarseGraining_controlled
    {MicroscopicTheory : Type u} {EffectiveField : Type v} {Scale : Type w}
    (action :
      WilsonianEffectiveActionFromNonperturbativeTheory
        MicroscopicTheory EffectiveField Scale)
    (scale : Scale) :
    0 ≤ (action.coarseGrainingCertificate scale).errorBound :=
  (action.coarseGrainingCertificate scale).errorBound_nonnegative

/-- Forget a nonperturbative Wilsonian effective action to the public
QFT-framework classification.  Effective fields are treated as observables of
the scale-dependent action, and scales as the states/contexts at which the
action is evaluated. -/
def WilsonianEffectiveActionFromNonperturbativeTheory.toQFTFramework
    {MicroscopicTheory : Type u} {EffectiveField : Type v} {Scale : Type w}
    (action :
      WilsonianEffectiveActionFromNonperturbativeTheory
        MicroscopicTheory EffectiveField Scale)
    (id : FrameworkId) : QFTFramework where
  id := id
  definitionMode := action.definitionMode
  uvStatus := UVCompletionStatus.nonperturbativeWilsonianDescendant
  Theory :=
    WilsonianEffectiveActionFromNonperturbativeTheory
      MicroscopicTheory EffectiveField Scale
  theory := action
  Observable := EffectiveField
  State := Scale
  PredictionValue := ActionScale
  prediction := fun field scale => action.wilsonianAction scale field
  validityRegime := ValidityRegimeKind.effective
  definitionCertificate :=
    { definedTheory := action
      definedTheory_eq := rfl
      kind := QFTDefinitionEvidenceKind.wilsonianDescendant action.rgRealization
      support := action.support }
  definitionCertificate_agrees :=
    QFTDefinitionCertificateStatusAgreement.wilsonianDescendant
      action.rgRealization_nonperturbative
  modeAgreement := QFTFrameworkModeAgreement.wilsonianDescendant
  validityAgreement := QFTFrameworkValidityAgreement.wilsonianEffective
  support := action.support

/-- Canonical philosophy-layer view of a Wilsonian effective action descended
from a nonperturbative microscopic theory. -/
def WilsonianEffectiveActionFromNonperturbativeTheory.toTheoryView
    {MicroscopicTheory : Type u} {EffectiveField : Type v} {Scale : Type w}
    (action :
      WilsonianEffectiveActionFromNonperturbativeTheory
        MicroscopicTheory EffectiveField Scale) :
    PhysicsLogic.Philosophy.TheoryView where
  id := mkCanonicalFrameworkId .qftWilsonianRG
  Theory :=
    WilsonianEffectiveActionFromNonperturbativeTheory
      MicroscopicTheory EffectiveField Scale
  theory := action
  ValidTheory :=
    { candidate :
        WilsonianEffectiveActionFromNonperturbativeTheory
          MicroscopicTheory EffectiveField Scale //
      candidate.definitionMode =
        QFTDefinitionMode.nonperturbativeWilsonianEffectiveAction ∧
      candidate.rgRealization = action.rgRealization ∧
      candidate.uvScale = action.uvScale ∧
      candidate.irScale = action.irScale }
  validTheory := fun candidate => candidate.1
  selectedValidTheory := ⟨action, ⟨rfl, rfl, rfl, rfl⟩⟩
  selected_eq := rfl
  notes := ""

instance {MicroscopicTheory : Type u} {EffectiveField : Type v} {Scale : Type w} :
    PhysicsLogic.Philosophy.FrameworkToTheory
      (WilsonianEffectiveActionFromNonperturbativeTheory
        MicroscopicTheory EffectiveField Scale) where
  toTheoryView := WilsonianEffectiveActionFromNonperturbativeTheory.toTheoryView

/-- Forgetting to the philosophy-layer RG-flow shape once a monotone c-like
quantity is supplied. -/
def WilsonianEffectiveActionFromNonperturbativeTheory.toPhilosophyRGFlow
    {MicroscopicTheory : Type u} {EffectiveField : Type v} {Scale : Type w}
    (action :
      WilsonianEffectiveActionFromNonperturbativeTheory
        MicroscopicTheory EffectiveField Scale)
    (cFunction : Scale -> ℝ)
    (c_monotone :
      ∀ s t, action.scaleOrder.le s t -> cFunction t ≤ cFunction s) :
    PhysicsLogic.Philosophy.RGFlow.{u, w} MicroscopicTheory where
  startTheory := action.microscopicTheory
  endTheory := action.microscopicTheory
  Scale := Scale
  scaleOrder :=
    { order := action.scaleOrder.order }
  uvScale := action.uvScale
  irScale := action.irScale
  uv_le_ir := ⟨action.uv_le_ir.ordered_in_preorder⟩
  cFunction := cFunction
  c_monotone := fun s t hst => c_monotone s t ⟨hst.ordered_in_preorder⟩

end PhysicsLogic.QFT.RG
