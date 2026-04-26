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

/-- Wilsonian effective action obtained from a nonperturbatively defined
microscopic theory by scale-dependent coarse graining. -/
structure WilsonianEffectiveActionFromNonperturbativeTheory
    (MicroscopicTheory : Type u) (EffectiveField : Type v) (Scale : Type w) where
  microscopicTheory : MicroscopicTheory
  scaleLe : Scale -> Scale -> Prop
  uvScale : Scale
  irScale : Scale
  uv_le_ir : scaleLe uvScale irScale
  coarseGrainingMap : Scale -> MicroscopicTheory -> EffectiveField
  wilsonianAction : Scale -> EffectiveField -> ActionScale
  microscopicNonperturbativeDefinition : MicroscopicTheory -> Prop
  microscopicNonperturbativeDefinition_holds :
    microscopicNonperturbativeDefinition microscopicTheory
  exactCoarseGrainingOrControlledApproximation : Scale -> Prop
  coarseGraining_controlled :
    ∀ scale, exactCoarseGrainingOrControlledApproximation scale
  rgRealization : RGFlowRealizationKind
  rgRealization_nonperturbative :
    rgRealization = RGFlowRealizationKind.nonperturbativeCoarseGraining ∨
    rgRealization = RGFlowRealizationKind.exactRenormalizationGroup ∨
    rgRealization = RGFlowRealizationKind.latticeContinuumTuning
  support : SupportId
  notes : String := ""

def WilsonianEffectiveActionFromNonperturbativeTheory.definitionMode
    {MicroscopicTheory : Type u} {EffectiveField : Type v} {Scale : Type w}
    (_action :
      WilsonianEffectiveActionFromNonperturbativeTheory
        MicroscopicTheory EffectiveField Scale) :
    QFTDefinitionMode :=
  QFTDefinitionMode.nonperturbativeWilsonianEffectiveAction

theorem WilsonianEffectiveActionFromNonperturbativeTheory.mode_eq_nonperturbative
    {MicroscopicTheory : Type u} {EffectiveField : Type v} {Scale : Type w}
    (action :
      WilsonianEffectiveActionFromNonperturbativeTheory
        MicroscopicTheory EffectiveField Scale) :
    action.definitionMode =
      QFTDefinitionMode.nonperturbativeWilsonianEffectiveAction :=
  rfl

theorem WilsonianEffectiveActionFromNonperturbativeTheory.not_derivative_eft
    {MicroscopicTheory : Type u} {EffectiveField : Type v} {Scale : Type w}
    (action :
      WilsonianEffectiveActionFromNonperturbativeTheory
        MicroscopicTheory EffectiveField Scale) :
    action.definitionMode ≠ QFTDefinitionMode.perturbativeDerivativeEFT := by
  change QFTDefinitionMode.nonperturbativeWilsonianEffectiveAction ≠
    QFTDefinitionMode.perturbativeDerivativeEFT
  decide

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
  nonperturbativeDefinition := fun wilsonianAction =>
    wilsonianAction.microscopicNonperturbativeDefinition
      wilsonianAction.microscopicTheory
  nonperturbativeDefinition_holds := by
    intro _hstatus
    exact action.microscopicNonperturbativeDefinition_holds
  perturbativeDefinition := fun _wilsonianAction => False
  perturbativeDefinition_holds := by
    intro hstatus
    cases hstatus
  modeAgreement := QFTFrameworkModeAgreement.wilsonianDescendant
  validityAgreement := QFTFrameworkValidityAgreement.wilsonianEffective
  support := action.support
  notes := action.notes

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
  validity := fun candidate =>
    candidate.definitionMode =
      QFTDefinitionMode.nonperturbativeWilsonianEffectiveAction ∧
      candidate.rgRealization = action.rgRealization ∧
      candidate.uvScale = action.uvScale ∧
      candidate.irScale = action.irScale
  validity_holds := ⟨rfl, rfl, rfl, rfl⟩
  notes := action.notes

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
    (c_monotone : ∀ s t, action.scaleLe s t -> cFunction t ≤ cFunction s) :
    PhysicsLogic.Philosophy.RGFlow.{u, w} MicroscopicTheory where
  startTheory := action.microscopicTheory
  endTheory := action.microscopicTheory
  Scale := Scale
  scaleLe := action.scaleLe
  uvScale := action.uvScale
  irScale := action.irScale
  uv_le_ir := action.uv_le_ir
  cFunction := cFunction
  c_monotone := c_monotone

end PhysicsLogic.QFT.RG
