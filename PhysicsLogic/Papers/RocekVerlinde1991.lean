import PhysicsLogic.Framework.ParentActionDualReduction
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Rocek and Verlinde's Duality Paper

This module parses the original 1991 author version of *Duality, Quotients,
and Currents*. It keeps the local first-order dual reduction, one-loop dilaton
correction, compact-worldsheet global completion, quotient construction,
mode/singularity interpretation, and N=2 extension as distinct routes.

All sigma-model calculations, functional integration, beta-function claims,
holonomy sums, current algebra, correlation matching, and Legendre transforms
remain explicit proposition-valued inputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.RocekVerlinde1991

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe u

inductive RocekVerlindeTheory where
  | conformalSigmaModelDuality

inductive RocekVerlindeWorld where
  | selectedCompactAbelianSigmaModel

/-- Typed source route for the local abelian first-order parent action. -/
inductive RocekVerlindeParentActionDerivation where
  | abelianFirstOrderParentEliminations

inductive QuotientDescriptionRole where
  | vectorQuotient
  | axialQuotient
deriving DecidableEq

/--
Equation (2.7) distinguishes the adapted isometry coordinate (0) from the
remaining spectator coordinates (a,b). This paper-local index keeps those
component families distinct without importing a general sigma-model tensor
library.
-/
inductive SigmaCoordinateIndex (spectator : Type u) where
  | isometry
  | spectator (index : spectator)

structure RocekVerlindeTypes where
  Description : Type u
  System : Type u
  Action : Type u
  Symmetry : Type u
  GaugeField : Type u
  Multiplier : Type u
  Background : Type u
  SpectatorIndex : Type u
  Current : Type u
  Observable : Type u
  Value : Type u
  Mode : Type u
  Point : Type u
  Superfield : Type u
  GaugeMultiplet : Type u
  Regime : Type u

structure RocekVerlindeFramework (T : RocekVerlindeTypes) where
  originalDescription : T.Description
  dualDescription : T.Description
  selectedSystem : T.System
  originalAction : T.Action
  parentAction : T.Action
  dualAction : T.Action
  selfDualAction : T.Action
  vectorQuotientAction : T.Action
  axialQuotientAction : T.Action
  n2OriginalAction : T.Action
  n2ParentAction : T.Action
  n2DualAction : T.Action
  selectedIsometry : T.Symmetry
  selectedGaugeField : T.GaugeField
  selectedMultiplier : T.Multiplier
  originalBackground : T.Background
  dualBackground : T.Background
  leftCurrent : T.Current
  rightCurrent : T.Current
  selectedObservable : T.Observable
  selectedValue : T.Value
  momentumMode : T.Mode
  windingMode : T.Mode
  fixedPoint : T.Point
  chiralField : T.Superfield
  twistedChiralField : T.Superfield
  ordinaryGaugeMultiplet : T.GaugeMultiplet
  twistedGaugeMultiplet : T.GaugeMultiplet
  bosonicRegime : T.Regime
  oneLoopRegime : T.Regime
  compactGlobalRegime : T.Regime
  quotientRegime : T.Regime
  n2Regime : T.Regime

  validity : ValidityContext T.Description T.Regime
  metricComponentValueAt :
    T.Background -> SigmaCoordinateIndex T.SpectatorIndex ->
      SigmaCoordinateIndex T.SpectatorIndex -> Real
  torsionPotentialComponentValueAt :
    T.Background -> SigmaCoordinateIndex T.SpectatorIndex ->
      SigmaCoordinateIndex T.SpectatorIndex -> Real
  dilatonValueAt : T.Background -> Real
  systemDescribedByAt :
    T.System -> T.Description -> T.Action -> T.Regime -> Prop
  sigmaModelActionAt :
    T.Action -> T.Background -> T.System -> T.Regime -> Prop
  isometryOfActionAt :
    T.Symmetry -> T.Action -> T.System -> T.Regime -> Prop
  metricInvariantUnderAt :
    T.Background -> T.Symmetry -> T.Regime -> Prop
  torsionInvariantUnderAt :
    T.Background -> T.Symmetry -> T.Regime -> Prop
  dilatonInvariantUnderAt :
    T.Background -> T.Symmetry -> T.Regime -> Prop
  parentActionGaugesIsometryAt :
    T.Action -> T.Symmetry -> T.Action -> T.Regime -> Prop
  multiplierConstrainsGaugeFlatnessAt :
    T.Multiplier -> T.GaugeField -> T.Action -> T.Regime -> Prop
  gaugeFixingAdmissibleAt :
    T.GaugeField -> T.Symmetry -> T.Action -> T.Regime -> Prop
  integratingOutMultiplierRecoversAt :
    T.Multiplier -> T.Action -> T.Action -> T.Regime -> Prop
  integratingOutGaugeFieldProducesAt :
    T.GaugeField -> T.Action -> T.Action -> T.Regime -> Prop

  gaugeIntegrationJacobianCalculatedAt :
    T.GaugeField -> T.Action -> T.Regime -> Prop
  oneLoopConformalInvarianceTransferredAt :
    T.Action -> T.Action -> T.Regime -> Prop

  compactU1IsometryAt : T.Symmetry -> T.Action -> T.Regime -> Prop
  isometryCoordinatePeriodicAt : T.Symmetry -> T.Regime -> Prop
  worldsheetHasNoncontractibleCyclesAt : T.System -> T.Regime -> Prop
  flatGaugeFieldMayHaveHolonomyAt : T.GaugeField -> T.Regime -> Prop
  multiplierWindingEliminatesHolonomyAt :
    T.Multiplier -> T.GaugeField -> T.Regime -> Prop
  integratedCurvatureQuantizedAt : T.GaugeField -> T.Regime -> Prop
  parentPathIntegralEquivalentToOriginalAt :
    T.Action -> T.Action -> T.Regime -> Prop
  originalAndDualCFTEquivalentAt :
    T.Description -> T.Description -> T.Regime -> Prop
  observableIn : T.Description -> T.Observable -> T.Regime -> Prop
  predicts :
    T.Description -> T.Observable -> T.Value -> T.Regime -> Prop
  translateObservable :
    T.Description -> T.Description -> T.Observable -> T.Observable
  selectedObservableSector : T.Observable -> Prop

  chiralCurrentAt : T.Current -> T.Action -> T.Regime -> Prop
  selfDualParentAt : T.Action -> T.Regime -> Prop
  vectorGaugingProducesAt :
    T.Action -> T.Current -> T.Action -> T.Regime -> Prop
  axialGaugingProducesAt :
    T.Action -> T.Current -> T.Action -> T.Regime -> Prop
  quotientPairRealizesDualDescriptionsAt :
    T.Action -> T.Action -> T.Description -> T.Description -> T.Regime -> Prop
  leftCoordinateSignReversalSymmetryAt : T.Action -> T.Regime -> Prop
  signReversalInterchangesVectorAndAxialAt :
    T.Action -> T.Action -> T.Action -> T.Regime -> Prop
  primaryFieldsMappedByLeftChargeReversalAt :
    T.Description -> T.Description -> T.Regime -> Prop
  correlationDataInvariantUnderLeftChargeReversalAt :
    T.Description -> T.Description -> T.Regime -> Prop
  primaryFieldDictionaryAt :
    T.Description -> T.Description -> T.Regime -> Prop
  mappedCorrelationsAgreeAt :
    T.Description -> T.Description -> T.Regime -> Prop

  fixedPointOfIsometryAt : T.Point -> T.Symmetry -> T.Regime -> Prop
  dualBackgroundSingularAt : T.Background -> T.Point -> T.Regime -> Prop
  momentumModeAt : T.Mode -> T.Description -> T.Regime -> Prop
  windingModeAt : T.Mode -> T.Description -> T.Regime -> Prop
  dualityMapsModeAt :
    T.Mode -> T.Mode -> T.Description -> T.Description -> T.Regime -> Prop
  mappedModeCorrelationsAgreeAt :
    T.Mode -> T.Mode -> T.Regime -> Prop

  n2SigmaModelAt : T.Action -> T.System -> T.Regime -> Prop
  chiralSuperfieldAt : T.Superfield -> T.Action -> T.Regime -> Prop
  twistedChiralSuperfieldAt : T.Superfield -> T.Action -> T.Regime -> Prop
  gaugeMultipletGaugesAt :
    T.GaugeMultiplet -> T.Superfield -> T.Action -> T.Regime -> Prop
  n2MultiplierConstrainsPureGaugeAt :
    T.Superfield -> T.GaugeMultiplet -> T.Action -> T.Regime -> Prop
  integratingOutN2MultiplierRecoversAt :
    T.Superfield -> T.Action -> T.Action -> T.Regime -> Prop
  integratingOutGaugeMultipletProducesAt :
    T.GaugeMultiplet -> T.Action -> T.Action -> T.Regime -> Prop
  n2PotentialsAreLegendreTransformsAt :
    T.Action -> T.Action -> T.Regime -> Prop

namespace RocekVerlindeFramework

variable {T : RocekVerlindeTypes}

def toValidityContext (framework : RocekVerlindeFramework T) :
    ValidityContext T.Description T.Regime :=
  framework.validity

/-! ## Source-level abelian dual-background and dilaton relations -/

/--
Original author version p. 4, equation (2.7). The five conjunctions retain
the displayed Buscher component families in the adapted coordinate system:
`00`, `0a`, `ab` for the metric and `0a`, `ab` for the torsion
potential. The gauge-field elimination remains imported; this proposition
records its paper-level output rather than an opaque calculation label.
-/
def dualBackgroundRulesCalculatedAt
    (framework : RocekVerlindeFramework T)
    (original dual : T.Background) (_action : T.Action) (_regime : T.Regime) :
    Prop :=
  framework.metricComponentValueAt dual .isometry .isometry =
      1 / framework.metricComponentValueAt original .isometry .isometry ∧
    (∀ a : T.SpectatorIndex,
      framework.metricComponentValueAt dual .isometry (.spectator a) =
        framework.torsionPotentialComponentValueAt
            original .isometry (.spectator a) /
          framework.metricComponentValueAt
            original .isometry .isometry) ∧
    (∀ a b : T.SpectatorIndex,
      framework.metricComponentValueAt
          dual (.spectator a) (.spectator b) =
        framework.metricComponentValueAt
            original (.spectator a) (.spectator b) -
          (framework.metricComponentValueAt
              original (.spectator a) .isometry *
              framework.metricComponentValueAt
                original .isometry (.spectator b) +
            framework.torsionPotentialComponentValueAt
              original (.spectator a) .isometry *
              framework.torsionPotentialComponentValueAt
                original .isometry (.spectator b)) /
            framework.metricComponentValueAt
              original .isometry .isometry) ∧
    (∀ a : T.SpectatorIndex,
      framework.torsionPotentialComponentValueAt
          dual .isometry (.spectator a) =
        framework.metricComponentValueAt
            original .isometry (.spectator a) /
          framework.metricComponentValueAt
            original .isometry .isometry) ∧
    (∀ a b : T.SpectatorIndex,
      framework.torsionPotentialComponentValueAt
          dual (.spectator a) (.spectator b) =
        framework.torsionPotentialComponentValueAt
            original (.spectator a) (.spectator b) +
          (framework.metricComponentValueAt
              original (.spectator a) .isometry *
              framework.torsionPotentialComponentValueAt
                original .isometry (.spectator b) +
            framework.torsionPotentialComponentValueAt
              original (.spectator a) .isometry *
              framework.metricComponentValueAt
                original .isometry (.spectator b)) /
            framework.metricComponentValueAt
              original .isometry .isometry)

/--
Original author version p. 4, equation (2.8): the gauge-field Jacobian shifts
the dual dilaton by the logarithm of the original isometry metric component.
The one-loop regime remains supplied by the surrounding route.
-/
def dilatonShiftCalculatedAt
    (framework : RocekVerlindeFramework T)
    (original dual : T.Background) (_regime : T.Regime) : Prop :=
  framework.dilatonValueAt dual =
    framework.dilatonValueAt original +
      Real.log
        (framework.metricComponentValueAt original .isometry .isometry)

def BosonicDualReductionSetup
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.validity.validAt
      framework.originalDescription framework.bosonicRegime ∧
    framework.systemDescribedByAt
      framework.selectedSystem framework.originalDescription
        framework.originalAction framework.bosonicRegime ∧
    framework.sigmaModelActionAt
      framework.originalAction framework.originalBackground
        framework.selectedSystem framework.bosonicRegime ∧
    framework.isometryOfActionAt
      framework.selectedIsometry framework.originalAction
        framework.selectedSystem framework.bosonicRegime ∧
    framework.metricInvariantUnderAt
      framework.originalBackground framework.selectedIsometry
        framework.bosonicRegime ∧
    framework.torsionInvariantUnderAt
      framework.originalBackground framework.selectedIsometry
        framework.bosonicRegime ∧
    framework.dilatonInvariantUnderAt
      framework.originalBackground framework.selectedIsometry
        framework.bosonicRegime ∧
    framework.parentActionGaugesIsometryAt
      framework.parentAction framework.selectedIsometry
        framework.originalAction framework.bosonicRegime ∧
    framework.multiplierConstrainsGaugeFlatnessAt
      framework.selectedMultiplier framework.selectedGaugeField
        framework.parentAction framework.bosonicRegime ∧
    framework.gaugeFixingAdmissibleAt
      framework.selectedGaugeField framework.selectedIsometry
        framework.parentAction framework.bosonicRegime

def BosonicDualReductionCalculation
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.BosonicDualReductionSetup ->
    framework.integratingOutMultiplierRecoversAt
        framework.selectedMultiplier framework.parentAction
          framework.originalAction framework.bosonicRegime ∧
      framework.integratingOutGaugeFieldProducesAt
        framework.selectedGaugeField framework.parentAction
          framework.dualAction framework.bosonicRegime ∧
      framework.dualBackgroundRulesCalculatedAt
        framework.originalBackground framework.dualBackground
          framework.dualAction framework.bosonicRegime

def EstablishedBosonicDualReduction
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.BosonicDualReductionSetup ∧
    framework.integratingOutMultiplierRecoversAt
        framework.selectedMultiplier framework.parentAction
          framework.originalAction framework.bosonicRegime ∧
      framework.integratingOutGaugeFieldProducesAt
        framework.selectedGaugeField framework.parentAction
          framework.dualAction framework.bosonicRegime ∧
      framework.dualBackgroundRulesCalculatedAt
        framework.originalBackground framework.dualBackground
          framework.dualAction framework.bosonicRegime

/--
The original first-order source route retains the complete bosonic setup and
calculation, but no established shared reduction or global CFT equivalence.
-/
def RocekVerlindeParentActionDerivationObtains
    (framework : RocekVerlindeFramework T) :
    RocekVerlindeParentActionDerivation -> Prop
  | .abelianFirstOrderParentEliminations =>
      framework.BosonicDualReductionSetup ∧
        framework.BosonicDualReductionCalculation

theorem first_order_parent_action_yields_original_and_dual_models
    (framework : RocekVerlindeFramework T)
    (setup : framework.BosonicDualReductionSetup)
    (calculation : framework.BosonicDualReductionCalculation) :
    framework.EstablishedBosonicDualReduction :=
  ⟨setup, calculation setup⟩

/--
Equation (2.7) remains visible after the local dual reduction is packaged:
the inverse `00` metric component and all four spectator-indexed component
families are retained as value equalities.
-/
theorem equation_dual_retains_all_five_background_component_rules
    (framework : RocekVerlindeFramework T)
    (reduction : framework.EstablishedBosonicDualReduction) :
    framework.metricComponentValueAt
        framework.dualBackground .isometry .isometry =
        1 / framework.metricComponentValueAt
          framework.originalBackground .isometry .isometry ∧
      (∀ a : T.SpectatorIndex,
        framework.metricComponentValueAt
            framework.dualBackground .isometry (.spectator a) =
          framework.torsionPotentialComponentValueAt
              framework.originalBackground .isometry (.spectator a) /
            framework.metricComponentValueAt
              framework.originalBackground .isometry .isometry) ∧
      (∀ a b : T.SpectatorIndex,
        framework.metricComponentValueAt
            framework.dualBackground (.spectator a) (.spectator b) =
          framework.metricComponentValueAt
              framework.originalBackground (.spectator a) (.spectator b) -
            (framework.metricComponentValueAt
                framework.originalBackground (.spectator a) .isometry *
                framework.metricComponentValueAt
                  framework.originalBackground .isometry (.spectator b) +
              framework.torsionPotentialComponentValueAt
                framework.originalBackground (.spectator a) .isometry *
                framework.torsionPotentialComponentValueAt
                  framework.originalBackground .isometry (.spectator b)) /
              framework.metricComponentValueAt
                framework.originalBackground .isometry .isometry) ∧
      (∀ a : T.SpectatorIndex,
        framework.torsionPotentialComponentValueAt
            framework.dualBackground .isometry (.spectator a) =
          framework.metricComponentValueAt
              framework.originalBackground .isometry (.spectator a) /
            framework.metricComponentValueAt
              framework.originalBackground .isometry .isometry) ∧
      (∀ a b : T.SpectatorIndex,
        framework.torsionPotentialComponentValueAt
            framework.dualBackground (.spectator a) (.spectator b) =
          framework.torsionPotentialComponentValueAt
              framework.originalBackground (.spectator a) (.spectator b) +
            (framework.metricComponentValueAt
                framework.originalBackground (.spectator a) .isometry *
                framework.torsionPotentialComponentValueAt
                  framework.originalBackground .isometry (.spectator b) +
              framework.torsionPotentialComponentValueAt
                framework.originalBackground (.spectator a) .isometry *
                framework.metricComponentValueAt
                  framework.originalBackground .isometry (.spectator b)) /
              framework.metricComponentValueAt
                framework.originalBackground .isometry .isometry) := by
  rcases reduction with ⟨_setup, _original, _dual, rules⟩
  simpa [dualBackgroundRulesCalculatedAt] using rules

theorem bosonic_setup_and_reductions_yield_established_dual_reduction
    (framework : RocekVerlindeFramework T)
    (setup : framework.BosonicDualReductionSetup)
    (original :
      framework.integratingOutMultiplierRecoversAt
        framework.selectedMultiplier framework.parentAction
          framework.originalAction framework.bosonicRegime)
    (dual :
      framework.integratingOutGaugeFieldProducesAt
          framework.selectedGaugeField framework.parentAction
            framework.dualAction framework.bosonicRegime ∧
        framework.dualBackgroundRulesCalculatedAt
          framework.originalBackground framework.dualBackground
            framework.dualAction framework.bosonicRegime) :
    framework.EstablishedBosonicDualReduction :=
  ⟨setup, original, dual.1, dual.2⟩

def OneLoopCorrectionLocalSetup
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.validity.validAt
    framework.dualDescription framework.oneLoopRegime

def OneLoopCorrectionSetup
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.EstablishedBosonicDualReduction ∧
    framework.OneLoopCorrectionLocalSetup

theorem bosonic_result_and_one_loop_local_setup_yield_one_loop_setup
    (framework : RocekVerlindeFramework T)
    (bosonic : framework.EstablishedBosonicDualReduction)
    (localSetup : framework.OneLoopCorrectionLocalSetup) :
    framework.OneLoopCorrectionSetup :=
  ⟨bosonic, localSetup⟩

def OneLoopCorrectionCalculation
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.OneLoopCorrectionSetup ->
    framework.gaugeIntegrationJacobianCalculatedAt
        framework.selectedGaugeField framework.parentAction
          framework.oneLoopRegime ∧
      framework.dilatonShiftCalculatedAt
        framework.originalBackground framework.dualBackground
          framework.oneLoopRegime ∧
      framework.oneLoopConformalInvarianceTransferredAt
        framework.originalAction framework.dualAction framework.oneLoopRegime

def EstablishedOneLoopCorrection
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.OneLoopCorrectionSetup ∧
    framework.gaugeIntegrationJacobianCalculatedAt
        framework.selectedGaugeField framework.parentAction
          framework.oneLoopRegime ∧
      framework.dilatonShiftCalculatedAt
        framework.originalBackground framework.dualBackground
          framework.oneLoopRegime ∧
      framework.oneLoopConformalInvarianceTransferredAt
        framework.originalAction framework.dualAction framework.oneLoopRegime

theorem gauge_jacobian_requires_dilaton_shift_for_one_loop_conformality
    (framework : RocekVerlindeFramework T)
    (setup : framework.OneLoopCorrectionSetup)
    (calculation : framework.OneLoopCorrectionCalculation) :
    framework.EstablishedOneLoopCorrection :=
  ⟨setup, calculation setup⟩

/--
Equation (2.8) remains a separate one-loop output: the dual dilaton equals
the original dilaton plus the logarithm of the original `00` metric
component.
-/
theorem equation_dilshift_retains_logarithmic_metric_correction
    (framework : RocekVerlindeFramework T)
    (correction : framework.EstablishedOneLoopCorrection) :
    framework.dilatonValueAt framework.dualBackground =
      framework.dilatonValueAt framework.originalBackground +
        Real.log
          (framework.metricComponentValueAt
            framework.originalBackground .isometry .isometry) := by
  rcases correction with ⟨_setup, _jacobian, shift, _transfer⟩
  simpa [dilatonShiftCalculatedAt] using shift

def toDualityContext (framework : RocekVerlindeFramework T) :
    DualityContext T.Description T.Observable T.Value T.Regime where
  observableIn := framework.observableIn
  predicts := framework.predicts
  translateObservable := framework.translateObservable
  physicallyDual := framework.originalAndDualCFTEquivalentAt

def CompactGlobalLocalSetup (framework : RocekVerlindeFramework T) : Prop :=
  framework.compactU1IsometryAt
    framework.selectedIsometry framework.originalAction
      framework.compactGlobalRegime ∧
  framework.isometryCoordinatePeriodicAt
    framework.selectedIsometry framework.compactGlobalRegime ∧
  framework.worldsheetHasNoncontractibleCyclesAt
    framework.selectedSystem framework.compactGlobalRegime ∧
  framework.flatGaugeFieldMayHaveHolonomyAt
    framework.selectedGaugeField framework.compactGlobalRegime

def CompactGlobalSetup (framework : RocekVerlindeFramework T) : Prop :=
  framework.EstablishedBosonicDualReduction ∧
    framework.CompactGlobalLocalSetup

theorem bosonic_result_and_compact_local_setup_yield_compact_setup
    (framework : RocekVerlindeFramework T)
    (bosonic : framework.EstablishedBosonicDualReduction)
    (localSetup : framework.CompactGlobalLocalSetup) :
    framework.CompactGlobalSetup :=
  ⟨bosonic, localSetup⟩

def CompactGlobalCalculation
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.CompactGlobalSetup ->
    framework.multiplierWindingEliminatesHolonomyAt
        framework.selectedMultiplier framework.selectedGaugeField
          framework.compactGlobalRegime ∧
      framework.integratedCurvatureQuantizedAt
        framework.selectedGaugeField framework.compactGlobalRegime ∧
      framework.parentPathIntegralEquivalentToOriginalAt
        framework.parentAction framework.originalAction
          framework.compactGlobalRegime

def EstablishedCompactGlobalCompletion
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.CompactGlobalSetup ∧
    framework.multiplierWindingEliminatesHolonomyAt
        framework.selectedMultiplier framework.selectedGaugeField
          framework.compactGlobalRegime ∧
      framework.integratedCurvatureQuantizedAt
        framework.selectedGaugeField framework.compactGlobalRegime ∧
      framework.parentPathIntegralEquivalentToOriginalAt
        framework.parentAction framework.originalAction
          framework.compactGlobalRegime

theorem compact_multiplier_periodicity_closes_holonomies_and_parent_equivalence
    (framework : RocekVerlindeFramework T)
    (setup : framework.CompactGlobalSetup)
    (calculation : framework.CompactGlobalCalculation) :
    framework.EstablishedCompactGlobalCompletion :=
  ⟨setup, calculation setup⟩

theorem compact_setup_calculation_and_equivalence_yield_completion
    (framework : RocekVerlindeFramework T)
    (setup : framework.CompactGlobalSetup)
    (calculation : framework.CompactGlobalCalculation)
    (equivalence :
      framework.parentPathIntegralEquivalentToOriginalAt
        framework.parentAction framework.originalAction
          framework.compactGlobalRegime) :
    framework.EstablishedCompactGlobalCompletion := by
  rcases calculation setup with ⟨holonomy, curvature, _calculatedEquivalence⟩
  exact ⟨setup, holonomy, curvature, equivalence⟩

def QuotientConstructionLocalSetup
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.validity.validAt
    framework.originalDescription framework.quotientRegime ∧
  framework.chiralCurrentAt
    framework.leftCurrent framework.selfDualAction
      framework.quotientRegime ∧
  framework.chiralCurrentAt
    framework.rightCurrent framework.selfDualAction
      framework.quotientRegime ∧
  framework.selfDualParentAt
    framework.selfDualAction framework.quotientRegime

def QuotientConstructionSetup
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.EstablishedCompactGlobalCompletion ∧
    framework.QuotientConstructionLocalSetup

theorem global_result_and_quotient_local_setup_yield_quotient_setup
    (framework : RocekVerlindeFramework T)
    (global : framework.EstablishedCompactGlobalCompletion)
    (localSetup : framework.QuotientConstructionLocalSetup) :
    framework.QuotientConstructionSetup :=
  ⟨global, localSetup⟩

def SignReversalQuotientDualityBridge
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.EstablishedCompactGlobalCompletion ->
    framework.leftCoordinateSignReversalSymmetryAt
        framework.selfDualAction framework.quotientRegime ->
      framework.signReversalInterchangesVectorAndAxialAt
          framework.selfDualAction framework.vectorQuotientAction
            framework.axialQuotientAction framework.quotientRegime ->
        framework.originalAndDualCFTEquivalentAt
          framework.originalDescription framework.dualDescription
            framework.quotientRegime

def LeftChargeReversalCorrelationBridge
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.primaryFieldsMappedByLeftChargeReversalAt
      framework.originalDescription framework.dualDescription
        framework.quotientRegime ->
    framework.correlationDataInvariantUnderLeftChargeReversalAt
        framework.originalDescription framework.dualDescription
          framework.quotientRegime ->
      framework.mappedCorrelationsAgreeAt
        framework.originalDescription framework.dualDescription
          framework.quotientRegime

def QuotientConstructionCalculation
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.QuotientConstructionSetup ->
    framework.vectorGaugingProducesAt
        framework.selfDualAction framework.leftCurrent
          framework.vectorQuotientAction framework.quotientRegime ∧
      framework.axialGaugingProducesAt
        framework.selfDualAction framework.rightCurrent
          framework.axialQuotientAction framework.quotientRegime ∧
      framework.quotientPairRealizesDualDescriptionsAt
        framework.vectorQuotientAction framework.axialQuotientAction
          framework.originalDescription framework.dualDescription
            framework.quotientRegime ∧
      framework.leftCoordinateSignReversalSymmetryAt
        framework.selfDualAction framework.quotientRegime ∧
      framework.signReversalInterchangesVectorAndAxialAt
        framework.selfDualAction framework.vectorQuotientAction
          framework.axialQuotientAction framework.quotientRegime ∧
      framework.SignReversalQuotientDualityBridge ∧
      framework.primaryFieldsMappedByLeftChargeReversalAt
        framework.originalDescription framework.dualDescription
          framework.quotientRegime ∧
      framework.correlationDataInvariantUnderLeftChargeReversalAt
        framework.originalDescription framework.dualDescription
          framework.quotientRegime ∧
      framework.LeftChargeReversalCorrelationBridge ∧
      framework.primaryFieldDictionaryAt
        framework.originalDescription framework.dualDescription
          framework.quotientRegime ∧
      framework.toDualityContext.DictionaryTotalAt
        framework.originalDescription framework.dualDescription
          framework.quotientRegime framework.selectedObservableSector ∧
      framework.toDualityContext.DualityPreservesPredictionsAt
        framework.originalDescription framework.dualDescription
          framework.quotientRegime framework.selectedObservableSector

def EstablishedQuotientConstruction
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.QuotientConstructionSetup ∧
    framework.vectorGaugingProducesAt
        framework.selfDualAction framework.leftCurrent
          framework.vectorQuotientAction framework.quotientRegime ∧
      framework.axialGaugingProducesAt
        framework.selfDualAction framework.rightCurrent
          framework.axialQuotientAction framework.quotientRegime ∧
      framework.quotientPairRealizesDualDescriptionsAt
        framework.vectorQuotientAction framework.axialQuotientAction
          framework.originalDescription framework.dualDescription
            framework.quotientRegime ∧
      framework.leftCoordinateSignReversalSymmetryAt
        framework.selfDualAction framework.quotientRegime ∧
      framework.signReversalInterchangesVectorAndAxialAt
        framework.selfDualAction framework.vectorQuotientAction
          framework.axialQuotientAction framework.quotientRegime ∧
      framework.SignReversalQuotientDualityBridge ∧
      framework.primaryFieldsMappedByLeftChargeReversalAt
        framework.originalDescription framework.dualDescription
          framework.quotientRegime ∧
      framework.correlationDataInvariantUnderLeftChargeReversalAt
        framework.originalDescription framework.dualDescription
          framework.quotientRegime ∧
      framework.LeftChargeReversalCorrelationBridge ∧
      framework.originalAndDualCFTEquivalentAt
        framework.originalDescription framework.dualDescription
          framework.quotientRegime ∧
      framework.primaryFieldDictionaryAt
        framework.originalDescription framework.dualDescription
          framework.quotientRegime ∧
      framework.toDualityContext.DictionaryTotalAt
        framework.originalDescription framework.dualDescription
          framework.quotientRegime framework.selectedObservableSector ∧
      framework.toDualityContext.DualityPreservesPredictionsAt
        framework.originalDescription framework.dualDescription
          framework.quotientRegime framework.selectedObservableSector ∧
      framework.mappedCorrelationsAgreeAt
        framework.originalDescription framework.dualDescription
          framework.quotientRegime

theorem vector_and_axial_quotients_realize_dual_cft_descriptions
    (framework : RocekVerlindeFramework T)
    (setup : framework.QuotientConstructionSetup)
    (calculation : framework.QuotientConstructionCalculation) :
    framework.EstablishedQuotientConstruction := by
  rcases calculation setup with
    ⟨vector, axial, pair, signSymmetry, interchange, dualityBridge,
      chargeDictionary, chargeInvariance, correlationBridge, dictionary,
      total, preserves⟩
  have duality := dualityBridge setup.1 signSymmetry interchange
  have correlations :=
    correlationBridge chargeDictionary chargeInvariance
  exact
    ⟨setup, vector, axial, pair, signSymmetry, interchange, dualityBridge,
      chargeDictionary, chargeInvariance, correlationBridge, duality,
      dictionary, total, preserves, correlations⟩

theorem quotient_duality_yields_mapped_prediction_agreement
    (framework : RocekVerlindeFramework T)
    (established : framework.EstablishedQuotientConstruction) :
    framework.toDualityContext.MappedEmpiricalAgreementAt
      framework.originalDescription framework.dualDescription
        framework.quotientRegime framework.selectedObservableSector := by
  rcases established with
    ⟨_setup, _vector, _axial, _pair, _signSymmetry, _interchange,
      _dualityBridge, _chargeDictionary, _chargeInvariance,
      _correlationBridge, duality, _dictionary, total, preserves,
      _correlations⟩
  exact exact_duality_with_total_dictionary_yields_mapped_agreement
    framework.toDualityContext
    framework.originalDescription framework.dualDescription
    framework.quotientRegime framework.selectedObservableSector
    duality total preserves

/-!
## Dual-description explanatory transfer

The paper does not infer explanatory transfer from matching correlations.
Both descriptions arise from one chiral-current model; a left-coordinate
sign reversal interchanges the vector and axial gaugings, reverses the left
charge in the primary-field dictionary, and leaves the relevant correlation
data invariant. These relations provide the additional explanatory bridge.
-/

def descriptionForQuotientRole
    (framework : RocekVerlindeFramework T) :
    QuotientDescriptionRole -> T.Description
  | .vectorQuotient => framework.originalDescription
  | .axialQuotient => framework.dualDescription

def translateObservableBetweenQuotientRoles
    (framework : RocekVerlindeFramework T)
    (left right : QuotientDescriptionRole)
    (observable : T.Observable) : T.Observable :=
  match left, right with
  | .vectorQuotient, .axialQuotient =>
      framework.translateObservable
        framework.originalDescription framework.dualDescription observable
  | .axialQuotient, .vectorQuotient =>
      framework.translateObservable
        framework.dualDescription framework.originalDescription observable
  | _, _ => observable

def SharedQuotientExplanationMechanism
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.EstablishedCompactGlobalCompletion ∧
    framework.validity.validAt
      framework.originalDescription framework.quotientRegime ∧
    framework.chiralCurrentAt
      framework.leftCurrent framework.selfDualAction
        framework.quotientRegime ∧
    framework.chiralCurrentAt
      framework.rightCurrent framework.selfDualAction
        framework.quotientRegime ∧
    framework.selfDualParentAt
      framework.selfDualAction framework.quotientRegime ∧
    framework.vectorGaugingProducesAt
      framework.selfDualAction framework.leftCurrent
        framework.vectorQuotientAction framework.quotientRegime ∧
    framework.axialGaugingProducesAt
      framework.selfDualAction framework.rightCurrent
        framework.axialQuotientAction framework.quotientRegime ∧
    framework.quotientPairRealizesDualDescriptionsAt
      framework.vectorQuotientAction framework.axialQuotientAction
        framework.originalDescription framework.dualDescription
          framework.quotientRegime ∧
    framework.leftCoordinateSignReversalSymmetryAt
      framework.selfDualAction framework.quotientRegime ∧
    framework.signReversalInterchangesVectorAndAxialAt
      framework.selfDualAction framework.vectorQuotientAction
        framework.axialQuotientAction framework.quotientRegime ∧
    framework.SignReversalQuotientDualityBridge ∧
    framework.primaryFieldsMappedByLeftChargeReversalAt
      framework.originalDescription framework.dualDescription
        framework.quotientRegime ∧
    framework.correlationDataInvariantUnderLeftChargeReversalAt
      framework.originalDescription framework.dualDescription
        framework.quotientRegime ∧
    framework.LeftChargeReversalCorrelationBridge ∧
    framework.primaryFieldDictionaryAt
      framework.originalDescription framework.dualDescription
        framework.quotientRegime ∧
    framework.toDualityContext.DictionaryTotalAt
      framework.originalDescription framework.dualDescription
        framework.quotientRegime framework.selectedObservableSector ∧
    framework.toDualityContext.DualityPreservesPredictionsAt
      framework.originalDescription framework.dualDescription
        framework.quotientRegime framework.selectedObservableSector ∧
    framework.mappedCorrelationsAgreeAt
      framework.originalDescription framework.dualDescription
        framework.quotientRegime

def QuotientConstructionExplainsAt
    (framework : RocekVerlindeFramework T) :
    QuotientDescriptionRole -> T.Observable -> T.Regime -> Prop
  | .vectorQuotient, observable, regime =>
      regime = framework.quotientRegime ∧
        framework.SharedQuotientExplanationMechanism ∧
          observable = framework.selectedObservable
  | .axialQuotient, observable, regime =>
      regime = framework.quotientRegime ∧
        framework.SharedQuotientExplanationMechanism ∧
          observable = framework.translateObservable
            framework.originalDescription framework.dualDescription
              framework.selectedObservable

def toQuotientExplanationContext
    (framework : RocekVerlindeFramework T) :
    DualityExplanationContext
      QuotientDescriptionRole T.Observable T.Value T.Regime where
  duality :=
    { observableIn := fun role observable regime =>
        framework.observableIn
          (framework.descriptionForQuotientRole role) observable regime
      predicts := fun role observable value regime =>
        framework.predicts
          (framework.descriptionForQuotientRole role)
            observable value regime
      translateObservable :=
        framework.translateObservableBetweenQuotientRoles
      physicallyDual := fun left right regime =>
        left = .vectorQuotient ∧
          right = .axialQuotient ∧
            regime = framework.quotientRegime ∧
              framework.originalAndDualCFTEquivalentAt
                framework.originalDescription framework.dualDescription
                  framework.quotientRegime }
  calculationExplains := framework.QuotientConstructionExplainsAt

def SelectedQuotientExplanationTransfer
    (framework : RocekVerlindeFramework T) : Prop :=
  let context := framework.toQuotientExplanationContext
  context.duality.MappedEmpiricalAgreementAt
      .vectorQuotient .axialQuotient framework.quotientRegime
        framework.selectedObservableSector ∧
    context.duality.physicallyDual
      .vectorQuotient .axialQuotient framework.quotientRegime ∧
    context.calculationExplains
      .vectorQuotient framework.selectedObservable
        framework.quotientRegime ∧
    context.ExplanationTransferBridge ∧
    context.calculationExplains .axialQuotient
      (context.duality.translateObservable
        .vectorQuotient .axialQuotient framework.selectedObservable)
      framework.quotientRegime

theorem established_quotient_construction_supplies_shared_explanation_mechanism
    (framework : RocekVerlindeFramework T)
    (established : framework.EstablishedQuotientConstruction) :
    framework.SharedQuotientExplanationMechanism := by
  rcases established with
    ⟨setup, vector, axial, pair, signSymmetry, interchange,
      dualityBridge, chargeDictionary, chargeInvariance,
      correlationBridge, _duality, dictionary, total, preserves,
      correlations⟩
  rcases setup with ⟨global, valid, left, right, parent⟩
  exact
    ⟨global, valid, left, right, parent, vector, axial, pair,
      signSymmetry, interchange, dualityBridge, chargeDictionary,
      chargeInvariance, correlationBridge, dictionary, total, preserves,
      correlations⟩

theorem common_quotient_mechanism_realizes_explanation_transfer_bridge
    (framework : RocekVerlindeFramework T) :
    framework.toQuotientExplanationContext.ExplanationTransferBridge := by
  intro left right observable regime dual source
  rcases dual with ⟨rfl, rfl, rfl, _duality⟩
  rcases source with ⟨_regime, mechanism, rfl⟩
  exact ⟨rfl, mechanism, rfl⟩

theorem quotient_role_duality_yields_mapped_prediction_agreement
    (framework : RocekVerlindeFramework T)
    (established : framework.EstablishedQuotientConstruction) :
    framework.toQuotientExplanationContext.duality.MappedEmpiricalAgreementAt
      .vectorQuotient .axialQuotient framework.quotientRegime
        framework.selectedObservableSector := by
  simpa [toQuotientExplanationContext, descriptionForQuotientRole,
    translateObservableBetweenQuotientRoles] using
      framework.quotient_duality_yields_mapped_prediction_agreement established

theorem selected_quotient_construction_realizes_explanation_transfer
    (framework : RocekVerlindeFramework T)
    (established : framework.EstablishedQuotientConstruction) :
    framework.SelectedQuotientExplanationTransfer := by
  let context := framework.toQuotientExplanationContext
  have mechanism :=
    framework.established_quotient_construction_supplies_shared_explanation_mechanism
      established
  have mapped :=
    framework.quotient_role_duality_yields_mapped_prediction_agreement
      established
  have duality :
      context.duality.physicallyDual
        .vectorQuotient .axialQuotient framework.quotientRegime := by
    rcases established with
      ⟨_setup, _vector, _axial, _pair, _signSymmetry, _interchange,
        _dualityBridge, _chargeDictionary, _chargeInvariance,
        _correlationBridge, duality, _dictionary, _total, _preserves,
        _correlations⟩
    exact ⟨rfl, rfl, rfl, duality⟩
  have source :
      context.calculationExplains
        .vectorQuotient framework.selectedObservable
          framework.quotientRegime :=
    ⟨rfl, mechanism, rfl⟩
  have bridge : context.ExplanationTransferBridge :=
    framework.common_quotient_mechanism_realizes_explanation_transfer_bridge
  have target :=
    duality_transfers_explanation_only_through_explanatory_bridge
      context .vectorQuotient .axialQuotient framework.selectedObservable
        framework.quotientRegime duality source bridge
  exact ⟨mapped, duality, source, bridge, target⟩

theorem quotient_result_and_mechanism_realize_explanation_transfer
    (framework : RocekVerlindeFramework T)
    (established : framework.EstablishedQuotientConstruction)
    (mechanism : framework.SharedQuotientExplanationMechanism) :
    framework.SelectedQuotientExplanationTransfer := by
  let context := framework.toQuotientExplanationContext
  have mapped :=
    framework.quotient_role_duality_yields_mapped_prediction_agreement
      established
  have duality :
      context.duality.physicallyDual
        .vectorQuotient .axialQuotient framework.quotientRegime := by
    rcases established with
      ⟨_setup, _vector, _axial, _pair, _signSymmetry, _interchange,
        _dualityBridge, _chargeDictionary, _chargeInvariance,
        _correlationBridge, duality, _dictionary, _total, _preserves,
        _correlations⟩
    exact ⟨rfl, rfl, rfl, duality⟩
  have source :
      context.calculationExplains
        .vectorQuotient framework.selectedObservable
          framework.quotientRegime :=
    ⟨rfl, mechanism, rfl⟩
  have bridge : context.ExplanationTransferBridge :=
    framework.common_quotient_mechanism_realizes_explanation_transfer_bridge
  have target :=
    duality_transfers_explanation_only_through_explanatory_bridge
      context .vectorQuotient .axialQuotient framework.selectedObservable
        framework.quotientRegime duality source bridge
  exact ⟨mapped, duality, source, bridge, target⟩

def ModeAndSingularityLocalSetup
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.fixedPointOfIsometryAt
    framework.fixedPoint framework.selectedIsometry
      framework.compactGlobalRegime ∧
  framework.momentumModeAt
    framework.momentumMode framework.originalDescription
      framework.compactGlobalRegime ∧
  framework.windingModeAt
    framework.windingMode framework.dualDescription
      framework.compactGlobalRegime

def ModeAndSingularitySetup
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.EstablishedQuotientConstruction ∧
    framework.ModeAndSingularityLocalSetup

theorem quotient_result_and_mode_local_setup_yield_mode_setup
    (framework : RocekVerlindeFramework T)
    (quotient : framework.EstablishedQuotientConstruction)
    (localSetup : framework.ModeAndSingularityLocalSetup) :
    framework.ModeAndSingularitySetup :=
  ⟨quotient, localSetup⟩

def ModeAndSingularityCalculation
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.ModeAndSingularitySetup ->
    framework.dualBackgroundSingularAt
        framework.dualBackground framework.fixedPoint
          framework.compactGlobalRegime ∧
      framework.dualityMapsModeAt
        framework.momentumMode framework.windingMode
          framework.originalDescription framework.dualDescription
            framework.compactGlobalRegime ∧
      framework.mappedModeCorrelationsAgreeAt
        framework.momentumMode framework.windingMode
          framework.compactGlobalRegime

def EstablishedModeAndSingularityInterpretation
    (framework : RocekVerlindeFramework T) : Prop :=
  framework.ModeAndSingularitySetup ∧
    framework.dualBackgroundSingularAt
        framework.dualBackground framework.fixedPoint
          framework.compactGlobalRegime ∧
      framework.dualityMapsModeAt
        framework.momentumMode framework.windingMode
          framework.originalDescription framework.dualDescription
            framework.compactGlobalRegime ∧
      framework.mappedModeCorrelationsAgreeAt
        framework.momentumMode framework.windingMode
          framework.compactGlobalRegime

theorem fixed_points_and_modes_receive_dual_singularity_and_winding_meaning
    (framework : RocekVerlindeFramework T)
    (setup : framework.ModeAndSingularitySetup)
    (calculation : framework.ModeAndSingularityCalculation) :
    framework.EstablishedModeAndSingularityInterpretation :=
  ⟨setup, calculation setup⟩

def N2DualitySetup (framework : RocekVerlindeFramework T) : Prop :=
  framework.validity.validAt
      framework.originalDescription framework.n2Regime ∧
    framework.n2SigmaModelAt
      framework.n2OriginalAction framework.selectedSystem framework.n2Regime ∧
    framework.chiralSuperfieldAt
      framework.chiralField framework.n2OriginalAction framework.n2Regime ∧
    framework.twistedChiralSuperfieldAt
      framework.twistedChiralField framework.n2OriginalAction
        framework.n2Regime ∧
    framework.gaugeMultipletGaugesAt
      framework.ordinaryGaugeMultiplet framework.chiralField
        framework.n2ParentAction framework.n2Regime ∧
    framework.n2MultiplierConstrainsPureGaugeAt
      framework.twistedChiralField framework.ordinaryGaugeMultiplet
        framework.n2ParentAction framework.n2Regime

def N2DualityCalculation (framework : RocekVerlindeFramework T) : Prop :=
  framework.N2DualitySetup ->
    framework.integratingOutN2MultiplierRecoversAt
        framework.twistedChiralField framework.n2ParentAction
          framework.n2OriginalAction framework.n2Regime ∧
      framework.integratingOutGaugeMultipletProducesAt
        framework.ordinaryGaugeMultiplet framework.n2ParentAction
          framework.n2DualAction framework.n2Regime ∧
      framework.n2PotentialsAreLegendreTransformsAt
        framework.n2OriginalAction framework.n2DualAction framework.n2Regime

def EstablishedN2Duality (framework : RocekVerlindeFramework T) : Prop :=
  framework.N2DualitySetup ∧
    framework.integratingOutN2MultiplierRecoversAt
        framework.twistedChiralField framework.n2ParentAction
          framework.n2OriginalAction framework.n2Regime ∧
      framework.integratingOutGaugeMultipletProducesAt
        framework.ordinaryGaugeMultiplet framework.n2ParentAction
          framework.n2DualAction framework.n2Regime ∧
      framework.n2PotentialsAreLegendreTransformsAt
        framework.n2OriginalAction framework.n2DualAction framework.n2Regime

theorem n2_multiplier_and_gauge_eliminations_give_legendre_dual_models
    (framework : RocekVerlindeFramework T)
    (setup : framework.N2DualitySetup)
    (calculation : framework.N2DualityCalculation) :
    framework.EstablishedN2Duality :=
  ⟨setup, calculation setup⟩

def CompletePaperResult (framework : RocekVerlindeFramework T) : Prop :=
  framework.EstablishedBosonicDualReduction ∧
    framework.EstablishedOneLoopCorrection ∧
    framework.EstablishedCompactGlobalCompletion ∧
    framework.EstablishedQuotientConstruction ∧
    framework.SelectedQuotientExplanationTransfer ∧
      framework.EstablishedModeAndSingularityInterpretation ∧
      framework.EstablishedN2Duality

theorem paper_conclusions_from_distinct_routes
    (framework : RocekVerlindeFramework T)
    (bosonic : framework.EstablishedBosonicDualReduction)
    (oneLoop : framework.EstablishedOneLoopCorrection)
    (global : framework.EstablishedCompactGlobalCompletion)
    (quotients : framework.EstablishedQuotientConstruction)
    (explanationTransfer : framework.SelectedQuotientExplanationTransfer)
    (modes : framework.EstablishedModeAndSingularityInterpretation)
    (n2 : framework.EstablishedN2Duality) :
    framework.CompletePaperResult :=
  ⟨bosonic, oneLoop, global, quotients, explanationTransfer, modes, n2⟩

/-! ## Shared parent-action dual-reduction adapter -/

def toSharedParentActionDualReductionContext
    (framework : RocekVerlindeFramework T) :
    ParentActionDualReductionContext
      T.Description T.System T.Symmetry T.Action T.Action T.Action
        T.GaugeField T.Multiplier T.Regime where
  selectedDescription := framework.originalDescription
  selectedSystem := framework.selectedSystem
  selectedSymmetry := framework.selectedIsometry
  selectedOriginalAction := framework.originalAction
  selectedParentAction := framework.parentAction
  selectedDualAction := framework.dualAction
  selectedAuxiliaryField := framework.selectedGaugeField
  selectedConstraintField := framework.selectedMultiplier
  selectedRegime := framework.bosonicRegime
  validAt := fun description regime =>
    description = framework.originalDescription ∧
      regime = framework.bosonicRegime ∧
        framework.validity.validAt description regime
  systemDescribedByAt := fun system description original regime =>
    system = framework.selectedSystem ∧
      description = framework.originalDescription ∧
        original = framework.originalAction ∧
          regime = framework.bosonicRegime ∧
            framework.systemDescribedByAt system description original regime
  symmetryActsOnOriginalAt := fun symmetry original system regime =>
    symmetry = framework.selectedIsometry ∧
      original = framework.originalAction ∧
        system = framework.selectedSystem ∧
          regime = framework.bosonicRegime ∧
            framework.isometryOfActionAt symmetry original system regime
  parentGaugesSymmetryAt := fun parent symmetry original regime =>
    parent = framework.parentAction ∧
      symmetry = framework.selectedIsometry ∧
        original = framework.originalAction ∧
          regime = framework.bosonicRegime ∧
            framework.parentActionGaugesIsometryAt
              parent symmetry original regime
  constraintImposesAuxiliaryFlatnessAt :=
    fun constraint auxiliary parent regime =>
      constraint = framework.selectedMultiplier ∧
        auxiliary = framework.selectedGaugeField ∧
          parent = framework.parentAction ∧
            regime = framework.bosonicRegime ∧
              framework.multiplierConstrainsGaugeFlatnessAt
                constraint auxiliary parent regime
  gaugeFixingAdmissibleAt := fun auxiliary symmetry parent regime =>
    auxiliary = framework.selectedGaugeField ∧
      symmetry = framework.selectedIsometry ∧
        parent = framework.parentAction ∧
          regime = framework.bosonicRegime ∧
            framework.gaugeFixingAdmissibleAt
              auxiliary symmetry parent regime
  constraintEliminationRecoversOriginalAt :=
    fun constraint parent original regime =>
      constraint = framework.selectedMultiplier ∧
        parent = framework.parentAction ∧
          original = framework.originalAction ∧
            regime = framework.bosonicRegime ∧
              framework.integratingOutMultiplierRecoversAt
                constraint parent original regime
  auxiliaryEliminationProducesDualAt :=
    fun auxiliary parent dual regime =>
      auxiliary = framework.selectedGaugeField ∧
        parent = framework.parentAction ∧
          dual = framework.dualAction ∧
            regime = framework.bosonicRegime ∧
              framework.integratingOutGaugeFieldProducesAt
                auxiliary parent dual regime

def selectedParentActionDualReductionModel
    (framework : RocekVerlindeFramework T) :
    ParentActionDualReductionModel
      T.Description T.System T.Symmetry T.Action T.Action T.Action
        T.GaugeField T.Multiplier T.Regime :=
  framework.toSharedParentActionDualReductionContext.modelAt

theorem shared_parent_action_model_retains_paper_semantics
    (framework : RocekVerlindeFramework T) :
    framework.toSharedParentActionDualReductionContext
      |>.SelectedParentActionSemanticsAt
        framework.selectedParentActionDualReductionModel :=
  rfl

/-- The raw first-order setup and calculation make the shared route usable. -/
theorem bosonic_source_inputs_make_shared_parent_action_route_applicable
    (framework : RocekVerlindeFramework T)
    (setup : framework.BosonicDualReductionSetup)
    (calculation : framework.BosonicDualReductionCalculation) :
    framework.toSharedParentActionDualReductionContext
      |>.ParentActionDualReductionRouteApplicableAt
        framework.selectedParentActionDualReductionModel := by
  let context := framework.toSharedParentActionDualReductionContext
  let model := framework.selectedParentActionDualReductionModel
  rcases calculation setup with
    ⟨originalRecovery, dualProduction, _backgroundRules⟩
  rcases setup with
    ⟨valid, described, _sigma, symmetry, _metric, _torsion, _dilaton,
      parent, flatness, gaugeFixing⟩
  have selected : context.SelectedParentActionSemanticsAt model :=
    framework.shared_parent_action_model_retains_paper_semantics
  have sharedSetup : context.ParentActionReductionSetupAt model :=
    ⟨selected,
      ⟨rfl, rfl, valid⟩,
      ⟨rfl, rfl, rfl, rfl, described⟩,
      ⟨rfl, rfl, rfl, rfl, symmetry⟩,
      ⟨rfl, rfl, rfl, rfl, parent⟩,
      ⟨rfl, rfl, rfl, rfl, flatness⟩,
      ⟨rfl, rfl, rfl, rfl, gaugeFixing⟩⟩
  have originalCalculation : context.OriginalReductionCalculationAt model := by
    intro _
    exact ⟨rfl, rfl, rfl, rfl, originalRecovery⟩
  have dualCalculation : context.DualReductionCalculationAt model := by
    intro _
    exact ⟨rfl, rfl, rfl, rfl, dualProduction⟩
  exact context.inputs_make_parent_action_route_applicable
    sharedSetup originalCalculation dualCalculation

/--
Rocek and Verlinde's first-order source route directly realizes the two local
derivational reductions without consuming an established reduction endpoint.
-/
theorem
    bosonic_source_inputs_realize_both_parent_action_derivational_reductions
    (framework : RocekVerlindeFramework T)
    (setup : framework.BosonicDualReductionSetup)
    (calculation : framework.BosonicDualReductionCalculation) :
    framework.toSharedParentActionDualReductionContext
      |>.DirectSourceParentActionDualDerivationalReductionsAt
        framework.selectedParentActionDualReductionModel
        .abelianFirstOrderParentEliminations
        framework.RocekVerlindeParentActionDerivationObtains := by
  have route :=
    framework.bosonic_source_inputs_make_shared_parent_action_route_applicable
      setup calculation
  exact
    framework.toSharedParentActionDualReductionContext
      |>.source_derivation_and_applicable_route_realize_both_derivational_reductions
        framework.selectedParentActionDualReductionModel
        RocekVerlindeParentActionDerivation.abelianFirstOrderParentEliminations
        framework.RocekVerlindeParentActionDerivationObtains
        ⟨setup, calculation⟩ route

/--
The raw abelian first-order parent inputs structurally explain the paired
local original/dual output without consuming an established endpoint or
derivational reduction.
-/
theorem
    bosonic_source_inputs_realize_structural_parent_action_dual_reduction_explanation
    (framework : RocekVerlindeFramework T)
    (setup : framework.BosonicDualReductionSetup)
    (calculation : framework.BosonicDualReductionCalculation) :
    framework.toSharedParentActionDualReductionContext
      |>.DirectStructuralParentActionDualReductionExplanationAt
        framework.selectedParentActionDualReductionModel :=
  framework.toSharedParentActionDualReductionContext
    |>.applicable_route_realizes_structural_parent_action_dual_reduction_explanation
      (framework
        |>.bosonic_source_inputs_make_shared_parent_action_route_applicable
          setup calculation)

/--
The typed Rocek-Verlinde source reconstructs the raw shared parent-action
route rather than storing an established reduction or ordinary explanation.
-/
theorem
    bosonic_source_derivation_makes_shared_parent_action_route_applicable
    (framework : RocekVerlindeFramework T)
    (source :
      framework.RocekVerlindeParentActionDerivationObtains
        .abelianFirstOrderParentEliminations) :
    framework.toSharedParentActionDualReductionContext
      |>.ParentActionDualReductionRouteApplicableAt
        framework.selectedParentActionDualReductionModel := by
  rcases source with ⟨setup, calculation⟩
  exact
    framework.bosonic_source_inputs_make_shared_parent_action_route_applicable
      setup calculation

/--
The typed abelian source realizes the stronger source-sensitive explanation
without identifying it with de la Ossa-Quevedo's non-abelian construction.
-/
theorem
    bosonic_source_inputs_realize_source_structural_parent_action_dual_reduction_explanation
    (framework : RocekVerlindeFramework T)
    (source :
      framework.RocekVerlindeParentActionDerivationObtains
        .abelianFirstOrderParentEliminations) :
    framework.toSharedParentActionDualReductionContext
      |>.DirectSourceStructuralParentActionDualReductionExplanationAt
        framework.selectedParentActionDualReductionModel
        .abelianFirstOrderParentEliminations
        framework.RocekVerlindeParentActionDerivationObtains := by
  apply
    framework.toSharedParentActionDualReductionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_parent_action_dual_reduction_explanation
        framework.selectedParentActionDualReductionModel
        .abelianFirstOrderParentEliminations
        framework.RocekVerlindeParentActionDerivationObtains
  · exact source
  · exact
      framework.bosonic_source_derivation_makes_shared_parent_action_route_applicable
        source

theorem bosonic_inputs_make_shared_parent_action_route_applicable
    (framework : RocekVerlindeFramework T)
    (bosonic : framework.EstablishedBosonicDualReduction) :
    framework.toSharedParentActionDualReductionContext
      |>.ParentActionDualReductionRouteApplicableAt
        framework.selectedParentActionDualReductionModel := by
  let context := framework.toSharedParentActionDualReductionContext
  let model := framework.selectedParentActionDualReductionModel
  rcases bosonic with
    ⟨setup, originalRecovery, dualProduction, _backgroundRules⟩
  rcases setup with
    ⟨valid, described, _sigma, symmetry, _metric, _torsion, _dilaton,
      parent, flatness, gaugeFixing⟩
  have selected : context.SelectedParentActionSemanticsAt model :=
    framework.shared_parent_action_model_retains_paper_semantics
  have sharedSetup : context.ParentActionReductionSetupAt model :=
    ⟨selected,
      ⟨rfl, rfl, valid⟩,
      ⟨rfl, rfl, rfl, rfl, described⟩,
      ⟨rfl, rfl, rfl, rfl, symmetry⟩,
      ⟨rfl, rfl, rfl, rfl, parent⟩,
      ⟨rfl, rfl, rfl, rfl, flatness⟩,
      ⟨rfl, rfl, rfl, rfl, gaugeFixing⟩⟩
  have originalCalculation : context.OriginalReductionCalculationAt model := by
    intro _
    exact ⟨rfl, rfl, rfl, rfl, originalRecovery⟩
  have dualCalculation : context.DualReductionCalculationAt model := by
    intro _
    exact ⟨rfl, rfl, rfl, rfl, dualProduction⟩
  exact context.inputs_make_parent_action_route_applicable
    sharedSetup originalCalculation dualCalculation

theorem bosonic_route_realizes_shared_parent_action_dual_reduction
    (framework : RocekVerlindeFramework T)
    (bosonic : framework.EstablishedBosonicDualReduction) :
    framework.toSharedParentActionDualReductionContext
      |>.EstablishedParentActionDualReductionAt
        framework.selectedParentActionDualReductionModel :=
  framework.toSharedParentActionDualReductionContext
    |>.applicable_route_establishes_parent_action_dual_reduction
      (framework.bosonic_inputs_make_shared_parent_action_route_applicable
        bosonic)

/-- The two local eliminations realize separate derivational reductions. -/
theorem bosonic_parent_action_realizes_both_derivational_reductions
    (framework : RocekVerlindeFramework T)
    (bosonic : framework.EstablishedBosonicDualReduction) :
    framework.selectedParentActionDualReductionModel
      |>.DirectParentActionDualDerivationalReductionsAt :=
  framework.toSharedParentActionDualReductionContext
    |>.established_parent_action_reduction_realizes_both_derivational_reductions
      (framework.bosonic_route_realizes_shared_parent_action_dual_reduction
        bosonic)

theorem bosonic_route_exhibits_nonvacuous_shared_parent_action_dual_reduction
    (framework : RocekVerlindeFramework T)
    (bosonic : framework.EstablishedBosonicDualReduction) :
    framework.selectedParentActionDualReductionModel
      |>.NonvacuousParentActionDualReductionAt :=
  framework.toSharedParentActionDualReductionContext
    |>.established_parent_action_reduction_exhibits_nonvacuous_dual_reduction
      (framework.bosonic_route_realizes_shared_parent_action_dual_reduction
        bosonic)

def toParentActionDualReductionInterpretation
    (framework : RocekVerlindeFramework T) :
    ParentActionDualReductionInterpretation
      RocekVerlindeTheory RocekVerlindeWorld
      T.Description T.System T.Symmetry T.Action T.Action T.Action
        T.GaugeField T.Multiplier T.Regime where
  theoryUsesParentActionModel := fun theory model =>
    theory = .conformalSigmaModelDuality ∧
      model = framework.selectedParentActionDualReductionModel
  parentActionModelRepresentsWorld := fun model world =>
    world = .selectedCompactAbelianSigmaModel ∧
      model = framework.selectedParentActionDualReductionModel
  theoryClaim := fun _ model claim =>
    framework.toSharedParentActionDualReductionContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toSharedParentActionDualReductionContext.ClaimHoldsAt model claim

theorem parent_action_model_inputs_establish_theory_model_grounding
    (framework : RocekVerlindeFramework T)
    (setup : framework.BosonicDualReductionSetup) :
    framework.toSharedParentActionDualReductionContext
      |>.TheoryModelGroundingAt
        framework.toParentActionDualReductionInterpretation
        .conformalSigmaModelDuality .selectedCompactAbelianSigmaModel
        framework.selectedParentActionDualReductionModel := by
  let context := framework.toSharedParentActionDualReductionContext
  let model := framework.selectedParentActionDualReductionModel
  rcases setup with
    ⟨valid, described, _sigma, symmetry, _metric, _torsion, _dilaton,
      parent, flatness, gaugeFixing⟩
  have selected : context.SelectedParentActionSemanticsAt model :=
    framework.shared_parent_action_model_retains_paper_semantics
  have sharedSetup : context.ParentActionReductionSetupAt model :=
    ⟨selected,
      ⟨rfl, rfl, valid⟩,
      ⟨rfl, rfl, rfl, rfl, described⟩,
      ⟨rfl, rfl, rfl, rfl, symmetry⟩,
      ⟨rfl, rfl, rfl, rfl, parent⟩,
      ⟨rfl, rfl, rfl, rfl, flatness⟩,
      ⟨rfl, rfl, rfl, rfl, gaugeFixing⟩⟩
  apply framework.toSharedParentActionDualReductionContext
    |>.theory_model_inputs_establish_grounding
      framework.toParentActionDualReductionInterpretation
  · exact selected
  · exact sharedSetup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _ claim
    exact claim
  · intro _ claim
    exact claim

theorem bosonic_route_establishes_grounded_shared_parent_action_result
    (framework : RocekVerlindeFramework T)
    (bosonic : framework.EstablishedBosonicDualReduction) :
    framework.toSharedParentActionDualReductionContext
      |>.TheoryModelGroundedParentActionDualReductionAt
        framework.toParentActionDualReductionInterpretation
        .conformalSigmaModelDuality .selectedCompactAbelianSigmaModel
        framework.selectedParentActionDualReductionModel :=
  framework.toSharedParentActionDualReductionContext
    |>.established_and_grounding_establish_grounded_result
      (framework.bosonic_route_realizes_shared_parent_action_dual_reduction
        bosonic)
      (framework.parent_action_model_inputs_establish_theory_model_grounding
        bosonic.1)

theorem grounded_parent_action_result_transfers_every_shared_claim
    (framework : RocekVerlindeFramework T)
    (grounded :
      framework.toSharedParentActionDualReductionContext
        |>.TheoryModelGroundedParentActionDualReductionAt
          framework.toParentActionDualReductionInterpretation
          .conformalSigmaModelDuality .selectedCompactAbelianSigmaModel
          framework.selectedParentActionDualReductionModel) :
    forall claim,
      (framework.toSharedParentActionDualReductionContext
        |>.toTheoryModelContext
          framework.toParentActionDualReductionInterpretation
        |>.theoryEntails
          (ParentActionDualReductionContext.parentActionTheoryAt
            RocekVerlindeTheory.conformalSigmaModelDuality
            framework.selectedParentActionDualReductionModel)
          claim ()) ∧
      (framework.toSharedParentActionDualReductionContext
        |>.toTheoryModelContext
          framework.toParentActionDualReductionInterpretation
        |>.trueIn
          (ParentActionDualReductionContext.parentActionWorldAt
            RocekVerlindeWorld.selectedCompactAbelianSigmaModel
            framework.selectedParentActionDualReductionModel)
          claim ()) :=
  framework.toSharedParentActionDualReductionContext
    |>.grounded_parent_action_reduction_transfers_all_claims grounded

end RocekVerlindeFramework

namespace Countermodels

structure LocalDualValueReport where
  originalIsometryMetric : Real
  dualIsometryMetric : Real
  originalDilaton : Real
  dualDilaton : Real

def satisfiesInverseIsometryMetricRule
    (report : LocalDualValueReport) : Prop :=
  report.dualIsometryMetric = 1 / report.originalIsometryMetric

def satisfiesLogarithmicDilatonShift
    (report : LocalDualValueReport) : Prop :=
  report.dualDilaton =
    report.originalDilaton + Real.log report.originalIsometryMetric

def classicalOnlyValueReport : LocalDualValueReport where
  originalIsometryMetric := 1
  dualIsometryMetric := 1
  originalDilaton := 0
  dualDilaton := 1

/--
The classical inverse-metric rule can hold while the quantum logarithmic
dilaton shift fails, so equation (2.8) cannot be inferred from equation
(2.7) alone.
-/
theorem
    classical_inverse_metric_rule_does_not_supply_one_loop_dilaton_shift :
    satisfiesInverseIsometryMetricRule classicalOnlyValueReport ∧
      ¬satisfiesLogarithmicDilatonShift classicalOnlyValueReport := by
  norm_num [satisfiesInverseIsometryMetricRule,
    satisfiesLogarithmicDilatonShift, classicalOnlyValueReport]

structure ReducedParentActionConstructionReadout where
  isometryKillingNormValue : Real
  parentActionConstructionResidualValue : Real

def ReducedParentActionConstructionReadout.HasSelectedIsometry
    (readout : ReducedParentActionConstructionReadout) : Prop :=
  0 < readout.isometryKillingNormValue

def ReducedParentActionConstructionReadout.HasConstructedParentAction
    (readout : ReducedParentActionConstructionReadout) : Prop :=
  readout.parentActionConstructionResidualValue = 0

noncomputable def selectedIsometryWithoutConstructedParentAction :
    ReducedParentActionConstructionReadout where
  isometryKillingNormValue := 1
  parentActionConstructionResidualValue := 1

theorem an_isometry_does_not_supply_the_parent_action_construction :
    selectedIsometryWithoutConstructedParentAction.HasSelectedIsometry ∧
      ¬selectedIsometryWithoutConstructedParentAction.HasConstructedParentAction := by
  norm_num [ReducedParentActionConstructionReadout.HasSelectedIsometry,
    ReducedParentActionConstructionReadout.HasConstructedParentAction,
    selectedIsometryWithoutConstructedParentAction]

structure ReducedAbelianGlobalDualityReadout where
  originalReductionResidualValue : Real
  dualReductionResidualValue : Real
  unresolvedHolonomySectorCount : Nat

def ReducedAbelianGlobalDualityReadout.HasLocalDualReductions
    (readout : ReducedAbelianGlobalDualityReadout) : Prop :=
  readout.originalReductionResidualValue = 0 ∧
    readout.dualReductionResidualValue = 0

def ReducedAbelianGlobalDualityReadout.HasGlobalCFTHolonomyEquivalence
    (readout : ReducedAbelianGlobalDualityReadout) : Prop :=
  readout.unresolvedHolonomySectorCount = 0

noncomputable def localDualReductionsWithUnresolvedHolonomy :
    ReducedAbelianGlobalDualityReadout where
  originalReductionResidualValue := 0
  dualReductionResidualValue := 0
  unresolvedHolonomySectorCount := 1

theorem local_dual_reduction_does_not_supply_global_cft_equivalence :
    localDualReductionsWithUnresolvedHolonomy.HasLocalDualReductions ∧
      ¬localDualReductionsWithUnresolvedHolonomy.HasGlobalCFTHolonomyEquivalence := by
  norm_num [ReducedAbelianGlobalDualityReadout.HasLocalDualReductions,
    ReducedAbelianGlobalDualityReadout.HasGlobalCFTHolonomyEquivalence,
    localDualReductionsWithUnresolvedHolonomy]

structure ReducedConformalLoopOrderReadout where
  oneLoopBetaResidualValue : Real
  higherLoopBetaResidualValue : Real

def ReducedConformalLoopOrderReadout.HasOneLoopConformalTransfer
    (readout : ReducedConformalLoopOrderReadout) : Prop :=
  readout.oneLoopBetaResidualValue = 0

def ReducedConformalLoopOrderReadout.HasAllOrdersConformalTransfer
    (readout : ReducedConformalLoopOrderReadout) : Prop :=
  readout.higherLoopBetaResidualValue = 0

noncomputable def oneLoopConformalityWithHigherOrderCorrection :
    ReducedConformalLoopOrderReadout where
  oneLoopBetaResidualValue := 0
  higherLoopBetaResidualValue := 1

theorem one_loop_conformal_transfer_does_not_establish_all_orders :
    oneLoopConformalityWithHigherOrderCorrection.HasOneLoopConformalTransfer ∧
      ¬oneLoopConformalityWithHigherOrderCorrection.HasAllOrdersConformalTransfer := by
  norm_num [ReducedConformalLoopOrderReadout.HasOneLoopConformalTransfer,
    ReducedConformalLoopOrderReadout.HasAllOrdersConformalTransfer,
    oneLoopConformalityWithHigherOrderCorrection]

structure ReducedGaugingInterchangeReadout where
  signReversalResidualValue : Real
  vectorAxialInterchangeResidualValue : Real
  unmatchedGlobalWindingSectorCount : Nat

def ReducedGaugingInterchangeReadout.HasSignReversalMechanism
    (readout : ReducedGaugingInterchangeReadout) : Prop :=
  readout.signReversalResidualValue = 0

def ReducedGaugingInterchangeReadout.HasVectorAxialInterchange
    (readout : ReducedGaugingInterchangeReadout) : Prop :=
  readout.vectorAxialInterchangeResidualValue = 0

def ReducedGaugingInterchangeReadout.HasCompleteGlobalDuality
    (readout : ReducedGaugingInterchangeReadout) : Prop :=
  readout.unmatchedGlobalWindingSectorCount = 0

noncomputable def gaugingInterchangeWithUnmatchedWindingSector :
    ReducedGaugingInterchangeReadout where
  signReversalResidualValue := 0
  vectorAxialInterchangeResidualValue := 0
  unmatchedGlobalWindingSectorCount := 1

theorem sign_reversal_and_gauging_interchange_do_not_by_themselves_establish_global_duality :
    gaugingInterchangeWithUnmatchedWindingSector.HasSignReversalMechanism ∧
      gaugingInterchangeWithUnmatchedWindingSector.HasVectorAxialInterchange ∧
        ¬gaugingInterchangeWithUnmatchedWindingSector.HasCompleteGlobalDuality := by
  norm_num [ReducedGaugingInterchangeReadout.HasSignReversalMechanism,
    ReducedGaugingInterchangeReadout.HasVectorAxialInterchange,
    ReducedGaugingInterchangeReadout.HasCompleteGlobalDuality,
    gaugingInterchangeWithUnmatchedWindingSector]

structure ReducedChargeCorrelationReadout where
  originalLeftChargeValue : Real
  mappedLeftChargeValue : Real
  originalCorrelationValue : Real
  mappedCorrelationValue : Real

def ReducedChargeCorrelationReadout.HasLeftChargeDictionary
    (readout : ReducedChargeCorrelationReadout) : Prop :=
  readout.mappedLeftChargeValue = -readout.originalLeftChargeValue

def ReducedChargeCorrelationReadout.HasLeftChargeSignInvariance
    (readout : ReducedChargeCorrelationReadout) : Prop :=
  readout.mappedLeftChargeValue = readout.originalLeftChargeValue

def ReducedChargeCorrelationReadout.HasMappedCorrelationAgreement
    (readout : ReducedChargeCorrelationReadout) : Prop :=
  readout.mappedCorrelationValue = readout.originalCorrelationValue

noncomputable def chargeDictionaryWithoutSignOrCorrelationInvariance :
    ReducedChargeCorrelationReadout where
  originalLeftChargeValue := 1
  mappedLeftChargeValue := -1
  originalCorrelationValue := 1
  mappedCorrelationValue := 2

theorem a_left_charge_dictionary_without_sign_invariance_does_not_establish_correlation_agreement :
    chargeDictionaryWithoutSignOrCorrelationInvariance.HasLeftChargeDictionary ∧
      ¬chargeDictionaryWithoutSignOrCorrelationInvariance.HasLeftChargeSignInvariance ∧
        ¬chargeDictionaryWithoutSignOrCorrelationInvariance.HasMappedCorrelationAgreement := by
  norm_num [ReducedChargeCorrelationReadout.HasLeftChargeDictionary,
    ReducedChargeCorrelationReadout.HasLeftChargeSignInvariance,
    ReducedChargeCorrelationReadout.HasMappedCorrelationAgreement,
    chargeDictionaryWithoutSignOrCorrelationInvariance]

end Countermodels

end PhysicsLogic.Papers.RocekVerlinde1991
