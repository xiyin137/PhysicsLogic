import PhysicsLogic.Paradigm.ClassicalQuantum
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.Measurement
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Action-Phase Composition

Dirac 1933 and Feynman 1948 independently realize the following narrow
technical route. A selected history between endpoint configurations carries
a paper-local action. A local quantum amplitude has a phase determined by
that action, segment actions compose across a selected partition, and the
finite transition amplitude is obtained by integrating over intermediate
configurations. In a separately declared zero-parameter limit, a
paper-local stationary-phase calculation suppresses nonstationary
contributions and a bridge identifies the retained contribution with a
stationary-action history.

The component does not define complex exponentials, functional integration,
normalization, probability, wave functions, the Schroedinger equation,
operator algebra, or field-boundary functionals. Dirac's transformation
function and Feynman's path contribution remain different paper-local
amplitude constructions; the selected amplitudes themselves index the shared
phase and composition relations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.Measurement
open PhysicsLogic.Paradigm.ClassicalQuantum
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uSystem uConfiguration uHistory uPartition uAction uLocalAmplitude
  uComposedAmplitude uRegime uTheory uWorld uDerivation

/--
Proof-free ordinary structure for one action-phase route. The selected
physical data are retained, but no paper-local derivation, phase,
composition, cancellation, or stationary-action output is stored.
-/
structure ActionPhaseCompositionConstraint
    (System : Type uSystem)
    (Configuration : Type uConfiguration)
    (History : Type uHistory)
    (Partition : Type uPartition)
    (Action : Type uAction)
    (LocalAmplitude : Type uLocalAmplitude)
    (ComposedAmplitude : Type uComposedAmplitude)
    (Regime : Type uRegime) where
  system : System
  initialConfiguration : Configuration
  intermediateConfiguration : Configuration
  finalConfiguration : Configuration
  history : History
  partition : Partition
  action : Action
  localAmplitude : LocalAmplitude
  composedAmplitude : ComposedAmplitude
  regime : Regime

/--
Source-sensitive refinement of the ordinary action-phase constraint. It adds
one typed paper-local derivation without making provenance part of ordinary
physical explanation.
-/
structure ActionPhaseCompositionSourceConstraint
    (System : Type uSystem)
    (Configuration : Type uConfiguration)
    (History : Type uHistory)
    (Partition : Type uPartition)
    (Action : Type uAction)
    (LocalAmplitude : Type uLocalAmplitude)
    (ComposedAmplitude : Type uComposedAmplitude)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  actionPhaseConstraint :
    ActionPhaseCompositionConstraint
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The endpoint transition and stationary-action recovery selected by one
action-phase composition route, separated from the derivation explaining it.
-/
structure StationaryActionRecoveryPhenomenon
    (System : Type uSystem)
    (Configuration : Type uConfiguration)
    (History : Type uHistory)
    (Partition : Type uPartition)
    (Action : Type uAction)
    (ComposedAmplitude : Type uComposedAmplitude)
    (Regime : Type uRegime) where
  system : System
  initialConfiguration : Configuration
  finalConfiguration : Configuration
  history : History
  partition : Partition
  action : Action
  composedAmplitude : ComposedAmplitude
  regime : Regime

/--
The stationary-action description recovered in the explicit zero-parameter
limit. History, action, and system remain distinct physical roles.
-/
structure StationaryActionDescription
    (History : Type uHistory) (Action : Type uAction)
    (System : Type uSystem) where
  history : History
  action : Action
  system : System

structure ActionPhaseCompositionModel
    (System : Type uSystem)
    (Configuration : Type uConfiguration)
    (History : Type uHistory)
    (Partition : Type uPartition)
    (Action : Type uAction)
    (LocalAmplitude : Type uLocalAmplitude)
    (ComposedAmplitude : Type uComposedAmplitude)
    (Regime : Type uRegime) where
  system : System
  initialConfiguration : Configuration
  intermediateConfiguration : Configuration
  finalConfiguration : Configuration
  history : History
  partition : Partition
  action : Action
  localAmplitude : LocalAmplitude
  composedAmplitude : ComposedAmplitude
  regime : Regime
  validAt : System -> Regime -> Prop
  systemSelectedAt : System -> Regime -> Prop
  endpointsSelectedAt :
    Configuration -> Configuration -> System -> Regime -> Prop
  partitionSelectsIntermediateAt :
    Partition -> Configuration -> System -> Regime -> Prop
  historyConnectsEndpointsAt :
    History -> Configuration -> Configuration -> System -> Regime -> Prop
  actionAssignedToHistoryAt :
    Action -> History -> System -> Regime -> Prop
  actionAdditiveOverPartitionAt :
    Action -> History -> Partition -> System -> Regime -> Prop
  localAmplitudeHasActionPhaseAt :
    LocalAmplitude -> Action -> History -> System -> Regime -> Prop
  intermediateCompositionCalculatedAt :
    ComposedAmplitude -> LocalAmplitude -> Partition -> Configuration ->
      System -> Regime -> Prop
  composedAmplitudeRepresentsEndpointTransitionAt :
    ComposedAmplitude -> Configuration -> Configuration -> System ->
      Regime -> Prop
  zeroParameterLimitAt : System -> Regime -> Prop
  nonstationaryContributionsCancelAt :
    ComposedAmplitude -> Partition -> System -> Regime -> Prop
  stationaryContributionCalculatedAt :
    History -> Action -> Partition -> System -> Regime -> Prop
  stationaryContributionRepresentsStationaryActionAt :
    History -> Action -> System -> Regime -> Prop
  stationaryHistoryAt : History -> Action -> System -> Regime -> Prop

/--
Value-bearing boundary data for the distinction between finite-small-Planck
stationary-phase dominance and exact stationary action in a zero-parameter
limit. The selected phase/composition indices remain explicit; the action
scale, nonstationary variation, cancellation residual, and two stationarity
residuals make the approximation and limiting claims independently testable.
-/
structure ActionPhaseLimitBoundaryReadout
    (System : Type uSystem)
    (Configuration : Type uConfiguration)
    (History : Type uHistory)
    (Partition : Type uPartition)
    (Action : Type uAction)
    (LocalAmplitude : Type uLocalAmplitude)
    (ComposedAmplitude : Type uComposedAmplitude)
    (Regime : Type uRegime) where
  system : System
  initialConfiguration : Configuration
  intermediateConfiguration : Configuration
  finalConfiguration : Configuration
  history : History
  partition : Partition
  action : Action
  localAmplitude : LocalAmplitude
  composedAmplitude : ComposedAmplitude
  regime : Regime
  finitePlanckValue : ℝ
  actionScaleValue : ℝ
  nonstationaryActionVariationValue : ℝ
  cancellationResidualValue : ℝ
  finiteStationarityResidualValue : ℝ
  approximationToleranceValue : ℝ
  limitPlanckValue : ℝ
  limitStationarityResidualValue : ℝ

namespace ActionPhaseLimitBoundaryReadout

variable
  {System : Type uSystem}
  {Configuration : Type uConfiguration}
  {History : Type uHistory}
  {Partition : Type uPartition}
  {Action : Type uAction}
  {LocalAmplitude : Type uLocalAmplitude}
  {ComposedAmplitude : Type uComposedAmplitude}
  {Regime : Type uRegime}

/--
Finite-small stationary-phase dominance: nonstationary action variations
are large on the Planck scale, their residual contribution is bounded, and
the surviving stationarity residual need only lie within a positive
approximation tolerance.
-/
def HasFiniteSmallStationaryPhaseAt
    (readout : ActionPhaseLimitBoundaryReadout
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  0 < readout.finitePlanckValue ∧
    readout.finitePlanckValue < readout.actionScaleValue ∧
      readout.finitePlanckValue <
        readout.nonstationaryActionVariationValue ∧
        0 ≤ readout.cancellationResidualValue ∧
          readout.cancellationResidualValue < 1 ∧
            0 < readout.approximationToleranceValue ∧
              |readout.finiteStationarityResidualValue| ≤
                readout.approximationToleranceValue

/-- The distinct exact endpoint: zero Planck parameter and zero action derivative. -/
def HasZeroParameterStationaryActionAt
    (readout : ActionPhaseLimitBoundaryReadout
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  readout.limitPlanckValue = 0 ∧
    readout.limitStationarityResidualValue = 0

end ActionPhaseLimitBoundaryReadout

/--
Value-level boundary data for the distinction shared by Dirac's
transformation-function composition and Feynman's time-sliced path sum. A
nonzero normalization and an explicit action phase determine the selected
local contribution; the value of the intermediate composition is a separate
input and need not equal the selected endpoint amplitude.
-/
structure ActionPhaseCompositionBoundaryReadout where
  planckValue : Real
  actionValue : Real
  phaseNormalizationValue : Complex
  localAmplitudeValue : Complex
  composedEndpointAmplitudeValue : Complex
  intermediateCompositionValue : Complex

namespace ActionPhaseCompositionBoundaryReadout

/-- The selected local amplitude has the normalized action-phase form. -/
def HasLocalActionPhaseAt
    (readout : ActionPhaseCompositionBoundaryReadout) : Prop :=
  0 < readout.planckValue ∧
    readout.phaseNormalizationValue ≠ 0 ∧
      readout.localAmplitudeValue =
        readout.phaseNormalizationValue *
          Complex.exp
            (Complex.I * (readout.actionValue : Complex) /
              (readout.planckValue : Complex))

/-- The separately calculated intermediate composition gives the endpoint amplitude. -/
def HasIntermediateCompositionAt
    (readout : ActionPhaseCompositionBoundaryReadout) : Prop :=
  readout.composedEndpointAmplitudeValue =
    readout.intermediateCompositionValue

end ActionPhaseCompositionBoundaryReadout

namespace ActionPhaseCompositionModel

variable
  {System : Type uSystem}
  {Configuration : Type uConfiguration}
  {History : Type uHistory}
  {Partition : Type uPartition}
  {Action : Type uAction}
  {LocalAmplitude : Type uLocalAmplitude}
  {ComposedAmplitude : Type uComposedAmplitude}
  {Regime : Type uRegime}

/--
The boundary readout retains every selected phase/composition index and the
inhabited setup, phase, composition, and cancellation facts of one model.
Its exact zero-parameter stationary-action endpoint is equivalent to the
model's limiting premise and stationary-action conclusions.
-/
def MatchesActionPhaseLimitBoundaryAt
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime)
    (readout : ActionPhaseLimitBoundaryReadout
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  readout.system = model.system ∧
    readout.initialConfiguration = model.initialConfiguration ∧
      readout.intermediateConfiguration =
        model.intermediateConfiguration ∧
        readout.finalConfiguration = model.finalConfiguration ∧
          readout.history = model.history ∧
            readout.partition = model.partition ∧
              readout.action = model.action ∧
                readout.localAmplitude = model.localAmplitude ∧
                  readout.composedAmplitude = model.composedAmplitude ∧
                    readout.regime = model.regime ∧
                      model.validAt model.system model.regime ∧
                        model.systemSelectedAt model.system model.regime ∧
                          model.endpointsSelectedAt
                              model.initialConfiguration
                                model.finalConfiguration model.system
                                  model.regime ∧
                            model.partitionSelectsIntermediateAt
                                model.partition
                                  model.intermediateConfiguration
                                    model.system model.regime ∧
                              model.historyConnectsEndpointsAt model.history
                                  model.initialConfiguration
                                    model.finalConfiguration model.system
                                      model.regime ∧
                                model.actionAssignedToHistoryAt model.action
                                    model.history model.system model.regime ∧
                                  model.actionAdditiveOverPartitionAt
                                      model.action model.history
                                        model.partition model.system
                                          model.regime ∧
                                    model.localAmplitudeHasActionPhaseAt
                                        model.localAmplitude model.action
                                          model.history model.system
                                            model.regime ∧
                                      model.intermediateCompositionCalculatedAt
                                          model.composedAmplitude
                                            model.localAmplitude
                                              model.partition
                                                model.intermediateConfiguration
                                                  model.system model.regime ∧
                                        model.composedAmplitudeRepresentsEndpointTransitionAt
                                            model.composedAmplitude
                                              model.initialConfiguration
                                                model.finalConfiguration
                                                  model.system model.regime ∧
                                          model.nonstationaryContributionsCancelAt
                                              model.composedAmplitude
                                                model.partition model.system
                                                  model.regime ∧
                                            (readout.HasZeroParameterStationaryActionAt ↔
                                              model.zeroParameterLimitAt
                                                  model.system model.regime ∧
                                                model.stationaryContributionRepresentsStationaryActionAt
                                                    model.history model.action
                                                      model.system model.regime ∧
                                                  model.stationaryHistoryAt
                                                    model.history model.action
                                                      model.system model.regime)

/--
The complete inhabited action-phase route at one selected model.

This proposition states the setup, phase, intermediate composition,
zero-parameter limit, cancellation calculation, and stationary-action
conclusion directly at the same physical indices. It is deliberately stronger
than the implication-valued paper-local calculation contracts, which remain
useful for recording what a calculation would establish under its stated
premises.
-/
def NonvacuousActionPhaseCompositionAt
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  model.validAt model.system model.regime ∧
    model.systemSelectedAt model.system model.regime ∧
      model.endpointsSelectedAt model.initialConfiguration
          model.finalConfiguration model.system model.regime ∧
        model.partitionSelectsIntermediateAt model.partition
            model.intermediateConfiguration model.system model.regime ∧
          model.historyConnectsEndpointsAt model.history
              model.initialConfiguration model.finalConfiguration
                model.system model.regime ∧
            model.actionAssignedToHistoryAt
                model.action model.history model.system model.regime ∧
              model.actionAdditiveOverPartitionAt
                  model.action model.history model.partition model.system
                    model.regime ∧
                model.localAmplitudeHasActionPhaseAt
                    model.localAmplitude model.action model.history
                      model.system model.regime ∧
                  model.intermediateCompositionCalculatedAt
                      model.composedAmplitude model.localAmplitude
                        model.partition model.intermediateConfiguration
                          model.system model.regime ∧
                    model.composedAmplitudeRepresentsEndpointTransitionAt
                        model.composedAmplitude model.initialConfiguration
                          model.finalConfiguration model.system model.regime ∧
                      model.zeroParameterLimitAt
                          model.system model.regime ∧
                        model.nonstationaryContributionsCancelAt
                            model.composedAmplitude model.partition
                              model.system model.regime ∧
                          model.stationaryContributionCalculatedAt
                              model.history model.action model.partition
                                model.system model.regime ∧
                            model.stationaryContributionRepresentsStationaryActionAt
                                model.history model.action model.system
                                  model.regime ∧
                              model.stationaryHistoryAt
                                model.history model.action model.system
                                  model.regime

/-- The stationary-action description selected by this model. -/
def selectedStationaryActionDescription
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) :
    StationaryActionDescription History Action System where
  history := model.history
  action := model.action
  system := model.system

/-- The exact ordinary constraint selected by one action-phase model. -/
def selectedActionPhaseCompositionConstraint
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) :
    ActionPhaseCompositionConstraint
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime where
  system := model.system
  initialConfiguration := model.initialConfiguration
  intermediateConfiguration := model.intermediateConfiguration
  finalConfiguration := model.finalConfiguration
  history := model.history
  partition := model.partition
  action := model.action
  localAmplitude := model.localAmplitude
  composedAmplitude := model.composedAmplitude
  regime := model.regime

/-- The exact source-sensitive constraint selected by one action-phase model. -/
def selectedActionPhaseCompositionSourceConstraint
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ActionPhaseCompositionSourceConstraint
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime Derivation where
  actionPhaseConstraint := model.selectedActionPhaseCompositionConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact output-side stationary-action phenomenon selected by a model. -/
def selectedStationaryActionRecoveryPhenomenon
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) :
    StationaryActionRecoveryPhenomenon
      System Configuration History Partition Action ComposedAmplitude
        Regime where
  system := model.system
  initialConfiguration := model.initialConfiguration
  finalConfiguration := model.finalConfiguration
  history := model.history
  partition := model.partition
  action := model.action
  composedAmplitude := model.composedAmplitude
  regime := model.regime

/--
Controlled classical-recovery semantics for the exact zero-parameter branch
of the shared action-phase route. The finite-small-parameter approximation is
not a control condition here. Phase and composition make the quantum
description valid, the zero limit controls the comparison, stationary-phase
cancellation is the recovery calculation, and stationary action is the
recovered classical behavior.
-/
def toZeroLimitClassicalRecoveryContext
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) :
    ClassicalRecoveryContext
      (ActionPhaseCompositionModel
        System Configuration History Partition Action LocalAmplitude
          ComposedAmplitude Regime)
      (StationaryActionDescription History Action System)
      Regime Regime where
  classicalDescriptionOf := fun candidate =>
    candidate.selectedStationaryActionDescription
  quantumDescriptionValidAt := fun candidate quantumRegime =>
    candidate = model ∧
      quantumRegime = model.regime ∧
        candidate.validAt candidate.system quantumRegime ∧
          candidate.systemSelectedAt candidate.system quantumRegime ∧
            candidate.endpointsSelectedAt
                candidate.initialConfiguration candidate.finalConfiguration
                  candidate.system quantumRegime ∧
              candidate.partitionSelectsIntermediateAt
                  candidate.partition candidate.intermediateConfiguration
                    candidate.system quantumRegime ∧
                candidate.historyConnectsEndpointsAt
                    candidate.history candidate.initialConfiguration
                      candidate.finalConfiguration candidate.system
                        quantumRegime ∧
                  candidate.actionAssignedToHistoryAt
                      candidate.action candidate.history candidate.system
                        quantumRegime ∧
                    candidate.actionAdditiveOverPartitionAt
                        candidate.action candidate.history candidate.partition
                          candidate.system quantumRegime ∧
                      candidate.localAmplitudeHasActionPhaseAt
                          candidate.localAmplitude candidate.action
                            candidate.history candidate.system quantumRegime ∧
                        candidate.intermediateCompositionCalculatedAt
                            candidate.composedAmplitude candidate.localAmplitude
                              candidate.partition
                                candidate.intermediateConfiguration
                                  candidate.system quantumRegime ∧
                          candidate.composedAmplitudeRepresentsEndpointTransitionAt
                            candidate.composedAmplitude
                              candidate.initialConfiguration
                                candidate.finalConfiguration candidate.system
                                  quantumRegime
  controlConditionAt := fun candidate quantumRegime classicalRegime =>
    candidate = model ∧
      quantumRegime = model.regime ∧
        classicalRegime = model.regime ∧
          candidate.zeroParameterLimitAt candidate.system quantumRegime
  recoveryCalculationAt :=
    fun candidate classical quantumRegime classicalRegime =>
      candidate = model ∧
        classical = candidate.selectedStationaryActionDescription ∧
          quantumRegime = model.regime ∧
            classicalRegime = model.regime ∧
              candidate.nonstationaryContributionsCancelAt
                  candidate.composedAmplitude candidate.partition
                    candidate.system quantumRegime ∧
                candidate.stationaryContributionCalculatedAt
                  classical.history classical.action candidate.partition
                    classical.system quantumRegime
  classicalBehaviorAt := fun classical classicalRegime =>
    classical = model.selectedStationaryActionDescription ∧
      classicalRegime = model.regime ∧
        model.stationaryContributionRepresentsStationaryActionAt
            classical.history classical.action classical.system
              classicalRegime ∧
          model.stationaryHistoryAt
            classical.history classical.action classical.system
              classicalRegime

/--
The selected action-phase model realizes controlled classical recovery only
through its explicit zero-parameter branch.
-/
def DirectZeroLimitClassicalRecoveryAt
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  model.toZeroLimitClassicalRecoveryContext.EstablishedAt
    model model.regime model.regime

theorem nonvacuous_action_phase_realizes_zero_limit_classical_recovery
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime)
    (result : model.NonvacuousActionPhaseCompositionAt) :
    model.DirectZeroLimitClassicalRecoveryAt := by
  rcases result with
    ⟨valid, systemSelected, endpoints, partitionSelection, historyConnection,
      assigned, additive, phase, composition, endpoint, zeroLimit,
      cancellation, stationary, stationaryAction, stationaryHistory⟩
  apply applicable_route_establishes_controlled_classical_recovery
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact
      ⟨rfl, rfl, valid, systemSelected, endpoints, partitionSelection,
        historyConnection, assigned, additive, phase, composition, endpoint⟩
  · exact ⟨rfl, rfl, rfl, zeroLimit⟩
  · exact ⟨rfl, rfl, rfl, rfl, cancellation, stationary⟩
  · intro _setup _calculation
    exact ⟨rfl, rfl, stationaryAction, stationaryHistory⟩

end ActionPhaseCompositionModel

structure ActionPhaseCompositionTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (Configuration : Type uConfiguration)
    (History : Type uHistory)
    (Partition : Type uPartition)
    (Action : Type uAction)
    (LocalAmplitude : Type uLocalAmplitude)
    (ComposedAmplitude : Type uComposedAmplitude)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    ActionPhaseCompositionModel System Configuration History Partition Action
      LocalAmplitude ComposedAmplitude Regime

structure ActionPhaseCompositionWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (Configuration : Type uConfiguration)
    (History : Type uHistory)
    (Partition : Type uPartition)
    (Action : Type uAction)
    (LocalAmplitude : Type uLocalAmplitude)
    (ComposedAmplitude : Type uComposedAmplitude)
    (Regime : Type uRegime) where
  world : World
  model :
    ActionPhaseCompositionModel System Configuration History Partition Action
      LocalAmplitude ComposedAmplitude Regime

inductive ActionPhaseCompositionClaim where
  | selectedActionPhaseSemantics
  | selectedActionPhaseSetup
  | validRegime
  | selectedSystem
  | selectedEndpoints
  | selectedIntermediatePartition
  | selectedHistory
  | assignedAction
  | additiveAction
  | localActionPhase
  | intermediateComposition
  | composedEndpointAmplitude
  | classicalLimitSetup
  | nonstationaryCancellation
  | stationaryContribution
  | stationaryActionBridge
  | stationaryHistory
  | routeApplicable
  | establishedActionPhaseComposition
deriving DecidableEq, Repr

structure ActionPhaseCompositionInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (Configuration : Type uConfiguration)
    (History : Type uHistory)
    (Partition : Type uPartition)
    (Action : Type uAction)
    (LocalAmplitude : Type uLocalAmplitude)
    (ComposedAmplitude : Type uComposedAmplitude)
    (Regime : Type uRegime) where
  theoryUsesActionPhaseModel :
    Theory ->
      ActionPhaseCompositionModel System Configuration History Partition
        Action LocalAmplitude ComposedAmplitude Regime -> Prop
  actionPhaseModelRepresentsWorld :
    ActionPhaseCompositionModel System Configuration History Partition Action
        LocalAmplitude ComposedAmplitude Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      ActionPhaseCompositionModel System Configuration History Partition
          Action LocalAmplitude ComposedAmplitude Regime ->
        ActionPhaseCompositionClaim -> Prop
  physicalClaim :
    World ->
      ActionPhaseCompositionModel System Configuration History Partition
          Action LocalAmplitude ComposedAmplitude Regime ->
        ActionPhaseCompositionClaim -> Prop

/--
The semantic context owns the ten physical selections
that determine its unique paper-adapter model. Relation fields then state the
paper-local predicates evaluated on those selections.
-/
structure ActionPhaseCompositionContext
    (System : Type uSystem)
    (Configuration : Type uConfiguration)
    (History : Type uHistory)
    (Partition : Type uPartition)
    (Action : Type uAction)
    (LocalAmplitude : Type uLocalAmplitude)
    (ComposedAmplitude : Type uComposedAmplitude)
    (Regime : Type uRegime) where
  selectedSystem : System
  selectedInitialConfiguration : Configuration
  selectedIntermediateConfiguration : Configuration
  selectedFinalConfiguration : Configuration
  selectedHistory : History
  selectedPartition : Partition
  selectedAction : Action
  selectedLocalAmplitude : LocalAmplitude
  selectedComposedAmplitude : ComposedAmplitude
  selectedRegime : Regime
  validAt : System -> Regime -> Prop
  systemSelectedAt : System -> Regime -> Prop
  endpointsSelectedAt :
    Configuration -> Configuration -> System -> Regime -> Prop
  partitionSelectsIntermediateAt :
    Partition -> Configuration -> System -> Regime -> Prop
  historyConnectsEndpointsAt :
    History -> Configuration -> Configuration -> System -> Regime -> Prop
  actionAssignedToHistoryAt :
    Action -> History -> System -> Regime -> Prop
  actionAdditiveOverPartitionAt :
    Action -> History -> Partition -> System -> Regime -> Prop
  localAmplitudeHasActionPhaseAt :
    LocalAmplitude -> Action -> History -> System -> Regime -> Prop
  intermediateCompositionCalculatedAt :
    ComposedAmplitude -> LocalAmplitude -> Partition -> Configuration ->
      System -> Regime -> Prop
  composedAmplitudeRepresentsEndpointTransitionAt :
    ComposedAmplitude -> Configuration -> Configuration -> System ->
      Regime -> Prop
  zeroParameterLimitAt : System -> Regime -> Prop
  nonstationaryContributionsCancelAt :
    ComposedAmplitude -> Partition -> System -> Regime -> Prop
  stationaryContributionCalculatedAt :
    History -> Action -> Partition -> System -> Regime -> Prop
  stationaryContributionRepresentsStationaryActionAt :
    History -> Action -> System -> Regime -> Prop
  stationaryHistoryAt : History -> Action -> System -> Regime -> Prop

namespace ActionPhaseCompositionContext

variable
  {System : Type uSystem}
  {Configuration : Type uConfiguration}
  {History : Type uHistory}
  {Partition : Type uPartition}
  {Action : Type uAction}
  {LocalAmplitude : Type uLocalAmplitude}
  {ComposedAmplitude : Type uComposedAmplitude}
  {Regime : Type uRegime}
  (context : ActionPhaseCompositionContext
    System Configuration History Partition Action LocalAmplitude
      ComposedAmplitude Regime)

def modelAt
    (system : System)
    (initialConfiguration intermediateConfiguration finalConfiguration :
      Configuration)
    (history : History)
    (partition : Partition)
    (action : Action)
    (localAmplitude : LocalAmplitude)
    (composedAmplitude : ComposedAmplitude)
    (regime : Regime) :
    ActionPhaseCompositionModel System Configuration History Partition Action
      LocalAmplitude ComposedAmplitude Regime where
  system := system
  initialConfiguration := initialConfiguration
  intermediateConfiguration := intermediateConfiguration
  finalConfiguration := finalConfiguration
  history := history
  partition := partition
  action := action
  localAmplitude := localAmplitude
  composedAmplitude := composedAmplitude
  regime := regime
  validAt := context.validAt
  systemSelectedAt := context.systemSelectedAt
  endpointsSelectedAt := context.endpointsSelectedAt
  partitionSelectsIntermediateAt := context.partitionSelectsIntermediateAt
  historyConnectsEndpointsAt := context.historyConnectsEndpointsAt
  actionAssignedToHistoryAt := context.actionAssignedToHistoryAt
  actionAdditiveOverPartitionAt := context.actionAdditiveOverPartitionAt
  localAmplitudeHasActionPhaseAt := context.localAmplitudeHasActionPhaseAt
  intermediateCompositionCalculatedAt :=
    context.intermediateCompositionCalculatedAt
  composedAmplitudeRepresentsEndpointTransitionAt :=
    context.composedAmplitudeRepresentsEndpointTransitionAt
  zeroParameterLimitAt := context.zeroParameterLimitAt
  nonstationaryContributionsCancelAt :=
    context.nonstationaryContributionsCancelAt
  stationaryContributionCalculatedAt :=
    context.stationaryContributionCalculatedAt
  stationaryContributionRepresentsStationaryActionAt :=
    context.stationaryContributionRepresentsStationaryActionAt
  stationaryHistoryAt := context.stationaryHistoryAt

/--
The unique action-phase model fixed by the context's ten selected physical
values.
-/
def selectedModel :
    ActionPhaseCompositionModel System Configuration History Partition Action
      LocalAmplitude ComposedAmplitude Regime :=
  context.modelAt
    context.selectedSystem context.selectedInitialConfiguration
      context.selectedIntermediateConfiguration context.selectedFinalConfiguration
        context.selectedHistory context.selectedPartition context.selectedAction
          context.selectedLocalAmplitude context.selectedComposedAmplitude
            context.selectedRegime

def SelectedActionPhaseSemanticsAt
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  model = context.selectedModel

def ActionPhaseSetupAt
    (_context : ActionPhaseCompositionContext
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime)
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  model.validAt model.system model.regime ∧
    model.systemSelectedAt model.system model.regime ∧
      model.endpointsSelectedAt model.initialConfiguration
          model.finalConfiguration model.system model.regime ∧
        model.partitionSelectsIntermediateAt model.partition
            model.intermediateConfiguration model.system model.regime ∧
          model.historyConnectsEndpointsAt model.history
            model.initialConfiguration model.finalConfiguration
              model.system model.regime

def ActionPhaseCalculationAt
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  context.ActionPhaseSetupAt model ->
    model.actionAssignedToHistoryAt
        model.action model.history model.system model.regime ∧
      model.localAmplitudeHasActionPhaseAt
        model.localAmplitude model.action model.history model.system model.regime

def IntermediateCompositionCalculationAt
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  context.ActionPhaseSetupAt model ->
    model.actionAssignedToHistoryAt
        model.action model.history model.system model.regime ->
      model.localAmplitudeHasActionPhaseAt
          model.localAmplitude model.action model.history model.system
            model.regime ->
        model.actionAdditiveOverPartitionAt
            model.action model.history model.partition model.system
              model.regime ∧
          model.intermediateCompositionCalculatedAt
              model.composedAmplitude model.localAmplitude model.partition
                model.intermediateConfiguration model.system model.regime ∧
            model.composedAmplitudeRepresentsEndpointTransitionAt
              model.composedAmplitude model.initialConfiguration
                model.finalConfiguration model.system model.regime

def ClassicalLimitSetupAt
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  context.ActionPhaseSetupAt model ∧
    model.zeroParameterLimitAt model.system model.regime

/--
The exact pre-output setup used for theory/model/world grounding. It fixes the
context-selected model, its valid endpoint/history/partition setup, and the
declared zero-parameter limit. It assumes no action phase, composition,
cancellation, or stationary-action output.
-/
def SelectedActionPhaseCompositionSetupAt
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  context.SelectedActionPhaseSemanticsAt model ∧
    context.ClassicalLimitSetupAt model

def StationaryPhaseCalculationAt
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  context.ClassicalLimitSetupAt model ->
    model.localAmplitudeHasActionPhaseAt
        model.localAmplitude model.action model.history model.system
          model.regime ->
      model.intermediateCompositionCalculatedAt
          model.composedAmplitude model.localAmplitude model.partition
            model.intermediateConfiguration model.system model.regime ->
        model.nonstationaryContributionsCancelAt
            model.composedAmplitude model.partition model.system model.regime ∧
          model.stationaryContributionCalculatedAt
            model.history model.action model.partition model.system model.regime

def StationaryActionBridgeAt
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  context.ClassicalLimitSetupAt model ->
    model.stationaryContributionCalculatedAt
        model.history model.action model.partition model.system model.regime ->
      model.stationaryContributionRepresentsStationaryActionAt
          model.history model.action model.system model.regime ∧
        model.stationaryHistoryAt
          model.history model.action model.system model.regime

def ActionPhaseCompositionRouteApplicableAt
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  context.SelectedActionPhaseSemanticsAt model ∧
    context.ActionPhaseSetupAt model ∧
      context.ActionPhaseCalculationAt model ∧
        context.IntermediateCompositionCalculationAt model ∧
          context.ClassicalLimitSetupAt model ∧
            context.StationaryPhaseCalculationAt model ∧
              context.StationaryActionBridgeAt model

/--
Direct occurrence of the composed endpoint transition and exact
zero-parameter stationary-action recovery.
-/
def SelectedStationaryActionRecoveryPhenomenonAt
    (_context : ActionPhaseCompositionContext
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime)
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  model.composedAmplitudeRepresentsEndpointTransitionAt
      model.composedAmplitude model.initialConfiguration
        model.finalConfiguration model.system model.regime ∧
    model.zeroParameterLimitAt model.system model.regime ∧
      model.nonstationaryContributionsCancelAt
          model.composedAmplitude model.partition model.system model.regime ∧
        model.stationaryContributionCalculatedAt
            model.history model.action model.partition model.system
              model.regime ∧
          model.stationaryContributionRepresentsStationaryActionAt
              model.history model.action model.system model.regime ∧
            model.stationaryHistoryAt
              model.history model.action model.system model.regime

/--
The full action-phase route is the ordinary explanatory constraint. The
endpoint and stationary-action outputs are not explanatory premises, and
paper provenance is retained only by the source-sensitive refinement below.
-/
def toStructuralExplanationContext
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) :
    StructuralExplanationContext
      (ActionPhaseCompositionModel
        System Configuration History Partition Action LocalAmplitude
          ComposedAmplitude Regime)
      (ActionPhaseCompositionConstraint
        System Configuration History Partition Action LocalAmplitude
          ComposedAmplitude Regime)
      (StationaryActionRecoveryPhenomenon
        System Configuration History Partition Action ComposedAmplitude
          Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedActionPhaseCompositionConstraint ∧
        regime = model.regime ∧
          context.ActionPhaseCompositionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedStationaryActionRecoveryPhenomenon ∧
        regime = model.regime ∧
          context.SelectedStationaryActionRecoveryPhenomenonAt candidate

/-- Ordinary structural explanation of stationary-action recovery. -/
def DirectStructuralStationaryActionRecoveryExplanationAt
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedStationaryActionRecoveryPhenomenon model.regime

def toSourceSensitiveStructuralExplanationContext
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (ActionPhaseCompositionModel
        System Configuration History Partition Action LocalAmplitude
          ComposedAmplitude Regime)
      (ActionPhaseCompositionSourceConstraint
        System Configuration History Partition Action LocalAmplitude
          ComposedAmplitude Regime Derivation)
      (StationaryActionRecoveryPhenomenon
        System Configuration History Partition Action ComposedAmplitude
          Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedActionPhaseCompositionSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedActionPhaseCompositionConstraint regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive structural explanation of stationary-action recovery. -/
def DirectSourceStructuralStationaryActionRecoveryExplanationAt
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedStationaryActionRecoveryPhenomenon model.regime

def EstablishedActionPhaseCompositionAt
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  context.SelectedActionPhaseSemanticsAt model ∧
    model.NonvacuousActionPhaseCompositionAt

theorem established_action_phase_iff_selected_and_nonvacuous
    {model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime} :
    context.EstablishedActionPhaseCompositionAt model ↔
      context.SelectedActionPhaseSemanticsAt model ∧
        model.NonvacuousActionPhaseCompositionAt :=
  Iff.rfl

def SharedClaimHoldsAt
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) :
    ActionPhaseCompositionClaim -> Prop
  | .selectedActionPhaseSemantics =>
      context.SelectedActionPhaseSemanticsAt model
  | .selectedActionPhaseSetup => context.ActionPhaseSetupAt model
  | .validRegime => model.validAt model.system model.regime
  | .selectedSystem => model.systemSelectedAt model.system model.regime
  | .selectedEndpoints =>
      model.endpointsSelectedAt model.initialConfiguration
        model.finalConfiguration model.system model.regime
  | .selectedIntermediatePartition =>
      model.partitionSelectsIntermediateAt model.partition
        model.intermediateConfiguration model.system model.regime
  | .selectedHistory =>
      model.historyConnectsEndpointsAt model.history model.initialConfiguration
        model.finalConfiguration model.system model.regime
  | .assignedAction =>
      model.actionAssignedToHistoryAt
        model.action model.history model.system model.regime
  | .additiveAction =>
      model.actionAdditiveOverPartitionAt
        model.action model.history model.partition model.system model.regime
  | .localActionPhase =>
      model.localAmplitudeHasActionPhaseAt
        model.localAmplitude model.action model.history model.system model.regime
  | .intermediateComposition =>
      model.intermediateCompositionCalculatedAt
        model.composedAmplitude model.localAmplitude model.partition
          model.intermediateConfiguration model.system model.regime
  | .composedEndpointAmplitude =>
      model.composedAmplitudeRepresentsEndpointTransitionAt
        model.composedAmplitude model.initialConfiguration
          model.finalConfiguration model.system model.regime
  | .classicalLimitSetup => context.ClassicalLimitSetupAt model
  | .nonstationaryCancellation =>
      model.nonstationaryContributionsCancelAt
        model.composedAmplitude model.partition model.system model.regime
  | .stationaryContribution =>
      model.stationaryContributionCalculatedAt
        model.history model.action model.partition model.system model.regime
  | .stationaryActionBridge =>
      model.stationaryContributionRepresentsStationaryActionAt
        model.history model.action model.system model.regime
  | .stationaryHistory =>
      model.stationaryHistoryAt model.history model.action model.system
        model.regime
  | .routeApplicable =>
      context.ActionPhaseCompositionRouteApplicableAt model
  | .establishedActionPhaseComposition =>
      context.EstablishedActionPhaseCompositionAt model

def actionPhaseTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) :
    ActionPhaseCompositionTheory Theory System Configuration History Partition
      Action LocalAmplitude ComposedAmplitude Regime :=
  ⟨theory, model⟩

def actionPhaseWorldAt
    {World : Type uWorld}
    (world : World)
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) :
    ActionPhaseCompositionWorld World System Configuration History Partition
      Action LocalAmplitude ComposedAmplitude Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : ActionPhaseCompositionInterpretation
      Theory World System Configuration History Partition Action
        LocalAmplitude ComposedAmplitude Regime) :
    TheoryModelContext
      (ActionPhaseCompositionWorld World System Configuration History
        Partition Action LocalAmplitude ComposedAmplitude Regime)
      (ActionPhaseCompositionTheory Theory System Configuration History
        Partition Action LocalAmplitude ComposedAmplitude Regime)
      (ActionPhaseCompositionModel System Configuration History Partition
        Action LocalAmplitude ComposedAmplitude Regime)
      ActionPhaseCompositionClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedActionPhaseCompositionSetupAt model ∧
        interpretation.theoryUsesActionPhaseModel theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedActionPhaseCompositionSetupAt model ∧
        interpretation.actionPhaseModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ := context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesActionPhaseModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.actionPhaseModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : ActionPhaseCompositionInterpretation
      Theory World System Configuration History Partition Action
        LocalAmplitude ComposedAmplitude Regime)
    (theory : Theory) (world : World)
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  let theoryUse := actionPhaseTheoryAt theory model
  let representedWorld := actionPhaseWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedActionPhaseCompositionAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : ActionPhaseCompositionInterpretation
      Theory World System Configuration History Partition Action
        LocalAmplitude ComposedAmplitude Regime)
    (theory : Theory) (world : World)
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime) : Prop :=
  context.EstablishedActionPhaseCompositionAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculations_make_action_phase_route_applicable
    {model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime}
    (selected : context.SelectedActionPhaseSemanticsAt model)
    (setup : context.ActionPhaseSetupAt model)
    (actionPhase : context.ActionPhaseCalculationAt model)
    (composition : context.IntermediateCompositionCalculationAt model)
    (classicalSetup : context.ClassicalLimitSetupAt model)
    (stationaryPhase : context.StationaryPhaseCalculationAt model)
    (stationaryAction : context.StationaryActionBridgeAt model) :
    context.ActionPhaseCompositionRouteApplicableAt model :=
  ⟨selected, setup, actionPhase, composition, classicalSetup,
    stationaryPhase, stationaryAction⟩

/--
The applicable route directly exhibits the endpoint transition and
stationary-action recovery without passing through the established endpoint.
-/
theorem applicable_route_exhibits_stationary_action_recovery_phenomenon
    {model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime}
    (applicable : context.ActionPhaseCompositionRouteApplicableAt model) :
    context.SelectedStationaryActionRecoveryPhenomenonAt model := by
  rcases applicable with
    ⟨_selected, setup, actionCalculation, compositionCalculation,
      classicalSetup, stationaryCalculation, stationaryBridge⟩
  rcases actionCalculation setup with ⟨assigned, phase⟩
  rcases compositionCalculation setup assigned phase with
    ⟨_additive, composition, endpoint⟩
  rcases stationaryCalculation classicalSetup phase composition with
    ⟨cancellation, stationary⟩
  rcases stationaryBridge classicalSetup stationary with
    ⟨stationaryAction, stationaryHistory⟩
  exact
    ⟨endpoint, classicalSetup.2, cancellation, stationary,
      stationaryAction, stationaryHistory⟩

/--
The complete action-phase route yields ordinary structural explanation without
consuming the established shared endpoint.
-/
theorem applicable_route_realizes_structural_stationary_action_recovery
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime)
    (applicable : context.ActionPhaseCompositionRouteApplicableAt model) :
    context.DirectStructuralStationaryActionRecoveryExplanationAt model := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model model.selectedActionPhaseCompositionConstraint
      model.selectedStationaryActionRecoveryPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedRegime,
        candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_stationary_action_recovery_phenomenon
            candidateRoute⟩

/--
An independently realized paper-local derivation and the complete action-
phase route yield source-sensitive explanation without consuming the endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_stationary_action_recovery
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.ActionPhaseCompositionRouteApplicableAt model) :
    context.DirectSourceStructuralStationaryActionRecoveryExplanationAt
      model sourceDerivation derivationObtains := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toSourceSensitiveStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model
      (model.selectedActionPhaseCompositionSourceConstraint
        sourceDerivation derivationObtains)
      model.selectedStationaryActionRecoveryPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedRegime,
        _sourceRealized, _sameCandidate, _ordinaryConstraint,
          _ordinaryRegime, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_stationary_action_recovery_phenomenon
            candidateRoute⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_stationary_action_recovery_explanation_exposes_derivation
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralStationaryActionRecoveryExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem
    source_structural_stationary_action_recovery_explanation_entails_ordinary_explanation
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralStationaryActionRecoveryExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralStationaryActionRecoveryExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model model.selectedActionPhaseCompositionConstraint
      model.selectedStationaryActionRecoveryPhenomenon model.regime
  · exact ordinarySatisfies
  · intro candidate candidateSatisfies
    rcases candidateSatisfies with
      ⟨selectedCandidate, _constraint, _regime, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_stationary_action_recovery_phenomenon
            candidateRoute⟩

/-- Structural explanation entails the selected recovery phenomenon. -/
theorem structural_explanation_entails_stationary_action_recovery_phenomenon
    (model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime)
    (explanation :
      context.DirectStructuralStationaryActionRecoveryExplanationAt
        model) :
    context.SelectedStationaryActionRecoveryPhenomenonAt model := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedStationaryActionRecoveryPhenomenon
        model.regime explanation
  exact obtains.2.2.2

theorem applicable_route_establishes_action_phase_composition
    {model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime}
    (applicable : context.ActionPhaseCompositionRouteApplicableAt model) :
    context.EstablishedActionPhaseCompositionAt model := by
  rcases applicable with
    ⟨selected, setup, actionCalculation, compositionCalculation,
      classicalSetup, stationaryCalculation, stationaryBridge⟩
  rcases actionCalculation setup with ⟨assigned, phase⟩
  rcases compositionCalculation setup assigned phase with
    ⟨additive, composition, endpoint⟩
  rcases stationaryCalculation classicalSetup phase composition with
    ⟨cancellation, stationary⟩
  rcases stationaryBridge classicalSetup stationary with
    ⟨stationaryAction, stationaryHistory⟩
  exact
    ⟨selected, setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1,
      setup.2.2.2.2, assigned, additive, phase, composition, endpoint,
      classicalSetup.2, cancellation, stationary, stationaryAction,
      stationaryHistory⟩

theorem established_action_phase_exposes_complete_route
    {model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime}
    (established : context.EstablishedActionPhaseCompositionAt model) :
    context.ActionPhaseCompositionRouteApplicableAt model := by
  rcases established with
    ⟨selected, valid, systemSelected, endpoints, partitionSelection,
      historyConnection, assigned, additive, phase, composition, endpoint,
      zeroLimit, cancellation, stationary, stationaryAction,
      stationaryHistory⟩
  let setup : context.ActionPhaseSetupAt model :=
    ⟨valid, systemSelected, endpoints, partitionSelection, historyConnection⟩
  exact
    ⟨selected, setup, (fun _setup => ⟨assigned, phase⟩),
      (fun _setup _assigned _phase => ⟨additive, composition, endpoint⟩),
      ⟨setup, zeroLimit⟩,
      (fun _setup _phase _composition => ⟨cancellation, stationary⟩),
      (fun _setup _stationary => ⟨stationaryAction, stationaryHistory⟩)⟩

theorem established_action_phase_exposes_phase_composition_and_stationarity
    {model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime}
    (established : context.EstablishedActionPhaseCompositionAt model) :
    model.localAmplitudeHasActionPhaseAt
          model.localAmplitude model.action model.history model.system
            model.regime ∧
      model.intermediateCompositionCalculatedAt
          model.composedAmplitude model.localAmplitude model.partition
            model.intermediateConfiguration model.system model.regime ∧
    model.stationaryHistoryAt
          model.history model.action model.system model.regime := by
  rcases established.2 with
    ⟨_valid, _systemSelected, _endpoints, _partitionSelection,
      _historyConnection, _assigned, _additive, phase, composition, _endpoint,
      _zeroLimit, _cancellation, _stationary, _stationaryAction,
      stationaryHistory⟩
  exact ⟨phase, composition, stationaryHistory⟩

theorem
    established_action_phase_exhibits_nonvacuous_action_phase_composition
    {model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime}
    (established : context.EstablishedActionPhaseCompositionAt model) :
    model.NonvacuousActionPhaseCompositionAt :=
  established.2

theorem established_action_phase_realizes_zero_limit_classical_recovery
    {model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime}
    (established : context.EstablishedActionPhaseCompositionAt model) :
    model.DirectZeroLimitClassicalRecoveryAt :=
  model.nonvacuous_action_phase_realizes_zero_limit_classical_recovery
    established.2

theorem established_action_phase_realizes_every_shared_claim
    {model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime}
    (established : context.EstablishedActionPhaseCompositionAt model) :
    forall claim, context.SharedClaimHoldsAt model claim := by
  rcases established.2 with
    ⟨valid, systemSelected, endpoints, partitionSelection, historyConnection,
      assigned, additive, phase, composition, endpoint, zeroLimit,
      cancellation, stationary, stationaryAction, stationaryHistory⟩
  let setup : context.ActionPhaseSetupAt model :=
    ⟨valid, systemSelected, endpoints, partitionSelection, historyConnection⟩
  intro claim
  cases claim with
  | selectedActionPhaseSemantics => exact established.1
  | selectedActionPhaseSetup => exact setup
  | validRegime => exact valid
  | selectedSystem => exact systemSelected
  | selectedEndpoints => exact endpoints
  | selectedIntermediatePartition => exact partitionSelection
  | selectedHistory => exact historyConnection
  | assignedAction => exact assigned
  | additiveAction => exact additive
  | localActionPhase => exact phase
  | intermediateComposition => exact composition
  | composedEndpointAmplitude => exact endpoint
  | classicalLimitSetup => exact ⟨setup, zeroLimit⟩
  | nonstationaryCancellation => exact cancellation
  | stationaryContribution => exact stationary
  | stationaryActionBridge => exact stationaryAction
  | stationaryHistory => exact stationaryHistory
  | routeApplicable =>
      exact context.established_action_phase_exposes_complete_route established
  | establishedActionPhaseComposition => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : ActionPhaseCompositionInterpretation
      Theory World System Configuration History Partition Action
        LocalAmplitude ComposedAmplitude Regime)
    {theory : Theory} {world : World}
    {model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime}
    (selectedSetup :
      context.SelectedActionPhaseCompositionSetupAt model)
    (theoryUse : interpretation.theoryUsesActionPhaseModel theory model)
    (worldRepresentation :
      interpretation.actionPhaseModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      forall claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (actionPhaseTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (actionPhaseWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation : ActionPhaseCompositionInterpretation
      Theory World System Configuration History Partition Action
        LocalAmplitude ComposedAmplitude Regime}
    {theory : Theory} {world : World}
    {model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedActionPhaseCompositionSetupAt model :=
  grounding.1.1.2.1

theorem established_action_phase_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : ActionPhaseCompositionInterpretation
      Theory World System Configuration History Partition Action
        LocalAmplitude ComposedAmplitude Regime)
    {theory : Theory} {world : World}
    {model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime}
    (established : context.EstablishedActionPhaseCompositionAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedActionPhaseCompositionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_action_phase_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : ActionPhaseCompositionInterpretation
      Theory World System Configuration History Partition Action
        LocalAmplitude ComposedAmplitude Regime)
    {theory : Theory} {world : World}
    {model : ActionPhaseCompositionModel
      System Configuration History Partition Action LocalAmplitude
        ComposedAmplitude Regime}
    (grounded : context.TheoryModelGroundedActionPhaseCompositionAt
      interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (actionPhaseTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (actionPhaseWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_action_phase_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

def phaseWithoutCompositionContext :
    ActionPhaseCompositionContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedInitialConfiguration := ()
  selectedIntermediateConfiguration := ()
  selectedFinalConfiguration := ()
  selectedHistory := ()
  selectedPartition := ()
  selectedAction := ()
  selectedLocalAmplitude := ()
  selectedComposedAmplitude := ()
  selectedRegime := ()
  validAt := fun _ _ => True
  systemSelectedAt := fun _ _ => True
  endpointsSelectedAt := fun _ _ _ _ => True
  partitionSelectsIntermediateAt := fun _ _ _ _ => True
  historyConnectsEndpointsAt := fun _ _ _ _ _ => True
  actionAssignedToHistoryAt := fun _ _ _ _ => True
  actionAdditiveOverPartitionAt := fun _ _ _ _ _ => True
  localAmplitudeHasActionPhaseAt := fun _ _ _ _ _ => True
  intermediateCompositionCalculatedAt := fun _ _ _ _ _ _ => False
  composedAmplitudeRepresentsEndpointTransitionAt := fun _ _ _ _ _ => False
  zeroParameterLimitAt := fun _ _ => True
  nonstationaryContributionsCancelAt := fun _ _ _ _ => False
  stationaryContributionCalculatedAt := fun _ _ _ _ _ => False
  stationaryContributionRepresentsStationaryActionAt := fun _ _ _ _ => False
  stationaryHistoryAt := fun _ _ _ _ => False

def phaseWithoutCompositionModel :=
  phaseWithoutCompositionContext.selectedModel

noncomputable def phaseWithoutCompositionReadout :
    ActionPhaseCompositionBoundaryReadout where
  planckValue := 1
  actionValue := 0
  phaseNormalizationValue := 1
  localAmplitudeValue := 1
  composedEndpointAmplitudeValue := 0
  intermediateCompositionValue := 1

theorem local_action_phase_does_not_supply_intermediate_composition :
    phaseWithoutCompositionReadout.HasLocalActionPhaseAt ∧
      ¬phaseWithoutCompositionReadout.HasIntermediateCompositionAt ∧
        phaseWithoutCompositionModel.localAmplitudeHasActionPhaseAt
        phaseWithoutCompositionModel.localAmplitude
          phaseWithoutCompositionModel.action
            phaseWithoutCompositionModel.history
              phaseWithoutCompositionModel.system
                phaseWithoutCompositionModel.regime ∧
      ¬phaseWithoutCompositionModel.intermediateCompositionCalculatedAt
        phaseWithoutCompositionModel.composedAmplitude
          phaseWithoutCompositionModel.localAmplitude
            phaseWithoutCompositionModel.partition
              phaseWithoutCompositionModel.intermediateConfiguration
                phaseWithoutCompositionModel.system
                phaseWithoutCompositionModel.regime := by
  norm_num [ActionPhaseCompositionBoundaryReadout.HasLocalActionPhaseAt,
    ActionPhaseCompositionBoundaryReadout.HasIntermediateCompositionAt,
    phaseWithoutCompositionReadout, phaseWithoutCompositionModel,
    phaseWithoutCompositionContext, selectedModel, modelAt]

def compositionWithoutStationarityContext :
    ActionPhaseCompositionContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedInitialConfiguration := ()
  selectedIntermediateConfiguration := ()
  selectedFinalConfiguration := ()
  selectedHistory := ()
  selectedPartition := ()
  selectedAction := ()
  selectedLocalAmplitude := ()
  selectedComposedAmplitude := ()
  selectedRegime := ()
  validAt := fun _ _ => True
  systemSelectedAt := fun _ _ => True
  endpointsSelectedAt := fun _ _ _ _ => True
  partitionSelectsIntermediateAt := fun _ _ _ _ => True
  historyConnectsEndpointsAt := fun _ _ _ _ _ => True
  actionAssignedToHistoryAt := fun _ _ _ _ => True
  actionAdditiveOverPartitionAt := fun _ _ _ _ _ => True
  localAmplitudeHasActionPhaseAt := fun _ _ _ _ _ => True
  intermediateCompositionCalculatedAt := fun _ _ _ _ _ _ => True
  composedAmplitudeRepresentsEndpointTransitionAt := fun _ _ _ _ _ => True
  zeroParameterLimitAt := fun _ _ => True
  nonstationaryContributionsCancelAt := fun _ _ _ _ => False
  stationaryContributionCalculatedAt := fun _ _ _ _ _ => False
  stationaryContributionRepresentsStationaryActionAt := fun _ _ _ _ => False
  stationaryHistoryAt := fun _ _ _ _ => False

def compositionWithoutStationarityModel :=
  compositionWithoutStationarityContext.selectedModel

theorem completed_composition_does_not_supply_stationary_phase_calculation :
    compositionWithoutStationarityModel.intermediateCompositionCalculatedAt
        compositionWithoutStationarityModel.composedAmplitude
          compositionWithoutStationarityModel.localAmplitude
            compositionWithoutStationarityModel.partition
              compositionWithoutStationarityModel.intermediateConfiguration
                compositionWithoutStationarityModel.system
                  compositionWithoutStationarityModel.regime ∧
      ¬compositionWithoutStationarityModel.stationaryContributionCalculatedAt
        compositionWithoutStationarityModel.history
          compositionWithoutStationarityModel.action
            compositionWithoutStationarityModel.partition
              compositionWithoutStationarityModel.system
                compositionWithoutStationarityModel.regime :=
  ⟨trivial, id⟩

def finiteSmallParameterWithoutZeroLimitContext :
    ActionPhaseCompositionContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedInitialConfiguration := ()
  selectedIntermediateConfiguration := ()
  selectedFinalConfiguration := ()
  selectedHistory := ()
  selectedPartition := ()
  selectedAction := ()
  selectedLocalAmplitude := ()
  selectedComposedAmplitude := ()
  selectedRegime := ()
  validAt := fun _ _ => True
  systemSelectedAt := fun _ _ => True
  endpointsSelectedAt := fun _ _ _ _ => True
  partitionSelectsIntermediateAt := fun _ _ _ _ => True
  historyConnectsEndpointsAt := fun _ _ _ _ _ => True
  actionAssignedToHistoryAt := fun _ _ _ _ => True
  actionAdditiveOverPartitionAt := fun _ _ _ _ _ => True
  localAmplitudeHasActionPhaseAt := fun _ _ _ _ _ => True
  intermediateCompositionCalculatedAt := fun _ _ _ _ _ _ => True
  composedAmplitudeRepresentsEndpointTransitionAt := fun _ _ _ _ _ => True
  zeroParameterLimitAt := fun _ _ => False
  nonstationaryContributionsCancelAt := fun _ _ _ _ => True
  stationaryContributionCalculatedAt := fun _ _ _ _ _ => True
  stationaryContributionRepresentsStationaryActionAt := fun _ _ _ _ => False
  stationaryHistoryAt := fun _ _ _ _ => False

def finiteSmallParameterWithoutZeroLimitModel :=
  finiteSmallParameterWithoutZeroLimitContext.selectedModel

noncomputable def finiteSmallWithoutZeroLimitReadout :
    ActionPhaseLimitBoundaryReadout
      Unit Unit Unit Unit Unit Unit Unit Unit where
  system := ()
  initialConfiguration := ()
  intermediateConfiguration := ()
  finalConfiguration := ()
  history := ()
  partition := ()
  action := ()
  localAmplitude := ()
  composedAmplitude := ()
  regime := ()
  finitePlanckValue := 1 / 100
  actionScaleValue := 1
  nonstationaryActionVariationValue := 1
  cancellationResidualValue := 1 / 100
  finiteStationarityResidualValue := 1 / 100
  approximationToleranceValue := 1 / 100
  limitPlanckValue := 1 / 100
  limitStationarityResidualValue := 1 / 100

/--
A finite-small parameter premise and cancellation calculation do not supply
the distinct zero-parameter limit required by the shared stationary-action
endpoint. This keeps the two stages used by Dirac and Feynman apart.
-/
theorem
    finite_small_parameter_cancellation_does_not_supply_zero_limit_stationary_action :
    finiteSmallParameterWithoutZeroLimitModel.MatchesActionPhaseLimitBoundaryAt
          finiteSmallWithoutZeroLimitReadout ∧
      finiteSmallWithoutZeroLimitReadout.HasFiniteSmallStationaryPhaseAt ∧
        ¬finiteSmallWithoutZeroLimitReadout.HasZeroParameterStationaryActionAt ∧
      finiteSmallParameterWithoutZeroLimitContext.ActionPhaseSetupAt
          finiteSmallParameterWithoutZeroLimitModel ∧
        finiteSmallParameterWithoutZeroLimitContext.ActionPhaseCalculationAt
            finiteSmallParameterWithoutZeroLimitModel ∧
          (finiteSmallParameterWithoutZeroLimitContext
            |>.IntermediateCompositionCalculationAt
              finiteSmallParameterWithoutZeroLimitModel) ∧
            (finiteSmallParameterWithoutZeroLimitModel
              |>.nonstationaryContributionsCancelAt
                  finiteSmallParameterWithoutZeroLimitModel.composedAmplitude
                    finiteSmallParameterWithoutZeroLimitModel.partition
                      finiteSmallParameterWithoutZeroLimitModel.system
                        finiteSmallParameterWithoutZeroLimitModel.regime) ∧
              ¬finiteSmallParameterWithoutZeroLimitModel.zeroParameterLimitAt
                finiteSmallParameterWithoutZeroLimitModel.system
                  finiteSmallParameterWithoutZeroLimitModel.regime ∧
                ¬(finiteSmallParameterWithoutZeroLimitContext
                  |>.ClassicalLimitSetupAt
                    finiteSmallParameterWithoutZeroLimitModel) ∧
                  ¬(finiteSmallParameterWithoutZeroLimitModel
                    |>.NonvacuousActionPhaseCompositionAt) := by
  norm_num [ActionPhaseCompositionModel.MatchesActionPhaseLimitBoundaryAt,
    ActionPhaseLimitBoundaryReadout.HasFiniteSmallStationaryPhaseAt,
    ActionPhaseLimitBoundaryReadout.HasZeroParameterStationaryActionAt,
    finiteSmallWithoutZeroLimitReadout, ActionPhaseSetupAt,
    ActionPhaseCalculationAt, IntermediateCompositionCalculationAt,
    ClassicalLimitSetupAt,
    ActionPhaseCompositionModel.NonvacuousActionPhaseCompositionAt,
    finiteSmallParameterWithoutZeroLimitModel,
    finiteSmallParameterWithoutZeroLimitContext, selectedModel, modelAt]

/--
Even a valid phase/composition description with the stationary-phase
calculation does not realize controlled classical recovery when the distinct
zero-parameter control condition is absent.
-/
theorem finite_small_parameter_without_zero_limit_does_not_realize_controlled_classical_recovery :
    (finiteSmallParameterWithoutZeroLimitModel
      |>.toZeroLimitClassicalRecoveryContext
      |>.quantumDescriptionValidAt
        finiteSmallParameterWithoutZeroLimitModel ()) ∧
      (finiteSmallParameterWithoutZeroLimitModel
        |>.toZeroLimitClassicalRecoveryContext
        |>.recoveryCalculationAt
          finiteSmallParameterWithoutZeroLimitModel
            (finiteSmallParameterWithoutZeroLimitModel
              |>.selectedStationaryActionDescription)
          () ()) ∧
        ¬(finiteSmallParameterWithoutZeroLimitModel
          |>.DirectZeroLimitClassicalRecoveryAt) := by
  refine ⟨?_, ?_, ?_⟩
  · exact
      ⟨rfl, rfl, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial⟩
  · exact ⟨rfl, rfl, rfl, rfl, trivial, trivial⟩
  · intro recovery
    exact recovery.1.1.2.2.2.2

def completedContext :
    ActionPhaseCompositionContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedInitialConfiguration := ()
  selectedIntermediateConfiguration := ()
  selectedFinalConfiguration := ()
  selectedHistory := ()
  selectedPartition := ()
  selectedAction := ()
  selectedLocalAmplitude := ()
  selectedComposedAmplitude := ()
  selectedRegime := ()
  validAt := fun _ _ => True
  systemSelectedAt := fun _ _ => True
  endpointsSelectedAt := fun _ _ _ _ => True
  partitionSelectsIntermediateAt := fun _ _ _ _ => True
  historyConnectsEndpointsAt := fun _ _ _ _ _ => True
  actionAssignedToHistoryAt := fun _ _ _ _ => True
  actionAdditiveOverPartitionAt := fun _ _ _ _ _ => True
  localAmplitudeHasActionPhaseAt := fun _ _ _ _ _ => True
  intermediateCompositionCalculatedAt := fun _ _ _ _ _ _ => True
  composedAmplitudeRepresentsEndpointTransitionAt := fun _ _ _ _ _ => True
  zeroParameterLimitAt := fun _ _ => True
  nonstationaryContributionsCancelAt := fun _ _ _ _ => True
  stationaryContributionCalculatedAt := fun _ _ _ _ _ => True
  stationaryContributionRepresentsStationaryActionAt := fun _ _ _ _ => True
  stationaryHistoryAt := fun _ _ _ _ => True

def completedModel := completedContext.selectedModel

noncomputable def zeroLimitStationaryActionReadout :
    ActionPhaseLimitBoundaryReadout
      Unit Unit Unit Unit Unit Unit Unit Unit where
  system := ()
  initialConfiguration := ()
  intermediateConfiguration := ()
  finalConfiguration := ()
  history := ()
  partition := ()
  action := ()
  localAmplitude := ()
  composedAmplitude := ()
  regime := ()
  finitePlanckValue := 1 / 100
  actionScaleValue := 1
  nonstationaryActionVariationValue := 1
  cancellationResidualValue := 1 / 100
  finiteStationarityResidualValue := 1 / 100
  approximationToleranceValue := 1 / 100
  limitPlanckValue := 0
  limitStationarityResidualValue := 0

theorem zero_parameter_limit_can_recover_exact_stationary_action :
    completedModel.MatchesActionPhaseLimitBoundaryAt
        zeroLimitStationaryActionReadout ∧
      zeroLimitStationaryActionReadout.HasFiniteSmallStationaryPhaseAt ∧
        zeroLimitStationaryActionReadout.HasZeroParameterStationaryActionAt ∧
          completedModel.NonvacuousActionPhaseCompositionAt := by
  norm_num [ActionPhaseCompositionModel.MatchesActionPhaseLimitBoundaryAt,
    ActionPhaseLimitBoundaryReadout.HasFiniteSmallStationaryPhaseAt,
    ActionPhaseLimitBoundaryReadout.HasZeroParameterStationaryActionAt,
    ActionPhaseCompositionModel.NonvacuousActionPhaseCompositionAt,
    zeroLimitStationaryActionReadout, completedModel, completedContext,
    selectedModel, modelAt]

def completedResult :
    completedContext.EstablishedActionPhaseCompositionAt completedModel := by
  apply completedContext.applicable_route_establishes_action_phase_composition
  exact
    ⟨rfl, ⟨trivial, trivial, trivial, trivial, trivial⟩,
      fun _ => ⟨trivial, trivial⟩,
      fun _ _ _ => ⟨trivial, trivial, trivial⟩,
      ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩,
      fun _ _ _ => ⟨trivial, trivial⟩,
      fun _ _ => ⟨trivial, trivial⟩⟩

/--
The complete output-led result and ordinary explanation do not reconstruct a
missing paper-local source derivation.
-/
theorem
    complete_action_phase_outputs_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedContext.EstablishedActionPhaseCompositionAt completedModel ∧
      completedContext.DirectStructuralStationaryActionRecoveryExplanationAt
          completedModel ∧
        ¬(completedContext
          |>.DirectSourceStructuralStationaryActionRecoveryExplanationAt
            completedModel () (fun _ : Unit => False)) := by
  have route :
      completedContext.ActionPhaseCompositionRouteApplicableAt
        completedModel :=
    completedContext.established_action_phase_exposes_complete_route
      completedResult
  have ordinary :=
    completedContext
      |>.applicable_route_realizes_structural_stationary_action_recovery
        completedModel route
  have noSourceExplanation :
      ¬(completedContext
        |>.DirectSourceStructuralStationaryActionRecoveryExplanationAt
          completedModel () (fun _ : Unit => False)) := by
    intro explanation
    exact
      completedContext
        |>.source_structural_stationary_action_recovery_explanation_exposes_derivation
          completedModel explanation
  exact ⟨completedResult, ordinary, noSourceExplanation⟩

def allClaimsDeclaredTrue :
    ActionPhaseCompositionInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesActionPhaseModel := fun _ _ => True
  actionPhaseModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def groundingWithoutRouteContext :
    ActionPhaseCompositionContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedInitialConfiguration := ()
  selectedIntermediateConfiguration := ()
  selectedFinalConfiguration := ()
  selectedHistory := ()
  selectedPartition := ()
  selectedAction := ()
  selectedLocalAmplitude := ()
  selectedComposedAmplitude := ()
  selectedRegime := ()
  validAt := fun _ _ => False
  systemSelectedAt := fun _ _ => False
  endpointsSelectedAt := fun _ _ _ _ => False
  partitionSelectsIntermediateAt := fun _ _ _ _ => False
  historyConnectsEndpointsAt := fun _ _ _ _ _ => False
  actionAssignedToHistoryAt := fun _ _ _ _ => False
  actionAdditiveOverPartitionAt := fun _ _ _ _ _ => False
  localAmplitudeHasActionPhaseAt := fun _ _ _ _ _ => False
  intermediateCompositionCalculatedAt := fun _ _ _ _ _ _ => False
  composedAmplitudeRepresentsEndpointTransitionAt := fun _ _ _ _ _ => False
  zeroParameterLimitAt := fun _ _ => False
  nonstationaryContributionsCancelAt := fun _ _ _ _ => False
  stationaryContributionCalculatedAt := fun _ _ _ _ _ => False
  stationaryContributionRepresentsStationaryActionAt := fun _ _ _ _ => False
  stationaryHistoryAt := fun _ _ _ _ => False

def groundingWithoutRouteModel := groundingWithoutRouteContext.selectedModel

theorem absent_action_phase_setup_cannot_supply_theory_model_grounding :
    ¬groundingWithoutRouteContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () groundingWithoutRouteModel := by
  intro grounding
  have selectedSetup :=
    groundingWithoutRouteContext
      |>.theory_model_grounding_exposes_selected_setup grounding
  exact selectedSetup.2.1.1

def groundingWithoutTechnicalRoute :
    phaseWithoutCompositionContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () phaseWithoutCompositionModel := by
  apply phaseWithoutCompositionContext.theory_model_inputs_establish_grounding
    allClaimsDeclaredTrue (model := phaseWithoutCompositionModel)
  · exact
      ⟨rfl, ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩⟩
  · trivial
  · trivial
  · intro _ _
    trivial
  · intro _ _
    trivial

theorem theory_model_grounding_does_not_supply_action_phase_route :
    phaseWithoutCompositionContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () phaseWithoutCompositionModel ∧
      ¬phaseWithoutCompositionContext.ActionPhaseCompositionRouteApplicableAt
        phaseWithoutCompositionModel := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  intro route
  have actionOutputs := route.2.2.1 route.2.1
  have compositionOutputs :=
    route.2.2.2.1 route.2.1 actionOutputs.1 actionOutputs.2
  exact compositionOutputs.2.1

/--
Implication-shaped calculation contracts can all hold when their physical
setup is false. The direct route proposition blocks that vacuity.
-/
theorem
    implication_valued_calculations_without_setup_do_not_exhibit_nonvacuous_action_phase_composition :
    groundingWithoutRouteContext.ActionPhaseCalculationAt
        groundingWithoutRouteModel ∧
      groundingWithoutRouteContext.IntermediateCompositionCalculationAt
          groundingWithoutRouteModel ∧
        groundingWithoutRouteContext.StationaryPhaseCalculationAt
            groundingWithoutRouteModel ∧
          groundingWithoutRouteContext.StationaryActionBridgeAt
              groundingWithoutRouteModel ∧
            ¬groundingWithoutRouteModel.NonvacuousActionPhaseCompositionAt := by
  simp [ActionPhaseCalculationAt, IntermediateCompositionCalculationAt,
    StationaryPhaseCalculationAt, StationaryActionBridgeAt,
    ClassicalLimitSetupAt, ActionPhaseSetupAt,
    ActionPhaseCompositionModel.NonvacuousActionPhaseCompositionAt,
    groundingWithoutRouteModel, groundingWithoutRouteContext, selectedModel,
    modelAt]

def rejectingInterpretation :
    ActionPhaseCompositionInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesActionPhaseModel := fun _ _ => False
  actionPhaseModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_technical_route_does_not_supply_grounding :
    completedContext.EstablishedActionPhaseCompositionAt completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectingInterpretation () () completedModel := by
  refine ⟨completedResult, ?_⟩
  intro grounding
  exact grounding.1.1.2.2

theorem theory_and_world_claims_do_not_reconstruct_action_phase_route :
    (forall claim,
      allClaimsDeclaredTrue.theoryClaim () phaseWithoutCompositionModel claim ∧
        allClaimsDeclaredTrue.physicalClaim
          () phaseWithoutCompositionModel claim) ∧
      ¬phaseWithoutCompositionContext.ActionPhaseCompositionRouteApplicableAt
        phaseWithoutCompositionModel := by
  constructor
  · intro _
    exact ⟨trivial, trivial⟩
  · exact theory_model_grounding_does_not_supply_action_phase_route.2

def amplitudeActivityContext :
    ActionPhaseCompositionContext
      Unit Unit Unit Unit Unit Bool Bool Unit where
  selectedSystem := ()
  selectedInitialConfiguration := ()
  selectedIntermediateConfiguration := ()
  selectedFinalConfiguration := ()
  selectedHistory := ()
  selectedPartition := ()
  selectedAction := ()
  selectedLocalAmplitude := false
  selectedComposedAmplitude := false
  selectedRegime := ()
  validAt := fun _ _ => True
  systemSelectedAt := fun _ _ => True
  endpointsSelectedAt := fun _ _ _ _ => True
  partitionSelectsIntermediateAt := fun _ _ _ _ => True
  historyConnectsEndpointsAt := fun _ _ _ _ _ => True
  actionAssignedToHistoryAt := fun _ _ _ _ => True
  actionAdditiveOverPartitionAt := fun _ _ _ _ _ => True
  localAmplitudeHasActionPhaseAt :=
    fun localAmplitude _ _ _ _ => localAmplitude = false
  intermediateCompositionCalculatedAt :=
    fun composedAmplitude localAmplitude _ _ _ _ =>
      composedAmplitude = false ∧ localAmplitude = false
  composedAmplitudeRepresentsEndpointTransitionAt :=
    fun composedAmplitude _ _ _ _ => composedAmplitude = false
  zeroParameterLimitAt := fun _ _ => True
  nonstationaryContributionsCancelAt :=
    fun composedAmplitude _ _ _ => composedAmplitude = false
  stationaryContributionCalculatedAt := fun _ _ _ _ _ => True
  stationaryContributionRepresentsStationaryActionAt :=
    fun _ _ _ _ => True
  stationaryHistoryAt := fun _ _ _ _ => True

def amplitudeActivityModel := amplitudeActivityContext.selectedModel

def changedLocalAmplitudeModel :
    ActionPhaseCompositionModel Unit Unit Unit Unit Unit Bool Bool Unit :=
  { amplitudeActivityModel with localAmplitude := true }

def changedComposedAmplitudeModelForActivity :
    ActionPhaseCompositionModel Unit Unit Unit Unit Unit Bool Bool Unit :=
  { amplitudeActivityModel with composedAmplitude := true }

/-- The concrete amplitude construction is consumed directly by the phase and
composition calculations; no nominal route-mode tag is needed to distinguish
Dirac's transformation function from Feynman's path contribution. -/
theorem selected_amplitude_construction_is_semantically_active :
    amplitudeActivityContext.ActionPhaseCalculationAt
        amplitudeActivityModel ∧
      amplitudeActivityContext.IntermediateCompositionCalculationAt
          amplitudeActivityModel ∧
        ¬amplitudeActivityContext.ActionPhaseCalculationAt
          changedLocalAmplitudeModel ∧
        ¬amplitudeActivityContext.IntermediateCompositionCalculationAt
          changedComposedAmplitudeModelForActivity := by
  simp [ActionPhaseCalculationAt, ActionPhaseSetupAt,
    IntermediateCompositionCalculationAt, amplitudeActivityModel,
    changedLocalAmplitudeModel, changedComposedAmplitudeModelForActivity,
    amplitudeActivityContext, selectedModel, modelAt]

namespace ModelSensitivity

def sensitivityContext :
    ActionPhaseCompositionContext
      Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedSystem := false
  selectedInitialConfiguration := false
  selectedIntermediateConfiguration := false
  selectedFinalConfiguration := false
  selectedHistory := false
  selectedPartition := false
  selectedAction := false
  selectedLocalAmplitude := false
  selectedComposedAmplitude := false
  selectedRegime := false
  validAt := fun system regime =>
    system = false ∧ regime = false
  systemSelectedAt := fun system regime =>
    system = false ∧ regime = false
  endpointsSelectedAt := fun initial final system regime =>
    initial = false ∧ final = false ∧ system = false ∧ regime = false
  partitionSelectsIntermediateAt := fun partition intermediate system regime =>
    partition = false ∧ intermediate = false ∧ system = false ∧
      regime = false
  historyConnectsEndpointsAt := fun history initial final system regime =>
    history = false ∧ initial = false ∧ final = false ∧ system = false ∧
      regime = false
  actionAssignedToHistoryAt := fun action history system regime =>
    action = false ∧ history = false ∧ system = false ∧ regime = false
  actionAdditiveOverPartitionAt := fun action history partition system regime =>
    action = false ∧ history = false ∧ partition = false ∧ system = false ∧
      regime = false
  localAmplitudeHasActionPhaseAt :=
    fun localAmplitude action history system regime =>
      localAmplitude = false ∧ action = false ∧ history = false ∧
        system = false ∧ regime = false
  intermediateCompositionCalculatedAt :=
    fun composed localAmplitude partition intermediate system regime =>
      composed = false ∧ localAmplitude = false ∧ partition = false ∧
        intermediate = false ∧ system = false ∧ regime = false
  composedAmplitudeRepresentsEndpointTransitionAt :=
    fun composed initial final system regime =>
      composed = false ∧ initial = false ∧ final = false ∧ system = false ∧
        regime = false
  zeroParameterLimitAt := fun system regime =>
    system = false ∧ regime = false
  nonstationaryContributionsCancelAt := fun composed partition system regime =>
    composed = false ∧ partition = false ∧ system = false ∧ regime = false
  stationaryContributionCalculatedAt :=
    fun history action partition system regime =>
      history = false ∧ action = false ∧ partition = false ∧ system = false ∧
        regime = false
  stationaryContributionRepresentsStationaryActionAt :=
    fun history action system regime =>
      history = false ∧ action = false ∧ system = false ∧ regime = false
  stationaryHistoryAt := fun history action system regime =>
    history = false ∧ action = false ∧ system = false ∧ regime = false

def sensitivityModel := sensitivityContext.selectedModel

def changedSystemModel := { sensitivityModel with system := true }
def changedInitialModel := { sensitivityModel with initialConfiguration := true }
def changedIntermediateModel :=
  { sensitivityModel with intermediateConfiguration := true }
def changedFinalModel := { sensitivityModel with finalConfiguration := true }
def changedHistoryModel := { sensitivityModel with history := true }
def changedPartitionModel := { sensitivityModel with partition := true }
def changedActionModel := { sensitivityModel with action := true }
def changedLocalAmplitudeModel := { sensitivityModel with localAmplitude := true }
def changedComposedAmplitudeModel :=
  { sensitivityModel with composedAmplitude := true }
def changedRegimeModel := { sensitivityModel with regime := true }

theorem all_ten_selected_indices_are_observable :
    (¬sensitivityContext.SelectedActionPhaseSemanticsAt
      changedSystemModel) ∧
      (¬sensitivityContext.SelectedActionPhaseSemanticsAt
        changedInitialModel) ∧
        (¬sensitivityContext.SelectedActionPhaseSemanticsAt
          changedIntermediateModel) ∧
          (¬sensitivityContext.SelectedActionPhaseSemanticsAt
            changedFinalModel) ∧
            (¬sensitivityContext.SelectedActionPhaseSemanticsAt
              changedHistoryModel) ∧
              (¬sensitivityContext.SelectedActionPhaseSemanticsAt
                changedPartitionModel) ∧
                (¬sensitivityContext.SelectedActionPhaseSemanticsAt
                  changedActionModel) ∧
                  (¬sensitivityContext.SelectedActionPhaseSemanticsAt
                    changedLocalAmplitudeModel) ∧
                    (¬sensitivityContext.SelectedActionPhaseSemanticsAt
                      changedComposedAmplitudeModel) ∧
                      ¬sensitivityContext.SelectedActionPhaseSemanticsAt
                        changedRegimeModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.system) selected
    simp [changedSystemModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.initialConfiguration) selected
    simp [changedInitialModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.intermediateConfiguration) selected
    simp [changedIntermediateModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.finalConfiguration) selected
    simp [changedFinalModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.history) selected
    simp [changedHistoryModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.partition) selected
    simp [changedPartitionModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.action) selected
    simp [changedActionModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.localAmplitude) selected
    simp [changedLocalAmplitudeModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.composedAmplitude) selected
    simp [changedComposedAmplitudeModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed

def changedValidityModel :=
  { sensitivityModel with validAt := fun _ _ => False }
def changedSystemSelectionModel :=
  { sensitivityModel with systemSelectedAt := fun _ _ => False }
def changedEndpointsModel :=
  { sensitivityModel with endpointsSelectedAt := fun _ _ _ _ => False }
def changedPartitionSelectionModel :=
  { sensitivityModel with
      partitionSelectsIntermediateAt := fun _ _ _ _ => False }
def changedHistoryConnectionModel :=
  { sensitivityModel with
      historyConnectsEndpointsAt := fun _ _ _ _ _ => False }
def changedActionAssignmentModel :=
  { sensitivityModel with actionAssignedToHistoryAt := fun _ _ _ _ => False }
def changedActionAdditivityModel :=
  { sensitivityModel with
      actionAdditiveOverPartitionAt := fun _ _ _ _ _ => False }
def changedLocalPhaseModel :=
  { sensitivityModel with
      localAmplitudeHasActionPhaseAt := fun _ _ _ _ _ => False }
def changedCompositionModel :=
  { sensitivityModel with
      intermediateCompositionCalculatedAt := fun _ _ _ _ _ _ => False }
def changedEndpointAmplitudeModel :=
  { sensitivityModel with
      composedAmplitudeRepresentsEndpointTransitionAt :=
        fun _ _ _ _ _ => False }
def changedZeroParameterLimitModel :=
  { sensitivityModel with zeroParameterLimitAt := fun _ _ => False }
def changedCancellationModel :=
  { sensitivityModel with
      nonstationaryContributionsCancelAt := fun _ _ _ _ => False }
def changedStationaryCalculationModel :=
  { sensitivityModel with
      stationaryContributionCalculatedAt := fun _ _ _ _ _ => False }
def changedStationaryBridgeModel :=
  { sensitivityModel with
      stationaryContributionRepresentsStationaryActionAt :=
        fun _ _ _ _ => False }
def changedStationaryHistoryModel :=
  { sensitivityModel with stationaryHistoryAt := fun _ _ _ _ => False }

private theorem changed_relation_breaks_selected_semantics
    (changed : ActionPhaseCompositionModel
      Bool Bool Bool Bool Bool Bool Bool Bool)
    (observe :
      ActionPhaseCompositionModel Bool Bool Bool Bool Bool Bool Bool Bool ->
        Prop)
    (changedFalse : ¬observe changed)
    (selectedTrue :
      observe (sensitivityContext.modelAt
        false false false false false false false false false false)) :
    ¬sensitivityContext.SelectedActionPhaseSemanticsAt changed := by
  intro selected
  apply changedFalse
  rw [selected]
  simpa [selectedModel, sensitivityContext] using selectedTrue

theorem all_fifteen_relation_families_are_observable :
    ¬sensitivityContext.SelectedActionPhaseSemanticsAt changedValidityModel ∧
      ¬sensitivityContext.SelectedActionPhaseSemanticsAt
          changedSystemSelectionModel ∧
        ¬sensitivityContext.SelectedActionPhaseSemanticsAt
            changedEndpointsModel ∧
            ¬sensitivityContext.SelectedActionPhaseSemanticsAt
                changedPartitionSelectionModel ∧
              ¬sensitivityContext.SelectedActionPhaseSemanticsAt
                  changedHistoryConnectionModel ∧
                ¬sensitivityContext.SelectedActionPhaseSemanticsAt
                    changedActionAssignmentModel ∧
                  ¬sensitivityContext.SelectedActionPhaseSemanticsAt
                      changedActionAdditivityModel ∧
                    ¬sensitivityContext.SelectedActionPhaseSemanticsAt
                        changedLocalPhaseModel ∧
                      ¬sensitivityContext.SelectedActionPhaseSemanticsAt
                          changedCompositionModel ∧
                        ¬sensitivityContext.SelectedActionPhaseSemanticsAt
                            changedEndpointAmplitudeModel ∧
                          ¬sensitivityContext.SelectedActionPhaseSemanticsAt
                              changedZeroParameterLimitModel ∧
                            ¬sensitivityContext.SelectedActionPhaseSemanticsAt
                                changedCancellationModel ∧
                              ¬sensitivityContext.SelectedActionPhaseSemanticsAt
                                  changedStationaryCalculationModel ∧
                                ¬sensitivityContext.SelectedActionPhaseSemanticsAt
                                    changedStationaryBridgeModel ∧
                                  ¬sensitivityContext.SelectedActionPhaseSemanticsAt
                                    changedStationaryHistoryModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply changed_relation_breaks_selected_semantics
      changedValidityModel (fun model => model.validAt false false)
    · simp [changedValidityModel, sensitivityModel, sensitivityContext]
    · simp [sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedSystemSelectionModel (fun model => model.systemSelectedAt false false)
    · simp [changedSystemSelectionModel, sensitivityModel, sensitivityContext]
    · simp [sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedEndpointsModel
        (fun model => model.endpointsSelectedAt false false false false)
    · simp [changedEndpointsModel, sensitivityModel, sensitivityContext]
    · simp [sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedPartitionSelectionModel
        (fun model => model.partitionSelectsIntermediateAt false false false false)
    · simp [changedPartitionSelectionModel, sensitivityModel,
        sensitivityContext]
    · simp [sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedHistoryConnectionModel
        (fun model => model.historyConnectsEndpointsAt
          false false false false false)
    · simp [changedHistoryConnectionModel, sensitivityModel,
        sensitivityContext]
    · simp [sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedActionAssignmentModel
        (fun model => model.actionAssignedToHistoryAt false false false false)
    · simp [changedActionAssignmentModel, sensitivityModel,
        sensitivityContext]
    · simp [sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedActionAdditivityModel
        (fun model => model.actionAdditiveOverPartitionAt
          false false false false false)
    · simp [changedActionAdditivityModel, sensitivityModel,
        sensitivityContext]
    · simp [sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedLocalPhaseModel
        (fun model => model.localAmplitudeHasActionPhaseAt
          false false false false false)
    · simp [changedLocalPhaseModel, sensitivityModel, sensitivityContext]
    · simp [sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedCompositionModel
        (fun model => model.intermediateCompositionCalculatedAt
          false false false false false false)
    · simp [changedCompositionModel, sensitivityModel, sensitivityContext]
    · simp [sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedEndpointAmplitudeModel
        (fun model => model.composedAmplitudeRepresentsEndpointTransitionAt
          false false false false false)
    · simp [changedEndpointAmplitudeModel, sensitivityModel,
        sensitivityContext]
    · simp [sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedZeroParameterLimitModel
        (fun model => model.zeroParameterLimitAt false false)
    · simp [changedZeroParameterLimitModel, sensitivityModel, sensitivityContext]
    · simp [sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedCancellationModel
        (fun model => model.nonstationaryContributionsCancelAt
          false false false false)
    · simp [changedCancellationModel, sensitivityModel, sensitivityContext]
    · simp [sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedStationaryCalculationModel
        (fun model => model.stationaryContributionCalculatedAt
          false false false false false)
    · simp [changedStationaryCalculationModel, sensitivityModel,
        sensitivityContext]
    · simp [sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedStationaryBridgeModel
        (fun model => model.stationaryContributionRepresentsStationaryActionAt
          false false false false)
    · simp [changedStationaryBridgeModel, sensitivityModel,
        sensitivityContext]
    · simp [sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedStationaryHistoryModel
        (fun model => model.stationaryHistoryAt false false false false)
    · simp [changedStationaryHistoryModel, sensitivityModel,
        sensitivityContext]
    · simp [sensitivityContext, modelAt]

inductive SelectedActionPhaseCompositionIndex where
  | system
  | initialConfiguration
  | intermediateConfiguration
  | finalConfiguration
  | history
  | partition
  | action
  | localAmplitude
  | composedAmplitude
  | regime
deriving DecidableEq, Repr

def mutateSelectedActionPhaseCompositionIndex :
    SelectedActionPhaseCompositionIndex →
      ActionPhaseCompositionModel Bool Bool Bool Bool Bool Bool Bool Bool
  | .system => changedSystemModel
  | .initialConfiguration => changedInitialModel
  | .intermediateConfiguration => changedIntermediateModel
  | .finalConfiguration => changedFinalModel
  | .history => changedHistoryModel
  | .partition => changedPartitionModel
  | .action => changedActionModel
  | .localAmplitude => changedLocalAmplitudeModel
  | .composedAmplitude => changedComposedAmplitudeModel
  | .regime => changedRegimeModel

inductive ActionPhaseCompositionRetainedFamily where
  | validity
  | systemSelection
  | endpoints
  | partitionSelection
  | historyConnection
  | actionAssignment
  | actionAdditivity
  | localPhase
  | composition
  | endpointAmplitude
  | zeroParameterLimit
  | cancellation
  | stationaryCalculation
  | stationaryBridge
  | stationaryHistory
deriving DecidableEq, Repr

def mutateActionPhaseCompositionRetainedFamily :
    ActionPhaseCompositionRetainedFamily →
      ActionPhaseCompositionModel Bool Bool Bool Bool Bool Bool Bool Bool
  | .validity => changedValidityModel
  | .systemSelection => changedSystemSelectionModel
  | .endpoints => changedEndpointsModel
  | .partitionSelection => changedPartitionSelectionModel
  | .historyConnection => changedHistoryConnectionModel
  | .actionAssignment => changedActionAssignmentModel
  | .actionAdditivity => changedActionAdditivityModel
  | .localPhase => changedLocalPhaseModel
  | .composition => changedCompositionModel
  | .endpointAmplitude => changedEndpointAmplitudeModel
  | .zeroParameterLimit => changedZeroParameterLimitModel
  | .cancellation => changedCancellationModel
  | .stationaryCalculation => changedStationaryCalculationModel
  | .stationaryBridge => changedStationaryBridgeModel
  | .stationaryHistory => changedStationaryHistoryModel

theorem selected_semantics_model_has_nonvacuous_action_phase_composition :
    sensitivityModel.NonvacuousActionPhaseCompositionAt := by
  simp [ActionPhaseCompositionModel.NonvacuousActionPhaseCompositionAt,
    sensitivityModel, sensitivityContext, selectedModel, modelAt]

theorem
    all_ten_selected_indices_directly_change_nonvacuous_action_phase_composition :
    ∀ index : SelectedActionPhaseCompositionIndex,
      sensitivityModel.NonvacuousActionPhaseCompositionAt ∧
        ¬((mutateSelectedActionPhaseCompositionIndex index)
          |>.NonvacuousActionPhaseCompositionAt) := by
  intro index
  cases index <;>
    simp [ActionPhaseCompositionModel.NonvacuousActionPhaseCompositionAt,
      mutateSelectedActionPhaseCompositionIndex, sensitivityModel,
      changedSystemModel, changedInitialModel, changedIntermediateModel,
      changedFinalModel, changedHistoryModel, changedPartitionModel,
      changedActionModel, changedLocalAmplitudeModel,
      changedComposedAmplitudeModel, changedRegimeModel, sensitivityContext,
      selectedModel, modelAt]

theorem
    all_fifteen_relation_families_directly_change_nonvacuous_action_phase_composition :
    ∀ family : ActionPhaseCompositionRetainedFamily,
      sensitivityModel.NonvacuousActionPhaseCompositionAt ∧
        ¬((mutateActionPhaseCompositionRetainedFamily family)
          |>.NonvacuousActionPhaseCompositionAt) := by
  intro family
  cases family <;>
    simp [ActionPhaseCompositionModel.NonvacuousActionPhaseCompositionAt,
      mutateActionPhaseCompositionRetainedFamily, sensitivityModel,
      changedValidityModel, changedSystemSelectionModel,
      changedEndpointsModel, changedPartitionSelectionModel,
      changedHistoryConnectionModel, changedActionAssignmentModel,
      changedActionAdditivityModel, changedLocalPhaseModel,
      changedCompositionModel, changedEndpointAmplitudeModel,
      changedZeroParameterLimitModel, changedCancellationModel,
      changedStationaryCalculationModel, changedStationaryBridgeModel,
      changedStationaryHistoryModel, sensitivityContext, selectedModel,
      modelAt]

end ModelSensitivity

inductive PhysicalActionPhaseSystem where
  | diracWellOrderedCanonicalTransformation
  | feynmanNonrelativisticPositionPath
  | feynmanNonlocalHigherDerivativeExtension
deriving DecidableEq, Repr

inductive PhysicalActionPhaseConfiguration where
  | diracInitialCanonicalCoordinate
  | diracIntermediateCanonicalCoordinate
  | diracFinalCanonicalCoordinate
  | feynmanInitialPosition
  | feynmanIntermediatePosition
  | feynmanAlternativeIntermediatePosition
  | feynmanFinalPosition
deriving DecidableEq, Repr

inductive PhysicalActionPhaseHistory where
  | diracCanonicalEndpointHistory
  | feynmanTimeSlicedPositionPath
  | feynmanAlternativePositionPath
  | feynmanNonlocalHigherDerivativePath
deriving DecidableEq, Repr

inductive PhysicalActionPhasePartition where
  | diracIntermediateCoordinateResolution
  | feynmanEqualTimeCoordinateSubdivision
  | feynmanMeasuredAlternativeSubdivision
  | feynmanUnnormalizedCoordinateSubdivision
deriving DecidableEq, Repr

inductive PhysicalActionPhaseAction where
  | diracCanonicalHamiltonPrincipalAction
  | feynmanQuadraticVelocityClassicalAction
  | feynmanNonlocalHigherDerivativeAction
deriving DecidableEq, Repr

inductive PhysicalActionPhaseLocalAmplitude where
  | diracInfinitesimalTransformationFunction
  | feynmanEqualMagnitudeActionPhaseContribution
  | feynmanResolvedAlternativeProbability
  | feynmanUnnormalizedPathContribution
deriving DecidableEq, Repr

inductive PhysicalActionPhaseComposedAmplitude where
  | diracIntegratedEndpointTransformationFunction
  | feynmanCoherentNormalizedRegionalAmplitude
  | feynmanResolvedIncoherentAlternativeWeight
  | feynmanUnnormalizedRegionalContribution
deriving DecidableEq, Repr

inductive PhysicalActionPhaseRegime where
  | diracVanishingPlanckCanonicalLimit
  | feynmanVanishingPlanckQuadraticVelocityLimit
  | feynmanFinitePlanckStationaryApproximation
  | feynmanNonquadraticVelocityExtension
  | feynmanNonlocalHigherDerivativeRegime
deriving DecidableEq, Repr

inductive PhysicalActionPhaseSource where
  | dirac1933OrderedTransformationFunction
  | feynman1948NormalizedPositionPathPostulates
deriving DecidableEq, Repr

inductive PhysicalActionPhaseSourceBridge where
  | diracWellOrderedMixedRepresentation
  | diracCanonicalContactGeneratingFunction
  | diracInfinitesimalLagrangianPhaseCorrespondence
  | diracFiniteEndpointSegmentActionAdditivity
  | diracIntermediateCanonicalCoordinateIntegration
  | diracFiniteEndpointTransformationComposition
  | diracVanishingPlanckStationaryPhaseCancellation
  | diracStationaryActionClassicalCorrespondence
  | diracFourDimensionalBoundaryCompositionProposal
  | feynmanDistinguishedAlternativesProbabilitySum
  | feynmanUndistinguishedAlternativesAmplitudeSum
  | feynmanIdealPositionRegionMeasurement
  | feynmanEqualMagnitudeActionPhasePostulate
  | feynmanEqualTimeCoordinateSubdivision
  | feynmanNonzeroSliceNormalization
  | feynmanTimeSliceLimitOfRegionalAmplitude
  | feynmanAdjacentSegmentActionAdditivity
  | feynmanCoherentAllPathConfigurationIntegral
  | feynmanRegionalProbabilityAbsoluteSquare
  | feynmanPastFuturePathFactorization
  | feynmanQuadraticVelocityLagrangianRestriction
  | feynmanShortTimeFirstOrderErrorControl
  | feynmanGaussianNormalizationAndMoments
  | feynmanSchrodingerWaveEquationDerivation
  | feynmanVanishingPlanckStationaryPhaseCancellation
  | feynmanStationaryActionClassicalCorrespondence
  | feynmanUndefinedIdealMeasurementAcknowledged
  | feynmanNonpositiveComplexPathMeasureCaveat
  | feynmanHigherDerivativeWaveFunctionObstruction
  | feynmanFormalRelativisticExtensionLimitation
deriving DecidableEq, Repr

inductive PhysicalActionPhaseInterpretiveClaim where
  | canonicalTransformationActionPhaseCorrespondence
  | normalizedNonrelativisticPathAmplitude
  | quadraticVelocitySchrodingerEquivalence
  | exactStationaryActionInVanishingPlanckLimit
  | rigorousContinuumComplexPathMeasure
  | preciseUndisturbingIdealMeasurementDefinition
  | generalNonquadraticSchrodingerEquivalence
  | fullyDerivedRelativisticPathDynamics
  | fourDimensionalGeneralizedBoundaryTransformation
deriving DecidableEq, Repr

inductive PhysicalActionPhaseScopeObligation where
  | intermediateAlternativeComposition
  | measuredAlternativeComposition
  | timeSliceNormalization
  | continuumComplexPathMeasure
  | preciseIdealMeasurementDefinition
  | schrodingerEquivalence
  | nonquadraticVelocitySchrodingerEquation
  | higherDerivativeWaveFunction
  | relativisticPathDynamics
  | fourDimensionalBoundaryComposition
  | finitePlanckExactClassicalTrajectory
deriving DecidableEq, Repr

inductive PhysicalActionPhaseScopeStatus where
  | transformationFunctionIntegration
  | coherentAmplitudeBeforeSquaring
  | incoherentProbabilityAfterDistinguishing
  | nonzeroNormalizationRequired
  | acknowledgedMathematicallyUnresolved
  | acknowledgedOperationallyUndefined
  | establishedOnlyForQuadraticVelocity
  | outsideEstablishedSourceScope
  | obstructedByNonlocalAction
  | formalExtensionNotPhysicallyEstablished
  | proposedBoundaryGeneralization
  | approximationNotExactAtFinitePlanck
deriving DecidableEq, Repr

inductive PhysicalActionPhaseMeasurementState where
  | coherentUnobservedAlternatives
  | resolvedDisturbedAlternatives
deriving DecidableEq, Repr

inductive PhysicalActionPhaseMeasurementIntervention where
  | idealRegionOnlyIntervention
  | whichAlternativeResolvingIntervention
deriving DecidableEq, Repr

inductive PhysicalActionPhaseMeasurementProcedure where
  | idealUnresolvedRegionProcedure
  | resolvedIntermediateAlternativeProcedure
deriving DecidableEq, Repr

inductive PhysicalActionPhaseMeasurementApparatus where
  | idealRegionDetector
  | resolvedAlternativeDetector
deriving DecidableEq, Repr

inductive PhysicalActionPhaseMeasurementRecord where
  | regionAffirmed
  | intermediateAlternativeIdentified
deriving DecidableEq, Repr

def physicalActionPhaseSourceBridgeAt :
    PhysicalActionPhaseSource → PhysicalActionPhaseSourceBridge → Prop
  | .dirac1933OrderedTransformationFunction,
      .diracWellOrderedMixedRepresentation => True
  | .dirac1933OrderedTransformationFunction,
      .diracCanonicalContactGeneratingFunction => True
  | .dirac1933OrderedTransformationFunction,
      .diracInfinitesimalLagrangianPhaseCorrespondence => True
  | .dirac1933OrderedTransformationFunction,
      .diracFiniteEndpointSegmentActionAdditivity => True
  | .dirac1933OrderedTransformationFunction,
      .diracIntermediateCanonicalCoordinateIntegration => True
  | .dirac1933OrderedTransformationFunction,
      .diracFiniteEndpointTransformationComposition => True
  | .dirac1933OrderedTransformationFunction,
      .diracVanishingPlanckStationaryPhaseCancellation => True
  | .dirac1933OrderedTransformationFunction,
      .diracStationaryActionClassicalCorrespondence => True
  | .dirac1933OrderedTransformationFunction,
      .diracFourDimensionalBoundaryCompositionProposal => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanDistinguishedAlternativesProbabilitySum => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanUndistinguishedAlternativesAmplitudeSum => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanIdealPositionRegionMeasurement => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanEqualMagnitudeActionPhasePostulate => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanEqualTimeCoordinateSubdivision => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanNonzeroSliceNormalization => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanTimeSliceLimitOfRegionalAmplitude => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanAdjacentSegmentActionAdditivity => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanCoherentAllPathConfigurationIntegral => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanRegionalProbabilityAbsoluteSquare => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanPastFuturePathFactorization => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanQuadraticVelocityLagrangianRestriction => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanShortTimeFirstOrderErrorControl => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanGaussianNormalizationAndMoments => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanSchrodingerWaveEquationDerivation => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanVanishingPlanckStationaryPhaseCancellation => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanStationaryActionClassicalCorrespondence => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanUndefinedIdealMeasurementAcknowledged => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanNonpositiveComplexPathMeasureCaveat => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanHigherDerivativeWaveFunctionObstruction => True
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanFormalRelativisticExtensionLimitation => True
  | _, _ => False

def physicalActionPhaseWithheldBridgeAt
    (source : PhysicalActionPhaseSource)
    (withheld bridge : PhysicalActionPhaseSourceBridge) : Prop :=
  physicalActionPhaseSourceBridgeAt source bridge ∧ bridge ≠ withheld

def physicalActionPhaseScopeStatusAt :
    PhysicalActionPhaseSource → PhysicalActionPhaseScopeObligation →
      PhysicalActionPhaseScopeStatus
  | .dirac1933OrderedTransformationFunction,
      .intermediateAlternativeComposition => .transformationFunctionIntegration
  | .feynman1948NormalizedPositionPathPostulates,
      .intermediateAlternativeComposition => .coherentAmplitudeBeforeSquaring
  | .feynman1948NormalizedPositionPathPostulates,
      .measuredAlternativeComposition =>
        .incoherentProbabilityAfterDistinguishing
  | .feynman1948NormalizedPositionPathPostulates,
      .timeSliceNormalization => .nonzeroNormalizationRequired
  | .feynman1948NormalizedPositionPathPostulates,
      .continuumComplexPathMeasure => .acknowledgedMathematicallyUnresolved
  | .feynman1948NormalizedPositionPathPostulates,
      .preciseIdealMeasurementDefinition => .acknowledgedOperationallyUndefined
  | .feynman1948NormalizedPositionPathPostulates,
      .schrodingerEquivalence => .establishedOnlyForQuadraticVelocity
  | .feynman1948NormalizedPositionPathPostulates,
      .nonquadraticVelocitySchrodingerEquation =>
        .outsideEstablishedSourceScope
  | .feynman1948NormalizedPositionPathPostulates,
      .higherDerivativeWaveFunction => .obstructedByNonlocalAction
  | .feynman1948NormalizedPositionPathPostulates,
      .relativisticPathDynamics => .formalExtensionNotPhysicallyEstablished
  | .dirac1933OrderedTransformationFunction,
      .fourDimensionalBoundaryComposition => .proposedBoundaryGeneralization
  | _, .finitePlanckExactClassicalTrajectory =>
      .approximationNotExactAtFinitePlanck
  | _, _ => .outsideEstablishedSourceScope

def physicalActionPhaseInterpretationPossibility :
    PossibilityStatusContext
      PhysicalActionPhaseInterpretiveClaim PhysicalActionPhaseSource where
  consideredPossibleAt
    | .canonicalTransformationActionPhaseCorrespondence,
        .dirac1933OrderedTransformationFunction => True
    | .normalizedNonrelativisticPathAmplitude,
        .feynman1948NormalizedPositionPathPostulates => True
    | .quadraticVelocitySchrodingerEquivalence,
        .feynman1948NormalizedPositionPathPostulates => True
    | .exactStationaryActionInVanishingPlanckLimit, _ => True
    | .rigorousContinuumComplexPathMeasure,
        .feynman1948NormalizedPositionPathPostulates => True
    | .preciseUndisturbingIdealMeasurementDefinition,
        .feynman1948NormalizedPositionPathPostulates => True
    | .generalNonquadraticSchrodingerEquivalence,
        .feynman1948NormalizedPositionPathPostulates => True
    | .fullyDerivedRelativisticPathDynamics,
        .feynman1948NormalizedPositionPathPostulates => True
    | .fourDimensionalGeneralizedBoundaryTransformation,
        .dirac1933OrderedTransformationFunction => True
    | _, _ => False

def physicalActionPhaseInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalActionPhaseInterpretiveClaim PhysicalActionPhaseSource where
  establishedAt
    | .canonicalTransformationActionPhaseCorrespondence,
        .dirac1933OrderedTransformationFunction => True
    | .normalizedNonrelativisticPathAmplitude,
        .feynman1948NormalizedPositionPathPostulates => True
    | .quadraticVelocitySchrodingerEquivalence,
        .feynman1948NormalizedPositionPathPostulates => True
    | .exactStationaryActionInVanishingPlanckLimit, _ => True
    | _, _ => False

def physicalActionPhaseAlternativeMeasurement :
    StateChangeMeasurementContext
      PhysicalActionPhaseSystem PhysicalActionPhaseMeasurementState
        PhysicalActionPhaseMeasurementIntervention
          PhysicalActionPhaseMeasurementProcedure
            PhysicalActionPhaseMeasurementApparatus
              PhysicalActionPhaseMeasurementRecord PhysicalActionPhaseRegime where
  performs
    | .idealUnresolvedRegionProcedure,
        .idealRegionDetector, .idealRegionOnlyIntervention,
          .feynmanNonrelativisticPositionPath,
            .coherentUnobservedAlternatives,
              .coherentUnobservedAlternatives, .regionAffirmed,
                .feynmanVanishingPlanckQuadraticVelocityLimit => True
    | .resolvedIntermediateAlternativeProcedure,
        .resolvedAlternativeDetector,
          .whichAlternativeResolvingIntervention,
            .feynmanNonrelativisticPositionPath,
              .coherentUnobservedAlternatives,
                .resolvedDisturbedAlternatives,
                  .intermediateAlternativeIdentified,
                    .feynmanVanishingPlanckQuadraticVelocityLimit => True
    | _, _, _, _, _, _, _, _ => False
  stateEquivalent left right _ := left = right

def physicalActionPhaseCoherentAlternativeWeightAt
    (left right : Int) : Int :=
  (left + right) * (left + right)

def physicalActionPhaseResolvedAlternativeWeightAt
    (left right : Int) : Int :=
  left * left + right * right

def physicalActionPhaseSliceNormalizationAt :
    PhysicalActionPhasePartition → Int
  | .diracIntermediateCoordinateResolution => 1
  | .feynmanEqualTimeCoordinateSubdivision => 2
  | .feynmanMeasuredAlternativeSubdivision => 2
  | .feynmanUnnormalizedCoordinateSubdivision => 0

def physicalActionPhaseSchrodingerEquivalenceAt :
    PhysicalActionPhaseSource → PhysicalActionPhaseRegime → Prop
  | .feynman1948NormalizedPositionPathPostulates,
      .feynmanVanishingPlanckQuadraticVelocityLimit =>
        physicalActionPhaseSourceBridgeAt
            .feynman1948NormalizedPositionPathPostulates
              .feynmanQuadraticVelocityLagrangianRestriction ∧
          physicalActionPhaseSourceBridgeAt
              .feynman1948NormalizedPositionPathPostulates
                .feynmanShortTimeFirstOrderErrorControl ∧
            physicalActionPhaseSourceBridgeAt
                .feynman1948NormalizedPositionPathPostulates
                  .feynmanGaussianNormalizationAndMoments ∧
              physicalActionPhaseSourceBridgeAt
                .feynman1948NormalizedPositionPathPostulates
                  .feynmanSchrodingerWaveEquationDerivation
  | _, _ => False

def physicalActionPhaseValidAt :
    PhysicalActionPhaseSystem → PhysicalActionPhaseRegime → Prop
  | .diracWellOrderedCanonicalTransformation,
      .diracVanishingPlanckCanonicalLimit => True
  | .feynmanNonrelativisticPositionPath,
      .feynmanVanishingPlanckQuadraticVelocityLimit => True
  | .feynmanNonrelativisticPositionPath,
      .feynmanFinitePlanckStationaryApproximation => True
  | _, _ => False

def physicalActionPhaseEndpointsSelectedAt :
    PhysicalActionPhaseConfiguration → PhysicalActionPhaseConfiguration →
      PhysicalActionPhaseSystem → PhysicalActionPhaseRegime → Prop
  | .diracInitialCanonicalCoordinate, .diracFinalCanonicalCoordinate,
      .diracWellOrderedCanonicalTransformation, regime =>
        physicalActionPhaseValidAt .diracWellOrderedCanonicalTransformation regime
  | .feynmanInitialPosition, .feynmanFinalPosition,
      .feynmanNonrelativisticPositionPath, regime =>
        physicalActionPhaseValidAt .feynmanNonrelativisticPositionPath regime
  | _, _, _, _ => False

def physicalActionPhaseIntermediateSelectedAt :
    PhysicalActionPhasePartition → PhysicalActionPhaseConfiguration →
      PhysicalActionPhaseSystem → PhysicalActionPhaseRegime → Prop
  | .diracIntermediateCoordinateResolution,
      .diracIntermediateCanonicalCoordinate,
        .diracWellOrderedCanonicalTransformation, regime =>
          physicalActionPhaseValidAt .diracWellOrderedCanonicalTransformation regime
  | .feynmanEqualTimeCoordinateSubdivision,
      .feynmanIntermediatePosition,
        .feynmanNonrelativisticPositionPath, regime =>
          physicalActionPhaseValidAt .feynmanNonrelativisticPositionPath regime
  | _, _, _, _ => False

def physicalActionPhaseHistoryConnectsAt :
    PhysicalActionPhaseHistory → PhysicalActionPhaseConfiguration →
      PhysicalActionPhaseConfiguration → PhysicalActionPhaseSystem →
        PhysicalActionPhaseRegime → Prop
  | .diracCanonicalEndpointHistory, .diracInitialCanonicalCoordinate,
      .diracFinalCanonicalCoordinate,
        .diracWellOrderedCanonicalTransformation, regime =>
          physicalActionPhaseValidAt .diracWellOrderedCanonicalTransformation regime
  | .feynmanTimeSlicedPositionPath, .feynmanInitialPosition,
      .feynmanFinalPosition, .feynmanNonrelativisticPositionPath, regime =>
        physicalActionPhaseValidAt .feynmanNonrelativisticPositionPath regime
  | _, _, _, _, _ => False

def physicalActionPhaseAssignedToHistoryAt :
    PhysicalActionPhaseAction → PhysicalActionPhaseHistory →
      PhysicalActionPhaseSystem → PhysicalActionPhaseRegime → Prop
  | .diracCanonicalHamiltonPrincipalAction, .diracCanonicalEndpointHistory,
      .diracWellOrderedCanonicalTransformation, regime =>
        physicalActionPhaseValidAt
            .diracWellOrderedCanonicalTransformation regime ∧
          physicalActionPhaseSourceBridgeAt
              .dirac1933OrderedTransformationFunction
                .diracWellOrderedMixedRepresentation ∧
            physicalActionPhaseSourceBridgeAt
              .dirac1933OrderedTransformationFunction
                .diracCanonicalContactGeneratingFunction
  | .feynmanQuadraticVelocityClassicalAction,
      .feynmanTimeSlicedPositionPath,
        .feynmanNonrelativisticPositionPath, regime =>
          physicalActionPhaseValidAt
              .feynmanNonrelativisticPositionPath regime ∧
            physicalActionPhaseSourceBridgeAt
              .feynman1948NormalizedPositionPathPostulates
                .feynmanQuadraticVelocityLagrangianRestriction
  | _, _, _, _ => False

def physicalActionPhaseAdditiveOverPartitionAt :
    PhysicalActionPhaseAction → PhysicalActionPhaseHistory →
      PhysicalActionPhasePartition → PhysicalActionPhaseSystem →
        PhysicalActionPhaseRegime → Prop
  | .diracCanonicalHamiltonPrincipalAction, .diracCanonicalEndpointHistory,
      .diracIntermediateCoordinateResolution,
        .diracWellOrderedCanonicalTransformation, regime =>
          physicalActionPhaseValidAt
              .diracWellOrderedCanonicalTransformation regime ∧
            physicalActionPhaseSourceBridgeAt
              .dirac1933OrderedTransformationFunction
                .diracFiniteEndpointSegmentActionAdditivity
  | .feynmanQuadraticVelocityClassicalAction,
      .feynmanTimeSlicedPositionPath,
        .feynmanEqualTimeCoordinateSubdivision,
          .feynmanNonrelativisticPositionPath, regime =>
            physicalActionPhaseValidAt
                .feynmanNonrelativisticPositionPath regime ∧
              physicalActionPhaseSourceBridgeAt
                .feynman1948NormalizedPositionPathPostulates
                  .feynmanAdjacentSegmentActionAdditivity
  | _, _, _, _, _ => False

def physicalActionPhaseLocalAmplitudeAt :
    PhysicalActionPhaseLocalAmplitude → PhysicalActionPhaseAction →
      PhysicalActionPhaseHistory → PhysicalActionPhaseSystem →
        PhysicalActionPhaseRegime → Prop
  | .diracInfinitesimalTransformationFunction,
      .diracCanonicalHamiltonPrincipalAction,
        .diracCanonicalEndpointHistory,
          .diracWellOrderedCanonicalTransformation, regime =>
            physicalActionPhaseValidAt
                .diracWellOrderedCanonicalTransformation regime ∧
              physicalActionPhaseSourceBridgeAt
                .dirac1933OrderedTransformationFunction
                  .diracInfinitesimalLagrangianPhaseCorrespondence
  | .feynmanEqualMagnitudeActionPhaseContribution,
      .feynmanQuadraticVelocityClassicalAction,
        .feynmanTimeSlicedPositionPath,
          .feynmanNonrelativisticPositionPath, regime =>
            physicalActionPhaseValidAt
                .feynmanNonrelativisticPositionPath regime ∧
              physicalActionPhaseSourceBridgeAt
                .feynman1948NormalizedPositionPathPostulates
                  .feynmanEqualMagnitudeActionPhasePostulate
  | _, _, _, _, _ => False

def physicalActionPhaseIntermediateCompositionAt :
    PhysicalActionPhaseComposedAmplitude → PhysicalActionPhaseLocalAmplitude →
      PhysicalActionPhasePartition → PhysicalActionPhaseConfiguration →
        PhysicalActionPhaseSystem → PhysicalActionPhaseRegime → Prop
  | .diracIntegratedEndpointTransformationFunction,
      .diracInfinitesimalTransformationFunction,
        .diracIntermediateCoordinateResolution,
          .diracIntermediateCanonicalCoordinate,
            .diracWellOrderedCanonicalTransformation, regime =>
              physicalActionPhaseValidAt
                  .diracWellOrderedCanonicalTransformation regime ∧
                physicalActionPhaseSourceBridgeAt
                  .dirac1933OrderedTransformationFunction
                    .diracIntermediateCanonicalCoordinateIntegration
  | .feynmanCoherentNormalizedRegionalAmplitude,
      .feynmanEqualMagnitudeActionPhaseContribution,
        .feynmanEqualTimeCoordinateSubdivision,
          .feynmanIntermediatePosition,
            .feynmanNonrelativisticPositionPath, regime =>
              physicalActionPhaseValidAt
                  .feynmanNonrelativisticPositionPath regime ∧
                physicalActionPhaseSourceBridgeAt
                    .feynman1948NormalizedPositionPathPostulates
                      .feynmanUndistinguishedAlternativesAmplitudeSum ∧
                  physicalActionPhaseSourceBridgeAt
                      .feynman1948NormalizedPositionPathPostulates
                        .feynmanIdealPositionRegionMeasurement ∧
                    physicalActionPhaseSourceBridgeAt
                        .feynman1948NormalizedPositionPathPostulates
                          .feynmanEqualTimeCoordinateSubdivision ∧
                      physicalActionPhaseSourceBridgeAt
                          .feynman1948NormalizedPositionPathPostulates
                            .feynmanNonzeroSliceNormalization ∧
                        physicalActionPhaseSourceBridgeAt
                            .feynman1948NormalizedPositionPathPostulates
                              .feynmanTimeSliceLimitOfRegionalAmplitude ∧
                          physicalActionPhaseSourceBridgeAt
                            .feynman1948NormalizedPositionPathPostulates
                              .feynmanCoherentAllPathConfigurationIntegral
  | _, _, _, _, _, _ => False

def physicalActionPhaseEndpointAmplitudeAt :
    PhysicalActionPhaseComposedAmplitude → PhysicalActionPhaseConfiguration →
      PhysicalActionPhaseConfiguration → PhysicalActionPhaseSystem →
        PhysicalActionPhaseRegime → Prop
  | .diracIntegratedEndpointTransformationFunction,
      .diracInitialCanonicalCoordinate, .diracFinalCanonicalCoordinate,
        .diracWellOrderedCanonicalTransformation, regime =>
          physicalActionPhaseValidAt
              .diracWellOrderedCanonicalTransformation regime ∧
            physicalActionPhaseSourceBridgeAt
              .dirac1933OrderedTransformationFunction
                .diracFiniteEndpointTransformationComposition
  | .feynmanCoherentNormalizedRegionalAmplitude,
      .feynmanInitialPosition, .feynmanFinalPosition,
        .feynmanNonrelativisticPositionPath, regime =>
          physicalActionPhaseValidAt
              .feynmanNonrelativisticPositionPath regime ∧
            physicalActionPhaseSourceBridgeAt
              .feynman1948NormalizedPositionPathPostulates
                .feynmanPastFuturePathFactorization
  | _, _, _, _, _ => False

def physicalActionPhaseZeroParameterLimitAt :
    PhysicalActionPhaseSystem → PhysicalActionPhaseRegime → Prop
  | .diracWellOrderedCanonicalTransformation,
      .diracVanishingPlanckCanonicalLimit =>
        physicalActionPhaseSourceBridgeAt
          .dirac1933OrderedTransformationFunction
            .diracVanishingPlanckStationaryPhaseCancellation
  | .feynmanNonrelativisticPositionPath,
      .feynmanVanishingPlanckQuadraticVelocityLimit =>
        physicalActionPhaseSourceBridgeAt
          .feynman1948NormalizedPositionPathPostulates
            .feynmanVanishingPlanckStationaryPhaseCancellation
  | _, _ => False

def physicalActionPhaseCancellationAt :
    PhysicalActionPhaseComposedAmplitude → PhysicalActionPhasePartition →
      PhysicalActionPhaseSystem → PhysicalActionPhaseRegime → Prop
  | .diracIntegratedEndpointTransformationFunction,
      .diracIntermediateCoordinateResolution,
        .diracWellOrderedCanonicalTransformation, regime =>
          physicalActionPhaseValidAt
              .diracWellOrderedCanonicalTransformation regime ∧
            physicalActionPhaseSourceBridgeAt
              .dirac1933OrderedTransformationFunction
                .diracVanishingPlanckStationaryPhaseCancellation
  | .feynmanCoherentNormalizedRegionalAmplitude,
      .feynmanEqualTimeCoordinateSubdivision,
        .feynmanNonrelativisticPositionPath, regime =>
          physicalActionPhaseValidAt
              .feynmanNonrelativisticPositionPath regime ∧
            physicalActionPhaseSourceBridgeAt
              .feynman1948NormalizedPositionPathPostulates
                .feynmanVanishingPlanckStationaryPhaseCancellation
  | _, _, _, _ => False

def physicalActionPhaseStationaryContributionAt :
    PhysicalActionPhaseHistory → PhysicalActionPhaseAction →
      PhysicalActionPhasePartition → PhysicalActionPhaseSystem →
        PhysicalActionPhaseRegime → Prop
  | .diracCanonicalEndpointHistory, .diracCanonicalHamiltonPrincipalAction,
      .diracIntermediateCoordinateResolution,
        .diracWellOrderedCanonicalTransformation, regime =>
          physicalActionPhaseValidAt
            .diracWellOrderedCanonicalTransformation regime
  | .feynmanTimeSlicedPositionPath, .feynmanQuadraticVelocityClassicalAction,
      .feynmanEqualTimeCoordinateSubdivision,
        .feynmanNonrelativisticPositionPath, regime =>
          physicalActionPhaseValidAt
            .feynmanNonrelativisticPositionPath regime
  | _, _, _, _, _ => False

def physicalActionPhaseStationaryActionAt :
    PhysicalActionPhaseHistory → PhysicalActionPhaseAction →
      PhysicalActionPhaseSystem → PhysicalActionPhaseRegime → Prop
  | .diracCanonicalEndpointHistory, .diracCanonicalHamiltonPrincipalAction,
      .diracWellOrderedCanonicalTransformation, regime =>
        physicalActionPhaseZeroParameterLimitAt
            .diracWellOrderedCanonicalTransformation regime ∧
          physicalActionPhaseSourceBridgeAt
            .dirac1933OrderedTransformationFunction
              .diracStationaryActionClassicalCorrespondence
  | .feynmanTimeSlicedPositionPath, .feynmanQuadraticVelocityClassicalAction,
      .feynmanNonrelativisticPositionPath, regime =>
        physicalActionPhaseZeroParameterLimitAt
            .feynmanNonrelativisticPositionPath regime ∧
          physicalActionPhaseSourceBridgeAt
            .feynman1948NormalizedPositionPathPostulates
              .feynmanStationaryActionClassicalCorrespondence
  | _, _, _, _ => False

def physicalDiracActionPhaseCompositionContext :
    ActionPhaseCompositionContext
      PhysicalActionPhaseSystem PhysicalActionPhaseConfiguration
        PhysicalActionPhaseHistory PhysicalActionPhasePartition
          PhysicalActionPhaseAction PhysicalActionPhaseLocalAmplitude
            PhysicalActionPhaseComposedAmplitude PhysicalActionPhaseRegime where
  selectedSystem := .diracWellOrderedCanonicalTransformation
  selectedInitialConfiguration := .diracInitialCanonicalCoordinate
  selectedIntermediateConfiguration := .diracIntermediateCanonicalCoordinate
  selectedFinalConfiguration := .diracFinalCanonicalCoordinate
  selectedHistory := .diracCanonicalEndpointHistory
  selectedPartition := .diracIntermediateCoordinateResolution
  selectedAction := .diracCanonicalHamiltonPrincipalAction
  selectedLocalAmplitude := .diracInfinitesimalTransformationFunction
  selectedComposedAmplitude := .diracIntegratedEndpointTransformationFunction
  selectedRegime := .diracVanishingPlanckCanonicalLimit
  validAt := physicalActionPhaseValidAt
  systemSelectedAt := physicalActionPhaseValidAt
  endpointsSelectedAt := physicalActionPhaseEndpointsSelectedAt
  partitionSelectsIntermediateAt := physicalActionPhaseIntermediateSelectedAt
  historyConnectsEndpointsAt := physicalActionPhaseHistoryConnectsAt
  actionAssignedToHistoryAt := physicalActionPhaseAssignedToHistoryAt
  actionAdditiveOverPartitionAt := physicalActionPhaseAdditiveOverPartitionAt
  localAmplitudeHasActionPhaseAt := physicalActionPhaseLocalAmplitudeAt
  intermediateCompositionCalculatedAt := physicalActionPhaseIntermediateCompositionAt
  composedAmplitudeRepresentsEndpointTransitionAt :=
    physicalActionPhaseEndpointAmplitudeAt
  zeroParameterLimitAt := physicalActionPhaseZeroParameterLimitAt
  nonstationaryContributionsCancelAt := physicalActionPhaseCancellationAt
  stationaryContributionCalculatedAt :=
    physicalActionPhaseStationaryContributionAt
  stationaryContributionRepresentsStationaryActionAt :=
    physicalActionPhaseStationaryActionAt
  stationaryHistoryAt := physicalActionPhaseStationaryActionAt

def physicalDiracActionPhaseCompositionModel :=
  physicalDiracActionPhaseCompositionContext.selectedModel

def physicalFeynmanActionPhaseCompositionContext :
    ActionPhaseCompositionContext
      PhysicalActionPhaseSystem PhysicalActionPhaseConfiguration
        PhysicalActionPhaseHistory PhysicalActionPhasePartition
          PhysicalActionPhaseAction PhysicalActionPhaseLocalAmplitude
            PhysicalActionPhaseComposedAmplitude PhysicalActionPhaseRegime :=
  { physicalDiracActionPhaseCompositionContext with
    selectedSystem := .feynmanNonrelativisticPositionPath
    selectedInitialConfiguration := .feynmanInitialPosition
    selectedIntermediateConfiguration := .feynmanIntermediatePosition
    selectedFinalConfiguration := .feynmanFinalPosition
    selectedHistory := .feynmanTimeSlicedPositionPath
    selectedPartition := .feynmanEqualTimeCoordinateSubdivision
    selectedAction := .feynmanQuadraticVelocityClassicalAction
    selectedLocalAmplitude := .feynmanEqualMagnitudeActionPhaseContribution
    selectedComposedAmplitude := .feynmanCoherentNormalizedRegionalAmplitude
    selectedRegime := .feynmanVanishingPlanckQuadraticVelocityLimit }

def physicalFeynmanActionPhaseCompositionModel :=
  physicalFeynmanActionPhaseCompositionContext.selectedModel

def physicalDiracWithoutOperatorOrderingContext :=
  { physicalDiracActionPhaseCompositionContext with
    actionAssignedToHistoryAt := fun action history system regime =>
      physicalActionPhaseAssignedToHistoryAt action history system regime ∧
        physicalActionPhaseWithheldBridgeAt
          .dirac1933OrderedTransformationFunction
            .diracWellOrderedMixedRepresentation
              .diracWellOrderedMixedRepresentation }

def physicalDiracWithoutOperatorOrderingModel :=
  physicalDiracWithoutOperatorOrderingContext.selectedModel

def physicalDiracWithoutIntermediateIntegrationContext :=
  { physicalDiracActionPhaseCompositionContext with
    intermediateCompositionCalculatedAt :=
      fun composed localAmplitude partition intermediate system regime =>
        physicalActionPhaseIntermediateCompositionAt
            composed localAmplitude partition intermediate system regime ∧
          physicalActionPhaseWithheldBridgeAt
            .dirac1933OrderedTransformationFunction
              .diracIntermediateCanonicalCoordinateIntegration
                .diracIntermediateCanonicalCoordinateIntegration }

def physicalDiracWithoutIntermediateIntegrationModel :=
  physicalDiracWithoutIntermediateIntegrationContext.selectedModel

def physicalDiracWithFeynmanPathAmplitudeContext :=
  { physicalDiracActionPhaseCompositionContext with
    selectedLocalAmplitude :=
      PhysicalActionPhaseLocalAmplitude.feynmanEqualMagnitudeActionPhaseContribution }

def physicalDiracWithFeynmanPathAmplitudeModel :=
  physicalDiracWithFeynmanPathAmplitudeContext.selectedModel

def physicalDiracWithoutVanishingPlanckLimitContext :=
  { physicalDiracActionPhaseCompositionContext with
    zeroParameterLimitAt := fun _ _ => False }

def physicalDiracWithoutVanishingPlanckLimitModel :=
  physicalDiracWithoutVanishingPlanckLimitContext.selectedModel

def physicalFeynmanWithoutIdealMeasurementContext :=
  { physicalFeynmanActionPhaseCompositionContext with
    intermediateCompositionCalculatedAt :=
      fun composed localAmplitude partition intermediate system regime =>
        physicalActionPhaseIntermediateCompositionAt
            composed localAmplitude partition intermediate system regime ∧
          physicalActionPhaseWithheldBridgeAt
            .feynman1948NormalizedPositionPathPostulates
              .feynmanIdealPositionRegionMeasurement
                .feynmanIdealPositionRegionMeasurement }

def physicalFeynmanWithoutIdealMeasurementModel :=
  physicalFeynmanWithoutIdealMeasurementContext.selectedModel

def physicalFeynmanWithoutActionPhasePostulateContext :=
  { physicalFeynmanActionPhaseCompositionContext with
    localAmplitudeHasActionPhaseAt :=
      fun localAmplitude action history system regime =>
        physicalActionPhaseLocalAmplitudeAt
            localAmplitude action history system regime ∧
          physicalActionPhaseWithheldBridgeAt
            .feynman1948NormalizedPositionPathPostulates
              .feynmanEqualMagnitudeActionPhasePostulate
                .feynmanEqualMagnitudeActionPhasePostulate }

def physicalFeynmanWithoutActionPhasePostulateModel :=
  physicalFeynmanWithoutActionPhasePostulateContext.selectedModel

def physicalFeynmanWithoutTimeSliceSubdivisionContext :=
  { physicalFeynmanActionPhaseCompositionContext with
    intermediateCompositionCalculatedAt :=
      fun composed localAmplitude partition intermediate system regime =>
        physicalActionPhaseIntermediateCompositionAt
            composed localAmplitude partition intermediate system regime ∧
          physicalActionPhaseWithheldBridgeAt
            .feynman1948NormalizedPositionPathPostulates
              .feynmanEqualTimeCoordinateSubdivision
                .feynmanEqualTimeCoordinateSubdivision }

def physicalFeynmanWithoutTimeSliceSubdivisionModel :=
  physicalFeynmanWithoutTimeSliceSubdivisionContext.selectedModel

def physicalFeynmanWithoutSliceNormalizationContext :=
  { physicalFeynmanActionPhaseCompositionContext with
    intermediateCompositionCalculatedAt :=
      fun composed localAmplitude partition intermediate system regime =>
        physicalActionPhaseIntermediateCompositionAt
            composed localAmplitude partition intermediate system regime ∧
          physicalActionPhaseWithheldBridgeAt
            .feynman1948NormalizedPositionPathPostulates
              .feynmanNonzeroSliceNormalization
                .feynmanNonzeroSliceNormalization }

def physicalFeynmanWithoutSliceNormalizationModel :=
  physicalFeynmanWithoutSliceNormalizationContext.selectedModel

def physicalFeynmanWithoutConfigurationIntegralContext :=
  { physicalFeynmanActionPhaseCompositionContext with
    intermediateCompositionCalculatedAt :=
      fun composed localAmplitude partition intermediate system regime =>
        physicalActionPhaseIntermediateCompositionAt
            composed localAmplitude partition intermediate system regime ∧
          physicalActionPhaseWithheldBridgeAt
            .feynman1948NormalizedPositionPathPostulates
              .feynmanCoherentAllPathConfigurationIntegral
                .feynmanCoherentAllPathConfigurationIntegral }

def physicalFeynmanWithoutConfigurationIntegralModel :=
  physicalFeynmanWithoutConfigurationIntegralContext.selectedModel

def physicalFeynmanWithMeasuredAlternativeCompositionContext :=
  { physicalFeynmanActionPhaseCompositionContext with
    selectedPartition :=
      PhysicalActionPhasePartition.feynmanMeasuredAlternativeSubdivision
    selectedComposedAmplitude :=
      PhysicalActionPhaseComposedAmplitude.feynmanResolvedIncoherentAlternativeWeight }

def physicalFeynmanWithMeasuredAlternativeCompositionModel :=
  physicalFeynmanWithMeasuredAlternativeCompositionContext.selectedModel

def physicalFeynmanWithDiracTransformationSubstitutionContext :=
  { physicalFeynmanActionPhaseCompositionContext with
    selectedLocalAmplitude :=
      PhysicalActionPhaseLocalAmplitude.diracInfinitesimalTransformationFunction }

def physicalFeynmanWithDiracTransformationSubstitutionModel :=
  physicalFeynmanWithDiracTransformationSubstitutionContext.selectedModel

def physicalFeynmanWithoutVanishingPlanckLimitContext :=
  { physicalFeynmanActionPhaseCompositionContext with
    selectedRegime :=
      PhysicalActionPhaseRegime.feynmanFinitePlanckStationaryApproximation }

def physicalFeynmanWithoutVanishingPlanckLimitModel :=
  physicalFeynmanWithoutVanishingPlanckLimitContext.selectedModel

def physicalFeynmanWithNonquadraticWaveEquationClaimContext :=
  { physicalFeynmanActionPhaseCompositionContext with
    selectedRegime :=
      PhysicalActionPhaseRegime.feynmanNonquadraticVelocityExtension }

def physicalFeynmanWithNonquadraticWaveEquationClaimModel :=
  physicalFeynmanWithNonquadraticWaveEquationClaimContext.selectedModel

def physicalFeynmanWithHigherDerivativePathContext :=
  { physicalFeynmanActionPhaseCompositionContext with
    selectedSystem :=
      PhysicalActionPhaseSystem.feynmanNonlocalHigherDerivativeExtension
    selectedHistory :=
      PhysicalActionPhaseHistory.feynmanNonlocalHigherDerivativePath
    selectedAction :=
      PhysicalActionPhaseAction.feynmanNonlocalHigherDerivativeAction
    selectedRegime :=
      PhysicalActionPhaseRegime.feynmanNonlocalHigherDerivativeRegime }

def physicalFeynmanWithHigherDerivativePathModel :=
  physicalFeynmanWithHigherDerivativePathContext.selectedModel

theorem physical_dirac_action_phase_composition_is_nonvacuous :
    physicalDiracActionPhaseCompositionModel
      |>.NonvacuousActionPhaseCompositionAt := by
  simp [ActionPhaseCompositionModel.NonvacuousActionPhaseCompositionAt,
    physicalDiracActionPhaseCompositionModel,
    physicalDiracActionPhaseCompositionContext, physicalActionPhaseValidAt,
    physicalActionPhaseEndpointsSelectedAt,
    physicalActionPhaseIntermediateSelectedAt,
    physicalActionPhaseHistoryConnectsAt,
    physicalActionPhaseAssignedToHistoryAt,
    physicalActionPhaseAdditiveOverPartitionAt,
    physicalActionPhaseLocalAmplitudeAt,
    physicalActionPhaseIntermediateCompositionAt,
    physicalActionPhaseEndpointAmplitudeAt,
    physicalActionPhaseZeroParameterLimitAt,
    physicalActionPhaseCancellationAt,
    physicalActionPhaseStationaryContributionAt,
    physicalActionPhaseStationaryActionAt,
    physicalActionPhaseSourceBridgeAt, selectedModel, modelAt]

theorem physical_feynman_action_phase_composition_is_nonvacuous :
    physicalFeynmanActionPhaseCompositionModel
      |>.NonvacuousActionPhaseCompositionAt := by
  simp [ActionPhaseCompositionModel.NonvacuousActionPhaseCompositionAt,
    physicalFeynmanActionPhaseCompositionModel,
    physicalFeynmanActionPhaseCompositionContext,
    physicalDiracActionPhaseCompositionContext, physicalActionPhaseValidAt,
    physicalActionPhaseEndpointsSelectedAt,
    physicalActionPhaseIntermediateSelectedAt,
    physicalActionPhaseHistoryConnectsAt,
    physicalActionPhaseAssignedToHistoryAt,
    physicalActionPhaseAdditiveOverPartitionAt,
    physicalActionPhaseLocalAmplitudeAt,
    physicalActionPhaseIntermediateCompositionAt,
    physicalActionPhaseEndpointAmplitudeAt,
    physicalActionPhaseZeroParameterLimitAt,
    physicalActionPhaseCancellationAt,
    physicalActionPhaseStationaryContributionAt,
    physicalActionPhaseStationaryActionAt,
    physicalActionPhaseSourceBridgeAt, selectedModel, modelAt]

theorem observed_alternatives_disturb_state_and_change_composition_rule :
    physicalActionPhaseAlternativeMeasurement.DisturbsAt
        .resolvedIntermediateAlternativeProcedure
          .feynmanNonrelativisticPositionPath
            .feynmanVanishingPlanckQuadraticVelocityLimit ∧
      physicalActionPhaseCoherentAlternativeWeightAt 1 1 = 4 ∧
        physicalActionPhaseResolvedAlternativeWeightAt 1 1 = 2 ∧
          physicalActionPhaseCoherentAlternativeWeightAt 1 (-1) = 0 ∧
            physicalActionPhaseResolvedAlternativeWeightAt 1 (-1) = 2 := by
  constructor
  · refine
      ⟨.resolvedAlternativeDetector,
        .whichAlternativeResolvingIntervention,
        .coherentUnobservedAlternatives,
        .resolvedDisturbedAlternatives,
        .intermediateAlternativeIdentified, trivial, ?_⟩
    simp [physicalActionPhaseAlternativeMeasurement]
  · norm_num [physicalActionPhaseCoherentAlternativeWeightAt,
      physicalActionPhaseResolvedAlternativeWeightAt]

theorem action_phase_continuum_and_extension_claims_remain_unestablished :
    physicalActionPhaseInterpretationPossibility.TentativeAt
        physicalActionPhaseInterpretationEstablishment
          .rigorousContinuumComplexPathMeasure
            .feynman1948NormalizedPositionPathPostulates ∧
      physicalActionPhaseInterpretationPossibility.TentativeAt
          physicalActionPhaseInterpretationEstablishment
            .preciseUndisturbingIdealMeasurementDefinition
              .feynman1948NormalizedPositionPathPostulates ∧
        physicalActionPhaseInterpretationPossibility.TentativeAt
            physicalActionPhaseInterpretationEstablishment
              .generalNonquadraticSchrodingerEquivalence
                .feynman1948NormalizedPositionPathPostulates ∧
          physicalActionPhaseInterpretationPossibility.TentativeAt
              physicalActionPhaseInterpretationEstablishment
                .fullyDerivedRelativisticPathDynamics
                  .feynman1948NormalizedPositionPathPostulates ∧
            physicalActionPhaseInterpretationPossibility.TentativeAt
                physicalActionPhaseInterpretationEstablishment
                  .fourDimensionalGeneralizedBoundaryTransformation
                    .dirac1933OrderedTransformationFunction := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalActionPhaseInterpretationPossibility,
    physicalActionPhaseInterpretationEstablishment]

theorem
    action_phase_composition_distinguishes_ordered_transformations_normalized_paths_measurements_and_classical_limits :
    physicalDiracActionPhaseCompositionModel.system ≠
        physicalFeynmanActionPhaseCompositionModel.system ∧
      physicalDiracActionPhaseCompositionModel.initialConfiguration ≠
          physicalFeynmanActionPhaseCompositionModel.initialConfiguration ∧
        physicalDiracActionPhaseCompositionModel.intermediateConfiguration ≠
            physicalFeynmanActionPhaseCompositionModel.intermediateConfiguration ∧
          physicalDiracActionPhaseCompositionModel.finalConfiguration ≠
              physicalFeynmanActionPhaseCompositionModel.finalConfiguration ∧
            physicalDiracActionPhaseCompositionModel.history ≠
                physicalFeynmanActionPhaseCompositionModel.history ∧
              physicalDiracActionPhaseCompositionModel.partition ≠
                  physicalFeynmanActionPhaseCompositionModel.partition ∧
                physicalDiracActionPhaseCompositionModel.action ≠
                    physicalFeynmanActionPhaseCompositionModel.action ∧
                  physicalDiracActionPhaseCompositionModel.localAmplitude ≠
                      physicalFeynmanActionPhaseCompositionModel.localAmplitude ∧
                    physicalDiracActionPhaseCompositionModel.composedAmplitude ≠
                        physicalFeynmanActionPhaseCompositionModel.composedAmplitude ∧
                      physicalDiracActionPhaseCompositionModel.regime ≠
                          physicalFeynmanActionPhaseCompositionModel.regime ∧
                        physicalActionPhaseSourceBridgeAt
                            .dirac1933OrderedTransformationFunction
                              .diracWellOrderedMixedRepresentation ∧
                          physicalActionPhaseSourceBridgeAt
                              .dirac1933OrderedTransformationFunction
                                .diracCanonicalContactGeneratingFunction ∧
                            physicalActionPhaseSourceBridgeAt
                                .dirac1933OrderedTransformationFunction
                                  .diracIntermediateCanonicalCoordinateIntegration ∧
                              physicalActionPhaseSourceBridgeAt
                                  .feynman1948NormalizedPositionPathPostulates
                                    .feynmanUndistinguishedAlternativesAmplitudeSum ∧
                                physicalActionPhaseSourceBridgeAt
                                    .feynman1948NormalizedPositionPathPostulates
                                      .feynmanDistinguishedAlternativesProbabilitySum ∧
                                  physicalActionPhaseSourceBridgeAt
                                      .feynman1948NormalizedPositionPathPostulates
                                        .feynmanEqualMagnitudeActionPhasePostulate ∧
                                    physicalActionPhaseSourceBridgeAt
                                        .feynman1948NormalizedPositionPathPostulates
                                          .feynmanNonzeroSliceNormalization ∧
                                      physicalActionPhaseSourceBridgeAt
                                          .feynman1948NormalizedPositionPathPostulates
                                            .feynmanCoherentAllPathConfigurationIntegral ∧
                                        physicalActionPhaseSourceBridgeAt
                                            .feynman1948NormalizedPositionPathPostulates
                                              .feynmanQuadraticVelocityLagrangianRestriction ∧
                                          ¬physicalActionPhaseSourceBridgeAt
                                              .dirac1933OrderedTransformationFunction
                                                .feynmanEqualMagnitudeActionPhasePostulate ∧
                                            ¬physicalActionPhaseSourceBridgeAt
                                                .feynman1948NormalizedPositionPathPostulates
                                                  .diracWellOrderedMixedRepresentation ∧
                                              physicalActionPhaseSliceNormalizationAt
                                                  .feynmanEqualTimeCoordinateSubdivision = 2 ∧
                                                physicalActionPhaseSliceNormalizationAt
                                                    .feynmanUnnormalizedCoordinateSubdivision = 0 ∧
                                                  physicalActionPhaseCoherentAlternativeWeightAt
                                                      1 1 = 4 ∧
                                                    physicalActionPhaseResolvedAlternativeWeightAt
                                                        1 1 = 2 ∧
                                                      physicalActionPhaseCoherentAlternativeWeightAt
                                                          1 (-1) = 0 ∧
                                                        physicalActionPhaseResolvedAlternativeWeightAt
                                                            1 (-1) = 2 ∧
                                                          physicalActionPhaseAlternativeMeasurement.DisturbsAt
                                                              .resolvedIntermediateAlternativeProcedure
                                                                .feynmanNonrelativisticPositionPath
                                                                  .feynmanVanishingPlanckQuadraticVelocityLimit ∧
                                                            physicalActionPhaseScopeStatusAt
                                                                .dirac1933OrderedTransformationFunction
                                                                  .intermediateAlternativeComposition =
                                                                    .transformationFunctionIntegration ∧
                                                              physicalActionPhaseScopeStatusAt
                                                                  .feynman1948NormalizedPositionPathPostulates
                                                                    .intermediateAlternativeComposition =
                                                                      .coherentAmplitudeBeforeSquaring ∧
                                                                physicalActionPhaseScopeStatusAt
                                                                    .feynman1948NormalizedPositionPathPostulates
                                                                      .measuredAlternativeComposition =
                                                                        .incoherentProbabilityAfterDistinguishing ∧
                                                                  physicalActionPhaseScopeStatusAt
                                                                      .feynman1948NormalizedPositionPathPostulates
                                                                        .timeSliceNormalization =
                                                                          .nonzeroNormalizationRequired ∧
                                                                    physicalActionPhaseScopeStatusAt
                                                                        .feynman1948NormalizedPositionPathPostulates
                                                                          .continuumComplexPathMeasure =
                                                                            .acknowledgedMathematicallyUnresolved ∧
                                                                      physicalActionPhaseScopeStatusAt
                                                                          .feynman1948NormalizedPositionPathPostulates
                                                                            .preciseIdealMeasurementDefinition =
                                                                              .acknowledgedOperationallyUndefined ∧
                                                                        physicalActionPhaseScopeStatusAt
                                                                            .feynman1948NormalizedPositionPathPostulates
                                                                              .schrodingerEquivalence =
                                                                                .establishedOnlyForQuadraticVelocity ∧
                                                                          physicalActionPhaseScopeStatusAt
                                                                              .feynman1948NormalizedPositionPathPostulates
                                                                                .higherDerivativeWaveFunction =
                                                                                  .obstructedByNonlocalAction ∧
                                                                            physicalActionPhaseScopeStatusAt
                                                                                .feynman1948NormalizedPositionPathPostulates
                                                                                  .relativisticPathDynamics =
                                                                                    .formalExtensionNotPhysicallyEstablished ∧
                                                                              physicalActionPhaseSchrodingerEquivalenceAt
                                                                                  .feynman1948NormalizedPositionPathPostulates
                                                                                    .feynmanVanishingPlanckQuadraticVelocityLimit ∧
                                                                                ¬physicalActionPhaseSchrodingerEquivalenceAt
                                                                                    .feynman1948NormalizedPositionPathPostulates
                                                                                      .feynmanNonquadraticVelocityExtension ∧
                                                                                  ¬physicalActionPhaseSchrodingerEquivalenceAt
                                                                                      .dirac1933OrderedTransformationFunction
                                                                                        .diracVanishingPlanckCanonicalLimit ∧
                                                                                    physicalActionPhaseInterpretationPossibility.TentativeAt
                                                                                        physicalActionPhaseInterpretationEstablishment
                                                                                          .rigorousContinuumComplexPathMeasure
                                                                                            .feynman1948NormalizedPositionPathPostulates ∧
                                                                                      physicalActionPhaseInterpretationPossibility.TentativeAt
                                                                                          physicalActionPhaseInterpretationEstablishment
                                                                                            .preciseUndisturbingIdealMeasurementDefinition
                                                                                              .feynman1948NormalizedPositionPathPostulates ∧
                                                                                        physicalActionPhaseInterpretationPossibility.TentativeAt
                                                                                            physicalActionPhaseInterpretationEstablishment
                                                                                              .fullyDerivedRelativisticPathDynamics
                                                                                                .feynman1948NormalizedPositionPathPostulates ∧
                                                                                          physicalActionPhaseInterpretationPossibility.TentativeAt
                                                                                              physicalActionPhaseInterpretationEstablishment
                                                                                                .fourDimensionalGeneralizedBoundaryTransformation
                                                                                                  .dirac1933OrderedTransformationFunction ∧
                                                                                            ¬physicalDiracWithoutOperatorOrderingModel.NonvacuousActionPhaseCompositionAt ∧
                                                                                              ¬physicalDiracWithoutIntermediateIntegrationModel.NonvacuousActionPhaseCompositionAt ∧
                                                                                                ¬physicalDiracWithFeynmanPathAmplitudeModel.NonvacuousActionPhaseCompositionAt ∧
                                                                                                  ¬physicalDiracWithoutVanishingPlanckLimitModel.NonvacuousActionPhaseCompositionAt ∧
                                                                                                    ¬physicalFeynmanWithoutIdealMeasurementModel.NonvacuousActionPhaseCompositionAt ∧
                                                                                                      ¬physicalFeynmanWithoutActionPhasePostulateModel.NonvacuousActionPhaseCompositionAt ∧
                                                                                                        ¬physicalFeynmanWithoutTimeSliceSubdivisionModel.NonvacuousActionPhaseCompositionAt ∧
                                                                                                          ¬physicalFeynmanWithoutSliceNormalizationModel.NonvacuousActionPhaseCompositionAt ∧
                                                                                                            ¬physicalFeynmanWithoutConfigurationIntegralModel.NonvacuousActionPhaseCompositionAt ∧
                                                                                                              ¬physicalFeynmanWithMeasuredAlternativeCompositionModel.NonvacuousActionPhaseCompositionAt ∧
                                                                                                                ¬physicalFeynmanWithDiracTransformationSubstitutionModel.NonvacuousActionPhaseCompositionAt ∧
                                                                                                                  ¬physicalFeynmanWithoutVanishingPlanckLimitModel.NonvacuousActionPhaseCompositionAt ∧
                                                                                                                    ¬physicalFeynmanWithNonquadraticWaveEquationClaimModel.NonvacuousActionPhaseCompositionAt ∧
                                                                                                                      ¬physicalFeynmanWithHigherDerivativePathModel.NonvacuousActionPhaseCompositionAt ∧
                                                                                                                        physicalDiracActionPhaseCompositionContext.EstablishedActionPhaseCompositionAt
                                                                                                                            physicalDiracActionPhaseCompositionModel ∧
                                                                                                                          physicalFeynmanActionPhaseCompositionContext.EstablishedActionPhaseCompositionAt
                                                                                                                              physicalFeynmanActionPhaseCompositionModel := by
  have measured :=
    observed_alternatives_disturb_state_and_change_composition_rule
  have openClaims :=
    action_phase_continuum_and_extension_claims_remain_unestablished
  have diracEstablished :
      physicalDiracActionPhaseCompositionContext.EstablishedActionPhaseCompositionAt
        physicalDiracActionPhaseCompositionModel :=
    ⟨rfl, physical_dirac_action_phase_composition_is_nonvacuous⟩
  have feynmanEstablished :
      physicalFeynmanActionPhaseCompositionContext.EstablishedActionPhaseCompositionAt
        physicalFeynmanActionPhaseCompositionModel :=
    ⟨rfl, physical_feynman_action_phase_composition_is_nonvacuous⟩
  simp only [measured.1, openClaims.1, openClaims.2.1,
    openClaims.2.2.2.1, openClaims.2.2.2.2,
    diracEstablished, feynmanEstablished, and_self, and_true, true_and]
  norm_num [ActionPhaseCompositionModel.NonvacuousActionPhaseCompositionAt,
    physicalDiracActionPhaseCompositionModel,
    physicalDiracActionPhaseCompositionContext,
    physicalFeynmanActionPhaseCompositionModel,
    physicalFeynmanActionPhaseCompositionContext,
    physicalDiracWithoutOperatorOrderingModel,
    physicalDiracWithoutOperatorOrderingContext,
    physicalDiracWithoutIntermediateIntegrationModel,
    physicalDiracWithoutIntermediateIntegrationContext,
    physicalDiracWithFeynmanPathAmplitudeModel,
    physicalDiracWithFeynmanPathAmplitudeContext,
    physicalDiracWithoutVanishingPlanckLimitModel,
    physicalDiracWithoutVanishingPlanckLimitContext,
    physicalFeynmanWithoutIdealMeasurementModel,
    physicalFeynmanWithoutIdealMeasurementContext,
    physicalFeynmanWithoutActionPhasePostulateModel,
    physicalFeynmanWithoutActionPhasePostulateContext,
    physicalFeynmanWithoutTimeSliceSubdivisionModel,
    physicalFeynmanWithoutTimeSliceSubdivisionContext,
    physicalFeynmanWithoutSliceNormalizationModel,
    physicalFeynmanWithoutSliceNormalizationContext,
    physicalFeynmanWithoutConfigurationIntegralModel,
    physicalFeynmanWithoutConfigurationIntegralContext,
    physicalFeynmanWithMeasuredAlternativeCompositionModel,
    physicalFeynmanWithMeasuredAlternativeCompositionContext,
    physicalFeynmanWithDiracTransformationSubstitutionModel,
    physicalFeynmanWithDiracTransformationSubstitutionContext,
    physicalFeynmanWithoutVanishingPlanckLimitModel,
    physicalFeynmanWithoutVanishingPlanckLimitContext,
    physicalFeynmanWithNonquadraticWaveEquationClaimModel,
    physicalFeynmanWithNonquadraticWaveEquationClaimContext,
    physicalFeynmanWithHigherDerivativePathModel,
    physicalFeynmanWithHigherDerivativePathContext,
    physicalActionPhaseValidAt, physicalActionPhaseEndpointsSelectedAt,
    physicalActionPhaseIntermediateSelectedAt,
    physicalActionPhaseHistoryConnectsAt,
    physicalActionPhaseAssignedToHistoryAt,
    physicalActionPhaseAdditiveOverPartitionAt,
    physicalActionPhaseLocalAmplitudeAt,
    physicalActionPhaseIntermediateCompositionAt,
    physicalActionPhaseEndpointAmplitudeAt,
    physicalActionPhaseZeroParameterLimitAt,
    physicalActionPhaseCancellationAt,
    physicalActionPhaseStationaryContributionAt,
    physicalActionPhaseStationaryActionAt,
    physicalActionPhaseSourceBridgeAt,
    physicalActionPhaseWithheldBridgeAt,
    physicalActionPhaseScopeStatusAt,
    physicalActionPhaseSliceNormalizationAt,
    physicalActionPhaseCoherentAlternativeWeightAt,
    physicalActionPhaseResolvedAlternativeWeightAt,
    physicalActionPhaseSchrodingerEquivalenceAt, selectedModel, modelAt]
  all_goals decide

end Countermodels

end ActionPhaseCompositionContext

end PhysicsLogic.Framework
