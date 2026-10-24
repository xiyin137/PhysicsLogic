import PhysicsLogic.Philosophy.Observer
import PhysicsLogic.Paradigm.QuantumInterpretiveCommitments
import PhysicsLogic.Framework.LinearRelativeStateMeasurement
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Rovelli 1996

This module parses Carlo Rovelli's *Relational Quantum Mechanics*.  It keeps
the paper's physical claims paper-local:

* a first observer may have a definite result while a second observer assigns
  a correlated state to the combined system;
* state and value assignments are relative to physical systems, not absolute;
* a correlation can tell the second observer that a measurement occurred
  without revealing which result occurred for the first observer;
* comparison of records is itself a physical interaction and yields
  consistent records;
* the two information postulates do not by themselves reconstruct quantum
  mechanics: the superposition postulate and supplementary assumptions remain
  explicit, and the paper qualifies the reconstruction as incomplete.

The Hilbert-space measurement calculation and reconstruction steps are
represented as explicit theorem hypotheses.  The word `Alternative` below
means a correlated term in the third-person state; it does not assert an
Everettian world or an observer-independent actuality.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Rovelli1996

open PhysicsLogic.Paradigm.QuantumInterpretiveCommitments
open PhysicsLogic.Philosophy.Observer
open PhysicsLogic.Framework

universe u

structure RovelliTypes where
  Description : Type u
  State : Type u
  System : Type u
  Dynamics : Type u
  Interaction : Type u
  Alternative : Type u
  Record : Type u
  Observable : Type u
  Value : Type u
  Information : Type u
  QuestionFamily : Type u
  Regime : Type u

/--
Paper-local semantic vocabulary.  Fields are physical data or
proposition-valued relations, never proofs of the paper's conclusions.
-/
structure RelationalFramework (T : RovelliTypes) where
  relationalDescription : T.Description
  universalDynamics : T.Dynamics

  targetSystem : T.System
  firstObserver : T.System
  secondObserver : T.System
  comparisonReference : T.System
  combinedSystem : T.System

  measurementInteraction : T.Interaction
  comparisonInteraction : T.Interaction

  initialSystemState : T.State
  firstEigenstate : T.State
  secondEigenstate : T.State
  initialObserverState : T.State
  firstObserverState : T.State
  secondObserverState : T.State
  correlatedState : T.State
  comparedState : T.State

  firstAlternative : T.Alternative
  secondAlternative : T.Alternative
  firstRecord : T.Record
  secondRecord : T.Record

  selectedObservable : T.Observable
  firstValue : T.Value
  secondValue : T.Value
  selectedInformation : T.Information
  selectedQuestionFamily : T.QuestionFamily
  objectAmplitudesAt : T.System -> T.State -> Bool -> Complex
  measuredRecordCoefficientsAt : T.System -> T.State -> CoherentRecordMeasurement.JointState Bool
  comparedRecordCoefficientsAt : T.System -> T.State -> CoherentRecordMeasurement.ComparedState Bool
  recordMeasurementMapAt : T.System -> T.Interaction ->
    (Bool -> Complex) →ₗ[Complex] CoherentRecordMeasurement.JointState Bool
  recordCommunicationMapAt : T.System -> T.Interaction ->
    CoherentRecordMeasurement.JointState Bool →ₗ[Complex]
      CoherentRecordMeasurement.ComparedState Bool

  measurementRegime : T.Regime
  comparisonRegime : T.Regime
  reconstructionRegime : T.Regime

  physicalSystem : T.System → Prop
  observerSystem : T.System → Prop
  consciousSystem : T.System → Prop

  calibratedOn :
    T.Interaction → T.State → T.State → T.State → T.Record →
      T.Alternative → T.Regime → Prop
  inputSuperposes :
    T.State → T.State → T.State → T.Regime → Prop
  linearEvolutionApplies :
    T.Dynamics → T.Interaction → T.Regime → Prop
  stateContainsAlternative :
    T.State → T.Alternative → T.Regime → Prop
  alternativeCorrelates :
    T.State → T.Alternative → T.State → T.State → T.Record →
      T.Regime → Prop
  recordDefiniteRelativeTo :
    T.Record → T.State → T.Alternative → T.Regime → Prop
  globallySelectsSingleOutcome : T.State → T.Regime → Prop

  stateAssignedRelativeTo :
    T.Description → T.State → T.System → T.System → T.Regime → Prop
  stateAssignedAbsolutely :
    T.Description → T.State → T.System → T.Regime → Prop
  quantityValueRelativeTo :
    T.Observable → T.Value → T.System → T.System → T.Regime → Prop
  descriptionsDifferForEvent :
    T.Description → T.System → T.System → T.Regime → Prop

  correlationVisibleTo :
    T.System → T.System → T.System → T.State → T.Regime → Prop
  observersPhysicallyCompare :
    T.Interaction → T.System → T.System → T.Regime → Prop
  observerHasInformation :
    T.System → T.Information → T.System → T.Regime → Prop
  informationAcquiredByInteraction :
    T.Information → T.Interaction → T.Regime → Prop

  relevantInformationBounded :
    T.System → T.QuestionFamily → T.Regime → Prop
  newInformationAlwaysAvailable :
    T.System → T.QuestionFamily → T.Regime → Prop
  superpositionPostulateAvailable : T.Regime → Prop
  supplementaryAssumptionsAvailable : T.Regime → Prop
  hilbertFormalismRecovered : T.Regime → Prop
  reconstructionFiniteDimensional : T.Regime → Prop
  reconstructionFullyRigorous : T.Regime → Prop

  physicallyAdmissible : T.State → T.Regime → Prop
  representedBy : T.Description → T.State → T.Regime → Prop
  observableIn : T.Observable → T.Regime → Prop
  predicts : T.Description → T.Observable → T.Value → Prop
  governs : T.Dynamics → T.System → T.Regime → Prop
  linearEvolution : T.Dynamics → T.Regime → Prop
  recordDefiniteFor : T.Record → T.System → T.Regime → Prop

variable {T : RovelliTypes}

namespace RelationalFramework

def recordProcessAt (framework : RelationalFramework T) (reference : T.System) :
    CoherentRecordMeasurement.Process Bool where
  inputAmplitude := framework.objectAmplitudesAt reference framework.initialSystemState
  measurement := framework.recordMeasurementMapAt reference framework.measurementInteraction
  communication := framework.recordCommunicationMapAt reference framework.comparisonInteraction

def recordProcess (framework : RelationalFramework T) : CoherentRecordMeasurement.Process Bool :=
  framework.recordProcessAt framework.secondObserver

/-- The coherent O-P comparison is described by a further reference system,
not by P's conditioned account of her own measurement. -/
def comparisonProcess (framework : RelationalFramework T) : CoherentRecordMeasurement.Process Bool :=
  framework.recordProcessAt framework.comparisonReference

/-- Certainty in the selected third-person description, not an absolute fact
about an observer-independent outcome or a claim about consciousness. -/
def observerKnowsMeasurementOccurred (framework : RelationalFramework T)
    (observer measuredObserver : T.System) (regime : T.Regime) : Prop :=
  observer = framework.secondObserver ∧ measuredObserver = framework.firstObserver ∧
    regime = framework.measurementRegime ∧
      CoherentRecordMeasurement.HasCertainCorrelation
        (framework.measuredRecordCoefficientsAt framework.secondObserver framework.correlatedState)

def observerKnowsOutcome (framework : RelationalFramework T)
    (observer measuredObserver : T.System) (value : T.Value) (regime : T.Regime) : Prop :=
  observer = framework.secondObserver ∧ measuredObserver = framework.firstObserver ∧
    regime = framework.measurementRegime ∧
      ∃ outcome : Bool, value = (if outcome then framework.secondValue else framework.firstValue) ∧
        CoherentRecordMeasurement.HasCertainOutcome
          (framework.measuredRecordCoefficientsAt framework.secondObserver framework.correlatedState) outcome

def comparisonResultsAgree (framework : RelationalFramework T)
    (first second : T.System) (observable : T.Observable) (regime : T.Regime) : Prop :=
  first = framework.firstObserver ∧ second = framework.secondObserver ∧
    observable = framework.selectedObservable ∧ regime = framework.comparisonRegime ∧
      framework.measuredRecordCoefficientsAt framework.comparisonReference framework.correlatedState =
          framework.comparisonProcess.measuredState ∧
        framework.comparedRecordCoefficientsAt framework.comparisonReference framework.comparedState =
            framework.comparisonProcess.comparedState ∧
          framework.comparisonProcess.NonvacuousRecordComparisonAt

def RecordStateCoordinatesRepresentSelectedPhysicsAt (framework : RelationalFramework T) : Prop :=
  framework.measuredRecordCoefficientsAt framework.comparisonReference framework.correlatedState =
      framework.comparisonProcess.measuredState ∧
    framework.comparedRecordCoefficientsAt framework.comparisonReference framework.comparedState =
      framework.comparisonProcess.comparedState

def ThirdPersonMeasurementSetup
    (framework : RelationalFramework T) : Prop :=
  framework.firstEigenstate ≠ framework.secondEigenstate ∧
    framework.firstObserverState ≠ framework.secondObserverState ∧
    framework.firstRecord ≠ framework.secondRecord ∧
    framework.firstAlternative ≠ framework.secondAlternative ∧
    framework.calibratedOn framework.measurementInteraction
      framework.firstEigenstate framework.initialObserverState
        framework.firstObserverState framework.firstRecord
          framework.firstAlternative framework.measurementRegime ∧
    framework.calibratedOn framework.measurementInteraction
      framework.secondEigenstate framework.initialObserverState
        framework.secondObserverState framework.secondRecord
          framework.secondAlternative framework.measurementRegime ∧
    framework.inputSuperposes framework.initialSystemState
      framework.firstEigenstate framework.secondEigenstate
        framework.measurementRegime ∧
    framework.linearEvolutionApplies framework.universalDynamics
      framework.measurementInteraction framework.measurementRegime

def ThirdPersonLinearCalculation
    (framework : RelationalFramework T) : Prop :=
  framework.ThirdPersonMeasurementSetup →
    framework.stateContainsAlternative framework.correlatedState
      framework.firstAlternative framework.measurementRegime ∧
    framework.stateContainsAlternative framework.correlatedState
      framework.secondAlternative framework.measurementRegime ∧
    framework.alternativeCorrelates framework.correlatedState
      framework.firstAlternative framework.firstEigenstate
        framework.firstObserverState framework.firstRecord
          framework.measurementRegime ∧
    framework.alternativeCorrelates framework.correlatedState
      framework.secondAlternative framework.secondEigenstate
        framework.secondObserverState framework.secondRecord
          framework.measurementRegime

def RelativeRecordInterpretation
    (framework : RelationalFramework T) : Prop :=
  framework.ThirdPersonMeasurementSetup →
    framework.alternativeCorrelates framework.correlatedState
        framework.firstAlternative framework.firstEigenstate
          framework.firstObserverState framework.firstRecord
            framework.measurementRegime →
    framework.alternativeCorrelates framework.correlatedState
        framework.secondAlternative framework.secondEigenstate
          framework.secondObserverState framework.secondRecord
            framework.measurementRegime →
      framework.recordDefiniteRelativeTo framework.firstRecord
          framework.firstObserverState framework.firstAlternative
            framework.measurementRegime ∧
      framework.recordDefiniteRelativeTo framework.secondRecord
          framework.secondObserverState framework.secondAlternative
            framework.measurementRegime ∧
      ¬framework.globallySelectsSingleOutcome framework.correlatedState
        framework.measurementRegime

theorem third_person_linear_measurement_yields_correlated_relative_records
    (framework : RelationalFramework T)
    (setup : framework.ThirdPersonMeasurementSetup)
    (calculation : framework.ThirdPersonLinearCalculation)
    (interpretation : framework.RelativeRecordInterpretation) :
    framework.stateContainsAlternative framework.correlatedState
        framework.firstAlternative framework.measurementRegime ∧
      framework.stateContainsAlternative framework.correlatedState
        framework.secondAlternative framework.measurementRegime ∧
      framework.alternativeCorrelates framework.correlatedState
        framework.firstAlternative framework.firstEigenstate
          framework.firstObserverState framework.firstRecord
            framework.measurementRegime ∧
      framework.alternativeCorrelates framework.correlatedState
        framework.secondAlternative framework.secondEigenstate
          framework.secondObserverState framework.secondRecord
            framework.measurementRegime ∧
      framework.recordDefiniteRelativeTo framework.firstRecord
        framework.firstObserverState framework.firstAlternative
          framework.measurementRegime ∧
      framework.recordDefiniteRelativeTo framework.secondRecord
        framework.secondObserverState framework.secondAlternative
          framework.measurementRegime ∧
      ¬framework.globallySelectsSingleOutcome framework.correlatedState
        framework.measurementRegime := by
  rcases calculation setup with
    ⟨firstContained, secondContained, firstCorrelation, secondCorrelation⟩
  rcases interpretation setup firstCorrelation secondCorrelation with
    ⟨firstRelative, secondRelative, noGlobalOutcome⟩
  exact
    ⟨firstContained, secondContained, firstCorrelation, secondCorrelation,
      firstRelative, secondRelative, noGlobalOutcome⟩

/-!
## Operational observer adapter

Rovelli's Sections 2 and 4 treat an observer as an ordinary physical system.
Measurement is a physical interaction that correlates an observer variable
with the target, and a record is meaningful only relative to that system. The
adapter realizes this interaction-indexed role without making consciousness,
macroscopicity, or an intrinsic observer class part of the definition.
The coefficient realization is in P's description (the second observer),
not O's conditioned account or the later comparison reference's description.
Calibration, agreement with that coefficient state, and a nonzero selected
record remain explicit obligations; role and correlation labels do not supply them.
-/

def toOperationalObserverContext
    (framework : RelationalFramework T) :
    OperationalObserverContext
      T.System T.System T.Interaction T.Record T.Regime where
  physicalSystemAt := fun system _ => framework.physicalSystem system
  interactsWithAt := fun interaction observer target regime =>
    framework.recordProcess.MeasurementCalibration ∧
    observer = framework.firstObserver ∧
      target = framework.targetSystem ∧
        (framework.calibratedOn interaction framework.firstEigenstate
            framework.initialObserverState framework.firstObserverState
              framework.firstRecord framework.firstAlternative regime ∨
          framework.calibratedOn interaction framework.secondEigenstate
            framework.initialObserverState framework.secondObserverState
              framework.secondRecord framework.secondAlternative regime)
  informationProducedByAt := fun interaction record regime =>
    interaction = framework.measurementInteraction ∧
      framework.measuredRecordCoefficientsAt framework.secondObserver framework.correlatedState =
        framework.recordProcess.measuredState ∧
      ((record = framework.firstRecord ∧
          framework.alternativeCorrelates framework.correlatedState
            framework.firstAlternative framework.firstEigenstate
              framework.firstObserverState framework.firstRecord regime ∧
          framework.recordProcess.measuredState (false, false) ≠ 0) ∨
        (record = framework.secondRecord ∧
          framework.alternativeCorrelates framework.correlatedState
            framework.secondAlternative framework.secondEigenstate
              framework.secondObserverState framework.secondRecord regime ∧
          framework.recordProcess.measuredState (true, true) ≠ 0))
  informationAvailableToAboutAt := fun record observer target regime =>
    observer = framework.firstObserver ∧
      target = framework.targetSystem ∧
        ((record = framework.firstRecord ∧
            framework.recordDefiniteRelativeTo framework.firstRecord
              framework.firstObserverState framework.firstAlternative regime) ∨
          (record = framework.secondRecord ∧
            framework.recordDefiniteRelativeTo framework.secondRecord
              framework.secondObserverState framework.secondAlternative regime))

def ObserverRelativeDescriptionSetup
    (framework : RelationalFramework T) : Prop :=
  framework.firstObserver ≠ framework.secondObserver ∧
    framework.physicalSystem framework.targetSystem ∧
    framework.observerSystem framework.firstObserver ∧
    framework.physicalSystem framework.firstObserver ∧
    framework.observerSystem framework.secondObserver ∧
    framework.physicalSystem framework.secondObserver

def ObserverRelativeDescriptionCalculation
    (framework : RelationalFramework T) : Prop :=
  framework.ObserverRelativeDescriptionSetup →
    framework.stateAssignedRelativeTo framework.relationalDescription
      framework.firstEigenstate framework.targetSystem
        framework.firstObserver framework.measurementRegime ∧
    framework.quantityValueRelativeTo framework.selectedObservable
      framework.firstValue framework.targetSystem framework.firstObserver
        framework.measurementRegime ∧
    framework.stateAssignedRelativeTo framework.relationalDescription
      framework.correlatedState framework.combinedSystem
        framework.secondObserver framework.measurementRegime ∧
    framework.descriptionsDifferForEvent framework.relationalDescription
      framework.firstObserver framework.secondObserver
        framework.measurementRegime ∧
    ¬framework.stateAssignedAbsolutely framework.relationalDescription
      framework.firstEigenstate framework.targetSystem
        framework.measurementRegime

theorem same_event_admits_distinct_correct_relative_descriptions
    (framework : RelationalFramework T)
    (setup : framework.ObserverRelativeDescriptionSetup)
    (calculation : framework.ObserverRelativeDescriptionCalculation) :
    framework.stateAssignedRelativeTo framework.relationalDescription
        framework.firstEigenstate framework.targetSystem
          framework.firstObserver framework.measurementRegime ∧
      framework.quantityValueRelativeTo framework.selectedObservable
        framework.firstValue framework.targetSystem framework.firstObserver
          framework.measurementRegime ∧
      framework.stateAssignedRelativeTo framework.relationalDescription
        framework.correlatedState framework.combinedSystem
          framework.secondObserver framework.measurementRegime ∧
      framework.descriptionsDifferForEvent framework.relationalDescription
        framework.firstObserver framework.secondObserver
          framework.measurementRegime ∧
      ¬framework.stateAssignedAbsolutely framework.relationalDescription
        framework.firstEigenstate framework.targetSystem
          framework.measurementRegime :=
  calculation setup

theorem physical_correlation_realizes_operational_observer_role
    (framework : RelationalFramework T)
    (measurementSetup : framework.ThirdPersonMeasurementSetup)
    (calculation : framework.ThirdPersonLinearCalculation)
    (interpretation : framework.RelativeRecordInterpretation)
    (observerSetup : framework.ObserverRelativeDescriptionSetup)
    (recordCalibration : framework.recordProcess.MeasurementCalibration)
    (stateCoordinates : framework.measuredRecordCoefficientsAt framework.secondObserver
      framework.correlatedState = framework.recordProcess.measuredState)
    (firstSupported : framework.recordProcess.inputAmplitude false ≠ 0) :
    framework.toOperationalObserverContext.OperationalObserverOfAt
      framework.firstObserver framework.targetSystem
        framework.measurementInteraction framework.firstRecord
          framework.measurementRegime := by
  have result :=
    framework.third_person_linear_measurement_yields_correlated_relative_records
      measurementSetup calculation interpretation
  have supported : framework.recordProcess.measuredState (false, false) ≠ 0 := by
    rw [framework.recordProcess.calibration_derives_measured_coefficients recordCalibration]
    simpa [CoherentRecordMeasurement.diagonalState] using firstSupported
  exact
    ⟨observerSetup.2.2.2.1,
      ⟨recordCalibration, rfl, rfl, Or.inl measurementSetup.2.2.2.2.1⟩,
      ⟨rfl, stateCoordinates, Or.inl ⟨rfl, result.2.2.1, supported⟩⟩,
      ⟨rfl, rfl, Or.inl ⟨rfl, result.2.2.2.2.1⟩⟩⟩

/-- A supported record in P's coefficient description determines its correlated
value within that description. It does not select an absolute outcome. -/
theorem operational_observer_exposes_a_supported_pointer_in_the_selected_description
    (framework : RelationalFramework T)
    (observer target : T.System) (interaction : T.Interaction)
    (record : T.Record) (regime : T.Regime)
    (role : framework.toOperationalObserverContext.OperationalObserverOfAt
      observer target interaction record regime) :
    ∃ outcome : Bool,
      record = (if outcome then framework.secondRecord else framework.firstRecord) ∧
        framework.measuredRecordCoefficientsAt framework.secondObserver framework.correlatedState
          (outcome, outcome) ≠ 0 ∧
        framework.recordProcess.toCorrelationAccessContext.RecordDeterminesValueAt
          false (Sum.inr outcome) outcome := by
  have calibration := role.2.1.1
  have diagonal := framework.recordProcess.calibration_derives_measured_coefficients calibration
  have coordinates := role.2.2.1.2.1
  rcases role.2.2.1.2.2 with ⟨recordEq, _correlation, support⟩ | ⟨recordEq, _correlation, support⟩
  · refine ⟨false, recordEq, ?_, ?_⟩
    · simpa only [coordinates] using support
    · apply framework.recordProcess.pointer_record_determines_the_correlated_value calibration
      simpa [diagonal, CoherentRecordMeasurement.diagonalState] using support
  · refine ⟨true, recordEq, ?_, ?_⟩
    · simpa only [coordinates] using support
    · apply framework.recordProcess.pointer_record_determines_the_correlated_value calibration
      simpa [diagonal, CoherentRecordMeasurement.diagonalState] using support

theorem zero_output_measurement_cannot_realize_an_operational_observer
    (framework : RelationalFramework T)
    (observer target : T.System) (interaction : T.Interaction)
    (record : T.Record) (regime : T.Regime) :
    let changed := { framework with recordMeasurementMapAt := fun _ _ => 0 }
    ¬changed.toOperationalObserverContext.OperationalObserverOfAt
      observer target interaction record regime := by
  dsimp only
  intro role
  rcases role.2.2.1.2.2 with ⟨_, _, support⟩ | ⟨_, _, support⟩
  · exact support rfl
  · exact support rfl

/-- The zero vector is not a normalized physical preparation. This tests
nonvacuity separately from retaining calibrated dynamics. -/
theorem zero_input_preserves_calibration_but_cannot_realize_a_record
    (framework : RelationalFramework T)
    (calibration : framework.recordProcess.MeasurementCalibration)
    (observer target : T.System) (interaction : T.Interaction)
    (record : T.Record) (regime : T.Regime) :
    let changed := { framework with objectAmplitudesAt := fun _ _ _ => 0 }
    changed.recordProcess.MeasurementCalibration ∧
      ¬changed.toOperationalObserverContext.OperationalObserverOfAt
        observer target interaction record regime := by
  dsimp only
  refine ⟨calibration, ?_⟩
  intro role
  rcases role.2.2.1.2.2 with ⟨_, _, support⟩ | ⟨_, _, support⟩
  · exact support (congrFun
      (map_zero (framework.recordMeasurementMapAt framework.secondObserver framework.measurementInteraction)) (false, false))
  · exact support (congrFun
      (map_zero (framework.recordMeasurementMapAt framework.secondObserver framework.measurementInteraction)) (true, true))

/-- Only the selected reference's coefficient state occurs in this role.
Other reference descriptions need not agree with it. -/
theorem unselected_state_coordinates_do_not_change_the_operational_role
    (framework : RelationalFramework T)
    (coordinates : T.System → T.State → CoherentRecordMeasurement.JointState Bool)
    (sameSelected : coordinates framework.secondObserver framework.correlatedState =
      framework.measuredRecordCoefficientsAt framework.secondObserver framework.correlatedState)
    (observer target : T.System) (interaction : T.Interaction)
    (record : T.Record) (regime : T.Regime) :
    let changed := { framework with measuredRecordCoefficientsAt := coordinates }
    changed.toOperationalObserverContext.OperationalObserverOfAt observer target interaction record regime ↔
      framework.toOperationalObserverContext.OperationalObserverOfAt observer target interaction record regime := by
  simp only [PhysicsLogic.Philosophy.Observer.OperationalObserverContext.OperationalObserverOfAt,
    toOperationalObserverContext, recordProcess, recordProcessAt, sameSelected]

def CorrelationInformationSetup
    (framework : RelationalFramework T) : Prop :=
  framework.firstValue ≠ framework.secondValue ∧
    framework.observerSystem framework.secondObserver ∧
    framework.physicalSystem framework.secondObserver ∧
    framework.correlationVisibleTo framework.secondObserver
      framework.firstObserver framework.targetSystem framework.correlatedState
        framework.measurementRegime

def CorrelationInformationCalculation
    (framework : RelationalFramework T) : Prop :=
  framework.CorrelationInformationSetup →
    framework.measuredRecordCoefficientsAt framework.secondObserver framework.correlatedState =
        framework.recordProcess.measuredState ∧
      framework.recordProcess.MeasurementInputs ∧
      framework.recordProcess.inputAmplitude false ≠ 0 ∧
        framework.recordProcess.inputAmplitude true ≠ 0 ∧
          framework.observerHasInformation framework.secondObserver
            framework.selectedInformation framework.combinedSystem
              framework.measurementRegime

theorem correlation_reveals_measurement_without_revealing_outcome
    (framework : RelationalFramework T)
    (setup : framework.CorrelationInformationSetup)
    (calculation : framework.CorrelationInformationCalculation) :
    framework.observerKnowsMeasurementOccurred framework.secondObserver
        framework.firstObserver framework.measurementRegime ∧
      framework.observerHasInformation framework.secondObserver
        framework.selectedInformation framework.combinedSystem
          framework.measurementRegime ∧
      ¬framework.observerKnowsOutcome framework.secondObserver
        framework.firstObserver framework.firstValue
          framework.measurementRegime ∧
      ¬framework.observerKnowsOutcome framework.secondObserver
        framework.firstObserver framework.secondValue
          framework.measurementRegime := by
  obtain ⟨represented, inputs, firstSupport, secondSupport, information⟩ := calculation setup
  have correlation := framework.recordProcess.measured_state_has_certain_correlation inputs
  have uncertain := framework.recordProcess.two_supported_alternatives_exclude_certain_outcome
    inputs.2 false true (by decide) firstSupport secondSupport
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, information, ?_, ?_⟩
  · rw [represented]
    exact correlation
  · rintro ⟨_, _, _, outcome, _, certain⟩
    rw [represented] at certain
    exact uncertain outcome certain
  · rintro ⟨_, _, _, outcome, _, certain⟩
    rw [represented] at certain
    exact uncertain outcome certain

theorem correlation_information_retains_actual_projector_and_outcome_obstruction
    (framework : RelationalFramework T) (setup : framework.CorrelationInformationSetup)
    (calculation : framework.CorrelationInformationCalculation) :
    CoherentRecordMeasurement.HasCertainCorrelation framework.recordProcess.measuredState ∧
      ∀ outcome, ¬CoherentRecordMeasurement.HasCertainOutcome
        framework.recordProcess.measuredState outcome := by
  obtain ⟨_, inputs, firstSupport, secondSupport, _⟩ := calculation setup
  exact ⟨framework.recordProcess.measured_state_has_certain_correlation inputs,
    framework.recordProcess.two_supported_alternatives_exclude_certain_outcome
      inputs.2 false true (by decide) firstSupport secondSupport⟩

theorem the_same_description_has_observer_relative_outcome_access
    (framework : RelationalFramework T) (setup : framework.CorrelationInformationSetup)
    (calculation : framework.CorrelationInformationCalculation) :
    framework.recordProcess.toCorrelationAccessContext.RecordDeterminesValueAt
        false (Sum.inr false) false ∧
      ¬∃ value, framework.recordProcess.toCorrelationAccessContext.RecordDeterminesValueAt
        true (Sum.inl true) value := by
  obtain ⟨_, inputs, firstSupport, secondSupport, _⟩ := calculation setup
  exact ⟨framework.recordProcess.pointer_record_determines_the_correlated_value
      inputs.2 false firstSupport,
    framework.recordProcess.correlation_record_does_not_determine_the_individual_value
      inputs.2 false true (by decide) firstSupport secondSupport⟩

def ObserverComparisonSetup
    (framework : RelationalFramework T) : Prop :=
  framework.firstObserver ≠ framework.secondObserver ∧
    framework.physicalSystem framework.comparisonReference ∧
    framework.observerSystem framework.comparisonReference ∧
    framework.comparisonReference ≠ framework.firstObserver ∧
    framework.comparisonReference ≠ framework.secondObserver ∧
    framework.comparisonReference ≠ framework.targetSystem ∧
    framework.observerSystem framework.firstObserver ∧
    framework.physicalSystem framework.firstObserver ∧
    framework.observerSystem framework.secondObserver ∧
    framework.physicalSystem framework.secondObserver ∧
    framework.informationAcquiredByInteraction framework.selectedInformation
      framework.comparisonInteraction framework.comparisonRegime

def ObserverComparisonCalculation
    (framework : RelationalFramework T) : Prop :=
  framework.ObserverComparisonSetup →
    framework.observersPhysicallyCompare framework.comparisonInteraction
      framework.firstObserver framework.secondObserver
        framework.comparisonRegime ∧
      framework.comparisonProcess.ComparisonInputs ∧
        framework.RecordStateCoordinatesRepresentSelectedPhysicsAt

theorem physical_comparison_yields_consistent_records
    (framework : RelationalFramework T)
    (setup : framework.ObserverComparisonSetup)
    (calculation : framework.ObserverComparisonCalculation) :
    framework.observersPhysicallyCompare framework.comparisonInteraction
        framework.firstObserver framework.secondObserver
          framework.comparisonRegime ∧
      framework.comparisonResultsAgree framework.firstObserver
        framework.secondObserver framework.selectedObservable
          framework.comparisonRegime := by
  obtain ⟨performed, inputs, measuredRepresentation, comparedRepresentation⟩ := calculation setup
  exact ⟨performed, rfl, rfl, rfl, rfl, measuredRepresentation, comparedRepresentation,
    framework.comparisonProcess.comparison_inputs_derive_nonvacuous_record_result inputs⟩

theorem physical_comparison_derives_actual_record_access
    (framework : RelationalFramework T) (setup : framework.ObserverComparisonSetup)
    (calculation : framework.ObserverComparisonCalculation) :
    framework.comparisonProcess.NonvacuousRecordComparisonAt :=
  (framework.physical_comparison_yields_consistent_records setup calculation).2.2.2.2.2.2.2

/-- P's account after a selected outcome uses a relative component. The
theorem does not choose that outcome or identify it with an absolute state. -/
theorem conditioned_comparison_in_p_account_has_a_matching_pointer
    (framework : RelationalFramework T) (setup : framework.CorrelationInformationSetup)
    (calculation : framework.CorrelationInformationCalculation) (outcome : Bool) :
    let state := CoherentRecordMeasurement.outcomeComponent
      (framework.measuredRecordCoefficientsAt framework.secondObserver framework.correlatedState) outcome
    (∃ pair, state pair ≠ 0) ∧ ∀ pair, state pair ≠ 0 -> pair.1 = outcome ∧ pair.2 = outcome := by
  obtain ⟨represented, inputs, firstSupport, secondSupport, _⟩ := calculation setup
  dsimp
  rw [represented]
  exact framework.recordProcess.selected_outcome_component_has_matching_pointer inputs.2 outcome
    (by cases outcome; exact firstSupport; exact secondSupport)

def InformationPostulates
    (framework : RelationalFramework T) : Prop :=
  framework.relevantInformationBounded framework.firstObserver
      framework.selectedQuestionFamily framework.reconstructionRegime ∧
    framework.newInformationAlwaysAvailable framework.firstObserver
      framework.selectedQuestionFamily framework.reconstructionRegime

def ReconstructionSuperpositionInput
    (framework : RelationalFramework T) : Prop :=
  framework.superpositionPostulateAvailable framework.reconstructionRegime

def ReconstructionSupplementaryInput
    (framework : RelationalFramework T) : Prop :=
  framework.supplementaryAssumptionsAvailable
    framework.reconstructionRegime

def QualifiedReconstructionCalculation
    (framework : RelationalFramework T) : Prop :=
  framework.InformationPostulates →
    framework.ReconstructionSuperpositionInput →
    framework.ReconstructionSupplementaryInput →
      framework.hilbertFormalismRecovered framework.reconstructionRegime ∧
      framework.reconstructionFiniteDimensional
        framework.reconstructionRegime ∧
      ¬framework.reconstructionFullyRigorous framework.reconstructionRegime

theorem information_postulates_support_only_qualified_reconstruction
    (framework : RelationalFramework T)
    (postulates : framework.InformationPostulates)
    (superposition : framework.ReconstructionSuperpositionInput)
    (supplements : framework.ReconstructionSupplementaryInput)
    (calculation : framework.QualifiedReconstructionCalculation) :
    framework.hilbertFormalismRecovered framework.reconstructionRegime ∧
      framework.reconstructionFiniteDimensional
        framework.reconstructionRegime ∧
      ¬framework.reconstructionFullyRigorous
        framework.reconstructionRegime :=
  calculation postulates superposition supplements

def toRelationalAssignmentContext
    (framework : RelationalFramework T) :
    RelationalAssignmentContext
      T.Description T.State T.Dynamics T.System T.Regime where
  completeness :=
    { physicallyAdmissible := framework.physicallyAdmissible
      representedBy := framework.representedBy }
  physicalSystem := framework.physicalSystem
  observerSystem := framework.observerSystem
  consciousSystem := framework.consciousSystem
  governs := framework.governs
  stateAssignedRelativeTo := framework.stateAssignedRelativeTo
  stateAssignedAbsolutely := framework.stateAssignedAbsolutely

def observerRoleContext
    (framework : RelationalFramework T) :
    ObserverRoleContext T.System Unit :=
  framework.toRelationalAssignmentContext.toObserverRoleContext

def RelationalCommitmentInputs
    (framework : RelationalFramework T) : Prop :=
  framework.toRelationalAssignmentContext.completeness.CompleteAt
      framework.relationalDescription framework.measurementRegime ∧
    framework.toRelationalAssignmentContext.UniversalDynamicsAt
      framework.universalDynamics framework.measurementRegime ∧
    framework.toRelationalAssignmentContext.AllObserversPhysical ∧
    framework.toRelationalAssignmentContext.HasNonconsciousObserver ∧
    framework.toRelationalAssignmentContext.AllAssignmentsRelativeAt
      framework.relationalDescription framework.measurementRegime ∧
    framework.toRelationalAssignmentContext.NoAbsoluteAssignmentAt
      framework.relationalDescription framework.measurementRegime

theorem paper_commitments_realize_relational_state_assignment
    (framework : RelationalFramework T)
    (inputs : framework.RelationalCommitmentInputs) :
    framework.toRelationalAssignmentContext.RelationalStateAssignmentAt
      framework.relationalDescription framework.universalDynamics
        framework.measurementRegime := by
  rcases inputs with
    ⟨complete, universal, allPhysical, nonconscious, relative, noAbsolute⟩
  exact
    ⟨complete, nonconscious,
      universal, allPhysical, relative, noAbsolute⟩

theorem paper_commitments_exhibit_physical_relational_assignment
    (framework : RelationalFramework T)
    (inputs : framework.RelationalCommitmentInputs) :
    ∃ state target reference,
      framework.physicallyAdmissible state framework.measurementRegime ∧
        framework.representedBy
          framework.relationalDescription state framework.measurementRegime ∧
        framework.observerSystem target ∧
        framework.physicalSystem target ∧
        ¬framework.consciousSystem target ∧
        framework.governs
          framework.universalDynamics target framework.measurementRegime ∧
        framework.observerSystem reference ∧
        framework.physicalSystem reference ∧
        framework.stateAssignedRelativeTo
          framework.relationalDescription state target reference
            framework.measurementRegime ∧
        ¬framework.stateAssignedAbsolutely
          framework.relationalDescription state target
            framework.measurementRegime :=
  relational_state_assignment_has_physical_relational_instance
    framework.toRelationalAssignmentContext framework.relationalDescription
      framework.universalDynamics framework.measurementRegime
        (framework.paper_commitments_realize_relational_state_assignment inputs)

theorem relational_inputs_realize_nonconscious_physical_observer
    (framework : RelationalFramework T)
    (inputs : framework.RelationalCommitmentInputs) :
    framework.observerRoleContext.HasNonconsciousObserverAt () ∧
      ¬framework.observerRoleContext.AllObserversConsciousAt () := by
  have witness :
      framework.observerRoleContext.HasNonconsciousObserverAt () :=
    inputs.2.2.2.1
  exact
    ⟨witness,
      nonconscious_physical_observer_refutes_all_observers_conscious
        framework.observerRoleContext () witness⟩

/--
The paper's universal physical-observer claim is nonvacuous because the same
relational commitment supplies an actual nonconscious observer system.

Source: original arXiv v1 pp. 6, 10-11, and 22.
-/
theorem relational_inputs_realize_nonvacuous_all_observers_physical
    (framework : RelationalFramework T)
    (inputs : framework.RelationalCommitmentInputs) :
    framework.observerRoleContext.NonvacuousAllObserversPhysicalAt () :=
  relational_state_assignment_has_nonvacuous_physical_observer_scope
    framework.toRelationalAssignmentContext framework.relationalDescription
      framework.universalDynamics framework.measurementRegime
        (framework.paper_commitments_realize_relational_state_assignment inputs)

def toLinearRelativeStateMeasurementContext
    (framework : RelationalFramework T) :
    LinearRelativeStateMeasurementContext
      T.State T.State T.State T.Record T.Alternative T.Interaction T.Regime where
  selectedInputState := framework.initialSystemState
  selectedFinalState := framework.correlatedState
  selectedFirstSystemState := framework.firstEigenstate
  selectedSecondSystemState := framework.secondEigenstate
  selectedInitialObserverState := framework.initialObserverState
  selectedFirstObserverState := framework.firstObserverState
  selectedSecondObserverState := framework.secondObserverState
  selectedFirstRecord := framework.firstRecord
  selectedSecondRecord := framework.secondRecord
  selectedFirstBranch := framework.firstAlternative
  selectedSecondBranch := framework.secondAlternative
  selectedInteraction := framework.measurementInteraction
  selectedRegime := framework.measurementRegime
  calibratedOn := framework.calibratedOn
  inputSuperposes := framework.inputSuperposes
  linearEvolutionApplies :=
    fun interaction regime =>
      framework.linearEvolutionApplies framework.universalDynamics
        interaction regime
  containsBranch := framework.stateContainsAlternative
  branchCorrelates := framework.alternativeCorrelates
  recordDefiniteRelativeTo := framework.recordDefiniteRelativeTo
  globallySelectsSingleOutcome := framework.globallySelectsSingleOutcome

def relativeMeasurementModel
    (framework : RelationalFramework T) :
    LinearRelativeStateMeasurementModel
      T.State T.State T.State T.Record T.Alternative T.Interaction T.Regime :=
  framework.toLinearRelativeStateMeasurementContext.selectedModel

theorem linear_relative_state_measurement_model_retains_paper_semantics
    (framework : RelationalFramework T) :
    framework.toLinearRelativeStateMeasurementContext
      |>.SelectedLinearRelativeStateMeasurementSemanticsAt
        framework.relativeMeasurementModel :=
  rfl

theorem third_person_inputs_realize_shared_calibrated_setup
    (framework : RelationalFramework T)
    (setup : framework.ThirdPersonMeasurementSetup) :
    framework.toLinearRelativeStateMeasurementContext
      |>.CalibratedSuperpositionSetupAt
        framework.relativeMeasurementModel := by
  rcases setup with
    ⟨systemsDistinct, observersDistinct, recordsDistinct, alternativesDistinct,
      firstCalibration, secondCalibration, superposition, linearity⟩
  exact
    ⟨framework.linear_relative_state_measurement_model_retains_paper_semantics,
      ⟨systemsDistinct, observersDistinct, recordsDistinct,
        alternativesDistinct⟩,
      firstCalibration, secondCalibration, superposition, linearity⟩

theorem third_person_calculation_realizes_shared_branch_correlation
    (framework : RelationalFramework T)
    (calculation : framework.ThirdPersonLinearCalculation) :
    framework.toLinearRelativeStateMeasurementContext
      |>.LinearCorrelationCalculationAt
        framework.relativeMeasurementModel := by
  intro sharedSetup
  rcases sharedSetup with
    ⟨_selected, ⟨systemsDistinct, observersDistinct, recordsDistinct,
      alternativesDistinct⟩, firstCalibration, secondCalibration,
      superposition, linearity⟩
  exact
    calculation
      ⟨systemsDistinct, observersDistinct, recordsDistinct,
        alternativesDistinct, firstCalibration, secondCalibration,
        superposition, linearity⟩

theorem relative_records_realize_shared_interpretation
    (framework : RelationalFramework T)
    (interpretation : framework.RelativeRecordInterpretation) :
    framework.toLinearRelativeStateMeasurementContext
      |>.RelativeRecordInterpretationAt
        framework.relativeMeasurementModel := by
  intro sharedSetup firstCorrelation secondCorrelation
  rcases sharedSetup with
    ⟨_selected, ⟨systemsDistinct, observersDistinct, recordsDistinct,
      alternativesDistinct⟩, firstCalibration, secondCalibration,
      superposition, linearity⟩
  exact
    interpretation
      ⟨systemsDistinct, observersDistinct, recordsDistinct,
        alternativesDistinct, firstCalibration, secondCalibration,
        superposition, linearity⟩
      firstCorrelation secondCorrelation

/-- Rovelli's third-person route to observer-relative outcome descriptions. -/
inductive RovelliLinearRelativeStateMeasurementDerivation where
  | thirdPersonLinearCorrelationAndObserverRelativeDescriptions
deriving DecidableEq, Repr

/--
Raw arXiv v1 Section 2.1 source chain. It retains the calibrated third-person
setup, linear correlation calculation, and observer-relative interpretation
without assuming the shared route, endpoint, or explanation.
-/
def rovelliLinearRelativeStateMeasurementDerivationObtains
    (framework : RelationalFramework T) :
    RovelliLinearRelativeStateMeasurementDerivation → Prop
  | .thirdPersonLinearCorrelationAndObserverRelativeDescriptions =>
      framework.ThirdPersonMeasurementSetup ∧
        framework.ThirdPersonLinearCalculation ∧
          framework.RelativeRecordInterpretation

theorem rovelli_source_inputs_make_shared_relative_measurement_route_applicable
    (framework : RelationalFramework T)
    (source : framework.rovelliLinearRelativeStateMeasurementDerivationObtains
      .thirdPersonLinearCorrelationAndObserverRelativeDescriptions) :
    framework.toLinearRelativeStateMeasurementContext
      |>.LinearRelativeStateMeasurementRouteApplicableAt
        framework.relativeMeasurementModel := by
  rcases source with ⟨setup, calculation, interpretation⟩
  apply
    framework.toLinearRelativeStateMeasurementContext
      |>.setup_calculation_and_interpretation_make_relative_measurement_applicable
  · exact framework.third_person_inputs_realize_shared_calibrated_setup setup
  · exact
      framework.third_person_calculation_realizes_shared_branch_correlation
        calculation
  · exact
      framework.relative_records_realize_shared_interpretation interpretation

theorem rovelli_source_inputs_realize_structural_linear_relative_state_measurement_explanation
    (framework : RelationalFramework T)
    (source : framework.rovelliLinearRelativeStateMeasurementDerivationObtains
      .thirdPersonLinearCorrelationAndObserverRelativeDescriptions) :
    framework.toLinearRelativeStateMeasurementContext
      |>.DirectStructuralLinearRelativeStateMeasurementExplanationAt
        framework.relativeMeasurementModel :=
  framework.toLinearRelativeStateMeasurementContext
    |>.applicable_route_realizes_structural_linear_relative_state_measurement_explanation
      (framework
        |>.rovelli_source_inputs_make_shared_relative_measurement_route_applicable
          source)

theorem rovelli_source_inputs_realize_source_structural_linear_relative_state_measurement_explanation
    (framework : RelationalFramework T)
    (source : framework.rovelliLinearRelativeStateMeasurementDerivationObtains
      .thirdPersonLinearCorrelationAndObserverRelativeDescriptions) :
    framework.toLinearRelativeStateMeasurementContext
      |>.DirectSourceStructuralLinearRelativeStateMeasurementExplanationAt
        framework.relativeMeasurementModel
          .thirdPersonLinearCorrelationAndObserverRelativeDescriptions
            framework.rovelliLinearRelativeStateMeasurementDerivationObtains :=
  framework.toLinearRelativeStateMeasurementContext
    |>.source_derivation_and_applicable_route_realize_source_structural_linear_relative_state_measurement_explanation
      .thirdPersonLinearCorrelationAndObserverRelativeDescriptions
      framework.rovelliLinearRelativeStateMeasurementDerivationObtains source
      (framework
        |>.rovelli_source_inputs_make_shared_relative_measurement_route_applicable
          source)

/--
Rovelli 1996, Section 2.1, equations (1)-(2): the first observer has a
definite relative record while a third observer assigns the correlated linear
state to the combined system, with no observer-independent global selection.
-/
theorem rovelli_inputs_make_shared_relative_measurement_route_applicable
    (framework : RelationalFramework T)
    (setup : framework.ThirdPersonMeasurementSetup)
    (calculation : framework.ThirdPersonLinearCalculation)
    (interpretation : framework.RelativeRecordInterpretation) :
    framework.toLinearRelativeStateMeasurementContext
      |>.LinearRelativeStateMeasurementRouteApplicableAt
        framework.relativeMeasurementModel := by
  apply
    framework.toLinearRelativeStateMeasurementContext
      |>.setup_calculation_and_interpretation_make_relative_measurement_applicable
  · exact framework.third_person_inputs_realize_shared_calibrated_setup setup
  · exact
      framework.third_person_calculation_realizes_shared_branch_correlation
        calculation
  · exact
      framework.relative_records_realize_shared_interpretation interpretation

theorem rovelli_third_person_measurement_realizes_shared_relative_state_measurement
    (framework : RelationalFramework T)
    (setup : framework.ThirdPersonMeasurementSetup)
    (calculation : framework.ThirdPersonLinearCalculation)
    (interpretation : framework.RelativeRecordInterpretation) :
    framework.toLinearRelativeStateMeasurementContext
      |>.EstablishedLinearRelativeStateMeasurementAt
        framework.relativeMeasurementModel :=
  framework.toLinearRelativeStateMeasurementContext
    |>.applicable_route_establishes_linear_relative_state_measurement
      (framework.rovelli_inputs_make_shared_relative_measurement_route_applicable
        setup calculation interpretation)

/--
Rovelli 1996, Section 2.1, pp. 7-9 and equations (1)-(2): the two calibrated
outcomes remain distinct, while the third-person linear description contains
both correlated system-observer alternatives and does not itself choose the
first observer's single relative result.
-/
theorem rovelli_measurement_exhibits_nonvacuous_shared_two_branch_route
    (framework : RelationalFramework T)
    (setup : framework.ThirdPersonMeasurementSetup)
    (calculation : framework.ThirdPersonLinearCalculation)
    (interpretation : framework.RelativeRecordInterpretation) :
    framework.relativeMeasurementModel
      |>.NonvacuousLinearRelativeStateMeasurementAt :=
  framework.toLinearRelativeStateMeasurementContext
    |>.established_measurement_exhibits_nonvacuous_two_branch_route
      (framework.rovelli_third_person_measurement_realizes_shared_relative_state_measurement
        setup calculation interpretation)

/--
Rovelli's ordinary-physical-system interpretation connects the first shared
relative record to the neutral operational-observer conditions.
-/
theorem first_shared_relative_record_realizes_operational_observer_bridge
    (framework : RelationalFramework T)
    (observerSetup : framework.ObserverRelativeDescriptionSetup)
    (recordCalibration : framework.recordProcess.MeasurementCalibration)
    (stateCoordinates : framework.measuredRecordCoefficientsAt framework.secondObserver
      framework.correlatedState = framework.recordProcess.measuredState)
    (firstSupported : framework.recordProcess.inputAmplitude false ≠ 0) :
    framework.relativeMeasurementModel.OperationalObserverBridgeAt
      framework.toOperationalObserverContext framework.firstObserver
        framework.targetSystem framework.firstEigenstate
          framework.firstObserverState framework.firstRecord
            framework.firstAlternative := by
  have supported : framework.recordProcess.measuredState (false, false) ≠ 0 := by
    rw [framework.recordProcess.calibration_derives_measured_coefficients recordCalibration]
    simpa [CoherentRecordMeasurement.diagonalState] using firstSupported
  refine ⟨observerSetup.2.2.2.1, ?_, ?_, ?_⟩
  · intro calibration
    exact ⟨recordCalibration, rfl, rfl, Or.inl calibration⟩
  · intro correlation
    exact ⟨rfl, stateCoordinates, Or.inl ⟨rfl, correlation, supported⟩⟩
  · intro definite
    exact ⟨rfl, rfl, Or.inl ⟨rfl, definite⟩⟩

/--
The shared relative-state result realizes the operational observer role only
through Rovelli's source-native physical-correlation bridge.
-/
theorem shared_relative_measurement_realizes_operational_observer_role
    (framework : RelationalFramework T)
    (setup : framework.ThirdPersonMeasurementSetup)
    (calculation : framework.ThirdPersonLinearCalculation)
    (interpretation : framework.RelativeRecordInterpretation)
    (observerSetup : framework.ObserverRelativeDescriptionSetup)
    (recordCalibration : framework.recordProcess.MeasurementCalibration)
    (stateCoordinates : framework.measuredRecordCoefficientsAt framework.secondObserver
      framework.correlatedState = framework.recordProcess.measuredState)
    (firstSupported : framework.recordProcess.inputAmplitude false ≠ 0) :
    framework.toOperationalObserverContext.OperationalObserverOfAt
      framework.firstObserver framework.targetSystem
        framework.measurementInteraction framework.firstRecord
          framework.measurementRegime :=
  framework.toLinearRelativeStateMeasurementContext
    |>.established_measurement_and_first_observer_bridge_realize_operational_observer
      framework.toOperationalObserverContext
        (framework.rovelli_third_person_measurement_realizes_shared_relative_state_measurement
          setup calculation interpretation)
        (framework.first_shared_relative_record_realizes_operational_observer_bridge
          observerSetup recordCalibration stateCoordinates firstSupported)

inductive RovelliRelativeMeasurementTheory where
  | relationalQuantumMechanics
deriving DecidableEq

inductive RovelliRelativeMeasurementWorld where
  | selectedObserverComparison
deriving DecidableEq

def toLinearRelativeStateMeasurementInterpretation
    (framework : RelationalFramework T) :
    LinearRelativeStateMeasurementInterpretation
      RovelliRelativeMeasurementTheory RovelliRelativeMeasurementWorld
      T.State T.State T.State T.Record T.Alternative T.Interaction T.Regime where
  theoryUsesMeasurementModel := fun theory model =>
    theory = .relationalQuantumMechanics ∧
      model = framework.relativeMeasurementModel ∧
        (framework.toLinearRelativeStateMeasurementContext
          |>.SelectedLinearRelativeStateMeasurementSemanticsAt model)
  measurementModelRepresentsWorld := fun model world =>
    world = .selectedObserverComparison ∧
      model = framework.relativeMeasurementModel ∧
        (framework.toLinearRelativeStateMeasurementContext
          |>.SelectedLinearRelativeStateMeasurementSemanticsAt model)
  theoryClaim := fun _ model claim =>
    framework.toLinearRelativeStateMeasurementContext
      |>.LinearRelativeStateMeasurementClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toLinearRelativeStateMeasurementContext
      |>.LinearRelativeStateMeasurementClaimHoldsAt model claim

theorem rovelli_measurement_model_inputs_establish_theory_model_grounding
    (framework : RelationalFramework T)
    (setup : framework.ThirdPersonMeasurementSetup) :
    framework.toLinearRelativeStateMeasurementContext.TheoryModelGroundingAt
      framework.toLinearRelativeStateMeasurementInterpretation
      .relationalQuantumMechanics .selectedObserverComparison
      framework.relativeMeasurementModel := by
  apply
    framework.toLinearRelativeStateMeasurementContext
      |>.theory_model_inputs_establish_grounding
        framework.toLinearRelativeStateMeasurementInterpretation
  · exact
      framework.third_person_inputs_realize_shared_calibrated_setup setup
  · exact
      ⟨rfl, rfl,
        framework.linear_relative_state_measurement_model_retains_paper_semantics⟩
  · exact
      ⟨rfl, rfl,
        framework.linear_relative_state_measurement_model_retains_paper_semantics⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem rovelli_measurement_establishes_grounded_shared_relative_measurement
    (framework : RelationalFramework T)
    (setup : framework.ThirdPersonMeasurementSetup)
    (calculation : framework.ThirdPersonLinearCalculation)
    (interpretation : framework.RelativeRecordInterpretation) :
    framework.toLinearRelativeStateMeasurementContext
      |>.TheoryModelGroundedLinearRelativeStateMeasurementAt
        framework.toLinearRelativeStateMeasurementInterpretation
        .relationalQuantumMechanics .selectedObserverComparison
        framework.relativeMeasurementModel :=
  framework.toLinearRelativeStateMeasurementContext
    |>.established_measurement_and_grounding_establish_grounded_measurement
      (framework.rovelli_third_person_measurement_realizes_shared_relative_state_measurement
        setup calculation interpretation)
      (framework
        |>.rovelli_measurement_model_inputs_establish_theory_model_grounding
          setup)

theorem grounded_rovelli_measurement_transfers_every_shared_claim
    (framework : RelationalFramework T)
    (grounded :
      framework.toLinearRelativeStateMeasurementContext
        |>.TheoryModelGroundedLinearRelativeStateMeasurementAt
          framework.toLinearRelativeStateMeasurementInterpretation
          .relationalQuantumMechanics .selectedObserverComparison
          framework.relativeMeasurementModel) :
    ∀ claim,
      (framework.toLinearRelativeStateMeasurementContext
        |>.toTheoryModelContext
          framework.toLinearRelativeStateMeasurementInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.LinearRelativeStateMeasurementContext.measurementTheoryAt
            RovelliRelativeMeasurementTheory.relationalQuantumMechanics
            framework.relativeMeasurementModel)
          claim ()) ∧
        (framework.toLinearRelativeStateMeasurementContext
          |>.toTheoryModelContext
            framework.toLinearRelativeStateMeasurementInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.LinearRelativeStateMeasurementContext.measurementWorldAt
              RovelliRelativeMeasurementWorld.selectedObserverComparison
              framework.relativeMeasurementModel)
            claim ()) :=
  framework.toLinearRelativeStateMeasurementContext
    |>.grounded_measurement_transfers_all_claims_to_theory_and_world
      grounded

namespace Countermodels

def correlatedAlternativesWithoutAbsoluteOutcome :
    LinearRelativeStateMeasurementContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedInputState := false
  selectedFinalState := true
  selectedFirstSystemState := false
  selectedSecondSystemState := true
  selectedInitialObserverState := false
  selectedFirstObserverState := false
  selectedSecondObserverState := true
  selectedFirstRecord := false
  selectedSecondRecord := true
  selectedFirstBranch := false
  selectedSecondBranch := true
  selectedInteraction := false
  selectedRegime := false
  calibratedOn :=
    fun interaction systemState initialObserverState observerState record
        alternative regime =>
      interaction = false ∧ initialObserverState = false ∧ regime = false ∧
        systemState = observerState ∧ observerState = record ∧
          record = alternative
  inputSuperposes := fun inputState firstSystemState secondSystemState regime =>
    inputState = false ∧ firstSystemState = false ∧
      secondSystemState = true ∧ regime = false
  linearEvolutionApplies := fun interaction regime =>
    interaction = false ∧ regime = false
  containsBranch := fun finalState _alternative regime =>
    finalState = true ∧ regime = false
  branchCorrelates :=
    fun finalState alternative systemState observerState record regime =>
      finalState = true ∧ regime = false ∧ alternative = systemState ∧
        systemState = observerState ∧ observerState = record
  recordDefiniteRelativeTo := fun record observerState alternative regime =>
    record = observerState ∧ observerState = alternative ∧ regime = false
  globallySelectsSingleOutcome := fun finalState regime =>
    finalState = false ∨ regime = true

def correlatedAlternativesWithoutAbsoluteOutcomeModel :=
  correlatedAlternativesWithoutAbsoluteOutcome.selectedModel

def correlatedAlternativesWithoutAbsoluteOutcomeIsEstablished :
    correlatedAlternativesWithoutAbsoluteOutcome
      |>.EstablishedLinearRelativeStateMeasurementAt
        correlatedAlternativesWithoutAbsoluteOutcomeModel := by
  constructor
  · rfl
  simp [LinearRelativeStateMeasurementModel.NonvacuousLinearRelativeStateMeasurementAt,
    correlatedAlternativesWithoutAbsoluteOutcome,
    correlatedAlternativesWithoutAbsoluteOutcomeModel,
    LinearRelativeStateMeasurementContext.selectedModel,
    LinearRelativeStateMeasurementContext.calculationModelAt]

theorem linear_correlation_does_not_supply_an_absolute_outcome :
    (correlatedAlternativesWithoutAbsoluteOutcome
      |>.EstablishedLinearRelativeStateMeasurementAt
        correlatedAlternativesWithoutAbsoluteOutcomeModel) ∧
      ¬(correlatedAlternativesWithoutAbsoluteOutcomeModel
        |>.globallySelectsSingleOutcome true false) := by
  refine ⟨correlatedAlternativesWithoutAbsoluteOutcomeIsEstablished, ?_⟩
  simp [correlatedAlternativesWithoutAbsoluteOutcomeModel,
    correlatedAlternativesWithoutAbsoluteOutcome,
    LinearRelativeStateMeasurementContext.selectedModel,
    LinearRelativeStateMeasurementContext.calculationModelAt]

structure ReducedCorrelationInformationReadout where
  process : CoherentRecordMeasurement.Process Bool

def ReducedCorrelationInformationReadout.HasCertainMeasurementCorrelation
    (readout : ReducedCorrelationInformationReadout) : Prop :=
  CoherentRecordMeasurement.HasCertainCorrelation readout.process.measuredState

def ReducedCorrelationInformationReadout.KnowsFirstOutcome
    (readout : ReducedCorrelationInformationReadout) : Prop :=
  CoherentRecordMeasurement.HasCertainOutcome readout.process.measuredState false

def ReducedCorrelationInformationReadout.KnowsSecondOutcome
    (readout : ReducedCorrelationInformationReadout) : Prop :=
  CoherentRecordMeasurement.HasCertainOutcome readout.process.measuredState true

noncomputable def matchedCorrelationWithoutOutcomeKnowledge :
    ReducedCorrelationInformationReadout where
  process :=
    { inputAmplitude := fun outcome =>
        if outcome then Complex.mk (1 / 2) (-1 / 2) else Complex.mk (1 / 2) (1 / 2)
      measurement := CoherentRecordMeasurement.recordingMap
      communication := CoherentRecordMeasurement.communicationMap }

theorem balanced_complex_record_process_is_normalized_and_calibrated :
    matchedCorrelationWithoutOutcomeKnowledge.process.ComparisonInputs := by
  refine ⟨⟨?_, CoherentRecordMeasurement.recording_map_is_calibrated⟩,
    CoherentRecordMeasurement.communication_map_is_calibrated⟩
  norm_num [CoherentRecordMeasurement.Process.NormalizedInput,
    matchedCorrelationWithoutOutcomeKnowledge, Fintype.sum_bool, Complex.normSq_apply]

theorem balanced_complex_record_process_has_both_alternatives :
    matchedCorrelationWithoutOutcomeKnowledge.process.inputAmplitude false ≠ 0 ∧
      matchedCorrelationWithoutOutcomeKnowledge.process.inputAmplitude true ≠ 0 := by
  norm_num [matchedCorrelationWithoutOutcomeKnowledge, Complex.ext_iff]

theorem knowing_that_measurement_occurred_does_not_reveal_which_outcome :
    matchedCorrelationWithoutOutcomeKnowledge.HasCertainMeasurementCorrelation ∧
      ¬matchedCorrelationWithoutOutcomeKnowledge.KnowsFirstOutcome ∧
        ¬matchedCorrelationWithoutOutcomeKnowledge.KnowsSecondOutcome := by
  have inputs := balanced_complex_record_process_is_normalized_and_calibrated
  have supports := balanced_complex_record_process_has_both_alternatives
  have uncertain := matchedCorrelationWithoutOutcomeKnowledge.process
    |>.two_supported_alternatives_exclude_certain_outcome inputs.1.2 false true
      (by decide) supports.1 supports.2
  exact ⟨matchedCorrelationWithoutOutcomeKnowledge.process
      |>.measured_state_has_certain_correlation inputs.1,
    uncertain false, uncertain true⟩

theorem a_correlated_pointer_record_is_not_a_public_outcome_record :
    matchedCorrelationWithoutOutcomeKnowledge.process.toCorrelationAccessContext.RecordDeterminesValueAt
        false (Sum.inr false) false ∧
      ¬∃ value, matchedCorrelationWithoutOutcomeKnowledge.process.toCorrelationAccessContext.RecordDeterminesValueAt
        true (Sum.inl true) value := by
  have calibration := balanced_complex_record_process_is_normalized_and_calibrated.1.2
  have supports := balanced_complex_record_process_has_both_alternatives
  exact ⟨matchedCorrelationWithoutOutcomeKnowledge.process
      |>.pointer_record_determines_the_correlated_value calibration false supports.1,
    matchedCorrelationWithoutOutcomeKnowledge.process
      |>.correlation_record_does_not_determine_the_individual_value
        calibration false true (by decide) supports.1 supports.2⟩

theorem actual_comparison_records_agree_without_a_single_outcome_state :
    matchedCorrelationWithoutOutcomeKnowledge.process.NonvacuousRecordComparisonAt ∧
      ¬∃ outcome, matchedCorrelationWithoutOutcomeKnowledge.process.HasCertainComparedOutcome outcome := by
  have inputs := balanced_complex_record_process_is_normalized_and_calibrated
  have supports := balanced_complex_record_process_has_both_alternatives
  refine ⟨matchedCorrelationWithoutOutcomeKnowledge.process
    |>.comparison_inputs_derive_nonvacuous_record_result inputs, ?_⟩
  rintro ⟨outcome, certain⟩
  exact matchedCorrelationWithoutOutcomeKnowledge.process
    |>.two_supported_alternatives_exclude_certain_compared_outcome
      inputs.1.2 inputs.2 false true (by decide) supports.1 supports.2 outcome certain

noncomputable def eigenstateCorrelationWithKnownOutcome : ReducedCorrelationInformationReadout where
  process :=
    { inputAmplitude := Pi.single false 1
      measurement := CoherentRecordMeasurement.recordingMap
      communication := CoherentRecordMeasurement.communicationMap }

theorem known_correlation_does_not_always_mean_an_unknown_outcome :
    eigenstateCorrelationWithKnownOutcome.HasCertainMeasurementCorrelation ∧
      eigenstateCorrelationWithKnownOutcome.KnowsFirstOutcome := by
  have inputs : eigenstateCorrelationWithKnownOutcome.process.MeasurementInputs := by
    refine ⟨?_, CoherentRecordMeasurement.recording_map_is_calibrated⟩
    norm_num [CoherentRecordMeasurement.Process.NormalizedInput,
      eigenstateCorrelationWithKnownOutcome, Fintype.sum_bool]
  refine ⟨eigenstateCorrelationWithKnownOutcome.process
    |>.measured_state_has_certain_correlation inputs, ⟨?_, ?_⟩⟩
  · refine ⟨(false, false), ?_⟩
    norm_num [CoherentRecordMeasurement.Process.measuredState, eigenstateCorrelationWithKnownOutcome,
      CoherentRecordMeasurement.recordingMap, CoherentRecordMeasurement.diagonalState]
  · rintro ⟨first, second⟩ supported
    cases first <;> cases second <;>
      simp_all [CoherentRecordMeasurement.Process.measuredState, eigenstateCorrelationWithKnownOutcome,
        CoherentRecordMeasurement.recordingMap, CoherentRecordMeasurement.diagonalState]

/-- The unnormalized component used in the conditioned account, not an
asserted observer-independent collapse of the full state. -/
noncomputable def selectedFirstOutcomeComponent : CoherentRecordMeasurement.JointState Bool :=
  CoherentRecordMeasurement.outcomeComponent
    matchedCorrelationWithoutOutcomeKnowledge.process.measuredState false

def SameNonzeroRay (first second : CoherentRecordMeasurement.JointState Bool) : Prop :=
  ∃ scale : Complex, scale ≠ 0 ∧ first = scale • second

theorem a_conditioned_outcome_is_not_the_unconditioned_coherent_description :
    CoherentRecordMeasurement.HasCertainOutcome selectedFirstOutcomeComponent false ∧
      ¬SameNonzeroRay selectedFirstOutcomeComponent
        matchedCorrelationWithoutOutcomeKnowledge.process.measuredState := by
  have inputs := balanced_complex_record_process_is_normalized_and_calibrated
  have supports := balanced_complex_record_process_has_both_alternatives
  have selected := matchedCorrelationWithoutOutcomeKnowledge.process
    |>.selected_outcome_component_has_matching_pointer inputs.1.2 false supports.1
  refine ⟨⟨selected.1, fun pair supported => (selected.2 pair supported).1⟩, ?_⟩
  rintro ⟨scale, nonzero, sameRay⟩
  have coefficient := congrFun sameRay (true, true)
  have measured := matchedCorrelationWithoutOutcomeKnowledge.process
    |>.calibration_preserves_the_same_input_coefficients inputs.1.2 inputs.2 true
  have vanished : scale * matchedCorrelationWithoutOutcomeKnowledge.process.inputAmplitude true = 0 := by
    simpa [selectedFirstOutcomeComponent, CoherentRecordMeasurement.outcomeComponent,
      measured.1, Pi.smul_apply, smul_eq_mul] using coefficient.symm
  exact (mul_ne_zero nonzero supports.2) vanished

/-- A normalized state with both matched and mismatched pointer terms. -/
noncomputable def imperfectCorrelationState : CoherentRecordMeasurement.JointState Bool :=
  fun _ => Complex.mk (1 / 2) 0

noncomputable def imperfectCorrelationYesWeight : Real :=
  CoherentRecordMeasurement.squaredNorm
    (CoherentRecordMeasurement.correlationProjector imperfectCorrelationState)

theorem imperfect_correlation_has_a_nonzero_but_nonunit_yes_weight :
    CoherentRecordMeasurement.squaredNorm imperfectCorrelationState = 1 ∧
      imperfectCorrelationYesWeight = 1 / 2 ∧
        0 < imperfectCorrelationYesWeight ∧ imperfectCorrelationYesWeight < 1 := by
  norm_num [CoherentRecordMeasurement.squaredNorm, imperfectCorrelationState,
    imperfectCorrelationYesWeight, CoherentRecordMeasurement.correlationProjector,
    Fintype.sum_prod_type, Fintype.sum_bool, Complex.normSq_apply]
  rfl

theorem imperfect_correlation_is_not_impossible_measurement :
    (CoherentRecordMeasurement.squaredNorm imperfectCorrelationState = 1 ∧
      imperfectCorrelationYesWeight < 1) ∧ ¬imperfectCorrelationYesWeight = 0 := by
  have weights := imperfect_correlation_has_a_nonzero_but_nonunit_yes_weight
  exact ⟨⟨weights.1, weights.2.2.2⟩, ne_of_gt weights.2.2.1⟩

structure ReducedInformationPostulateReadout where
  maximumRelevantBits : Nat
  hilbertDimension : Nat
  retainedRelevantBitsAt : Nat → Nat
  nextQuestionIndexAt : Nat → Nat
  superpositionCompositionRuleCount : Nat
  supplementaryAssumptionCount : Nat

def ReducedInformationPostulateReadout.HasLimitedRelevantInformation
    (readout : ReducedInformationPostulateReadout) : Prop :=
  0 < readout.maximumRelevantBits ∧
    0 < readout.hilbertDimension ∧
      readout.hilbertDimension ≤ 2 ^ readout.maximumRelevantBits ∧
        ∀ step : Nat,
          readout.retainedRelevantBitsAt step ≤ readout.maximumRelevantBits

def ReducedInformationPostulateReadout.HasUnlimitedNewQuestions
    (readout : ReducedInformationPostulateReadout) : Prop :=
  ∀ step : Nat, step < readout.nextQuestionIndexAt step

def ReducedInformationPostulateReadout.HasSuperpositionPostulate
    (readout : ReducedInformationPostulateReadout) : Prop :=
  0 < readout.superpositionCompositionRuleCount

def ReducedInformationPostulateReadout.HasFormalismReconstruction
    (readout : ReducedInformationPostulateReadout) : Prop :=
  readout.HasSuperpositionPostulate ∧
    0 < readout.supplementaryAssumptionCount

def boundedInformationAndNewQuestionsWithoutSuperposition :
    ReducedInformationPostulateReadout where
  maximumRelevantBits := 1
  hilbertDimension := 2
  retainedRelevantBitsAt := fun _ => 1
  nextQuestionIndexAt := fun step => step + 1
  superpositionCompositionRuleCount := 0
  supplementaryAssumptionCount := 0

theorem two_information_postulates_alone_do_not_supply_reconstruction :
    boundedInformationAndNewQuestionsWithoutSuperposition.HasLimitedRelevantInformation ∧
      boundedInformationAndNewQuestionsWithoutSuperposition.HasUnlimitedNewQuestions ∧
        ¬boundedInformationAndNewQuestionsWithoutSuperposition.HasSuperpositionPostulate ∧
          ¬boundedInformationAndNewQuestionsWithoutSuperposition.HasFormalismReconstruction := by
  constructor
  · refine ⟨by decide, by decide, by decide, ?_⟩
    intro step
    simp [boundedInformationAndNewQuestionsWithoutSuperposition]
  constructor
  · intro step
    simp [boundedInformationAndNewQuestionsWithoutSuperposition]
  norm_num [ReducedInformationPostulateReadout.HasSuperpositionPostulate,
    ReducedInformationPostulateReadout.HasFormalismReconstruction,
    boundedInformationAndNewQuestionsWithoutSuperposition]

inductive ObserverKind where
  | apparatus
  | consciousAgent
deriving DecidableEq

structure ReducedPhysicalObserverReadout where
  kind : ObserverKind
  measurementInteractionCount : Nat
  correlatedRecordCount : Nat

def ReducedPhysicalObserverReadout.HasPhysicalObserverRole
    (readout : ReducedPhysicalObserverReadout) : Prop :=
  0 < readout.measurementInteractionCount ∧
    0 < readout.correlatedRecordCount

def ReducedPhysicalObserverReadout.IsConsciousObserver
    (readout : ReducedPhysicalObserverReadout) : Prop :=
  readout.kind = .consciousAgent

def recordingApparatusObserver : ReducedPhysicalObserverReadout where
  kind := .apparatus
  measurementInteractionCount := 1
  correlatedRecordCount := 2

theorem a_physical_observer_need_not_be_conscious :
    recordingApparatusObserver.HasPhysicalObserverRole ∧
      ¬recordingApparatusObserver.IsConsciousObserver := by
  constructor
  · norm_num [ReducedPhysicalObserverReadout.HasPhysicalObserverRole,
      recordingApparatusObserver]
  · simp [ReducedPhysicalObserverReadout.IsConsciousObserver,
      recordingApparatusObserver]

end Countermodels

end RelationalFramework

end PhysicsLogic.Papers.Rovelli1996
