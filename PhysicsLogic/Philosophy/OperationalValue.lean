import PhysicsLogic.Philosophy.MathematicsAndNature
import PhysicsLogic.Philosophy.Observability

/-!
# Operationally Grounded Physical Values

An available and performed measurement does not by itself identify the
mathematical state used in a value calculation. Conversely, a faithful
mathematical value representation need not have been produced by an actual
measurement. This module retains the missing record relation and combines the
two routes without identifying either one with physical truth.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.OperationalValue

open PhysicsLogic.Philosophy.MathematicsAndNature
open PhysicsLogic.Philosophy.Observability

universe uSystem uPhysicalState uMathematicalState uPhysicalQuantity
  uMathematicalQuantity uPhysicalValue uMathematicalValue uProcedure
  uApparatus uAgent uRegime

structure OperationalValueContext
    (System : Type uSystem)
    (PhysicalState : Type uPhysicalState)
    (MathematicalState : Type uMathematicalState)
    (PhysicalQuantity : Type uPhysicalQuantity)
    (MathematicalQuantity : Type uMathematicalQuantity)
    (PhysicalValue : Type uPhysicalValue)
    (MathematicalValue : Type uMathematicalValue)
    (Procedure : Type uProcedure)
    (Apparatus : Type uApparatus)
    (Agent : Type uAgent)
    (Regime : Type uRegime) where
  quantityRepresentation :
    QuantityRepresentationContext
      System PhysicalState MathematicalState PhysicalQuantity
        MathematicalQuantity PhysicalValue MathematicalValue Regime
  measurementAccess :
    OperationalAccessContext
      System PhysicalQuantity Procedure Apparatus Agent Regime
  measurementPerformance :
    MeasurementPerformanceContext
      System PhysicalQuantity Procedure Agent Regime
  procedureRecordsMathematicalStateAt :
    Procedure -> MathematicalState -> System -> Regime -> Prop

variable
  {System : Type uSystem}
  {PhysicalState : Type uPhysicalState}
  {MathematicalState : Type uMathematicalState}
  {PhysicalQuantity : Type uPhysicalQuantity}
  {MathematicalQuantity : Type uMathematicalQuantity}
  {PhysicalValue : Type uPhysicalValue}
  {MathematicalValue : Type uMathematicalValue}
  {Procedure : Type uProcedure}
  {Apparatus : Type uApparatus}
  {Agent : Type uAgent}
  {Regime : Type uRegime}

/--
An actual accessible procedure produced the mathematical state used in the
represented value assignment. No physical-value conclusion occurs here.
-/
def OperationalValueContext.RecordedMeasurementAssignmentAt
    (context :
      OperationalValueContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Procedure
            Apparatus Agent Regime)
    (agent : Agent)
    (mathematicalState : MathematicalState)
    (physicalState : PhysicalState)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (mathematicalValue : MathematicalValue)
    (physicalValue : PhysicalValue)
    (system : System) (regime : Regime) : Prop :=
  exists procedure apparatus,
    context.measurementAccess.procedureMeasures
        procedure physicalQuantity system regime /\
      context.measurementAccess.apparatusImplements
          apparatus procedure regime /\
        context.measurementAccess.accessibleTo agent apparatus regime /\
          context.measurementPerformance.procedureMeasures
              procedure physicalQuantity system regime /\
            context.measurementPerformance.procedurePerformedBy
                agent procedure system regime /\
              context.procedureRecordsMathematicalStateAt
                  procedure mathematicalState system regime /\
                context.quantityRepresentation.AssignedRepresentedValueAt
                  mathematicalState physicalState mathematicalQuantity
                    physicalQuantity mathematicalValue physicalValue system
                      regime

/--
An operationally established value combines the recorded measurement
assignment with its physical-value conclusion. Faithfulness is one sufficient
way to justify that conclusion; performance alone supplies neither it nor
universal soundness of the interpretation.
-/
def OperationalValueContext.OperationallyEstablishedValueAt
    (context :
      OperationalValueContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Procedure
            Apparatus Agent Regime)
    (agent : Agent)
    (mathematicalState : MathematicalState)
    (physicalState : PhysicalState)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (mathematicalValue : MathematicalValue)
    (physicalValue : PhysicalValue)
    (system : System) (regime : Regime) : Prop :=
  context.RecordedMeasurementAssignmentAt
      agent mathematicalState physicalState mathematicalQuantity
        physicalQuantity mathematicalValue physicalValue system regime /\
    context.quantityRepresentation.physicallyHasValueAt
      physicalQuantity physicalState system physicalValue regime

theorem recorded_measurement_contains_assigned_representation
    (context : OperationalValueContext
      System PhysicalState MathematicalState PhysicalQuantity
        MathematicalQuantity PhysicalValue MathematicalValue Procedure Apparatus Agent Regime)
    (agent : Agent) (mathematicalState : MathematicalState) (physicalState : PhysicalState)
    (mathematicalQuantity : MathematicalQuantity) (physicalQuantity : PhysicalQuantity)
    (mathematicalValue : MathematicalValue) (physicalValue : PhysicalValue)
    (system : System) (regime : Regime)
    (recorded : context.RecordedMeasurementAssignmentAt agent mathematicalState physicalState
      mathematicalQuantity physicalQuantity mathematicalValue physicalValue system regime) :
    context.quantityRepresentation.AssignedRepresentedValueAt mathematicalState physicalState
      mathematicalQuantity physicalQuantity mathematicalValue physicalValue system regime := by
  rcases recorded with ⟨_, _, _, _, _, _, _, _, assigned⟩
  exact assigned

theorem faithful_recorded_measurement_establishes_operational_value
    (context :
      OperationalValueContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Procedure
            Apparatus Agent Regime)
    (agent : Agent)
    (mathematicalState : MathematicalState)
    (physicalState : PhysicalState)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (mathematicalValue : MathematicalValue)
    (physicalValue : PhysicalValue)
    (system : System) (regime : Regime)
    (recorded :
      context.RecordedMeasurementAssignmentAt
        agent mathematicalState physicalState mathematicalQuantity
          physicalQuantity mathematicalValue physicalValue system regime)
    (faithful :
      context.quantityRepresentation.FaithfullyRepresentsAt
        mathematicalQuantity physicalQuantity system regime) :
    context.OperationallyEstablishedValueAt
      agent mathematicalState physicalState mathematicalQuantity
        physicalQuantity mathematicalValue physicalValue system regime := by
  have assignment := recorded_measurement_contains_assigned_representation
    context agent mathematicalState physicalState mathematicalQuantity physicalQuantity
      mathematicalValue physicalValue system regime recorded
  have established :=
    faithful_assignment_establishes_physical_quantity_value
      context.quantityRepresentation mathematicalState physicalState
        mathematicalQuantity physicalQuantity mathematicalValue physicalValue
          system regime assignment.1 assignment.2.1 assignment.2.2 faithful
  exact ⟨recorded, established.2⟩

theorem operational_value_contains_accessible_performed_measurement
    (context :
      OperationalValueContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Procedure
            Apparatus Agent Regime)
    (agent : Agent)
    (mathematicalState : MathematicalState)
    (physicalState : PhysicalState)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (mathematicalValue : MathematicalValue)
    (physicalValue : PhysicalValue)
    (system : System) (regime : Regime)
    (established :
      context.OperationallyEstablishedValueAt
        agent mathematicalState physicalState mathematicalQuantity
          physicalQuantity mathematicalValue physicalValue system regime) :
    context.measurementAccess.OperationallyAccessible
        agent physicalQuantity system regime /\
      context.measurementPerformance.MeasurementPerformedAt
        agent physicalQuantity system regime := by
  rcases established.1 with
    ⟨procedure, apparatus, accessMeasures, implements, accessible,
      performanceMeasures, performed, records, assignment⟩
  exact
    ⟨⟨procedure, apparatus, accessMeasures, implements, accessible⟩,
      ⟨procedure, performanceMeasures, performed⟩⟩

theorem operational_value_contains_established_representation
    (context :
      OperationalValueContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Procedure
            Apparatus Agent Regime)
    (agent : Agent)
    (mathematicalState : MathematicalState)
    (physicalState : PhysicalState)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (mathematicalValue : MathematicalValue)
    (physicalValue : PhysicalValue)
    (system : System) (regime : Regime)
    (established :
      context.OperationallyEstablishedValueAt
        agent mathematicalState physicalState mathematicalQuantity
          physicalQuantity mathematicalValue physicalValue system regime) :
    context.quantityRepresentation.EstablishedRepresentedValueAt
      mathematicalState physicalState mathematicalQuantity physicalQuantity
        mathematicalValue physicalValue system regime :=
  ⟨recorded_measurement_contains_assigned_representation context agent mathematicalState
    physicalState mathematicalQuantity physicalQuantity mathematicalValue physicalValue
      system regime established.1, established.2⟩

/-- Removing the duplicate assignment preserves the previous full contract. -/
theorem operational_value_iff_recorded_and_established_representation
    (context : OperationalValueContext
      System PhysicalState MathematicalState PhysicalQuantity
        MathematicalQuantity PhysicalValue MathematicalValue Procedure Apparatus Agent Regime)
    (agent : Agent) (mathematicalState : MathematicalState) (physicalState : PhysicalState)
    (mathematicalQuantity : MathematicalQuantity) (physicalQuantity : PhysicalQuantity)
    (mathematicalValue : MathematicalValue) (physicalValue : PhysicalValue)
    (system : System) (regime : Regime) :
    context.OperationallyEstablishedValueAt agent mathematicalState physicalState
        mathematicalQuantity physicalQuantity mathematicalValue physicalValue system regime ↔
      context.RecordedMeasurementAssignmentAt agent mathematicalState physicalState
        mathematicalQuantity physicalQuantity mathematicalValue physicalValue system regime ∧
      context.quantityRepresentation.EstablishedRepresentedValueAt mathematicalState physicalState
        mathematicalQuantity physicalQuantity mathematicalValue physicalValue system regime := by
  constructor
  · intro established
    exact ⟨established.1, operational_value_contains_established_representation context agent
      mathematicalState physicalState mathematicalQuantity physicalQuantity mathematicalValue
        physicalValue system regime established⟩
  · rintro ⟨recorded, established⟩
    exact ⟨recorded, established.2⟩

/-- The entire operational contract, without hidden assignment predicates.
These relations must themselves describe the intended experiment. -/
theorem operational_value_iff_explicit_record_assignment_and_physical_value
    (context : OperationalValueContext
      System PhysicalState MathematicalState PhysicalQuantity
        MathematicalQuantity PhysicalValue MathematicalValue Procedure Apparatus Agent Regime)
    (agent : Agent) (mathematicalState : MathematicalState) (physicalState : PhysicalState)
    (mathematicalQuantity : MathematicalQuantity) (physicalQuantity : PhysicalQuantity)
    (mathematicalValue : MathematicalValue) (physicalValue : PhysicalValue)
    (system : System) (regime : Regime) :
    context.OperationallyEstablishedValueAt agent mathematicalState physicalState
        mathematicalQuantity physicalQuantity mathematicalValue physicalValue system regime ↔
      ∃ procedure apparatus,
        context.measurementAccess.procedureMeasures procedure physicalQuantity system regime ∧
        context.measurementAccess.apparatusImplements apparatus procedure regime ∧
        context.measurementAccess.accessibleTo agent apparatus regime ∧
        context.measurementPerformance.procedureMeasures procedure physicalQuantity system regime ∧
        context.measurementPerformance.procedurePerformedBy agent procedure system regime ∧
        context.procedureRecordsMathematicalStateAt procedure mathematicalState system regime ∧
        context.quantityRepresentation.mathematicalStateAdmissibleAt mathematicalState regime ∧
        context.quantityRepresentation.mathematicalQuantityAdmissibleAt mathematicalQuantity regime ∧
        context.quantityRepresentation.representsStateAt mathematicalState physicalState system regime ∧
        context.quantityRepresentation.representsQuantityAt mathematicalQuantity physicalQuantity system regime ∧
        context.quantityRepresentation.assignsValueAt mathematicalQuantity mathematicalState mathematicalValue regime ∧
        context.quantityRepresentation.representsValueAt mathematicalValue physicalValue mathematicalQuantity physicalQuantity regime ∧
        context.quantityRepresentation.physicallyHasValueAt physicalQuantity physicalState system physicalValue regime := by
  constructor
  · rintro ⟨⟨procedure, apparatus, access, implements, accessible, measures, performed, record,
      ⟨state, quantity, stateRep, quantityRep⟩, assignment, valueRep⟩, physical⟩
    exact ⟨procedure, apparatus, access, implements, accessible, measures, performed, record,
      state, quantity, stateRep, quantityRep, assignment, valueRep, physical⟩
  · rintro ⟨procedure, apparatus, access, implements, accessible, measures, performed, record,
      state, quantity, stateRep, quantityRep, assignment, valueRep, physical⟩
    exact ⟨⟨procedure, apparatus, access, implements, accessible, measures, performed, record,
      ⟨state, quantity, stateRep, quantityRep⟩, assignment, valueRep⟩, physical⟩

namespace Countermodels

inductive MeasurementSystem where
  | sample
  | calibrationStandard
deriving DecidableEq

inductive MeasurementPhysicalState where
  | preparedSample
  | preparedStandard
deriving DecidableEq

inductive MeasurementMathematicalState where
  | spectroscopyState
  | radiometryState
deriving DecidableEq

inductive MeasurementPhysicalQuantity where
  | resonanceFrequency
  | backgroundTemperature
deriving DecidableEq

inductive MeasurementMathematicalQuantity where
  | frequencyCoordinate
  | temperatureCoordinate
deriving DecidableEq

inductive MeasurementPhysicalValue where
  | resonanceValue
  | backgroundValue
  | spuriousValue
deriving DecidableEq

inductive MeasurementMathematicalValue where
  | frequencyReading
  | temperatureReading
deriving DecidableEq

inductive MeasurementProcedure where
  | spectroscopicScan
  | radiometricScan
deriving DecidableEq

inductive MeasurementApparatus where
  | spectrometer
  | radiometer
deriving DecidableEq

inductive MeasurementAgent where
  | spectroscopist
  | radiometrist
deriving DecidableEq

inductive MeasurementRegime where
  | selected
  | control
deriving DecidableEq

def faithfulQuantityRepresentation :
    QuantityRepresentationContext
      MeasurementSystem MeasurementPhysicalState MeasurementMathematicalState
        MeasurementPhysicalQuantity MeasurementMathematicalQuantity
          MeasurementPhysicalValue MeasurementMathematicalValue
            MeasurementRegime where
  physicallyHasValueAt := fun quantity state system value regime =>
    (quantity = .resonanceFrequency /\ state = .preparedSample /\
      system = .sample /\ value = .resonanceValue /\
        regime = .selected) \/
      (quantity = .backgroundTemperature /\ state = .preparedStandard /\
        system = .calibrationStandard /\ value = .backgroundValue /\
          regime = .control)
  mathematicalStateAdmissibleAt := fun state regime =>
    (state = .spectroscopyState /\ regime = .selected) \/
      (state = .radiometryState /\ regime = .control)
  mathematicalQuantityAdmissibleAt := fun quantity regime =>
    (quantity = .frequencyCoordinate /\ regime = .selected) \/
      (quantity = .temperatureCoordinate /\ regime = .control)
  representsStateAt := fun mathematical physical system regime =>
    (mathematical = .spectroscopyState /\ physical = .preparedSample /\
      system = .sample /\ regime = .selected) \/
      (mathematical = .radiometryState /\ physical = .preparedStandard /\
        system = .calibrationStandard /\ regime = .control)
  representsQuantityAt := fun mathematical physical system regime =>
    (mathematical = .frequencyCoordinate /\
      physical = .resonanceFrequency /\ system = .sample /\
        regime = .selected) \/
      (mathematical = .temperatureCoordinate /\
        physical = .backgroundTemperature /\
          system = .calibrationStandard /\ regime = .control)
  assignsValueAt := fun quantity state value regime =>
    (quantity = .frequencyCoordinate /\ state = .spectroscopyState /\
      value = .frequencyReading /\ regime = .selected) \/
      (quantity = .temperatureCoordinate /\ state = .radiometryState /\
        value = .temperatureReading /\ regime = .control)
  representsValueAt := fun mathematical physical quantity observable regime =>
    (mathematical = .frequencyReading /\ physical = .resonanceValue /\
      quantity = .frequencyCoordinate /\
        observable = .resonanceFrequency /\ regime = .selected) \/
      (mathematical = .temperatureReading /\ physical = .backgroundValue /\
        quantity = .temperatureCoordinate /\
          observable = .backgroundTemperature /\ regime = .control)

def availableMeasurementAccess :
    OperationalAccessContext
      MeasurementSystem MeasurementPhysicalQuantity MeasurementProcedure
        MeasurementApparatus MeasurementAgent MeasurementRegime where
  procedureMeasures := fun procedure quantity system regime =>
    (procedure = .spectroscopicScan /\ quantity = .resonanceFrequency /\
      system = .sample /\ regime = .selected) \/
      (procedure = .radiometricScan /\ quantity = .backgroundTemperature /\
        system = .calibrationStandard /\ regime = .control)
  apparatusImplements := fun apparatus procedure regime =>
    (apparatus = .spectrometer /\ procedure = .spectroscopicScan /\
      regime = .selected) \/
      (apparatus = .radiometer /\ procedure = .radiometricScan /\
        regime = .control)
  accessibleTo := fun agent apparatus regime =>
    (agent = .spectroscopist /\ apparatus = .spectrometer /\
      regime = .selected) \/
      (agent = .radiometrist /\ apparatus = .radiometer /\
        regime = .control)

def selectedAndControlMeasurementPerformance :
    MeasurementPerformanceContext
      MeasurementSystem MeasurementPhysicalQuantity MeasurementProcedure
        MeasurementAgent MeasurementRegime where
  procedureMeasures :=
    availableMeasurementAccess.procedureMeasures
  procedurePerformedBy := fun agent procedure system regime =>
    (agent = .spectroscopist /\ procedure = .spectroscopicScan /\
      system = .sample /\ regime = .selected) \/
      (agent = .radiometrist /\ procedure = .radiometricScan /\
        system = .calibrationStandard /\ regime = .control)

def recordedMathematicalState
    (procedure : MeasurementProcedure)
    (state : MeasurementMathematicalState)
    (system : MeasurementSystem)
    (regime : MeasurementRegime) : Prop :=
  (procedure = .spectroscopicScan /\ state = .spectroscopyState /\
    system = .sample /\ regime = .selected) \/
    (procedure = .radiometricScan /\ state = .radiometryState /\
      system = .calibrationStandard /\ regime = .control)

def faithfulButUnperformed :
    OperationalValueContext
      MeasurementSystem MeasurementPhysicalState MeasurementMathematicalState
        MeasurementPhysicalQuantity MeasurementMathematicalQuantity
          MeasurementPhysicalValue MeasurementMathematicalValue
            MeasurementProcedure MeasurementApparatus MeasurementAgent
              MeasurementRegime where
  quantityRepresentation := faithfulQuantityRepresentation
  measurementAccess := availableMeasurementAccess
  measurementPerformance :=
    { procedureMeasures := availableMeasurementAccess.procedureMeasures
      procedurePerformedBy := fun agent procedure system regime =>
        agent = .radiometrist /\ procedure = .radiometricScan /\
          system = .calibrationStandard /\ regime = .control }
  procedureRecordsMathematicalStateAt := recordedMathematicalState

theorem measurement_representation_distinguishes_quantities_states_and_values :
    faithfulButUnperformed.quantityRepresentation.physicallyHasValueAt
        .resonanceFrequency .preparedSample .sample .resonanceValue
          .selected /\
      Not (faithfulButUnperformed.quantityRepresentation.physicallyHasValueAt
        .resonanceFrequency .preparedSample .sample .spuriousValue
          .selected) /\
      faithfulButUnperformed.quantityRepresentation.physicallyHasValueAt
        .backgroundTemperature .preparedStandard .calibrationStandard
          .backgroundValue .control /\
      faithfulButUnperformed.measurementAccess.procedureMeasures
        .spectroscopicScan .resonanceFrequency .sample .selected /\
      Not (faithfulButUnperformed.measurementAccess.procedureMeasures
        .spectroscopicScan .backgroundTemperature .sample .selected) /\
      faithfulButUnperformed.procedureRecordsMathematicalStateAt
        .radiometricScan .radiometryState .calibrationStandard .control := by
  simp [faithfulButUnperformed, faithfulQuantityRepresentation,
    availableMeasurementAccess, recordedMathematicalState]

theorem selected_quantity_representation_is_physically_faithful :
    faithfulButUnperformed.quantityRepresentation.FaithfullyRepresentsAt
      .frequencyCoordinate .resonanceFrequency .sample .selected := by
  simp [QuantityRepresentationContext.FaithfullyRepresentsAt,
    QuantityRepresentationContext.ValueBearingRepresentationAt,
    QuantityRepresentationContext.AssignmentSoundAt,
    QuantityRepresentationContext.AssignedRepresentedValueAt,
    QuantityRepresentationContext.RepresentationalSetupAt,
    faithfulButUnperformed, faithfulQuantityRepresentation]
  intro _mathematicalState _physicalState _mathematicalValue _physicalValue
    _selectedMathematicalState selectedPhysicalState
    _repeatedMathematicalState _selectedMathematicalValue selectedPhysicalValue
  exact ⟨selectedPhysicalState, selectedPhysicalValue⟩

theorem unperformed_selected_measurement_preserves_an_established_control :
    faithfulButUnperformed.measurementAccess.OperationallyAccessible
        .spectroscopist .resonanceFrequency .sample .selected /\
      Not (faithfulButUnperformed.measurementPerformance.MeasurementPerformedAt
        .spectroscopist .resonanceFrequency .sample .selected) /\
      faithfulButUnperformed.OperationallyEstablishedValueAt
        .radiometrist .radiometryState .preparedStandard
          .temperatureCoordinate .backgroundTemperature
            .temperatureReading .backgroundValue .calibrationStandard
              .control := by
  simp [OperationalAccessContext.OperationallyAccessible,
    MeasurementPerformanceContext.MeasurementPerformedAt,
    OperationalValueContext.OperationallyEstablishedValueAt,
    OperationalValueContext.RecordedMeasurementAssignmentAt,
    QuantityRepresentationContext.EstablishedRepresentedValueAt,
    QuantityRepresentationContext.AssignedRepresentedValueAt,
    QuantityRepresentationContext.RepresentationalSetupAt,
    faithfulButUnperformed, faithfulQuantityRepresentation,
    availableMeasurementAccess, recordedMathematicalState]

theorem faithful_representation_without_performance_is_not_operational_value :
    faithfulButUnperformed.quantityRepresentation.FaithfullyRepresentsAt
        .frequencyCoordinate .resonanceFrequency .sample .selected /\
      Not (faithfulButUnperformed.RecordedMeasurementAssignmentAt
        .spectroscopist .spectroscopyState .preparedSample
          .frequencyCoordinate .resonanceFrequency .frequencyReading
            .resonanceValue .sample .selected) /\
        Not (faithfulButUnperformed.OperationallyEstablishedValueAt
          .spectroscopist .spectroscopyState .preparedSample
            .frequencyCoordinate .resonanceFrequency .frequencyReading
              .resonanceValue .sample .selected) := by
  have notRecorded :
      Not (faithfulButUnperformed.RecordedMeasurementAssignmentAt
        .spectroscopist .spectroscopyState .preparedSample
          .frequencyCoordinate .resonanceFrequency .frequencyReading
            .resonanceValue .sample .selected) := by
    intro recorded
    rcases recorded with
      ⟨_procedure, _apparatus, _accessMeasures, _implements, _accessible,
        _performanceMeasures, performed, _records, _assignment⟩
    exact MeasurementAgent.noConfusion performed.1
  exact
    ⟨selected_quantity_representation_is_physically_faithful,
      notRecorded, fun established => notRecorded established.1⟩

def performedButUnrecorded :
    OperationalValueContext
      MeasurementSystem MeasurementPhysicalState MeasurementMathematicalState
        MeasurementPhysicalQuantity MeasurementMathematicalQuantity
          MeasurementPhysicalValue MeasurementMathematicalValue
            MeasurementProcedure MeasurementApparatus MeasurementAgent
              MeasurementRegime where
  quantityRepresentation := faithfulButUnperformed.quantityRepresentation
  measurementAccess := availableMeasurementAccess
  measurementPerformance := selectedAndControlMeasurementPerformance
  procedureRecordsMathematicalStateAt := fun procedure state system regime =>
    procedure = .radiometricScan /\ state = .radiometryState /\
      system = .calibrationStandard /\ regime = .control

theorem performed_selected_measurement_preserves_a_recorded_control :
    performedButUnrecorded.measurementPerformance.MeasurementPerformedAt
        .spectroscopist .resonanceFrequency .sample .selected /\
      Not (performedButUnrecorded.procedureRecordsMathematicalStateAt
        .spectroscopicScan .spectroscopyState .sample .selected) /\
      performedButUnrecorded.OperationallyEstablishedValueAt
        .radiometrist .radiometryState .preparedStandard
          .temperatureCoordinate .backgroundTemperature
            .temperatureReading .backgroundValue .calibrationStandard
              .control := by
  simp [MeasurementPerformanceContext.MeasurementPerformedAt,
    OperationalValueContext.OperationallyEstablishedValueAt,
    OperationalValueContext.RecordedMeasurementAssignmentAt,
    QuantityRepresentationContext.EstablishedRepresentedValueAt,
    QuantityRepresentationContext.AssignedRepresentedValueAt,
    QuantityRepresentationContext.RepresentationalSetupAt,
    performedButUnrecorded, faithfulButUnperformed,
    faithfulQuantityRepresentation, availableMeasurementAccess,
    selectedAndControlMeasurementPerformance]

theorem performed_measurement_without_record_link_is_not_operational_value :
    performedButUnrecorded.measurementAccess.OperationallyAccessible
        .spectroscopist .resonanceFrequency .sample .selected /\
      performedButUnrecorded.measurementPerformance.MeasurementPerformedAt
          .spectroscopist .resonanceFrequency .sample .selected /\
        performedButUnrecorded.quantityRepresentation.FaithfullyRepresentsAt
            .frequencyCoordinate .resonanceFrequency .sample .selected /\
          Not (performedButUnrecorded.RecordedMeasurementAssignmentAt
            .spectroscopist .spectroscopyState .preparedSample
              .frequencyCoordinate .resonanceFrequency .frequencyReading
                .resonanceValue .sample .selected) /\
            Not (performedButUnrecorded.OperationallyEstablishedValueAt
              .spectroscopist .spectroscopyState .preparedSample
                .frequencyCoordinate .resonanceFrequency .frequencyReading
                  .resonanceValue .sample .selected) := by
  have notRecorded :
      Not (performedButUnrecorded.RecordedMeasurementAssignmentAt
        .spectroscopist .spectroscopyState .preparedSample
          .frequencyCoordinate .resonanceFrequency .frequencyReading
            .resonanceValue .sample .selected) := by
    intro recorded
    rcases recorded with
      ⟨_procedure, _apparatus, _accessMeasures, _implements, _accessible,
        _performanceMeasures, _performed, records, _assignment⟩
    exact MeasurementMathematicalState.noConfusion records.2.1
  have accessible :
      performedButUnrecorded.measurementAccess.OperationallyAccessible
        .spectroscopist .resonanceFrequency .sample .selected := by
    simpa [performedButUnrecorded] using
      unperformed_selected_measurement_preserves_an_established_control.1
  exact
    ⟨accessible,
      performed_selected_measurement_preserves_a_recorded_control.1,
      faithful_representation_without_performance_is_not_operational_value.1,
      notRecorded, fun established => notRecorded established.1⟩

def recordedButUnfaithful :
    OperationalValueContext
      MeasurementSystem MeasurementPhysicalState MeasurementMathematicalState
        MeasurementPhysicalQuantity MeasurementMathematicalQuantity
          MeasurementPhysicalValue MeasurementMathematicalValue
            MeasurementProcedure MeasurementApparatus MeasurementAgent
              MeasurementRegime where
  quantityRepresentation :=
    { faithfulQuantityRepresentation with
      physicallyHasValueAt := fun quantity state system value regime =>
        quantity = .backgroundTemperature /\ state = .preparedStandard /\
          system = .calibrationStandard /\ value = .backgroundValue /\
            regime = .control }
  measurementAccess := availableMeasurementAccess
  measurementPerformance := selectedAndControlMeasurementPerformance
  procedureRecordsMathematicalStateAt := recordedMathematicalState

theorem recorded_selected_assignment_preserves_a_physical_control_value :
    recordedButUnfaithful.quantityRepresentation.AssignedRepresentedValueAt
        .spectroscopyState .preparedSample .frequencyCoordinate
          .resonanceFrequency .frequencyReading .resonanceValue
            .sample .selected /\
      Not (recordedButUnfaithful.quantityRepresentation.physicallyHasValueAt
        .resonanceFrequency .preparedSample .sample .resonanceValue
          .selected) /\
      recordedButUnfaithful.quantityRepresentation.physicallyHasValueAt
        .backgroundTemperature .preparedStandard .calibrationStandard
          .backgroundValue .control /\
      recordedButUnfaithful.OperationallyEstablishedValueAt
        .radiometrist .radiometryState .preparedStandard
          .temperatureCoordinate .backgroundTemperature
            .temperatureReading .backgroundValue .calibrationStandard
              .control := by
  simp [OperationalValueContext.OperationallyEstablishedValueAt,
    OperationalValueContext.RecordedMeasurementAssignmentAt,
    QuantityRepresentationContext.EstablishedRepresentedValueAt,
    QuantityRepresentationContext.AssignedRepresentedValueAt,
    QuantityRepresentationContext.RepresentationalSetupAt,
    recordedButUnfaithful, faithfulQuantityRepresentation,
    availableMeasurementAccess, selectedAndControlMeasurementPerformance,
    recordedMathematicalState]

theorem recorded_assignment_without_faithfulness_does_not_establish_value :
    recordedButUnfaithful.RecordedMeasurementAssignmentAt
        .spectroscopist .spectroscopyState .preparedSample
          .frequencyCoordinate .resonanceFrequency .frequencyReading
            .resonanceValue .sample .selected /\
      recordedButUnfaithful.quantityRepresentation.UnfaithfullyRepresentsAt
        .frequencyCoordinate .resonanceFrequency .sample .selected /\
      Not (recordedButUnfaithful.OperationallyEstablishedValueAt
        .spectroscopist .spectroscopyState .preparedSample
          .frequencyCoordinate .resonanceFrequency .frequencyReading
            .resonanceValue .sample .selected) := by
  have assignment :
      recordedButUnfaithful.quantityRepresentation.AssignedRepresentedValueAt
        .spectroscopyState .preparedSample .frequencyCoordinate
          .resonanceFrequency .frequencyReading .resonanceValue
            .sample .selected :=
    recorded_selected_assignment_preserves_a_physical_control_value.1
  have recorded :
      recordedButUnfaithful.RecordedMeasurementAssignmentAt
        .spectroscopist .spectroscopyState .preparedSample
          .frequencyCoordinate .resonanceFrequency .frequencyReading
            .resonanceValue .sample .selected := by
    refine ⟨.spectroscopicScan, .spectrometer, ?_, ?_, ?_, ?_, ?_, ?_,
      assignment⟩
    all_goals
      simp [recordedButUnfaithful, faithfulQuantityRepresentation,
        availableMeasurementAccess, selectedAndControlMeasurementPerformance,
        recordedMathematicalState]
  have unfaithful :
      recordedButUnfaithful.quantityRepresentation.UnfaithfullyRepresentsAt
        .frequencyCoordinate .resonanceFrequency .sample .selected :=
    ⟨.spectroscopyState, .preparedSample, .frequencyReading, .resonanceValue,
      assignment,
      recorded_selected_assignment_preserves_a_physical_control_value.2.1⟩
  refine ⟨recorded, unfaithful, ?_⟩
  intro established
  exact
    recorded_selected_assignment_preserves_a_physical_control_value.2.1
      established.2

end Countermodels

end PhysicsLogic.Philosophy.OperationalValue
