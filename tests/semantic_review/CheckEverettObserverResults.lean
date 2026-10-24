import PhysicsLogic.Papers.Everett1957

open PhysicsLogic.Papers.Everett1957
open PhysicsLogic.Philosophy.Observer

variable {T : EverettTypes}

example (framework : RelativeStateFramework T) :
    PhysicalObserverRoleContext T.System Unit := framework.observerRoleContext

example (framework : RelativeStateFramework T) :
    framework.observerRoleContext.physicalSystemAt = (fun system _ => framework.physicalSystem system) := rfl

example (framework : RelativeStateFramework T) :
    framework.observerRoleContext.observerSystemAt = (fun system _ => framework.observerSystemPredicate system) := rfl

example : forall (framework : RelativeStateFramework T) (observer : T.System),
    framework.observerRoleContext.PhysicalObserverAt observer () <->
      framework.observerSystemPredicate observer /\ framework.physicalSystem observer :=
  RelativeStateFramework.physical_observer_role_iff_declared_role_and_physical_system

example : forall (framework : RelativeStateFramework T),
    framework.ExternalObservationProblemSetup ->
      framework.observerRoleContext.PhysicalObserverAt framework.observerSystem () :=
  RelativeStateFramework.closed_system_setup_realizes_physical_observer_role

example : forall (framework : RelativeStateFramework T),
    framework.ExternalObservationProblemSetup -> framework.GoodMeasurementSetup ->
      framework.LinearMeasurementCalculation -> framework.RelativeRecordInterpretation ->
        framework.FirstCoherentRecordRealizationInputs ->
        framework.toOperationalObserverContext.OperationalObserverOfAt
          framework.observerSystem framework.objectSystem framework.measurementInteraction
            framework.firstRecord framework.measurementRegime :=
  RelativeStateFramework.correlated_memory_record_realizes_operational_observer_role

example : forall (framework : RelativeStateFramework T)
    (observer target : T.System) (interaction : T.Interaction) (record : T.Record) (regime : T.Regime),
    framework.toOperationalObserverContext.OperationalObserverOfAt observer target interaction record regime ->
      exists outcome : Bool,
        record = (if outcome then framework.secondRecord else framework.firstRecord) /\
          framework.recordProcess.toCorrelationAccessContext.RecordDeterminesValueAt
            false (Sum.inr outcome) outcome :=
  RelativeStateFramework.operational_observer_exposes_a_supported_pointer_record

example : forall (framework : RelativeStateFramework T)
    (observer target : T.System) (interaction : T.Interaction) (record : T.Record) (regime : T.Regime),
    let changed := { framework with recordMeasurementMapAt := fun _ => 0 }
    Not (changed.toOperationalObserverContext.OperationalObserverOfAt observer target interaction record regime) :=
  RelativeStateFramework.zero_output_measurement_cannot_realize_an_operational_observer

example : forall (framework : RelativeStateFramework T),
    framework.recordProcess.MeasurementCalibration ->
    forall (observer target : T.System) (interaction : T.Interaction) (record : T.Record) (regime : T.Regime),
      let changed := { framework with objectAmplitudesAt := fun _ _ => 0 }
      changed.recordProcess.MeasurementCalibration /\
        Not (changed.toOperationalObserverContext.OperationalObserverOfAt observer target interaction record regime) :=
  RelativeStateFramework.zero_input_preserves_calibration_but_cannot_realize_a_record

example : forall (framework : RelativeStateFramework T),
    framework.ExternalObservationProblemSetup -> framework.FirstCoherentRecordRealizationInputs ->
      framework.relativeMeasurementModel.OperationalObserverBridgeAt
        framework.toOperationalObserverContext framework.observerSystem framework.objectSystem
          framework.firstEigenstate framework.firstObserverState framework.firstRecord framework.firstBranch :=
  RelativeStateFramework.first_shared_relative_record_realizes_operational_observer_bridge

example : forall (framework : RelativeStateFramework T),
    framework.ExternalObservationProblemSetup -> framework.GoodMeasurementSetup ->
      framework.LinearMeasurementCalculation -> framework.RelativeRecordInterpretation ->
        framework.FirstCoherentRecordRealizationInputs ->
        framework.toOperationalObserverContext.OperationalObserverOfAt
          framework.observerSystem framework.objectSystem framework.measurementInteraction
            framework.firstRecord framework.measurementRegime :=
  RelativeStateFramework.shared_relative_measurement_realizes_operational_observer_role

#print axioms RelativeStateFramework.physical_observer_role_iff_declared_role_and_physical_system
#print axioms RelativeStateFramework.correlated_memory_record_realizes_operational_observer_role
#print axioms RelativeStateFramework.operational_observer_exposes_a_supported_pointer_record
#print axioms RelativeStateFramework.zero_output_measurement_cannot_realize_an_operational_observer
