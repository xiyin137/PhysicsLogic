import PhysicsLogic.Papers.Rovelli1996

open PhysicsLogic.Papers.Rovelli1996
open PhysicsLogic.Framework

variable {T : RovelliTypes}

example : forall (framework : RelationalFramework T),
    framework.ThirdPersonMeasurementSetup -> framework.ThirdPersonLinearCalculation ->
      framework.RelativeRecordInterpretation -> framework.ObserverRelativeDescriptionSetup ->
        framework.recordProcess.MeasurementCalibration ->
        framework.measuredRecordCoefficientsAt framework.secondObserver framework.correlatedState =
          framework.recordProcess.measuredState ->
        framework.recordProcess.inputAmplitude false ≠ 0 ->
        framework.toOperationalObserverContext.OperationalObserverOfAt
          framework.firstObserver framework.targetSystem framework.measurementInteraction
            framework.firstRecord framework.measurementRegime :=
  RelationalFramework.physical_correlation_realizes_operational_observer_role

example : forall (framework : RelationalFramework T),
    framework.ObserverRelativeDescriptionSetup -> framework.recordProcess.MeasurementCalibration ->
      framework.measuredRecordCoefficientsAt framework.secondObserver framework.correlatedState =
        framework.recordProcess.measuredState ->
      framework.recordProcess.inputAmplitude false ≠ 0 ->
      framework.relativeMeasurementModel.OperationalObserverBridgeAt
        framework.toOperationalObserverContext framework.firstObserver framework.targetSystem
          framework.firstEigenstate framework.firstObserverState framework.firstRecord framework.firstAlternative :=
  RelationalFramework.first_shared_relative_record_realizes_operational_observer_bridge

example : forall (framework : RelationalFramework T),
    framework.ThirdPersonMeasurementSetup -> framework.ThirdPersonLinearCalculation ->
      framework.RelativeRecordInterpretation -> framework.ObserverRelativeDescriptionSetup ->
        framework.recordProcess.MeasurementCalibration ->
        framework.measuredRecordCoefficientsAt framework.secondObserver framework.correlatedState =
          framework.recordProcess.measuredState ->
        framework.recordProcess.inputAmplitude false ≠ 0 ->
        framework.toOperationalObserverContext.OperationalObserverOfAt
          framework.firstObserver framework.targetSystem framework.measurementInteraction
            framework.firstRecord framework.measurementRegime :=
  RelationalFramework.shared_relative_measurement_realizes_operational_observer_role

example : forall (framework : RelationalFramework T)
    (observer target : T.System) (interaction : T.Interaction) (record : T.Record) (regime : T.Regime),
    framework.toOperationalObserverContext.OperationalObserverOfAt observer target interaction record regime ->
      exists outcome : Bool,
        record = (if outcome then framework.secondRecord else framework.firstRecord) /\
          framework.measuredRecordCoefficientsAt framework.secondObserver framework.correlatedState
            (outcome, outcome) ≠ 0 /\
          framework.recordProcess.toCorrelationAccessContext.RecordDeterminesValueAt
            false (Sum.inr outcome) outcome :=
  RelationalFramework.operational_observer_exposes_a_supported_pointer_in_the_selected_description

example : forall (framework : RelationalFramework T)
    (observer target : T.System) (interaction : T.Interaction) (record : T.Record) (regime : T.Regime),
    let changed := { framework with recordMeasurementMapAt := fun _ _ => 0 }
    Not (changed.toOperationalObserverContext.OperationalObserverOfAt observer target interaction record regime) :=
  RelationalFramework.zero_output_measurement_cannot_realize_an_operational_observer

example : forall (framework : RelationalFramework T),
    framework.recordProcess.MeasurementCalibration ->
    forall (observer target : T.System) (interaction : T.Interaction) (record : T.Record) (regime : T.Regime),
      let changed := { framework with objectAmplitudesAt := fun _ _ _ => 0 }
      changed.recordProcess.MeasurementCalibration /\
        Not (changed.toOperationalObserverContext.OperationalObserverOfAt observer target interaction record regime) :=
  RelationalFramework.zero_input_preserves_calibration_but_cannot_realize_a_record

example : forall (framework : RelationalFramework T)
    (coordinates : T.System -> T.State -> CoherentRecordMeasurement.JointState Bool),
    coordinates framework.secondObserver framework.correlatedState =
      framework.measuredRecordCoefficientsAt framework.secondObserver framework.correlatedState ->
    forall (observer target : T.System) (interaction : T.Interaction) (record : T.Record) (regime : T.Regime),
      let changed := { framework with measuredRecordCoefficientsAt := coordinates }
      changed.toOperationalObserverContext.OperationalObserverOfAt observer target interaction record regime <->
        framework.toOperationalObserverContext.OperationalObserverOfAt observer target interaction record regime :=
  RelationalFramework.unselected_state_coordinates_do_not_change_the_operational_role

#print axioms RelationalFramework.physical_correlation_realizes_operational_observer_role
#print axioms RelationalFramework.operational_observer_exposes_a_supported_pointer_in_the_selected_description
#print axioms RelationalFramework.zero_output_measurement_cannot_realize_an_operational_observer
#print axioms RelationalFramework.zero_input_preserves_calibration_but_cannot_realize_a_record
#print axioms RelationalFramework.unselected_state_coordinates_do_not_change_the_operational_role
