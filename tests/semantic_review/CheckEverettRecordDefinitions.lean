import PhysicsLogic.Papers.Everett1957

open PhysicsLogic.Papers.Everett1957

variable {T : EverettTypes} (framework : RelativeStateFramework T)

example : framework.recordProcess.inputAmplitude =
    framework.objectAmplitudesAt framework.initialObjectState := rfl
example : framework.recordProcess.measurement =
    framework.recordMeasurementMapAt framework.measurementInteraction := rfl
example : framework.recordProcess.communication =
    framework.recordCommunicationMapAt framework.communicationInteraction := rfl

example : framework.FirstCoherentRecordRealizationInputs =
    (framework.recordProcess.MeasurementCalibration /\
      framework.measuredRecordCoefficientsAt framework.correlatedMeasurementState =
        framework.recordProcess.measuredState /\
      framework.recordProcess.inputAmplitude false ≠ 0) := rfl

example : framework.toOperationalObserverContext.physicalSystemAt =
    (fun system _ => framework.physicalSystem system) := rfl

example : framework.toOperationalObserverContext.interactsWithAt =
    (fun interaction observer target regime =>
      framework.recordProcess.MeasurementCalibration /\
      observer = framework.observerSystem /\ target = framework.objectSystem /\
        (framework.calibratedOn interaction framework.firstEigenstate framework.initialObserverState
          framework.firstObserverState framework.firstRecord framework.firstBranch regime \/
         framework.calibratedOn interaction framework.secondEigenstate framework.initialObserverState
          framework.secondObserverState framework.secondRecord framework.secondBranch regime)) := rfl

example : framework.toOperationalObserverContext.informationProducedByAt =
    (fun interaction record regime =>
      interaction = framework.measurementInteraction /\
      framework.measuredRecordCoefficientsAt framework.correlatedMeasurementState =
        framework.recordProcess.measuredState /\
      ((record = framework.firstRecord /\
        framework.branchCorrelates framework.correlatedMeasurementState framework.firstBranch
          framework.firstEigenstate framework.firstObserverState framework.firstRecord regime /\
        framework.recordProcess.measuredState (false, false) ≠ 0) \/
       (record = framework.secondRecord /\
        framework.branchCorrelates framework.correlatedMeasurementState framework.secondBranch
          framework.secondEigenstate framework.secondObserverState framework.secondRecord regime /\
        framework.recordProcess.measuredState (true, true) ≠ 0))) := rfl

example : framework.toOperationalObserverContext.informationAvailableToAboutAt =
    (fun record observer target regime =>
      observer = framework.observerSystem /\ target = framework.objectSystem /\
      ((record = framework.firstRecord /\
        framework.recordDefiniteRelativeTo framework.firstRecord framework.firstObserverState framework.firstBranch regime) \/
       (record = framework.secondRecord /\
        framework.recordDefiniteRelativeTo framework.secondRecord framework.secondObserverState framework.secondBranch regime))) := rfl
