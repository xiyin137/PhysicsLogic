import PhysicsLogic.Papers.Rovelli1996

open PhysicsLogic.Papers.Rovelli1996

variable {T : RovelliTypes} (framework : RelationalFramework T)

example (reference : T.System) : (framework.recordProcessAt reference).inputAmplitude =
    framework.objectAmplitudesAt reference framework.initialSystemState := rfl
example (reference : T.System) : (framework.recordProcessAt reference).measurement =
    framework.recordMeasurementMapAt reference framework.measurementInteraction := rfl
example (reference : T.System) : (framework.recordProcessAt reference).communication =
    framework.recordCommunicationMapAt reference framework.comparisonInteraction := rfl
example : framework.recordProcess = framework.recordProcessAt framework.secondObserver := rfl
example : framework.comparisonProcess = framework.recordProcessAt framework.comparisonReference := rfl

example : framework.toOperationalObserverContext.physicalSystemAt =
    (fun system _ => framework.physicalSystem system) := rfl

example : framework.toOperationalObserverContext.interactsWithAt =
    (fun interaction observer target regime =>
      framework.recordProcess.MeasurementCalibration /\
      observer = framework.firstObserver /\ target = framework.targetSystem /\
        (framework.calibratedOn interaction framework.firstEigenstate framework.initialObserverState
          framework.firstObserverState framework.firstRecord framework.firstAlternative regime \/
         framework.calibratedOn interaction framework.secondEigenstate framework.initialObserverState
          framework.secondObserverState framework.secondRecord framework.secondAlternative regime)) := rfl

example : framework.toOperationalObserverContext.informationProducedByAt =
    (fun interaction record regime =>
      interaction = framework.measurementInteraction /\
      framework.measuredRecordCoefficientsAt framework.secondObserver framework.correlatedState =
        framework.recordProcess.measuredState /\
      ((record = framework.firstRecord /\
        framework.alternativeCorrelates framework.correlatedState framework.firstAlternative
          framework.firstEigenstate framework.firstObserverState framework.firstRecord regime /\
        framework.recordProcess.measuredState (false, false) ≠ 0) \/
       (record = framework.secondRecord /\
        framework.alternativeCorrelates framework.correlatedState framework.secondAlternative
          framework.secondEigenstate framework.secondObserverState framework.secondRecord regime /\
        framework.recordProcess.measuredState (true, true) ≠ 0))) := rfl

example : framework.toOperationalObserverContext.informationAvailableToAboutAt =
    (fun record observer target regime =>
      observer = framework.firstObserver /\ target = framework.targetSystem /\
      ((record = framework.firstRecord /\
        framework.recordDefiniteRelativeTo framework.firstRecord framework.firstObserverState framework.firstAlternative regime) \/
       (record = framework.secondRecord /\
        framework.recordDefiniteRelativeTo framework.secondRecord framework.secondObserverState framework.secondAlternative regime))) := rfl
