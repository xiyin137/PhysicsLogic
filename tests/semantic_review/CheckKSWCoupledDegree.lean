import PhysicsLogic.Papers.KaplanSavageWise1998

open PhysicsLogic.Papers.KaplanSavageWise1998

example (observable : CoupledObservable) : observable.leadingPhaseDegree =
    match observable with
    | .sWave => 0
    | .mixingAngle | .dWave => 1 := rfl

-- Common degree one gives different relative accuracy, without requiring
-- any leading coefficient to be nonzero at every physical momentum.
example : CoupledObservable.sWave.leadingPhaseDegree + 1 = 1 ∧
    CoupledObservable.mixingAngle.leadingPhaseDegree + 1 = 2 ∧
    CoupledObservable.dWave.leadingPhaseDegree + 1 = 2 := by decide
