import PhysicsLogicConsumer.CosmicVariance

open MeasureTheory PhysicsLogicConsumer.CosmicVariance.InferenceQuantifiers

example (state : Fin 2) : fairLaw state = ENNReal.ofReal (1 / 2) := rfl

example : fairMeasure = fairLaw.toMeasure := rfl

example (upper : Bool) : target upper = (if upper then 10 else 2) := rfl

example (upper : Bool) (state : Fin 2) :
    reading upper state = target upper + (if state = 0 then -1 else 1) := rfl

example (observed : Real) : decode observed = (if observed < 6 then 2 else 10) := rfl
