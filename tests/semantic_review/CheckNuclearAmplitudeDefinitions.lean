import PhysicsLogic.Framework.LargeScatteringLengthResummation

open PhysicsLogic.Framework.ElasticSWave

example (k p : Real) : denominator k p = (k : Complex) - Complex.I * (p : Complex) := rfl
example (k p : Real) : reducedAmplitude k p = ((k : Complex) - Complex.I * (p : Complex))⁻¹ := rfl
example (p : Real) (f : Complex) : sMatrix p f = 1 + 2 * Complex.I * (p : Complex) * f := rfl
example (p : Real) (f : Complex) : ElasticUnitaryAt p f ↔ Complex.normSq (sMatrix p f) = 1 := Iff.rfl
example (p : Real) (f : Complex) : OpticalTheoremAt p f ↔ f.im = p * Complex.normSq f := Iff.rfl
example (p : Real) (f g : Complex) : LinearizedOpticalTheoremAt p f g ↔
    g.im = 2 * p * (star f * g).re := Iff.rfl
example (p : Real) (f : Complex) : opticalDefect p f = f.im - p * Complex.normSq f := rfl
example (k p : Real) (f : Complex) : NonvacuousElasticSWaveAt k p f ↔
    0 < p ∧ f = ((k : Complex) - Complex.I * (p : Complex))⁻¹ := Iff.rfl
example (v : Real) (f : Complex) : inverseRangeCorrection v f = -(v : Complex) * f ^ 2 := rfl
example (c m p : Real) : contactDenominator c m p =
    1 + (c : Complex) * ((m : Complex) + Complex.I * (p : Complex)) := rfl
example (c m p : Real) : contactAmplitude c m p = -(c : Complex) / contactDenominator c m p := rfl
example (c d m p : Real) : contactInsertionAmplitude c d m p =
    -(d : Complex) / contactDenominator c m p ^ 2 := rfl
example (momentum : Real) (band : Set Real) :
    phaseApproximationContext.predictions.observableIn momentum band ↔ momentum ∈ band := Iff.rfl
example (phase : Real → Real) (momentum value : Real) :
    phaseApproximationContext.predictions.predicts phase momentum value ↔ value = phase momentum := Iff.rfl
example (phase : Real → Real) (band : Set Real) :
    phaseApproximationContext.validity.validAt phase band ↔
      ∀ momentum ∈ band, 0 < momentum := Iff.rfl
example (error left right : Real) : phaseApproximationContext.agreesWithin error left right ↔
    |left - right| ≤ error := Iff.rfl
example : amplitudeApproximationContext =
    phaseApproximationContext.mapValues (fun momentum value => reducedAmplitude value momentum)
      (fun error left right => ‖left - right‖ ≤ error) := rfl
