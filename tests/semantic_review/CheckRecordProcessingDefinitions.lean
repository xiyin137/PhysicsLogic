import PhysicsLogicConsumer.MeasurementRecords

open PhysicsLogicConsumer.MeasurementRecords.ReversalCalibration

example (g offset gain center up down : Real) :
    (⟨g, offset, gain, center, up, down⟩ : MeanResponseState) =
      { gravity := g, intrinsicOffset := offset, gain := gain, calibrationCenter := center,
        upwardTemperature := up, downwardTemperature := down } := rfl

example (up down positive negative upTemperature downTemperature : Real) :
    (⟨up, down, positive, negative, upTemperature, downTemperature⟩ : Readout) =
      { upwardContrast := up, downwardContrast := down, calibrationPositive := positive,
        calibrationNegative := negative, upwardTemperature := upTemperature,
        downwardTemperature := downTemperature } := rfl

example : temperatureSlope = (-2 : Real) := rfl
example : calibrationShift = (4 : Real) := rfl

example (s : MeanResponseState) : ValidAt s ↔
    0 < s.gain ∧ 0 < 300 + s.upwardTemperature ∧ 0 < 300 + s.downwardTemperature := Iff.rfl

example (available : Bool) (s : MeanResponseState) : records available s =
    { upwardContrast := s.gain * (s.intrinsicOffset + s.gravity + (-2) * s.upwardTemperature),
      downwardContrast := s.gain * (s.intrinsicOffset - s.gravity + (-2) * s.downwardTemperature),
      calibrationPositive := s.gain * (s.calibrationCenter + 4),
      calibrationNegative := s.gain * (s.calibrationCenter - 4),
      upwardTemperature := if available then s.upwardTemperature else 0,
      downwardTemperature := if available then s.downwardTemperature else 0 } := rfl

example : measurementContext =
    { admissible := ValidAt, recordAt := records, valueAt := MeanResponseState.gravity } := rfl

example (r : Readout) : omitTemperature r =
    { upwardContrast := r.upwardContrast, downwardContrast := r.downwardContrast,
      calibrationPositive := r.calibrationPositive, calibrationNegative := r.calibrationNegative,
      upwardTemperature := 0, downwardTemperature := 0 } := rfl

example : warmerSource = (⟨-1, -6, 5, -4, 1 / 2, -1 / 2⟩ : MeanResponseState) := rfl
example : strongerGravity = (⟨-2, -6, 5, -4, 0, 0⟩ : MeanResponseState) := rfl
