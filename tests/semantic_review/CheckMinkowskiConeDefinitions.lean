import PhysicsLogic.Papers.Minkowski1908

open PhysicsLogic.Papers.Minkowski1908
open OriginalConeProperTimeReadout

example (r : OriginalConeProperTimeReadout) :
    r.HasOriginalTimelikeNullAndSpacelikeSeparation ↔
      0 < r.lightSpeedValue ∧
      0 < r.lightSpeedValue ^ 2 * r.timelikeTimeSeparationValue ^ 2 - r.timelikeSpaceSeparationValue ^ 2 ∧
      0 < r.futureLightTimeValue ∧
      r.lightSpeedValue ^ 2 * r.futureLightTimeValue ^ 2 - r.futureLightSpaceValue ^ 2 = 0 ∧
      r.lightSpeedValue ^ 2 * r.spacelikeTimeFirstFrameValue ^ 2 - r.spacelikeSpaceValue ^ 2 < 0 := Iff.rfl

example (r : OriginalConeProperTimeReadout) :
    r.HasOriginalProperTimeUnitTangentAndOrthogonalAcceleration ↔
      0 < r.properTimeValue ∧
      r.properTimeValue ^ 2 = r.timelikeTimeSeparationValue ^ 2 -
        r.timelikeSpaceSeparationValue ^ 2 / r.lightSpeedValue ^ 2 ∧
      r.fourVelocityTimeValue = r.timelikeTimeSeparationValue / r.properTimeValue ∧
      r.fourVelocitySpaceValue = r.timelikeSpaceSeparationValue / r.properTimeValue ∧
      r.lightSpeedValue ^ 2 * r.fourVelocityTimeValue ^ 2 - r.fourVelocitySpaceValue ^ 2 = r.lightSpeedValue ^ 2 ∧
      r.lightSpeedValue ^ 2 * r.fourVelocityTimeValue * r.fourAccelerationTimeValue -
        r.fourVelocitySpaceValue * r.fourAccelerationSpaceValue = 0 := Iff.rfl

example (r : OriginalConeProperTimeReadout) :
    r.HasOriginalInvariantTimelikeAndReversedSpacelikeOrder ↔
      0 < r.futureTimeFirstFrameValue ∧ 0 < r.futureTimeSecondFrameValue ∧
      0 < r.spacelikeTimeFirstFrameValue ∧
      r.spacelikeTimeSecondFrameValue = r.boostFactorValue *
        (r.spacelikeTimeFirstFrameValue - r.boostValue * r.spacelikeSpaceValue / r.lightSpeedValue) ∧
      r.spacelikeTimeSecondFrameValue < 0 ∧
      0 < r.lightSpeedValue ∧ |r.boostValue| < 1 ∧ 0 < r.boostFactorValue ∧
      r.boostFactorValue ^ 2 * (1 - r.boostValue ^ 2) = 1 ∧
      r.futureTimeFirstFrameValue = r.timelikeTimeSeparationValue ∧
      r.futureTimeSecondFrameValue = r.boostFactorValue *
        (r.futureTimeFirstFrameValue - r.boostValue * r.timelikeSpaceSeparationValue / r.lightSpeedValue) := Iff.rfl

example (r : OriginalConeProperTimeReadout) :
    r.RetainsOriginalConeProperTimeAccelerationAndOrder ↔
      r.HasOriginalTimelikeNullAndSpacelikeSeparation ∧
      r.HasOriginalProperTimeUnitTangentAndOrthogonalAcceleration ∧
      r.HasOriginalInvariantTimelikeAndReversedSpacelikeOrder := Iff.rfl
