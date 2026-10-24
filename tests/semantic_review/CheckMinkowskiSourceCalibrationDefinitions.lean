import PhysicsLogic.Papers.Minkowski1908

open PhysicsLogic.Papers.Minkowski1908

example {T : MinkowskiTypes} (s : SpacetimeContext T) (x : T.WorldPoint → CausalCoordinates.Event) :
    s.SourceCoordinateCalibration x ↔
      (∀ p, ∃ chart, s.coordinatesDescribeAt chart p s.firstFrame s.relativisticRegime) ∧
      (∀ p chart a b c t, s.coordinatesDescribeAt chart p s.firstFrame s.relativisticRegime →
        (s.coordinateQuadrupleValueAt chart p a b c t ↔
          a = (x p).2 0 ∧ b = (x p).2 1 ∧ c = (x p).2 2 ∧ t = (x p).1)) ∧
      (∀ p, s.insidePastConeAt p s.pastCone s.relativisticRegime ↔
        CausalCoordinates.FutureTimelike s.finiteCParameterValue (x p) (x s.originPoint)) ∧
      (∀ p, s.insideFutureConeAt p s.futureCone s.relativisticRegime ↔
        CausalCoordinates.FutureTimelike s.finiteCParameterValue (x s.originPoint) (x p)) := Iff.rfl

example {T : MinkowskiTypes} (s : SpacetimeContext T) :
    s.HasCausalCoordinateRealization ↔
      ∃ x : T.WorldPoint → CausalCoordinates.Event,
        CausalCoordinates.Calibrates s.toLightSignalPropagationContext x s.finiteCParameterValue ∧
          s.SourceCoordinateCalibration x := Iff.rfl

example {T : MinkowskiTypes} (s : SpacetimeContext T) (p q : T.WorldPoint) :
    s.toLightSignalPropagationContext.spacelike p q ↔
      s.outsideBothConesAt p q s.relativisticRegime := Iff.rfl
example {T : MinkowskiTypes} (s : SpacetimeContext T) (p q : T.WorldPoint) :
    s.toLightSignalPropagationContext.causallyReachable p q ↔
      s.causallyReachableAt p q s.relativisticRegime := Iff.rfl
example {T : MinkowskiTypes} (s : SpacetimeContext T) (p q : T.WorldPoint) :
    s.toLightSignalPropagationContext.signalPossible p q ↔
      s.lightSignalPossibleAt p q s.relativisticRegime := Iff.rfl

example {T : MinkowskiTypes} (s : SpacetimeContext T) :
    s.CausalGeometrySetup ↔
      s.pastLightConeAt s.pastCone s.originPoint s.relativisticRegime ∧
      s.futureLightConeAt s.futureCone s.originPoint s.relativisticRegime ∧
      s.insidePastConeAt s.pastPoint s.pastCone s.relativisticRegime ∧
      s.insideFutureConeAt s.futurePoint s.futureCone s.relativisticRegime ∧
      s.outsideBothConesAt s.spacelikePoint s.originPoint s.relativisticRegime ∧
      s.timelikeVectorAt s.timelikeVector s.relativisticRegime ∧
      s.spacelikeVectorAt s.spacelikeVector s.relativisticRegime ∧
      s.lightSignalPossibleAt s.pastLightPoint s.originPoint s.relativisticRegime ∧
      s.lightSignalPossibleAt s.originPoint s.futureLightPoint s.relativisticRegime := Iff.rfl

example {T : MinkowskiTypes} (s : SpacetimeContext T) :
    s.EstablishedCausalProperTimeGeometry ↔
      s.HasCausalCoordinateRealization ∧
      s.necessarilyEarlierInEveryFrameAt s.pastPoint s.originPoint s.relativisticRegime ∧
      s.necessarilyLaterInEveryFrameAt s.futurePoint s.originPoint s.relativisticRegime ∧
      s.temporalOrderCanVaryByFrameAt s.spacelikePoint s.originPoint s.relativisticRegime ∧
      s.properTimeAlongAt s.selectedProperTime s.selectedWorldLine s.relativisticRegime ∧
      s.fourVelocityAt s.fourVelocity s.selectedWorldLine s.selectedProperTime ∧
      s.fourAccelerationAt s.fourAcceleration s.selectedWorldLine s.selectedProperTime ∧
      s.normalizedTimelikeAt s.fourVelocity s.relativisticRegime ∧
      s.orthogonalAt s.fourVelocity s.fourAcceleration s.invariantForm ∧
      s.curvatureHyperbolaAt s.curvatureHyperbola s.selectedWorldLine s.originPoint ∧
      s.accelerationMagnitudeGivenByCurvatureAt s.fourAcceleration s.curvatureHyperbola
        s.invariantLightVelocity s.relativisticRegime ∧
      s.originalConeProperTimeReadout.RetainsOriginalConeProperTimeAccelerationAndOrder ∧
      s.originalConeProperTimeReadout.lightSpeedValue = s.finiteCParameterValue := Iff.rfl

example {T : MinkowskiTypes} (s : SpacetimeContext T) :
    s.CausalProperTimeCalculation ↔
      (s.EstablishedWorldLineKinematics → s.CausalGeometrySetup →
        s.EstablishedCausalProperTimeGeometry) := Iff.rfl
