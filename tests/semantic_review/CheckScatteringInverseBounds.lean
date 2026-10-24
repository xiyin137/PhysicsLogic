import PhysicsLogic.Framework.LargeScatteringLengthResummation

open PhysicsLogic.Framework.ElasticSWave

example : ∀ left right momentum : Real, 0 < momentum →
    |left - right| = ‖reducedAmplitude left momentum - reducedAmplitude right momentum‖ /
      (‖reducedAmplitude left momentum‖ * ‖reducedAmplitude right momentum‖) :=
  amplitude_distance_recovers_phase_distance

example : ∀ left right momentum error lowerAmplitude : Real, 0 < momentum → 0 < lowerAmplitude →
    lowerAmplitude ≤ ‖reducedAmplitude left momentum‖ →
    lowerAmplitude ≤ ‖reducedAmplitude right momentum‖ →
    ‖reducedAmplitude left momentum - reducedAmplitude right momentum‖ ≤ error →
    |left - right| ≤ error / lowerAmplitude ^ 2 :=
  controlled_amplitude_error_bounds_phase_error

example : ∀ (approximate target : Real → Real) (band : Set Real)
    (sector : PhysicsLogic.Philosophy.Representation.ObservableSector Real) (error lowerAmplitude : Real),
    amplitudeApproximationContext.ControlledApproximation approximate target band sector error →
    0 < lowerAmplitude →
    (∀ momentum, sector momentum → momentum ∈ band →
      lowerAmplitude ≤ ‖reducedAmplitude (approximate momentum) momentum‖ ∧
        lowerAmplitude ≤ ‖reducedAmplitude (target momentum) momentum‖) →
    phaseApproximationContext.ControlledApproximation approximate target band sector
      (error / lowerAmplitude ^ 2) :=
  controlled_amplitude_approximation_recovers_the_phase

#print axioms amplitude_distance_recovers_phase_distance
#print axioms controlled_amplitude_error_bounds_phase_error
#print axioms controlled_amplitude_approximation_recovers_the_phase
