import PhysicsLogic.Framework.LargeScatteringLengthResummation

open PhysicsLogic.Framework.ElasticSWave

example : ∀ (left right : Real → Real) (band : Set Real) (sector : Real → Prop) (error : Real),
    phaseApproximationContext.ControlledApproximation left right band sector error ↔
      (∀ momentum ∈ band, 0 < momentum) ∧
        (∃ momentum, sector momentum ∧ momentum ∈ band) ∧
          ∀ momentum, sector momentum → momentum ∈ band → |left momentum - right momentum| ≤ error :=
  controlled_phase_approximation_iff_nonempty_sector_and_uniform_error
example : ∀ (left right : Real → Real) (band : Set Real) (sector : Real → Prop) (error : Real),
    amplitudeApproximationContext.ControlledApproximation left right band sector error ↔
      (∀ momentum ∈ band, 0 < momentum) ∧
        (∃ momentum, sector momentum ∧ momentum ∈ band) ∧
          ∀ momentum, sector momentum → momentum ∈ band →
            ‖reducedAmplitude (left momentum) momentum - reducedAmplitude (right momentum) momentum‖ ≤ error :=
  controlled_amplitude_approximation_iff_nonempty_sector_and_uniform_error

#print axioms controlled_phase_approximation_iff_nonempty_sector_and_uniform_error
#print axioms controlled_amplitude_approximation_iff_nonempty_sector_and_uniform_error
