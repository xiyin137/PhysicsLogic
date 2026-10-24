import Mathlib.Tactic.NormNum

/-!
Historical scalar-only controls, retired from the active Blatt-Jackson module.
The assigned derivative, wave errors, phase values, and quartic coefficient
were not computed from a functional or a momentum-dependent wave family.
The active SchwingerFunctional.Controls now supply actual bilinear functionals,
directional derivatives, normalized comparisons, and limiting coefficients.
These archived assignments are not microscopic scattering counterexamples.
-/

namespace PhysicsLogic.Deprecated.BlattJackson1949AssignedVariationalReadouts

structure ReducedStationaryFunctionalReadout where
  firstVariationValue : Real
  exactPhaseFunctionValue : Real
  firstTrialPhaseFunctionValue : Real
  secondTrialPhaseFunctionValue : Real
  firstTrialWaveErrorValue : Real
  secondTrialWaveErrorValue : Real
  quadraticErrorCoefficientValue : Real

def ReducedStationaryFunctionalReadout.StationaryWithQuadraticError
    (readout : ReducedStationaryFunctionalReadout) : Prop :=
  readout.firstVariationValue = 0 /\
    0 < readout.quadraticErrorCoefficientValue /\
      abs
          (readout.firstTrialPhaseFunctionValue -
            readout.exactPhaseFunctionValue) ≤
        readout.quadraticErrorCoefficientValue *
          readout.firstTrialWaveErrorValue ^ 2 /\
      abs
          (readout.secondTrialPhaseFunctionValue -
            readout.exactPhaseFunctionValue) ≤
        readout.quadraticErrorCoefficientValue *
          readout.secondTrialWaveErrorValue ^ 2

def ReducedStationaryFunctionalReadout.UpperBoundForBothTrials
    (readout : ReducedStationaryFunctionalReadout) : Prop :=
  readout.exactPhaseFunctionValue ≤ readout.firstTrialPhaseFunctionValue /\
    readout.exactPhaseFunctionValue ≤ readout.secondTrialPhaseFunctionValue

def ReducedStationaryFunctionalReadout.LowerBoundForBothTrials
    (readout : ReducedStationaryFunctionalReadout) : Prop :=
  readout.firstTrialPhaseFunctionValue ≤ readout.exactPhaseFunctionValue /\
    readout.secondTrialPhaseFunctionValue ≤ readout.exactPhaseFunctionValue

def stationaryFunctionalWithTwoSidedErrors :
    ReducedStationaryFunctionalReadout where
  firstVariationValue := 0
  exactPhaseFunctionValue := 0
  firstTrialPhaseFunctionValue := 1
  secondTrialPhaseFunctionValue := -1
  firstTrialWaveErrorValue := 1
  secondTrialWaveErrorValue := 1
  quadraticErrorCoefficientValue := 1

theorem stationary_functional_does_not_give_a_bound_direction :
    stationaryFunctionalWithTwoSidedErrors.StationaryWithQuadraticError ∧
      ¬stationaryFunctionalWithTwoSidedErrors.UpperBoundForBothTrials ∧
        ¬stationaryFunctionalWithTwoSidedErrors.LowerBoundForBothTrials := by
  norm_num [ReducedStationaryFunctionalReadout.StationaryWithQuadraticError,
    ReducedStationaryFunctionalReadout.UpperBoundForBothTrials,
    ReducedStationaryFunctionalReadout.LowerBoundForBothTrials,
    stationaryFunctionalWithTwoSidedErrors]

structure ReducedZeroEnergyTrialReadout where
  waveNumberSquaredValue : Real
  trialWaveErrorValue : Real
  phaseFunctionErrorValue : Real
  kFourCoefficientValue : Real

def ReducedZeroEnergyTrialReadout.ZeroEnergyTrialControlled
    (readout : ReducedZeroEnergyTrialReadout) : Prop :=
  0 < readout.waveNumberSquaredValue /\
    abs readout.trialWaveErrorValue ≤ readout.waveNumberSquaredValue /\
      abs readout.phaseFunctionErrorValue ≤
        readout.trialWaveErrorValue ^ 2

def ReducedZeroEnergyTrialReadout.ExactAtAllOrders
    (readout : ReducedZeroEnergyTrialReadout) : Prop :=
  readout.kFourCoefficientValue = 0

def controlledTrialWithKFourRemainder : ReducedZeroEnergyTrialReadout where
  waveNumberSquaredValue := 1
  trialWaveErrorValue := 1
  phaseFunctionErrorValue := 1
  kFourCoefficientValue := 1

theorem zero_energy_trial_control_does_not_remove_k4_remainder :
    controlledTrialWithKFourRemainder.ZeroEnergyTrialControlled ∧
      ¬controlledTrialWithKFourRemainder.ExactAtAllOrders := by
  norm_num [ReducedZeroEnergyTrialReadout.ZeroEnergyTrialControlled,
    ReducedZeroEnergyTrialReadout.ExactAtAllOrders,
    controlledTrialWithKFourRemainder]

end PhysicsLogic.Deprecated.BlattJackson1949AssignedVariationalReadouts
