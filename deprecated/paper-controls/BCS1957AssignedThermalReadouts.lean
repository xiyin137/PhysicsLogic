import Mathlib

/-!
# Deprecated BCS Thermal Readouts

Historical assigned scalar values and a transition-order label. These did not
encode limits, entropy derivatives, or free-energy minimization. The active
paper replaces them with `Thermal.Controls` on actual functions and operators.
This file is outside the active Lean package and must not be imported there.
-/

namespace PhysicsLogic.Deprecated.BCS1957ThermalReadouts

structure TemperatureGapReadout where
  boltzmannConstantValue : Real
  subcriticalTemperatureValue : Real
  criticalTemperatureValue : Real
  subcriticalGapValue : Real
  criticalGapValue : Real
  transitionOrderValue : Nat
  continuousClosureResidualValue : Real

def TemperatureGapReadout.PositiveSubcriticalGap
    (readout : TemperatureGapReadout) : Prop :=
  0 < readout.boltzmannConstantValue ∧
    0 < readout.subcriticalTemperatureValue ∧
      readout.subcriticalTemperatureValue < readout.criticalTemperatureValue ∧
        0 < readout.subcriticalGapValue

def TemperatureGapReadout.CriticalGapClosed
    (readout : TemperatureGapReadout) : Prop :=
  readout.criticalGapValue = 0

noncomputable def positiveGapWithoutCriticalClosure : TemperatureGapReadout where
  boltzmannConstantValue := 1
  subcriticalTemperatureValue := 1 / 2
  criticalTemperatureValue := 1
  subcriticalGapValue := 1
  criticalGapValue := 1
  transitionOrderValue := 2
  continuousClosureResidualValue := 1

theorem positive_gap_at_one_temperature_does_not_imply_critical_closure :
    positiveGapWithoutCriticalClosure.PositiveSubcriticalGap ∧
      ¬positiveGapWithoutCriticalClosure.CriticalGapClosed := by
  norm_num [TemperatureGapReadout.PositiveSubcriticalGap,
    TemperatureGapReadout.CriticalGapClosed,
    positiveGapWithoutCriticalClosure]

def TemperatureGapReadout.EndpointAndSecondOrderTransition
    (readout : TemperatureGapReadout) : Prop :=
  readout.criticalGapValue = 0 ∧
    readout.transitionOrderValue = 2

def TemperatureGapReadout.EquationThreeThirtyOneGapValue
    (readout : TemperatureGapReadout) : Prop :=
  readout.subcriticalGapValue =
    (16 / 5 : Real) * readout.boltzmannConstantValue *
      readout.criticalTemperatureValue *
        Real.sqrt
          (1 - readout.subcriticalTemperatureValue /
            readout.criticalTemperatureValue)

def TemperatureGapReadout.ContinuousCriticalClosure
    (readout : TemperatureGapReadout) : Prop :=
  readout.continuousClosureResidualValue = 0

noncomputable def endpointWithoutCriticalAsymptotic : TemperatureGapReadout where
  boltzmannConstantValue := 1
  subcriticalTemperatureValue := 3 / 4
  criticalTemperatureValue := 1
  subcriticalGapValue := 1
  criticalGapValue := 0
  transitionOrderValue := 2
  continuousClosureResidualValue := 1

/--
An endpoint zero and a second-order label do not themselves retain BCS's
near-critical square-root law or continuous approach to that endpoint.
-/
theorem
    endpoint_gap_and_transition_order_do_not_supply_critical_gap_closure :
    endpointWithoutCriticalAsymptotic.PositiveSubcriticalGap ∧
      endpointWithoutCriticalAsymptotic.EndpointAndSecondOrderTransition ∧
        ¬endpointWithoutCriticalAsymptotic.EquationThreeThirtyOneGapValue ∧
          ¬endpointWithoutCriticalAsymptotic.ContinuousCriticalClosure := by
  norm_num [TemperatureGapReadout.PositiveSubcriticalGap,
    TemperatureGapReadout.EndpointAndSecondOrderTransition,
    TemperatureGapReadout.EquationThreeThirtyOneGapValue,
    TemperatureGapReadout.ContinuousCriticalClosure,
    endpointWithoutCriticalAsymptotic]

end PhysicsLogic.Deprecated.BCS1957ThermalReadouts

