import Mathlib.Tactic.NormNum

/-!
Historical scalar-only control, retired from the active Stanley formalization.
Its residuals and indices are independent fields, not actual limits of a
free-energy family. It does not establish a thermodynamic counterexample.
The active CriticalResponseControls replace it with derivatives and limits
of explicitly given free energies.
-/

namespace PhysicsLogic.Deprecated.Stanley1968AssignedCriticalReadout

structure CriticalLimitScopeReadout where
  spinDimensionValue : Nat
  noncriticalTemperatureValue : Real
  criticalTemperatureValue : Real
  finiteNoncriticalFreeEnergyValue : Real
  sphericalNoncriticalFreeEnergyValue : Real
  finiteSpinCorrectionValue : Real
  noncriticalConvergenceResidualValue : Real
  finiteCriticalFreeEnergyValue : Real
  sphericalCriticalFreeEnergyValue : Real
  criticalConvergenceResidualValue : Real
  spinThenCriticalIndexValue : Real
  criticalThenSpinIndexValue : Real

def NoncriticalFreeEnergyConvergenceAt
    (readout : CriticalLimitScopeReadout) : Prop :=
  0 < readout.spinDimensionValue /\
    0 < readout.noncriticalTemperatureValue /\
      0 < readout.criticalTemperatureValue /\
        readout.noncriticalTemperatureValue ≠
            readout.criticalTemperatureValue /\
          readout.finiteNoncriticalFreeEnergyValue =
              readout.sphericalNoncriticalFreeEnergyValue +
                readout.finiteSpinCorrectionValue /\
            readout.noncriticalConvergenceResidualValue = 0

def CriticalFreeEnergyConvergenceAt
    (readout : CriticalLimitScopeReadout) : Prop :=
  readout.finiteCriticalFreeEnergyValue =
      readout.sphericalCriticalFreeEnergyValue /\
    readout.criticalConvergenceResidualValue = 0

def CriticalLimitOrdersCommuteAt
    (readout : CriticalLimitScopeReadout) : Prop :=
  readout.spinThenCriticalIndexValue =
    readout.criticalThenSpinIndexValue

noncomputable def noncriticalLimitWithoutCriticalControl :
    CriticalLimitScopeReadout where
  spinDimensionValue := 3
  noncriticalTemperatureValue := 2
  criticalTemperatureValue := 1
  finiteNoncriticalFreeEnergyValue := 3 / 2
  sphericalNoncriticalFreeEnergyValue := 1
  finiteSpinCorrectionValue := 1 / 2
  noncriticalConvergenceResidualValue := 0
  finiteCriticalFreeEnergyValue := 2
  sphericalCriticalFreeEnergyValue := 1
  criticalConvergenceResidualValue := 1
  spinThenCriticalIndexValue := 1
  criticalThenSpinIndexValue := 0

theorem noncritical_convergence_does_not_logically_supply_critical_convergence :
    NoncriticalFreeEnergyConvergenceAt
        noncriticalLimitWithoutCriticalControl /\
      CriticalLimitScopeReadout.finiteNoncriticalFreeEnergyValue
          noncriticalLimitWithoutCriticalControl ≠
        CriticalLimitScopeReadout.sphericalNoncriticalFreeEnergyValue
          noncriticalLimitWithoutCriticalControl /\
        ¬CriticalFreeEnergyConvergenceAt
            noncriticalLimitWithoutCriticalControl /\
          ¬CriticalLimitOrdersCommuteAt
            noncriticalLimitWithoutCriticalControl := by
  norm_num [NoncriticalFreeEnergyConvergenceAt,
    CriticalFreeEnergyConvergenceAt, CriticalLimitOrdersCommuteAt,
    noncriticalLimitWithoutCriticalControl]

end PhysicsLogic.Deprecated.Stanley1968AssignedCriticalReadout
