import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Tactic

/-!
# Hamiltonian Trajectory Work

The original author TeX, equation (3) and the isolated-system argument before
equation (8), uses one Hamiltonian for both trajectory evolution and external
work. This finite-dimensional realization makes the differential, Hamilton
equations, endpoint map, and actual time integral explicit. General existence,
uniqueness, and phase-volume preservation are separate obligations, not
consequences of a chosen trajectory label.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Jarzynski1997.HamiltonianWork

open scoped BigOperators
open MeasureTheory

noncomputable section

abbrev Phase (n : Nat) := (Fin n → Real) × (Fin n → Real)

def canonicalDifferential {n : Nat} (control : Real) (position momentum : Fin n → Real) :
    (Real × Phase n) →L[Real] Real :=
  control • ContinuousLinearMap.fst Real Real (Phase n) +
    (∑ i, position i • ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.fst Real (Fin n → Real) (Fin n → Real)).comp
        (ContinuousLinearMap.snd Real Real (Phase n))) +
    (∑ i, momentum i • ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.snd Real (Fin n → Real) (Fin n → Real)).comp
        (ContinuousLinearMap.snd Real Real (Phase n)))

theorem canonical_differential_on_hamiltonian_velocity {n : Nat}
    (control rate : Real) (position momentum : Fin n → Real) :
    canonicalDifferential control position momentum (rate, (momentum, -position)) = rate * control := by
  simp [canonicalDifferential, Finset.sum_neg_distrib, mul_comm]

structure Hamiltonian (n : Nat) where
  energy : Real → Phase n → Real
  controlGradient : Real → Phase n → Real
  positionGradient : Real → Phase n → Fin n → Real
  momentumGradient : Real → Phase n → Fin n → Real

namespace Hamiltonian

def DifferentialAt {n : Nat} (system : Hamiltonian n) (control : Real) (point : Phase n) : Prop :=
  HasFDerivAt (fun input : Real × Phase n => system.energy input.1 input.2)
    (canonicalDifferential (system.controlGradient control point)
      (system.positionGradient control point) (system.momentumGradient control point)) (control, point)

def velocity {n : Nat} (system : Hamiltonian n) (control : Real) (point : Phase n) : Phase n :=
  (system.momentumGradient control point, -system.positionGradient control point)

end Hamiltonian

structure SwitchingHistory (n : Nat) where
  hamiltonian : Hamiltonian n
  duration : Real
  evolution : Phase n ≃ᵐ Phase n
  trajectory : Phase n → Real → Phase n

namespace SwitchingHistory

variable {n : Nat}

def parameter (history : SwitchingHistory n) (time : Real) : Real := time / history.duration

def power (history : SwitchingHistory n) (finalPoint : Phase n) (time : Real) : Real :=
  history.duration⁻¹ * history.hamiltonian.controlGradient (history.parameter time)
    (history.trajectory finalPoint time)

def work (history : SwitchingHistory n) (finalPoint : Phase n) : Real :=
  ∫ time in (0 : Real)..history.duration, history.power finalPoint time

def HamiltonEquationsAt (history : SwitchingHistory n) (finalPoint : Phase n) (time : Real) : Prop :=
  history.hamiltonian.DifferentialAt (history.parameter time) (history.trajectory finalPoint time) ∧
    HasDerivAt (history.trajectory finalPoint)
      (history.hamiltonian.velocity (history.parameter time) (history.trajectory finalPoint time)) time

def RealizesSwitching (history : SwitchingHistory n) : Prop :=
  0 < history.duration ∧ ∀ finalPoint,
    history.trajectory finalPoint 0 = history.evolution.symm finalPoint ∧
      history.trajectory finalPoint history.duration = finalPoint ∧
        (∀ time ∈ Set.Icc 0 history.duration, history.HamiltonEquationsAt finalPoint time) ∧
          IntervalIntegrable (history.power finalPoint) volume 0 history.duration

theorem hamilton_equations_give_actual_energy_derivative
    (history : SwitchingHistory n) (finalPoint : Phase n) (time : Real)
    (equations : history.HamiltonEquationsAt finalPoint time) :
    HasDerivAt (fun value => history.hamiltonian.energy (history.parameter value)
      (history.trajectory finalPoint value)) (history.power finalPoint time) time := by
  have parameterDerivative : HasDerivAt history.parameter history.duration⁻¹ time := by
    simpa [parameter, div_eq_mul_inv] using (hasDerivAt_id time).mul_const history.duration⁻¹
  have differential := equations.1
  unfold Hamiltonian.DifferentialAt at differential
  have along := differential.comp_hasDerivAt time (parameterDerivative.prodMk equations.2)
  simpa only [Hamiltonian.velocity, canonical_differential_on_hamiltonian_velocity, power] using along

theorem actual_trajectory_work_equals_endpoint_energy_change
    (history : SwitchingHistory n) (physical : history.RealizesSwitching) (finalPoint : Phase n) :
    history.work finalPoint = history.hamiltonian.energy 1 finalPoint -
      history.hamiltonian.energy 0 (history.evolution.symm finalPoint) := by
  obtain ⟨positive, evolution⟩ := physical
  obtain ⟨initial, final, equations, integrable⟩ := evolution finalPoint
  have changeOfEnergy := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun time inside => history.hamilton_equations_give_actual_energy_derivative finalPoint time
      (equations time (by simpa [Set.uIcc_of_le positive.le] using inside))) integrable
  simpa [work, parameter, initial, final, ne_of_gt positive] using changeOfEnergy

end SwitchingHistory
end
end PhysicsLogic.Papers.Jarzynski1997.HamiltonianWork
