import PhysicsLogic.Papers.Jarzynski1997.HamiltonianWork

/-!
# System Work in the Combined Hamiltonian System

The original author TeX before equation (9) writes the full Hamiltonian as
the controlled system energy plus control-independent reservoir and interaction
energies. This is an energy/state factorization, not an assertion that an
arbitrary splitting is canonical. Hamilton equations are imposed on the full
canonical phase space. No weak-coupling or large-reservoir limit is used here.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Jarzynski1997

open MeasureTheory HamiltonianWork

noncomputable section

universe u

structure SystemReservoirCoupling (FullState : Type u) where
  SystemPhase : Type u
  ReservoirPhase : Type u
  split : FullState ≃ SystemPhase × ReservoirPhase
  systemEnergy : Real → SystemPhase → Real
  reservoirEnergy : ReservoirPhase → Real
  interactionEnergy : SystemPhase → ReservoirPhase → Real

namespace SystemReservoirCoupling

def totalEnergy {FullState : Type u} (coupling : SystemReservoirCoupling FullState)
    (control : Real) (point : FullState) : Real :=
  coupling.systemEnergy control (coupling.split point).1 +
    coupling.reservoirEnergy (coupling.split point).2 +
    coupling.interactionEnergy (coupling.split point).1 (coupling.split point).2

def DescribesHamiltonian {n : Nat} (coupling : SystemReservoirCoupling (Phase n))
    (hamiltonian : Hamiltonian n) : Prop :=
  ∀ control point, hamiltonian.energy control point = coupling.totalEnergy control point

def systemControlDerivative {FullState : Type u}
    (coupling : SystemReservoirCoupling FullState) (control : Real) (point : FullState) : Real :=
  deriv (fun value => coupling.systemEnergy value (coupling.split point).1) control

theorem actual_system_control_derivative {n : Nat}
    (coupling : SystemReservoirCoupling (Phase n)) (hamiltonian : Hamiltonian n)
    (decomposition : coupling.DescribesHamiltonian hamiltonian) (control : Real) (point : Phase n)
    (differential : hamiltonian.DifferentialAt control point) :
    HasDerivAt (fun value => coupling.systemEnergy value (coupling.split point).1)
      (hamiltonian.controlGradient control point) control := by
  unfold Hamiltonian.DifferentialAt at differential
  have fullDerivative := differential.comp_hasDerivAt control
    ((hasDerivAt_id control).prodMk (hasDerivAt_const control point))
  have full : HasDerivAt (fun value => hamiltonian.energy value point)
      (hamiltonian.controlGradient control point) control := by
    simpa [canonicalDifferential] using fullDerivative
  have energyFunction : (fun value => coupling.systemEnergy value (coupling.split point).1) =
      (fun value => hamiltonian.energy value point -
        coupling.reservoirEnergy (coupling.split point).2 -
        coupling.interactionEnergy (coupling.split point).1 (coupling.split point).2) := by
    funext value
    rw [decomposition value point]
    dsimp [totalEnergy]
    ring
  rw [energyFunction]
  exact (full.sub_const _).sub_const _

variable {n : Nat}

def systemPower (coupling : SystemReservoirCoupling (Phase n))
    (history : SwitchingHistory n) (finalPoint : Phase n) (time : Real) : Real :=
  history.duration⁻¹ * coupling.systemControlDerivative (history.parameter time)
    (history.trajectory finalPoint time)

def systemWork (coupling : SystemReservoirCoupling (Phase n))
    (history : SwitchingHistory n) (finalPoint : Phase n) : Real :=
  ∫ time in (0 : Real)..history.duration, coupling.systemPower history finalPoint time

def systemEnergyChange (coupling : SystemReservoirCoupling (Phase n))
    (history : SwitchingHistory n) (finalPoint : Phase n) : Real :=
  coupling.systemEnergy 1 (coupling.split finalPoint).1 -
    coupling.systemEnergy 0 (coupling.split (history.evolution.symm finalPoint)).1

def reservoirEnergyChange (coupling : SystemReservoirCoupling (Phase n))
    (history : SwitchingHistory n) (finalPoint : Phase n) : Real :=
  coupling.reservoirEnergy (coupling.split finalPoint).2 -
    coupling.reservoirEnergy (coupling.split (history.evolution.symm finalPoint)).2

def interactionEnergyChange (coupling : SystemReservoirCoupling (Phase n))
    (history : SwitchingHistory n) (finalPoint : Phase n) : Real :=
  coupling.interactionEnergy (coupling.split finalPoint).1 (coupling.split finalPoint).2 -
    coupling.interactionEnergy (coupling.split (history.evolution.symm finalPoint)).1
      (coupling.split (history.evolution.symm finalPoint)).2

theorem controlled_system_power_equals_full_power
    (coupling : SystemReservoirCoupling (Phase n)) (history : SwitchingHistory n)
    (decomposition : coupling.DescribesHamiltonian history.hamiltonian)
    (physical : history.RealizesSwitching) (finalPoint : Phase n)
    (time : Real) (inside : time ∈ Set.Icc 0 history.duration) :
    coupling.systemPower history finalPoint time = history.power finalPoint time := by
  have derivative := coupling.actual_system_control_derivative history.hamiltonian decomposition
    (history.parameter time) (history.trajectory finalPoint time) ((physical.2 finalPoint).2.2.1 time inside).1
  exact congrArg (history.duration⁻¹ * ·) derivative.deriv

theorem controlled_system_power_is_integrable
    (coupling : SystemReservoirCoupling (Phase n)) (history : SwitchingHistory n)
    (decomposition : coupling.DescribesHamiltonian history.hamiltonian)
    (physical : history.RealizesSwitching) (finalPoint : Phase n) :
    IntervalIntegrable (coupling.systemPower history finalPoint) volume 0 history.duration := by
  apply (intervalIntegrable_congr (g := history.power finalPoint) ?_).mpr (physical.2 finalPoint).2.2.2
  intro time inside
  apply coupling.controlled_system_power_equals_full_power history decomposition physical finalPoint time
  rw [Set.uIoc_of_le physical.1.le] at inside
  exact ⟨inside.1.le, inside.2⟩

theorem controlled_system_work_equals_full_work
    (coupling : SystemReservoirCoupling (Phase n)) (history : SwitchingHistory n)
    (decomposition : coupling.DescribesHamiltonian history.hamiltonian)
    (physical : history.RealizesSwitching) (finalPoint : Phase n) :
    coupling.systemWork history finalPoint = history.work finalPoint := by
  apply intervalIntegral.integral_congr
  intro time inside
  exact coupling.controlled_system_power_equals_full_power history decomposition physical finalPoint time
    (by simpa [Set.uIcc_of_le physical.1.le] using inside)

theorem controlled_system_work_equals_total_energy_change
    (coupling : SystemReservoirCoupling (Phase n)) (history : SwitchingHistory n)
    (decomposition : coupling.DescribesHamiltonian history.hamiltonian)
    (physical : history.RealizesSwitching) (finalPoint : Phase n) :
    coupling.systemWork history finalPoint = history.hamiltonian.energy 1 finalPoint -
      history.hamiltonian.energy 0 (history.evolution.symm finalPoint) :=
  (coupling.controlled_system_work_equals_full_work history decomposition physical finalPoint).trans
    (history.actual_trajectory_work_equals_endpoint_energy_change physical finalPoint)

theorem controlled_work_resolves_all_three_energy_changes
    (coupling : SystemReservoirCoupling (Phase n)) (history : SwitchingHistory n)
    (decomposition : coupling.DescribesHamiltonian history.hamiltonian)
    (physical : history.RealizesSwitching) (finalPoint : Phase n) :
    coupling.systemWork history finalPoint = coupling.systemEnergyChange history finalPoint +
      coupling.reservoirEnergyChange history finalPoint + coupling.interactionEnergyChange history finalPoint := by
  rw [coupling.controlled_system_work_equals_total_energy_change history decomposition physical finalPoint,
    decomposition, decomposition]
  dsimp [totalEnergy, systemEnergyChange, reservoirEnergyChange, interactionEnergyChange]
  ring

theorem reservoir_and_interaction_exchange_obstruct_reduced_energy_work
    (coupling : SystemReservoirCoupling (Phase n)) (history : SwitchingHistory n)
    (decomposition : coupling.DescribesHamiltonian history.hamiltonian)
    (physical : history.RealizesSwitching) (finalPoint : Phase n)
    (exchange : coupling.reservoirEnergyChange history finalPoint +
      coupling.interactionEnergyChange history finalPoint ≠ 0) :
    coupling.systemWork history finalPoint ≠ coupling.systemEnergyChange history finalPoint := by
  have balance := coupling.controlled_work_resolves_all_three_energy_changes history decomposition physical finalPoint
  intro equality
  apply exchange
  linarith

end SystemReservoirCoupling
end
end PhysicsLogic.Papers.Jarzynski1997
