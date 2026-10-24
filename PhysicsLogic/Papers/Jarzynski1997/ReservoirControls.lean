import PhysicsLogic.Papers.Jarzynski1997.SystemReservoirWork
import PhysicsLogic.Papers.Jarzynski1997.HamiltonianControls

/-! An initial-energy match cannot replace the full control-family
decomposition. This linear diagnostic makes no canonical-ensemble claim. -/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Jarzynski1997.ReservoirCountermodels

open HamiltonianWork

noncomputable section

def initialOnly : SystemReservoirCoupling (Phase 1) where
  SystemPhase := Phase 1
  ReservoirPhase := Unit
  split :=
    { toFun := fun point => (point, ())
      invFun := fun point => point.1
      left_inv := fun _ => rfl
      right_inv := fun point => by cases point; rfl }
  systemEnergy := fun _ point => point.2 0
  reservoirEnergy := fun _ => 0
  interactionEnergy := fun _ _ => 0

def InitialEnergyMatch : Prop :=
  (∀ point, HamiltonianCountermodels.linearHamiltonian.energy 0 point = initialOnly.totalEnergy 0 point) ∧
    ∀ control point, HamiltonianCountermodels.linearHamiltonian.DifferentialAt control point

theorem the_initial_match_retains_actual_hamiltonian_derivatives : InitialEnergyMatch :=
  ⟨fun _ => by dsimp [HamiltonianCountermodels.linearHamiltonian, initialOnly,
    SystemReservoirCoupling.totalEnergy]; ring, HamiltonianCountermodels.the_control_gradients_are_actual⟩

theorem initial_energy_matching_does_not_supply_a_control_family :
    InitialEnergyMatch ∧ ¬initialOnly.DescribesHamiltonian HamiltonianCountermodels.linearHamiltonian := by
  refine ⟨the_initial_match_retains_actual_hamiltonian_derivatives, ?_⟩
  intro family
  have mismatch := family 1 (0 : Phase 1)
  change (1 : Real) + 0 = 0 + 0 + 0 at mismatch
  norm_num at mismatch

theorem actual_system_and_full_control_derivatives_disagree :
    initialOnly.systemControlDerivative 0 (0 : Phase 1) = 0 ∧
      HamiltonianCountermodels.linearHamiltonian.controlGradient 0 (0 : Phase 1) = 1 := by
  simp [SystemReservoirCoupling.systemControlDerivative, initialOnly,
    HamiltonianCountermodels.linearHamiltonian]

end
end PhysicsLogic.Papers.Jarzynski1997.ReservoirCountermodels
