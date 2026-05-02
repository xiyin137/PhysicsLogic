import PhysicsLogic.QFT.Supersymmetry.Algebra

/-!
# Supersymmetric Quantum Mechanics Metadata
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Supersymmetry

open PhysicsLogic.PaperLogic

universe u v

/-- Supersymmetric quantum mechanics with typed state space, Hamiltonian, and
supercharges. Analytic hypotheses such as trace-class and discrete-spectrum
facts remain explicit support ids. -/
structure SUSYQuantumMechanics where
  id : String
  stateSpace : Z2GradedStateSpace.{u}
  algebra : SupersymmetryAlgebraData.{u, v} stateSpace
  traceClassSupport : SupportId
  discreteSpectrumSupport : SupportId
  vacuumCriterion : SupersymmetricVacuumCriterion.{u, v} stateSpace algebra
  notes : String := ""

def SUSYQuantumMechanics.Hamiltonian
    (system : SUSYQuantumMechanics.{u, v}) :
    system.stateSpace.State -> system.stateSpace.State :=
  system.algebra.hamiltonian

end PhysicsLogic.QFT.Supersymmetry
