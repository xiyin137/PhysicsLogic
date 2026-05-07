import PhysicsLogic.QFT.Supersymmetry.Algebra

/-!
# Supersymmetric Quantum Mechanics Metadata
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Supersymmetry

open PhysicsLogic.PaperLogic

universe u v

/-- Supersymmetric quantum mechanics with typed state space, Hamiltonian,
fermion parity, and selected supercharges. Analytic hypotheses such as
trace-class and discrete-spectrum facts remain explicit support ids. -/
structure SUSYQuantumMechanics where
  id : String
  stateSpace : Z2GradedStateSpace.{u}
  algebra : SupersymmetryAlgebraData.{u, v} stateSpace
  /-- The `(-1)^F` operator used in the Witten-index trace. It is kept as a
      named field so the paper-facing system exposes fermion parity directly. -/
  fermionParityOperator : stateSpace.State -> stateSpace.State
  fermionParityOperator_eq_grading :
    fermionParityOperator = stateSpace.parityOperator
  /-- The selected adjoint supercharge in the paper's normalization. -/
  selectedAdjointSupercharge : SuperchargeData stateSpace
  selectedAdjointSupercharge_mem :
    selectedAdjointSupercharge ∈ algebra.supercharges
  /-- Normalization relating `{Q, Q†}` to the Hamiltonian. Many physics
      conventions use `2`; some finite validation examples absorb the factor
      into `H`, so the scale is explicit rather than hidden in prose. -/
  selectedAnticommutatorScale : ℂ
  selectedAnticommutator_eq_scaledHamiltonian :
    letI := stateSpace.quantumStateSpace
    ∀ state,
      algebra.anticommutator
          algebra.selectedSupercharge selectedAdjointSupercharge state =
        selectedAnticommutatorScale • algebra.hamiltonian state
  traceClassSupport : SupportId
  discreteSpectrumSupport : SupportId
  vacuumCriterion : SupersymmetricVacuumCriterion.{u, v} stateSpace algebra
  notes : String := ""

namespace SUSYQuantumMechanics

theorem fermionParityOperator_eq_stateSpace
    (system : SUSYQuantumMechanics.{u, v}) :
    system.fermionParityOperator = system.stateSpace.parityOperator :=
  system.fermionParityOperator_eq_grading

theorem selectedAnticommutator_eq_scaledHamiltonian_apply
    (system : SUSYQuantumMechanics.{u, v}) :
    letI := system.stateSpace.quantumStateSpace
    ∀ state,
      system.algebra.anticommutator
          system.algebra.selectedSupercharge
          system.selectedAdjointSupercharge state =
        system.selectedAnticommutatorScale •
          system.algebra.hamiltonian state :=
  system.selectedAnticommutator_eq_scaledHamiltonian

end SUSYQuantumMechanics

end PhysicsLogic.QFT.Supersymmetry
