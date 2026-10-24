import PhysicsLogic.Framework.SupersymmetricVacuumEnergy

open PhysicsLogic.Framework.SupersymmetricOperator
open scoped BigOperators

variable {C S : Type} [Fintype C] [NormedAddCommGroup S] [InnerProductSpace Complex S]
variable (d : ChargeEnergyData C S) (s : S)

example : NormalizedAt s ↔ ‖s‖ = 1 := by rfl
example : d.hamiltonian =
    (d.normalization : Complex) • ∑ c, d.charge c * d.charge c := by rfl
example : d.energy s = (inner Complex s (d.hamiltonian s)).re := by rfl
example : d.SymmetricChargesAt ↔ ∀ c, (d.charge c).IsSymmetric := by rfl
example : d.CommonKernelAt s ↔ ∀ c, d.charge c s = 0 := by rfl
example : d.GroundStateAt s ↔ NormalizedAt s ∧
    ∀ t, NormalizedAt t → d.energy s ≤ d.energy t := by rfl
example : d.AttainedGroundEnergyAt 0 ↔
    ∃ t, d.GroundStateAt t ∧ d.energy t = 0 := by rfl
example : d.HasSupersymmetricState ↔ ∃ t, NormalizedAt t ∧ d.CommonKernelAt t := by rfl
example : d.NonvacuousUnbrokenChargeVacuumAt s ↔
    0 < d.normalization ∧ d.SymmetricChargesAt ∧
      NormalizedAt s ∧ d.CommonKernelAt s ∧ d.hamiltonian s = 0 ∧
        d.energy s = 0 ∧ d.GroundStateAt s := by rfl
