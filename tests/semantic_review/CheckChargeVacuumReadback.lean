import PhysicsLogic.Framework.SupersymmetricVacuumEnergy

open PhysicsLogic.Framework.SupersymmetricOperator

variable {C S : Type} [Fintype C] [NormedAddCommGroup S] [InnerProductSpace Complex S]

example : ∀ (d : ChargeEnergyData C S) (s : S),
    d.NonvacuousUnbrokenChargeVacuumAt s ↔
      0 < d.normalization ∧ (∀ c, (d.charge c).IsSymmetric) ∧
        ‖s‖ = 1 ∧ ∀ c, d.charge c s = 0 :=
  ChargeEnergyData.nonvacuous_charge_vacuum_iff_positive_symmetric_normalized_kernel

#print axioms ChargeEnergyData.nonvacuous_charge_vacuum_iff_positive_symmetric_normalized_kernel
