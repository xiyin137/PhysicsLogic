import PhysicsLogic.Papers.WittenIndex1982.PeriodicModes

open PhysicsLogic.Papers.WittenIndex1982.PeriodicModes

example : ∀ {rank : Nat} (basis : Matrix (Fin rank) (Fin rank) Real) (length coupling : Real),
    0 < length → ∀ wave : CartanWave rank,
      printedCartanEnergy basis length coupling wave = coupling / length * cartanLevel basis wave :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicModes.printed_cartan_energy_has_the_source_scale

example : ∀ (rank : Nat) (basis : Matrix (Fin rank) (Fin rank) Real) (length coupling : Real),
    printedCartanEnergy basis length coupling (0 : CartanWave rank) = 0 :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicModes.the_zero_fourier_label_has_zero_cartan_energy

example : ∀ {rank : Nat} (spectrum : Spectrum rank) (length cutoff : Real),
    spectrum.WeakAt → spectrum.RealizesPrintedCartanHamiltonian length → 0 ≤ cutoff →
      ∀ wave : CartanWave rank, cartanLevel spectrum.periodBasis wave ≤ cutoff →
        spectrum.cartanEnergy wave ≤ spectrum.relativeTolerance * cutoff / length :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicModes.a_fixed_cartan_cutoff_has_a_quantitative_scale_bound

example : Diagnostic.spectrum.WeakAt ∧ Diagnostic.spectrum.HasDiscardedMomentumGap 1 ∧
    Diagnostic.spectrum.RealizesPrintedCartanHamiltonian 1 ∧
      nonzeroMomentumThreshold 1 < Diagnostic.spectrum.cartanEnergy Diagnostic.highCartanWave :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicModes.Diagnostic.small_coupling_does_not_put_every_cartan_level_below_the_hard_threshold

#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicModes.Diagnostic.small_coupling_does_not_put_every_cartan_level_below_the_hard_threshold
