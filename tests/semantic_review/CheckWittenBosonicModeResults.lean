import PhysicsLogic.Papers.WittenIndex1982.PeriodicModes

open PhysicsLogic.Papers.WittenIndex1982.PeriodicModes

example : ∀ {rank : Nat} (basis : Matrix (Fin rank) (Fin rank) Real)
    (length coupling : Real), 0 < length → 0 < coupling → basis.det ≠ 0 →
      ∀ wave : CartanWave rank, printedCartanEnergy basis length coupling wave = 0 ↔ wave = 0 :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicModes.printed_cartan_energy_vanishes_iff_zero_wave

example : ∀ {rank : Nat} (spectrum : Spectrum rank) (length : Real),
    0 < spectrum.squaredCoupling → spectrum.RealizesPrintedCartanHamiltonian length →
      spectrum.bosonicZeroModeCount = 1 :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicModes.Spectrum.the_printed_hamiltonian_has_exactly_one_bosonic_zero_mode

example : ∀ {rank : Nat} (spectrum : Spectrum rank) (length : Real),
    0 < spectrum.squaredCoupling → spectrum.RealizesPrintedCartanHamiltonian length →
      ∀ wave : CartanWave rank, spectrum.cartanEnergy wave = 0 →
        ∀ coordinates, cartanProfile spectrum.periodBasis length wave coordinates = 1 :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicModes.Spectrum.the_unique_zero_fourier_mode_has_constant_profile

example : Diagnostic.zeroCouplingSpectrum.HasDiscardedMomentumGap 1 ∧
    Diagnostic.zeroCouplingSpectrum.RealizesPrintedCartanHamiltonian 1 ∧
    Diagnostic.firstCartanWave ≠ 0 ∧
    Diagnostic.zeroCouplingSpectrum.cartanEnergy 0 = 0 ∧
    Diagnostic.zeroCouplingSpectrum.cartanEnergy Diagnostic.firstCartanWave = 0 ∧
    cartanProfile 1 1 0 Diagnostic.halfPeriodCoordinates = 1 ∧
    cartanProfile 1 1 Diagnostic.firstCartanWave Diagnostic.halfPeriodCoordinates = -1 ∧
    ¬Diagnostic.zeroCouplingSpectrum.WeakAt :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicModes.Diagnostic.positive_box_and_hard_gap_do_not_make_zero_coupling_zero_mode_unique

#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicModes.printed_cartan_energy_vanishes_iff_zero_wave
#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicModes.Spectrum.the_printed_hamiltonian_has_exactly_one_bosonic_zero_mode
#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicModes.Spectrum.the_unique_zero_fourier_mode_has_constant_profile
#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicModes.Diagnostic.positive_box_and_hard_gap_do_not_make_zero_coupling_zero_mode_unique
