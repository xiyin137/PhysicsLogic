import PhysicsLogic.QFT.Supersymmetry.PairedSpectrum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# SUSY Harmonic Oscillator Cutoff Trace

This file proves the exact finite-cutoff cancellation pattern of the
supersymmetric harmonic oscillator spectrum.  It is deliberately a cutoff
theorem: the full infinite trace requires a separate convergence and limit
argument.  The cutoff already captures the core Witten-index cancellation:
the bosonic zero mode survives, while each positive bosonic level is canceled
by its fermionic partner.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.SUSYHarmonicOscillator

open PhysicsLogic.PaperLogic
open PhysicsLogic.QFT.Supersymmetry

/-- Positive inverse temperature for oscillator trace cutoffs. -/
structure PositiveOscillatorBeta where
  value : ℝ
  positive : 0 < value

/-- Boltzmann weight for the oscillator level `n`. -/
noncomputable def oscillatorBoltzmannWeight
    (beta : PositiveOscillatorBeta) (n : ℕ) : ℝ :=
  Real.exp (-(beta.value) * (n : ℝ))

/-- Bosonic contribution through energy level `cutoff`. -/
noncomputable def cutoffBosonicTrace
    (beta : PositiveOscillatorBeta) (cutoff : ℕ) : ℝ :=
  (Finset.range (cutoff + 1)).sum fun n => oscillatorBoltzmannWeight beta n

/-- Fermionic contribution through the paired positive levels `1, ..., cutoff`. -/
noncomputable def cutoffFermionicTrace
    (beta : PositiveOscillatorBeta) (cutoff : ℕ) : ℝ :=
  (Finset.range cutoff).sum fun n => oscillatorBoltzmannWeight beta (n + 1)

/-- Finite cutoff supertrace for the SUSY oscillator spectrum. -/
noncomputable def cutoffSupertrace
    (beta : PositiveOscillatorBeta) (cutoff : ℕ) : ℝ :=
  cutoffBosonicTrace beta cutoff - cutoffFermionicTrace beta cutoff

/-- Exact finite-cutoff cancellation for the SUSY harmonic oscillator spectrum.

The bosonic level `0` remains unpaired; every positive bosonic level included in
this cutoff is canceled by the fermionic level one step lower. -/
theorem cutoffSupertrace_eq_one
    (beta : PositiveOscillatorBeta) (cutoff : ℕ) :
    cutoffSupertrace beta cutoff = 1 := by
  unfold cutoffSupertrace
  induction cutoff with
  | zero =>
      simp [cutoffBosonicTrace, cutoffFermionicTrace,
        oscillatorBoltzmannWeight]
  | succ cutoff ih =>
      simpa [cutoffBosonicTrace, cutoffFermionicTrace, Finset.sum_range_succ,
        oscillatorBoltzmannWeight, Nat.cast_add, Nat.cast_one,
        add_sub_add_right_eq_sub] using ih

/-- The finite cutoff supertrace is integer-valued, with value `1`. -/
theorem cutoffSupertrace_integerValued
    (beta : PositiveOscillatorBeta) (cutoff : ℕ) :
    ∃ index : Int, cutoffSupertrace beta cutoff = (index : ℝ) := by
  exact ⟨1, by simpa using cutoffSupertrace_eq_one beta cutoff⟩

/-- One paired positive oscillator level as a finite SUSY pairing block. -/
private noncomputable def cutoffPairingBlock
    (level : ℕ) : NonzeroEnergySUSYPairingBlock where
  BosonicEigenspace := PUnit
  FermionicEigenspace := PUnit
  bosonicFintype := inferInstance
  fermionicFintype := inferInstance
  energy := (level + 1 : ℝ)
  energy_ne_zero := by
    have hpos : 0 < (level + 1 : ℝ) := by
      exact_mod_cast Nat.succ_pos level
    exact ne_of_gt hpos
  superchargeMap := fun _ => PUnit.unit
  adjointSuperchargeMap := fun _ => PUnit.unit
  adjoint_supercharge_left_inverse := by
    intro mode
    cases mode
    rfl
  supercharge_adjoint_left_inverse := by
    intro mode
    cases mode
    rfl

/-- The first `cutoff` positive oscillator levels as concrete block-paired
finite spectral data.

This is a cutoff object, not the full analytic harmonic oscillator trace. -/
noncomputable def cutoffBlockPairedSpectrum
    (cutoff : ℕ) :
    FiniteBlockPairedSpectrum.{0, 0} PositiveOscillatorBeta where
  PositiveLevel := Fin cutoff
  fintypePositiveLevel := inferInstance
  BosonicZeroMode := PUnit
  FermionicZeroMode := Fin 0
  bosonicZeroModeFintype := inferInstance
  fermionicZeroModeFintype := inferInstance
  betaValue := fun beta => beta.value
  positiveBeta := fun beta => 0 < beta.value
  positiveBeta_value_pos := by
    intro beta h
    exact h
  block := fun level => cutoffPairingBlock level.val
  block_energy_nonnegative := by
    intro level
    have hpos : 0 < ((level.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos level.val
    simpa [cutoffPairingBlock] using le_of_lt hpos
  support :=
    mkSupportId "examples.susy_harmonic_oscillator.cutoff_block_spectrum"

/-- The block-paired finite-spectrum machinery also computes each cutoff trace
as the integer index `1`. -/
theorem cutoffBlockPairedSpectrum_trace_eq_one
    (beta : PositiveOscillatorBeta) (cutoff : ℕ) :
    ((cutoffBlockPairedSpectrum cutoff).toFinitePairedSpectrum).gradedTraceReal beta =
      (1 : ℝ) := by
  calc
    ((cutoffBlockPairedSpectrum cutoff).toFinitePairedSpectrum).gradedTraceReal beta =
        (((cutoffBlockPairedSpectrum cutoff).toFinitePairedSpectrum).zeroModeIndex : ℝ) :=
      (cutoffBlockPairedSpectrum cutoff).gradedTraceReal_eq_zeroModeIndex_from_blocks beta
    _ = (1 : ℝ) := by
      simp [cutoffBlockPairedSpectrum, FinitePairedSpectrum.zeroModeIndex,
        FiniteBlockPairedSpectrum.toFinitePairedSpectrum,
        FiniteBlockPairedSpectrum.bosonicZeroModes,
        FiniteBlockPairedSpectrum.fermionicZeroModes]

end PhysicsLogic.Examples.SUSYHarmonicOscillator
