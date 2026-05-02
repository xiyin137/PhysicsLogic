import PhysicsLogic.QFT.Supersymmetry.PairedSpectrum
import PhysicsLogic.Philosophy.Relations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Basic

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
open PhysicsLogic.Philosophy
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

/-- The finite-cutoff supertrace sequence converges to the Witten index `1`.

For this finite-spectrum model the convergence is stronger than an asymptotic
statement: every cutoff already has value `1`, so no additional analytic
assumption is smuggled into the limit. -/
theorem cutoffSupertrace_tendsto_one (beta : PositiveOscillatorBeta) :
    Filter.Tendsto (fun cutoff : ℕ => cutoffSupertrace beta cutoff)
      Filter.atTop (nhds (1 : ℝ)) := by
  exact tendsto_const_nhds.congr
    (fun cutoff => (cutoffSupertrace_eq_one beta cutoff).symm)

/-- Finite cutoff oscillator states: the unpaired bosonic vacuum plus one
bosonic and one fermionic state for each positive level below the cutoff. -/
inductive CutoffOscillatorState (cutoff : ℕ) where
  | zeroBoson : CutoffOscillatorState cutoff
  | positiveBoson : Fin cutoff -> CutoffOscillatorState cutoff
  | positiveFermion : Fin cutoff -> CutoffOscillatorState cutoff
deriving DecidableEq, Repr

/-- Energy of a finite cutoff oscillator state. -/
def cutoffStateEnergy {cutoff : ℕ} :
    CutoffOscillatorState cutoff -> ℝ
  | .zeroBoson => 0
  | .positiveBoson level => (level.val + 1 : ℝ)
  | .positiveFermion level => (level.val + 1 : ℝ)

/-- Bosonic sector of the finite cutoff oscillator. -/
inductive CutoffBosonicSector {cutoff : ℕ} :
    CutoffOscillatorState cutoff -> Prop where
  | zero : CutoffBosonicSector CutoffOscillatorState.zeroBoson
  | positive (level : Fin cutoff) :
      CutoffBosonicSector (CutoffOscillatorState.positiveBoson level)

/-- Witness that a finite cutoff oscillator state is a positive fermionic
level below the cutoff. -/
structure CutoffFermionicSectorWitness {cutoff : ℕ}
    (state : CutoffOscillatorState cutoff) where
  /-- The positive fermionic level represented by this state. -/
  level : Fin cutoff
  /-- The selected state is precisely the positive fermion at `level`. -/
  state_eq : state = CutoffOscillatorState.positiveFermion level

/-- Fermionic sector of the finite cutoff oscillator: precisely the positive
fermionic levels below the cutoff. -/
abbrev CutoffFermionicSector {cutoff : ℕ}
    (state : CutoffOscillatorState cutoff) :=
  Nonempty (CutoffFermionicSectorWitness state)

/-- The finite cutoff oscillator has exactly one zero-energy state, the
unpaired bosonic vacuum. -/
theorem cutoffStateEnergy_eq_zero_iff {cutoff : ℕ}
    (state : CutoffOscillatorState cutoff) :
    cutoffStateEnergy state = 0 ↔
      state = CutoffOscillatorState.zeroBoson := by
  cases state with
  | zeroBoson =>
      simp [cutoffStateEnergy]
  | positiveBoson level =>
      constructor
      · intro h
        have hpos : 0 < ((level.val + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_pos level.val
        exfalso
        exact (ne_of_gt hpos) (by simpa [cutoffStateEnergy] using h)
      · intro h
        cases h
  | positiveFermion level =>
      constructor
      · intro h
        have hpos : 0 < ((level.val + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_pos level.val
        exfalso
        exact (ne_of_gt hpos) (by simpa [cutoffStateEnergy] using h)
      · intro h
        cases h

theorem cutoffZeroEnergy_unique (cutoff : ℕ) :
    ∃! state : CutoffOscillatorState cutoff, cutoffStateEnergy state = 0 := by
  refine ⟨CutoffOscillatorState.zeroBoson, rfl, ?_⟩
  intro state h_zero
  exact (cutoffStateEnergy_eq_zero_iff state).mp h_zero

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
    FiniteBlockPairedSpectrum.{0, 0, 0, 0} PositiveOscillatorBeta where
  PositiveLevel := Fin cutoff
  fintypePositiveLevel := inferInstance
  BosonicZeroMode := PUnit
  FermionicZeroMode := Fin 0
  bosonicZeroModeFintype := inferInstance
  fermionicZeroModeFintype := inferInstance
  betaValue := fun beta => beta.value
  block := fun level => cutoffPairingBlock level.val
  block_energy_nonnegative := by
    intro level
    have hpos : 0 < ((level.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos level.val
    simpa [cutoffPairingBlock] using le_of_lt hpos
  support :=
    mkSupportId "examples.susy_harmonic_oscillator.cutoff_block_spectrum"

/-- The finite block spectrum computes the zero-mode index as the single bosonic
vacuum contribution. -/
theorem cutoffBlockPairedSpectrum_zeroModeIndex_eq_one
    (cutoff : ℕ) :
    ((cutoffBlockPairedSpectrum cutoff).toFinitePairedSpectrum).zeroModeIndex =
      (1 : Int) := by
  rw [FiniteBlockPairedSpectrum.toFinitePairedSpectrum_zeroModeIndex_eq
    (cutoffBlockPairedSpectrum cutoff)]
  simp [cutoffBlockPairedSpectrum,
    FiniteBlockPairedSpectrum.bosonicZeroModes,
    FiniteBlockPairedSpectrum.fermionicZeroModes]

/-- Ground-state interpretation of the finite cutoff spectrum.  The unique
zero-mode sector is mapped to the explicit bosonic vacuum state. -/
noncomputable def cutoffGroundStateSpectrum
    (cutoff : ℕ) :
    FiniteBlockGroundStateSpectrum.{0, 0, 0, 0} PositiveOscillatorBeta where
  toFiniteBlockPairedSpectrum := cutoffBlockPairedSpectrum cutoff
  State := CutoffOscillatorState cutoff
  stateEnergy := cutoffStateEnergy
  stateEnergy_nonnegative := by
    intro state
    cases state with
    | zeroBoson =>
        simp [cutoffStateEnergy]
    | positiveBoson level =>
        have hpos : 0 < ((level.val + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_pos level.val
        simpa [cutoffStateEnergy] using le_of_lt hpos
    | positiveFermion level =>
        have hpos : 0 < ((level.val + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_pos level.val
        simpa [cutoffStateEnergy] using le_of_lt hpos
  bosonicZeroModeState := fun _ => CutoffOscillatorState.zeroBoson
  fermionicZeroModeState := fun mode => Fin.elim0 mode
  bosonicZeroMode_zeroEnergy := by
    intro mode
    cases mode
    rfl
  fermionicZeroMode_zeroEnergy := by
    intro mode
    exact Fin.elim0 mode

/-- The block-paired finite-spectrum machinery also computes each cutoff trace
as the integer index `1`. -/
theorem cutoffBlockPairedSpectrum_trace_eq_one
    (beta : PositiveOscillatorBeta) (cutoff : ℕ) :
    ((cutoffBlockPairedSpectrum cutoff).toFinitePairedSpectrum).gradedTraceReal beta =
      (1 : ℝ) := by
  have h_spectrum_trace :
      ((cutoffBlockPairedSpectrum cutoff).toFinitePairedSpectrum).gradedTraceReal beta =
        (((cutoffBlockPairedSpectrum cutoff).toFinitePairedSpectrum).zeroModeIndex : ℝ) :=
    (cutoffBlockPairedSpectrum cutoff).gradedTraceReal_eq_zeroModeIndex_from_blocks beta
  have h_spectrum_index :
      ((cutoffBlockPairedSpectrum cutoff).toFinitePairedSpectrum).zeroModeIndex =
        (1 : Int) :=
    cutoffBlockPairedSpectrum_zeroModeIndex_eq_one cutoff
  calc
    ((cutoffBlockPairedSpectrum cutoff).toFinitePairedSpectrum).gradedTraceReal beta =
        (((cutoffBlockPairedSpectrum cutoff).toFinitePairedSpectrum).zeroModeIndex : ℝ) :=
      h_spectrum_trace
    _ = (1 : ℝ) := by
      exact_mod_cast h_spectrum_index

/-- The block-paired finite-spectrum traces converge to `1` along cutoffs.

This is the paper-facing cutoff-limit form of the harmonic-oscillator
calculation: the imported finite block theorem proves the trace value exactly
at every cutoff, and hence proves the limit. -/
theorem cutoffBlockPairedSpectrum_trace_tendsto_one
    (beta : PositiveOscillatorBeta) :
    Filter.Tendsto
      (fun cutoff : ℕ =>
        ((cutoffBlockPairedSpectrum cutoff).toFinitePairedSpectrum).gradedTraceReal beta)
      Filter.atTop (nhds (1 : ℝ)) := by
  exact tendsto_const_nhds.congr
    (fun cutoff => (cutoffBlockPairedSpectrum_trace_eq_one beta cutoff).symm)

/-- The cutoff block spectra form a typed limit relation to the integer Witten
index `1`, tested by the finite real graded trace at every positive inverse
temperature. -/
noncomputable def cutoffBlockTraceLimitToIndexOne :
    IsLimitOf ℕ
      (FiniteBlockPairedSpectrum.{0, 0, 0, 0} PositiveOscillatorBeta)
      Int PositiveOscillatorBeta where
  filter := Filter.atTop
  approximants := cutoffBlockPairedSpectrum
  target := (1 : Int)
  approxValue := fun spectrum beta =>
    spectrum.toFinitePairedSpectrum.gradedTraceReal beta
  targetValue := fun index _ => (index : ℝ)
  tendsTo := by
    intro beta
    simpa using cutoffBlockPairedSpectrum_trace_tendsto_one beta

/-- The nonzero cutoff index produces an actual zero-energy oscillator state
in the bosonic sector. -/
theorem cutoffBlockSpectrum_nonzeroIndex_zeroEnergyState
    (cutoff : ℕ) :
    ∃ state : CutoffOscillatorState cutoff,
      cutoffStateEnergy state = 0 ∧
        (CutoffBosonicSector state ∨ CutoffFermionicSector state) := by
  let spectrum : FiniteBlockPairedSpectrum.{0, 0, 0, 0} PositiveOscillatorBeta :=
    cutoffBlockPairedSpectrum cutoff
  let ground : FiniteBlockGroundStateSpectrum.{0, 0, 0, 0} PositiveOscillatorBeta :=
    cutoffGroundStateSpectrum cutoff
  have h_nonzero :
      (spectrum.toFinitePairedSpectrum).zeroModeIndex ≠ 0 := by
    rw [cutoffBlockPairedSpectrum_zeroModeIndex_eq_one cutoff]
    norm_num
  rcases
    FiniteBlockGroundStateSpectrum.zeroModeIndex_nonzero_implies_zeroEnergyState
      ground h_nonzero with
    ⟨state, hzero, hmode⟩
  refine ⟨state, hzero.state_energy_zero, ?_⟩
  cases hmode with
  | bosonic h_boson =>
      rcases h_boson with ⟨witness⟩
      cases witness.mode
      rw [witness.state_eq]
      exact Or.inl CutoffBosonicSector.zero
  | fermionic h_fermion =>
      rcases h_fermion with ⟨witness⟩
      exact Fin.elim0 witness.mode

/-- The computed nonzero finite graded trace itself produces a zero-energy
oscillator state; the proof factors through the reusable finite trace-to-ground
state theorem rather than inserting a separate nonzero-index assumption. -/
theorem cutoffBlockSpectrum_nonzeroTrace_zeroEnergyState
    (beta : PositiveOscillatorBeta) (cutoff : ℕ) :
    ∃ state : CutoffOscillatorState cutoff,
      cutoffStateEnergy state = 0 ∧
        (CutoffBosonicSector state ∨ CutoffFermionicSector state) := by
  have h_trace_ne :
      ((cutoffGroundStateSpectrum cutoff).toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).gradedTraceReal
          beta ≠ 0 := by
    intro h_trace_zero
    have h_trace_one :
        ((cutoffGroundStateSpectrum cutoff).toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).gradedTraceReal
            beta = (1 : ℝ) :=
      cutoffBlockPairedSpectrum_trace_eq_one beta cutoff
    rw [h_trace_one] at h_trace_zero
    norm_num at h_trace_zero
  rcases
    FiniteBlockGroundStateSpectrum.zeroEnergyState_of_gradedTraceReal_ne_zero
      (cutoffGroundStateSpectrum cutoff) beta h_trace_ne with
    ⟨state, hzero, hmode⟩
  refine ⟨state, hzero.state_energy_zero, ?_⟩
  cases hmode with
  | bosonic h_boson =>
      rcases h_boson with ⟨witness⟩
      cases witness.mode
      rw [witness.state_eq]
      exact Or.inl CutoffBosonicSector.zero
  | fermionic h_fermion =>
      rcases h_fermion with ⟨witness⟩
      exact Fin.elim0 witness.mode

end PhysicsLogic.Examples.SUSYHarmonicOscillator
