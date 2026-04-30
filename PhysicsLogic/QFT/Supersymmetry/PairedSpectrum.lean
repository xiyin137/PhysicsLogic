import PhysicsLogic.QFT.Supersymmetry.Index
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Option

/-!
# Paired Spectra and Witten-Index Derivations

The Witten index is useful because positive-energy boson/fermion pairs cancel
in the graded trace.  This file proves that cancellation for finite spectral
data with explicit real energy levels and the Boltzmann factor `exp(-βE)`.
It is intentionally finite, but it is a real derivation layer rather than
another support slot: given multiplicity pairing away from zero energy, the
real regulated trace equals the integer zero-mode index and is independent of
the trace parameter.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Supersymmetry

open PhysicsLogic.PaperLogic
open scoped BigOperators

universe u v w

/-- Finite spectral data for a Witten-index computation.

The fields carry the physical structure used by the cancellation proof:
real nonnegative energies, a zero-energy predicate identified with `E = 0`,
and boson/fermion multiplicities paired away from zero energy. Positive trace
parameters are the canonical inequality `0 < betaValue beta`, not a supplied
predicate. -/
structure FinitePairedSpectrum (Beta : Type v) where
  EnergyLevel : Type u
  fintypeEnergy : Fintype EnergyLevel
  zeroEnergy : EnergyLevel -> Prop
  decidableZeroEnergy : DecidablePred zeroEnergy
  betaValue : Beta -> ℝ
  energy : EnergyLevel -> ℝ
  energy_nonnegative : ∀ level, 0 ≤ energy level
  zeroEnergy_iff_energy_zero :
    ∀ level, zeroEnergy level ↔ energy level = 0
  bosonicMultiplicity : EnergyLevel -> Nat
  fermionicMultiplicity : EnergyLevel -> Nat
  positiveEnergy_pairing :
    ∀ level, ¬ zeroEnergy level ->
      bosonicMultiplicity level = fermionicMultiplicity level
  zeroModeIndexValue : Int
  zeroModeIndex_eq :
    zeroModeIndexValue =
      letI : Fintype EnergyLevel := fintypeEnergy
      letI : DecidablePred zeroEnergy := decidableZeroEnergy
      ∑ level,
        if zeroEnergy level then
          Int.ofNat (bosonicMultiplicity level) -
            Int.ofNat (fermionicMultiplicity level)
        else
          0
  support : SupportId

/-- Finite Witten-index spectral data whose positive-energy levels are not
bare multiplicity fields: each positive level carries an actual finite SUSY
pairing block.  The construction below turns this into a
`FinitePairedSpectrum` and derives the positive-level multiplicity equality
from the block bijection theorem in `Supersymmetry.Algebra`. -/
structure FiniteBlockPairedSpectrum (Beta : Type v) where
  PositiveLevel : Type u
  fintypePositiveLevel : Fintype PositiveLevel
  BosonicZeroMode : Type u
  FermionicZeroMode : Type u
  bosonicZeroModeFintype : Fintype BosonicZeroMode
  fermionicZeroModeFintype : Fintype FermionicZeroMode
  betaValue : Beta -> ℝ
  block : PositiveLevel -> NonzeroEnergySUSYPairingBlock
  block_energy_nonnegative : ∀ level, 0 ≤ (block level).energy
  support : SupportId

/-- A finite block-paired spectrum whose zero-mode sectors are tied to actual
states.  This is the finite ground-state bridge needed for the Witten-index
obstruction: a nonzero index should produce a zero-energy state, not merely a
positive cardinality. -/
structure FiniteBlockGroundStateSpectrum (Beta : Type v)
    extends FiniteBlockPairedSpectrum.{u, v} Beta where
  State : Type u
  zeroEnergyCondition : State -> Prop
  stateEnergy : State -> ℝ
  zeroEnergy_iff_stateEnergy_zero :
    ∀ state, zeroEnergyCondition state ↔ stateEnergy state = 0
  bosonicZeroModeState : BosonicZeroMode -> State
  fermionicZeroModeState : FermionicZeroMode -> State
  bosonicZeroMode_zeroEnergy :
    ∀ mode, zeroEnergyCondition (bosonicZeroModeState mode)
  fermionicZeroMode_zeroEnergy :
    ∀ mode, zeroEnergyCondition (fermionicZeroModeState mode)

namespace FinitePairedSpectrum

/-- Positive trace parameters for finite paired spectra are exactly positive
real values of the supplied regulator map. -/
def positiveBeta {Beta : Type v}
    (spectrum : FinitePairedSpectrum.{u, v} Beta) (beta : Beta) : Prop :=
  0 < spectrum.betaValue beta

end FinitePairedSpectrum

namespace FiniteBlockPairedSpectrum

/-- Positive trace parameters for block-paired spectra are exactly positive
real values of the supplied regulator map. -/
def positiveBeta {Beta : Type v}
    (spectrum : FiniteBlockPairedSpectrum.{u, v} Beta) (beta : Beta) : Prop :=
  0 < spectrum.betaValue beta

/-- The number of bosonic zero modes is the cardinality of the typed finite
zero-mode sector, not an independent numeric field. -/
noncomputable def bosonicZeroModes {Beta : Type v}
    (spectrum : FiniteBlockPairedSpectrum.{u, v} Beta) : Nat :=
  letI : Fintype spectrum.BosonicZeroMode := spectrum.bosonicZeroModeFintype
  Fintype.card spectrum.BosonicZeroMode

/-- The number of fermionic zero modes is the cardinality of the typed finite
zero-mode sector, not an independent numeric field. -/
noncomputable def fermionicZeroModes {Beta : Type v}
    (spectrum : FiniteBlockPairedSpectrum.{u, v} Beta) : Nat :=
  letI : Fintype spectrum.FermionicZeroMode := spectrum.fermionicZeroModeFintype
  Fintype.card spectrum.FermionicZeroMode

/-- Convert a spectrum built from positive-energy SUSY pairing blocks into the
finite paired-spectrum interface.  The unique `none` level is the zero-energy
sector; `some level` ranges over positive paired blocks. -/
noncomputable def toFinitePairedSpectrum {Beta : Type v}
    (spectrum : FiniteBlockPairedSpectrum.{u, v} Beta) :
    FinitePairedSpectrum.{u, v} Beta where
  EnergyLevel := Option spectrum.PositiveLevel
  fintypeEnergy := by
    letI : Fintype spectrum.PositiveLevel := spectrum.fintypePositiveLevel
    infer_instance
  zeroEnergy := fun
    | none => True
    | some _ => False
  decidableZeroEnergy := by
    intro level
    cases level <;> infer_instance
  betaValue := spectrum.betaValue
  energy := fun
    | none => 0
    | some level => (spectrum.block level).energy
  energy_nonnegative := by
    intro level
    cases level with
    | none => simp
    | some level => exact spectrum.block_energy_nonnegative level
  zeroEnergy_iff_energy_zero := by
    intro level
    cases level with
    | none => simp
    | some level =>
        simp
        exact (spectrum.block level).energy_ne_zero
  bosonicMultiplicity := fun
    | none => spectrum.bosonicZeroModes
    | some level =>
        letI : Fintype (spectrum.block level).BosonicEigenspace :=
          (spectrum.block level).bosonicFintype
        Fintype.card (spectrum.block level).BosonicEigenspace
  fermionicMultiplicity := fun
    | none => spectrum.fermionicZeroModes
    | some level =>
        letI : Fintype (spectrum.block level).FermionicEigenspace :=
          (spectrum.block level).fermionicFintype
        Fintype.card (spectrum.block level).FermionicEigenspace
  positiveEnergy_pairing := by
    intro level h_positive
    cases level with
    | none => exact False.elim (h_positive trivial)
    | some level =>
        exact (spectrum.block level).bosonic_card_eq_fermionic
  zeroModeIndexValue := Int.ofNat spectrum.bosonicZeroModes -
    Int.ofNat spectrum.fermionicZeroModes
  zeroModeIndex_eq := by
    classical
    letI : Fintype spectrum.PositiveLevel := spectrum.fintypePositiveLevel
    rw [univ_option]
    simp [Finset.insertNone]
  support := spectrum.support

/-- At a positive level supplied by a SUSY pairing block, the bosonic and
fermionic multiplicities are derived from the block equivalence, not asserted
as an independent spectrum field. -/
theorem positiveLevel_pairing_from_block {Beta : Type v}
    (spectrum : FiniteBlockPairedSpectrum.{u, v} Beta)
    (level : spectrum.PositiveLevel) :
    (spectrum.toFinitePairedSpectrum).bosonicMultiplicity (some level) =
      (spectrum.toFinitePairedSpectrum).fermionicMultiplicity (some level) := by
  exact (spectrum.block level).bosonic_card_eq_fermionic

end FiniteBlockPairedSpectrum

namespace FinitePairedSpectrum

/-- Boson-minus-fermion multiplicity at a spectral level. -/
def levelImbalanceInt {Beta : Type v}
    (spectrum : FinitePairedSpectrum.{u, v} Beta)
    (level : spectrum.EnergyLevel) : Int :=
  Int.ofNat (spectrum.bosonicMultiplicity level) -
    Int.ofNat (spectrum.fermionicMultiplicity level)

/-- Boson-minus-fermion multiplicity, viewed in the real trace formula. -/
def levelImbalanceReal {Beta : Type v}
    (spectrum : FinitePairedSpectrum.{u, v} Beta)
    (level : spectrum.EnergyLevel) : ℝ :=
  (spectrum.levelImbalanceInt level : ℝ)

/-- The finite Boltzmann weight `exp(-βE)` for one spectral level. -/
noncomputable def boltzmannWeight {Beta : Type v}
    (spectrum : FinitePairedSpectrum.{u, v} Beta)
    (beta : Beta) (level : spectrum.EnergyLevel) : ℝ :=
  Real.exp (-(spectrum.betaValue beta) * spectrum.energy level)

/-- Regulated finite graded trace with its real Boltzmann factor. -/
noncomputable def gradedTraceReal {Beta : Type v}
    (spectrum : FinitePairedSpectrum.{u, v} Beta)
    (beta : Beta) : ℝ :=
  letI : Fintype spectrum.EnergyLevel := spectrum.fintypeEnergy
  ∑ level, spectrum.levelImbalanceReal level * spectrum.boltzmannWeight beta level

/-- Zero-mode contribution to the finite Witten index. -/
def zeroModeIndex {Beta : Type v}
    (spectrum : FinitePairedSpectrum.{u, v} Beta) : Int :=
  spectrum.zeroModeIndexValue

theorem positive_level_imbalance_zero {Beta : Type v}
    (spectrum : FinitePairedSpectrum.{u, v} Beta)
    (level : spectrum.EnergyLevel) (h_positive : ¬ spectrum.zeroEnergy level) :
    spectrum.levelImbalanceInt level = 0 := by
  simp [levelImbalanceInt, spectrum.positiveEnergy_pairing level h_positive]

theorem positive_level_imbalanceReal_zero {Beta : Type v}
    (spectrum : FinitePairedSpectrum.{u, v} Beta)
    (level : spectrum.EnergyLevel) (h_positive : ¬ spectrum.zeroEnergy level) :
    spectrum.levelImbalanceReal level = 0 := by
  simp [levelImbalanceReal, positive_level_imbalance_zero spectrum level h_positive]

theorem zero_level_boltzmannWeight {Beta : Type v}
    (spectrum : FinitePairedSpectrum.{u, v} Beta)
    (beta : Beta) (level : spectrum.EnergyLevel)
    (h_zero : spectrum.zeroEnergy level) :
    spectrum.boltzmannWeight beta level = 1 := by
  have h_energy : spectrum.energy level = 0 :=
    (spectrum.zeroEnergy_iff_energy_zero level).mp h_zero
  simp [boltzmannWeight, h_energy]

/-- Positive-energy paired levels do not contribute to the graded trace. -/
theorem positive_level_contribution_zero {Beta : Type v}
    (spectrum : FinitePairedSpectrum.{u, v} Beta)
    (beta : Beta) (level : spectrum.EnergyLevel)
    (h_positive : ¬ spectrum.zeroEnergy level) :
    spectrum.levelImbalanceReal level * spectrum.boltzmannWeight beta level = 0 := by
  simp [positive_level_imbalanceReal_zero spectrum level h_positive]

/-- Finite paired-spectrum derivation of the Witten-index trace formula. -/
theorem gradedTraceReal_eq_zeroModeIndex {Beta : Type v}
    (spectrum : FinitePairedSpectrum.{u, v} Beta) (beta : Beta) :
    spectrum.gradedTraceReal beta = (spectrum.zeroModeIndex : ℝ) := by
  rw [zeroModeIndex, spectrum.zeroModeIndex_eq, gradedTraceReal]
  letI : Fintype spectrum.EnergyLevel := spectrum.fintypeEnergy
  letI : DecidablePred spectrum.zeroEnergy := spectrum.decidableZeroEnergy
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro level _h_mem
  by_cases h_zero : spectrum.zeroEnergy level
  · simp [levelImbalanceReal, levelImbalanceInt, h_zero,
      zero_level_boltzmannWeight spectrum beta level h_zero]
  · simp [h_zero, positive_level_contribution_zero spectrum beta level h_zero]

/-- Finite paired-spectrum proof that the real regulated Witten trace is
integer-valued.  The integer is not introduced as a free metadata slot: it is
the zero-mode index obtained after positive-energy cancellation. -/
theorem gradedTraceReal_integerValued {Beta : Type v}
    (spectrum : FinitePairedSpectrum.{u, v} Beta) (beta : Beta) :
    ∃ index : Int, spectrum.gradedTraceReal beta = (index : ℝ) :=
  ⟨spectrum.zeroModeIndex, spectrum.gradedTraceReal_eq_zeroModeIndex beta⟩

/-- Finite paired-spectrum proof of β-independence. -/
theorem gradedTraceReal_betaIndependent {Beta : Type v}
    (spectrum : FinitePairedSpectrum.{u, v} Beta) (beta₁ beta₂ : Beta) :
    spectrum.gradedTraceReal beta₁ = spectrum.gradedTraceReal beta₂ := by
  calc
    spectrum.gradedTraceReal beta₁ = (spectrum.zeroModeIndex : ℝ) :=
      spectrum.gradedTraceReal_eq_zeroModeIndex beta₁
    _ = spectrum.gradedTraceReal beta₂ :=
      (spectrum.gradedTraceReal_eq_zeroModeIndex beta₂).symm

/-- Trace expression produced from a finite paired-spectrum theorem.

`WittenIndexData` stores an integer-valued trace evaluation, while the
physical finite trace here is real-valued.  This wrapper keeps the real trace
and the derived integer index together, with a theorem relating them. -/
structure DerivedFiniteWittenTrace (Beta : Type v) where
  beta : Beta
  realTrace : ℝ
  index : Int
  realTrace_eq_index : realTrace = (index : ℝ)

/-- The real trace expression and derived integer index at a chosen regulator. -/
noncomputable def derivedTraceExpression {Beta : Type v}
    (spectrum : FinitePairedSpectrum.{u, v} Beta)
    (beta : Beta) : DerivedFiniteWittenTrace Beta where
  beta := beta
  realTrace := spectrum.gradedTraceReal beta
  index := spectrum.zeroModeIndex
  realTrace_eq_index := spectrum.gradedTraceReal_eq_zeroModeIndex beta

/-- Build `WittenIndexData` from a finite paired-spectrum derivation. -/
noncomputable def toWittenIndexData {Beta : Type v} {RegulatorParameter : Type w}
    (spectrum : FinitePairedSpectrum.{u, v} Beta)
    (id : String) (system : SUSYQuantumMechanics)
    (positiveBeta_nonempty : ∃ beta, spectrum.positiveBeta beta)
    (regulatorParameter : RegulatorParameter)
    (definitionSupport traceSupport betaIndependenceSupport
      positiveEnergyPairingSupport : SupportId) :
    WittenIndexData where
  id := id
  system := system
  Beta := Beta
  TraceExpression := DerivedFiniteWittenTrace Beta
  RegulatorParameter := RegulatorParameter
  positiveBeta := spectrum.positiveBeta
  positiveBeta_nonempty := positiveBeta_nonempty
  indexValue := fun _ => spectrum.zeroModeIndex
  traceExpressionAt := spectrum.derivedTraceExpression
  traceValue := fun trace => trace.index
  traceFormula := by
    intro beta _h_beta
    rfl
  regulatorParameter := regulatorParameter
  definitionSupport := definitionSupport
  traceSupport := traceSupport
  betaIndependenceSupport := betaIndependenceSupport
  positiveEnergyPairingSupport := positiveEnergyPairingSupport

theorem toWittenIndexData_betaIndependent {Beta : Type v}
    {RegulatorParameter : Type w}
    (spectrum : FinitePairedSpectrum.{u, v} Beta)
    (id : String) (system : SUSYQuantumMechanics)
    (positiveBeta_nonempty : ∃ beta, spectrum.positiveBeta beta)
    (regulatorParameter : RegulatorParameter)
    (definitionSupport traceSupport betaIndependenceSupport
      positiveEnergyPairingSupport : SupportId) :
    WittenIndexBetaIndependent
      (spectrum.toWittenIndexData id system positiveBeta_nonempty
        regulatorParameter definitionSupport traceSupport betaIndependenceSupport
        positiveEnergyPairingSupport) := by
  intro beta₁ beta₂ _h₁ _h₂
  rfl

theorem toWittenIndexData_nonzero {Beta : Type v}
    {RegulatorParameter : Type w}
    (spectrum : FinitePairedSpectrum.{u, v} Beta)
    (id : String) (system : SUSYQuantumMechanics)
    (positiveBeta_nonempty : ∃ beta, spectrum.positiveBeta beta)
    (regulatorParameter : RegulatorParameter)
    (definitionSupport traceSupport betaIndependenceSupport
      positiveEnergyPairingSupport : SupportId)
    (h_nonzero : spectrum.zeroModeIndex ≠ 0) :
    WittenIndexNonzero
      (spectrum.toWittenIndexData id system positiveBeta_nonempty
        regulatorParameter definitionSupport traceSupport betaIndependenceSupport
        positiveEnergyPairingSupport) := by
  obtain ⟨beta, h_beta⟩ := positiveBeta_nonempty
  exact ⟨beta, h_beta, h_nonzero⟩

/-- If a concrete finite paired-spectrum trace evaluates to a nonzero real
number, then the associated `WittenIndexData` has nonzero integer index. -/
theorem toWittenIndexData_nonzero_of_gradedTraceReal_ne_zero {Beta : Type v}
    {RegulatorParameter : Type w}
    (spectrum : FinitePairedSpectrum.{u, v} Beta)
    (id : String) (system : SUSYQuantumMechanics)
    (positiveBeta_nonempty : ∃ beta, spectrum.positiveBeta beta)
    (regulatorParameter : RegulatorParameter)
    (definitionSupport traceSupport betaIndependenceSupport
      positiveEnergyPairingSupport : SupportId)
    (beta : Beta) (h_beta : spectrum.positiveBeta beta)
    (h_trace : spectrum.gradedTraceReal beta ≠ 0) :
    WittenIndexNonzero
      (spectrum.toWittenIndexData id system positiveBeta_nonempty
        regulatorParameter definitionSupport traceSupport betaIndependenceSupport
        positiveEnergyPairingSupport) := by
  refine ⟨beta, h_beta, ?_⟩
  intro h_index_zero
  have h_zero : spectrum.zeroModeIndex = 0 := by
    simpa [toWittenIndexData] using h_index_zero
  apply h_trace
  calc
    spectrum.gradedTraceReal beta = (spectrum.zeroModeIndex : ℝ) :=
      spectrum.gradedTraceReal_eq_zeroModeIndex beta
    _ = 0 := by simp [h_zero]

end FinitePairedSpectrum

namespace FiniteBlockPairedSpectrum

/-- Finite block-paired spectra inherit the real Witten-trace cancellation
theorem after conversion to `FinitePairedSpectrum`. -/
theorem gradedTraceReal_eq_zeroModeIndex_from_blocks {Beta : Type v}
    (spectrum : FiniteBlockPairedSpectrum.{u, v} Beta)
    (beta : Beta) :
    (spectrum.toFinitePairedSpectrum).gradedTraceReal beta =
      ((spectrum.toFinitePairedSpectrum).zeroModeIndex : ℝ) :=
  (spectrum.toFinitePairedSpectrum).gradedTraceReal_eq_zeroModeIndex beta

/-- Finite block-paired spectra inherit integer-valued regulated Witten traces
from the block-derived positive-energy cancellation theorem. -/
theorem gradedTraceReal_integerValued_from_blocks {Beta : Type v}
    (spectrum : FiniteBlockPairedSpectrum.{u, v} Beta)
    (beta : Beta) :
    ∃ index : Int,
      (spectrum.toFinitePairedSpectrum).gradedTraceReal beta = (index : ℝ) :=
  (spectrum.toFinitePairedSpectrum).gradedTraceReal_integerValued beta

/-- In a finite block-paired spectrum, a nonzero Witten index forces a
nonempty zero-mode sector.  This is the finite algebraic core behind the
physics slogan that a nonzero Witten index detects supersymmetric ground
states; analytic and continuum bridges remain separate hypotheses. -/
theorem zeroModeIndex_nonzero_implies_zeroMode_present {Beta : Type v}
    (spectrum : FiniteBlockPairedSpectrum.{u, v} Beta)
    (h_nonzero : (spectrum.toFinitePairedSpectrum).zeroModeIndex ≠ 0) :
    0 < spectrum.bosonicZeroModes ∨ 0 < spectrum.fermionicZeroModes := by
  by_contra hnone
  push_neg at hnone
  have hb : spectrum.bosonicZeroModes = 0 := Nat.eq_zero_of_le_zero hnone.1
  have hf : spectrum.fermionicZeroModes = 0 := Nat.eq_zero_of_le_zero hnone.2
  apply h_nonzero
  simp [FinitePairedSpectrum.zeroModeIndex, toFinitePairedSpectrum, hb, hf]

/-- A nonzero finite block-derived index gives an actual inhabited typed
zero-mode sector.  This is stronger than merely reporting a positive numeric
count. -/
theorem zeroModeIndex_nonzero_implies_zeroMode_nonempty {Beta : Type v}
    (spectrum : FiniteBlockPairedSpectrum.{u, v} Beta)
    (h_nonzero : (spectrum.toFinitePairedSpectrum).zeroModeIndex ≠ 0) :
    Nonempty spectrum.BosonicZeroMode ∨ Nonempty spectrum.FermionicZeroMode := by
  letI : Fintype spectrum.BosonicZeroMode := spectrum.bosonicZeroModeFintype
  letI : Fintype spectrum.FermionicZeroMode := spectrum.fermionicZeroModeFintype
  cases spectrum.zeroModeIndex_nonzero_implies_zeroMode_present h_nonzero with
  | inl h_boson =>
      exact Or.inl ((Fintype.card_pos_iff).mp h_boson)
  | inr h_fermion =>
      exact Or.inr ((Fintype.card_pos_iff).mp h_fermion)

end FiniteBlockPairedSpectrum

namespace FiniteBlockGroundStateSpectrum

/-- A state lies in the typed bosonic zero-mode image when it is one of the
selected bosonic zero-mode representatives. -/
def IsBosonicZeroModeState {Beta : Type v}
    (spectrum : FiniteBlockGroundStateSpectrum.{u, v} Beta)
    (state : spectrum.State) : Prop :=
  ∃ mode, state = spectrum.bosonicZeroModeState mode

/-- A state lies in the typed fermionic zero-mode image when it is one of the
selected fermionic zero-mode representatives. -/
def IsFermionicZeroModeState {Beta : Type v}
    (spectrum : FiniteBlockGroundStateSpectrum.{u, v} Beta)
    (state : spectrum.State) : Prop :=
  ∃ mode, state = spectrum.fermionicZeroModeState mode

/-- A finite ground state is not accepted via a free predicate: it must be one
of the selected bosonic or fermionic zero-mode representatives. -/
def IsZeroModeState {Beta : Type v}
    (spectrum : FiniteBlockGroundStateSpectrum.{u, v} Beta)
    (state : spectrum.State) : Prop :=
  spectrum.IsBosonicZeroModeState state ∨ spectrum.IsFermionicZeroModeState state

/-- A nonzero finite block-derived index gives an actual zero-energy state in
one of the graded sectors.  Analytic continuum and regulator bridges are still
separate hypotheses; this theorem only performs the finite ground-state step. -/
theorem zeroModeIndex_nonzero_implies_zeroEnergyState {Beta : Type v}
    (spectrum : FiniteBlockGroundStateSpectrum.{u, v} Beta)
    (h_nonzero :
      (spectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).zeroModeIndex ≠ 0) :
    ∃ state : spectrum.State,
      spectrum.zeroEnergyCondition state ∧ spectrum.IsZeroModeState state := by
  have h_sector :
      Nonempty spectrum.BosonicZeroMode ∨ Nonempty spectrum.FermionicZeroMode :=
    FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_nonempty
      spectrum.toFiniteBlockPairedSpectrum h_nonzero
  cases h_sector with
  | inl h_boson =>
      rcases h_boson with ⟨mode⟩
      exact
        ⟨spectrum.bosonicZeroModeState mode,
          spectrum.bosonicZeroMode_zeroEnergy mode,
          Or.inl ⟨mode, rfl⟩⟩
  | inr h_fermion =>
      rcases h_fermion with ⟨mode⟩
      exact
        ⟨spectrum.fermionicZeroModeState mode,
          spectrum.fermionicZeroMode_zeroEnergy mode,
          Or.inr ⟨mode, rfl⟩⟩

/-- A nonzero finite graded trace produces an actual zero-energy state in one
of the graded sectors.  This composes the finite trace-cancellation theorem
with the finite zero-mode ground-state bridge, so users do not need to insert
a separate nonzero-index hypothesis by hand. -/
theorem zeroEnergyState_of_gradedTraceReal_ne_zero {Beta : Type v}
    (spectrum : FiniteBlockGroundStateSpectrum.{u, v} Beta)
    (beta : Beta)
    (h_trace :
      (spectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).gradedTraceReal beta ≠ 0) :
    ∃ state : spectrum.State,
      spectrum.zeroEnergyCondition state ∧ spectrum.IsZeroModeState state := by
  have h_nonzero :
      (spectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).zeroModeIndex ≠ 0 := by
    intro h_index_zero
    apply h_trace
    calc
      (spectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).gradedTraceReal beta =
          (((spectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).zeroModeIndex) : ℝ) :=
        (spectrum.toFiniteBlockPairedSpectrum).gradedTraceReal_eq_zeroModeIndex_from_blocks beta
      _ = 0 := by simp [h_index_zero]
  exact spectrum.zeroModeIndex_nonzero_implies_zeroEnergyState h_nonzero

end FiniteBlockGroundStateSpectrum

end PhysicsLogic.QFT.Supersymmetry
